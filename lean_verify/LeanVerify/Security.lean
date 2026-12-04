import LeanVerify.Invariants
namespace LeanVerify
theorem cause_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : causeMint st amt val = none := by
  simp [causeMint, hLock]

theorem cause_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * causeUnitCostWei) : causeMint st amt val = none := by
  unfold causeMint
  simp [Nat.not_le_of_lt hUnder]

theorem cause_zero_owner_rejected (st : ContractState) :
    causeAcceptOwner st 0 = none := by
  simp [causeAcceptOwner]
end LeanVerify

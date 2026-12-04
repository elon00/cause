import LeanVerify.Correctness
namespace LeanVerify
def causeInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (causeMint causeInit 2 (2 * causeUnitCostWei)).isSome = true := by decide
example : causeMint { causeInit with locked := 2 } 1 causeUnitCostWei = none := by decide
example : causeAcceptOwner causeInit 0 = none := by decide
end LeanVerify

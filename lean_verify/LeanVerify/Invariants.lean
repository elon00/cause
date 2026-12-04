import LeanVerify.Transitions
namespace LeanVerify
def causeSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= causeMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify

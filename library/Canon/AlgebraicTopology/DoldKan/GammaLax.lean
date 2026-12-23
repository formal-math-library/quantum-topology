import Canon.AlgebraicTopology.DoldKan.GammaLax.AWBasic
import Canon.AlgebraicTopology.DoldKan.GammaLax.Counit
import Canon.AlgebraicTopology.DoldKan.GammaLax.Forget

namespace DGNerve

/-- The laws of the Alexander–Whitney maps: a chain map in every degree, killing degeneracies,
natural, coassociative and counital against Mathlib's monoidal structures, with `N_1(𝟙) = 0`. -/
theorem nLaws : NLaws where
  aw := AW.awComm
  pInfty X Y := AWBasic.awPInfty X Y (AW.awComm X Y)
  eta := AWBasic.etaCycle
  natL := AWBasic.awNatL AW.awComm
  natR := AWBasic.awNatR AW.awComm
  coassoc := AWAssoc.awCoassoc AW.awComm fun X Y ↦ AWBasic.awPInfty X Y (AW.awComm X Y)
  counitL := AWAssoc.awCounitL AWBasic.etaCycle AW.awComm
  counitR := AWAssoc.awCounitR AWBasic.etaCycle AW.awComm

/-- The forgetful functor's lax structure sends the point to `1` and `(m, n)` to `m ⊗ₜ n`. -/
theorem forgetPin' : ForgetPin := forgetPin

end DGNerve

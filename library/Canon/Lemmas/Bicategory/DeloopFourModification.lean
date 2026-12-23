/-
Monoidal modifications in the double delooping of `ℤ/4`.
-/
import Canon.Lemmas.Bicategory.DeloopFour
import Mathlib.Tactic.Ring

/-!
# Monoidal modifications in the double delooping of `ℤ/4`

A modification between two transformation data `transData … q e` and `transData … q' e'` on
the identity transformation of `scale k` is an element `c` of `ℤ/4`. It is monoidal exactly
when `c = q - q'` (compatibility with the tensor cells `Π`) and `c = e - e'` (compatibility
with the unit cells `M`): `transMod` builds it, and `monoidalModification_val` shows that every
monoidal modification has this value.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.DeloopFour

/-- The monoidal modification with value `c` from `transData … q e` to `transData … q' e'`,
for `c = q - q'` and `c = e - e'`. -/
def transMod (k w g d w' g' d' q e q' e' c : ZMod 4) (hq : c = q - q') (he : c = e - e') :
    MonoidalModification (transData k w g d w' g' d' q e) (transData k w g d w' g' d' q' e') where
  toModification := scaleMod k c
  tensor_comm A B := by
    cases A; cases B
    subst hq
    show ((q - q' : ZMod 4) + (q - q')) + q' = q + (q - q')
    ring
  unit_comm := by
    subst he
    show ((e - e' : ZMod 4)) + e' = e
    ring

/-- The value of `transMod`. -/
theorem transMod_val (k w g d w' g' d' q e q' e' c : ZMod 4) (hq : c = q - q')
    (he : c = e - e') : val ((transMod k w g d w' g' d' q e q' e' c hq he).app pt) = c :=
  rfl

/-- Every monoidal modification from `transData … q e` to `transData … q' e'` has the value
`q - q'`, by its compatibility with the tensor cells. -/
theorem monoidalModification_val_tensor (k w g d w' g' d' q e q' e' : ZMod 4)
    (μ : MonoidalModification (transData k w g d w' g' d' q e)
      (transData k w g d w' g' d' q' e')) : val (μ.app pt) = q - q' := by
  have h : (val (μ.app pt) + val (μ.app pt)) + q' = q + val (μ.app pt) := μ.tensor_comm pt pt
  have key : ∀ c q q' : ZMod 4, c + c + q' = q + c → c = q - q' := by decide
  exact key _ _ _ h

/-- Every monoidal modification from `transData … q e` to `transData … q' e'` has the value
`e - e'`, by its compatibility with the unit cells. -/
theorem monoidalModification_val_unit (k w g d w' g' d' q e q' e' : ZMod 4)
    (μ : MonoidalModification (transData k w g d w' g' d' q e)
      (transData k w g d w' g' d' q' e')) : val (μ.app pt) = e - e' := by
  have h : val (μ.app pt) + e' = e := μ.unit_comm
  have key : ∀ c e e' : ZMod 4, c + e' = e → c = e - e' := by decide
  exact key _ _ _ h

/-- Every monoidal modification between monoidal transformation data in the double delooping
of `ℤ/4` has as value the difference of the tensor cells of its source and its target. -/
theorem monoidalModification_val {H₁ H₂ : MonoidalHomomorphismData tensorUnit tensorUnit}
    {θ θ' : MonoidalTransformationData H₁ H₂} (μ : MonoidalModification θ θ') :
    val (μ.app pt) = val (θ.tensorMod pt pt).hom - val (θ'.tensorMod pt pt).hom := by
  have h : (val (μ.app pt) + val (μ.app pt)) + val (θ'.tensorMod pt pt).hom =
      val (θ.tensorMod pt pt).hom + val (μ.app pt) := μ.tensor_comm pt pt
  have key : ∀ c q q' : ZMod 4, c + c + q' = q + c → c = q - q' := by decide
  exact key _ _ _ h

end CategoryTheory.Bicategory.DeloopFour

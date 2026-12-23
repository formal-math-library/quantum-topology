import Canon.Bridge.Proofs.Hopf.UniversalInvariant
import Canon.Hennings.BottomTangle
import Canon.Hopf.Integral
import Canon.Other.Proofs.Lemmas.HopfAlgebra.RibbonUnimodular
import Canon.Other.Proofs.QuantumInvariant.Hennings.FullTwist

/-!
# The Hennings value of a bottom tangle word and that of its diagram

The Hennings value of a sliced word with framings is the number the other part of the library gives to the
bottom tangle diagram of the word with the same framings and a framed link with the same indices
of inertia.

## Main results

* `Hopf.IsLeftIntegralOn.isHenningsIntegral`: a left integral that is invertible at the ribbon
  element and at its inverse is a functional of the Hennings invariant.
* `Hennings.surgeryValue_eq_other`: the two values are equal.
-/

noncomputable section

open scoped TensorProduct
open Diagram.Sliced

namespace Hopf

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}
  {lam : A →ₗ[k] k}

/-- A left integral on a finite-dimensional ribbon Hopf algebra with non-zero values at the
ribbon element and at its inverse is a functional of the Hennings invariant: it is ad-invariant,
the Hopf algebra being unimodular. -/
theorem IsLeftIntegralOn.isHenningsIntegral [FiniteDimensional k A] (hlam : IsLeftIntegralOn k lam)
    (hv : IsRibbonElement k R v) (hpos : lam v ≠ 0) (hneg : lam (Ring.inverse v) ≠ 0) :
    Canon.IsHenningsIntegral hv.toOther lam := by
  rw [hv.ringInverse_eq] at hneg
  exact ⟨hv.toOther.isAdInvariant hlam hpos hneg, hlam, hpos.isUnit, hneg.isUnit⟩

/-- An integral power of the ribbon element. -/
theorem IsRibbonElement.zpowInverse_eq_ribbonPower (hv : IsRibbonElement k R v) (m : ℤ) :
    Hennings.zpowInverse v m = Canon.ribbonPower hv.toOther m := by
  cases m with
  | ofNat a => simp [Hennings.zpowInverse, Canon.ribbonPower]
  | negSucc a => simp [Hennings.zpowInverse, Canon.ribbonPower, hv.ringInverse_eq, ← inv_pow]

end Hopf

namespace Hennings

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- The Hennings value of a word with framings is that of its bottom tangle diagram and of a
framed link with the same indices of inertia. -/
theorem surgeryValue_eq_other (hv : Hopf.IsRibbonElement k R v) (lam : A →ₗ[k] k)
    {w : List (List Diagram.Elementary)} {n : ℕ} (hT : IsBottomTangle w n) (f : Fin n → ℤ)
    (F : Canon.SpatialFramedLink)
    (hp : ((bottomLinkingMatrix w n + Matrix.diagonal f).map (Int.cast : ℤ → ℝ)).posInertia =
      F.sigmaPos)
    (hn : ((bottomLinkingMatrix w n + Matrix.diagonal f).map (Int.cast : ℤ → ℝ)).negInertia =
      F.sigmaNeg) :
    surgeryValue k R v lam w f =
      Canon.henningsPresentationValue hv.toOther lam hT.toDiagram f F := by
  have h1 : Canon.ribbonPower hv.toOther (-1) = Ring.inverse v := by
    simp [Canon.ribbonPower, hv.ringInverse_eq]
  have h2 : Canon.ribbonPower hv.toOther 1 = v := by simp [Canon.ribbonPower]
  rw [surgeryValue, Canon.henningsPresentationValue, Canon.henningsTangleValue,
    hv.universalInvariant_toDiagram hT, hp, hn, h1, h2]
  simp only [Ring.inverse_eq_inv', zpow_neg, zpow_natCast]
  congr 1
  generalize Hopf.universalInvariant k R v w n = J
  induction J using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    simp [Hopf.piTensorForm, Canon.tensorFunctional, hv.zpowInverse_eq_ribbonPower]
  | add x y hx hy => rw [mul_add, map_add, map_add, map_add, hx, hy]

end Hennings

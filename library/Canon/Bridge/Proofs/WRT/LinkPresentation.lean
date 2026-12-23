/-
Values of framed links as values of the manifolds they present.
-/
import Canon.Bridge.Proofs.Surgery.Converse
import Canon.Bridge.Proofs.Surgery.LickorishWallace
import Canon.Bridge.Proofs.WRT.Manifold
import Canon.Lemmas.WRT.FourthRoot
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold

/-!
# Framed links, presented manifolds and their values

## Main results

* `WRT.exists_isSurgery_and_isWRTInvariant_of_isLinkValue`: a value of a framed link of the sphere
  is a value of a manifold that it presents.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace WRT

/-- A value of a framed link of the sphere at a primitive `4r`-th root `A` is the value at `-A` of
a result of surgery on it in the other development. -/
theorem exists_isSurgery_and_isWRTInvariant_of_isLinkValue {r : ℕ} {A : ℂˣ} (hr : 0 < r)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (n : ℕ)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (s : ℂ)
    (h : IsLinkValue r A L s) :
    ∃ N : Canon.ClosedOrientedManifold 3,
      Kirby.IsSurgery L N.carrier (Manifold.Orientation.ofOther N.orientation) ∧
        N.IsWRTInvariant r (-A) s := by
  obtain ⟨F, e, hiso⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne L
  obtain ⟨N, hN, hS⟩ := Kirby.exists_isSurgery_and_isSurgeryPresentation hiso
  have hA' : IsPrimitiveRoot ((-A : ℂˣ) : ℂ) (4 * r) := by
    rw [Units.val_neg]
    exact isPrimitiveRoot_neg_of_four_mul hr.ne' hA
  refine ⟨N, hS, ⟨hr, hA'⟩, F, ⟨N, hN, Canon.AreOrientedHomeomorphic.refl _⟩, ?_⟩
  rcases eq_or_ne r 1 with rfl | h1
  · rw [if_pos rfl]
    exact isLinkValue_one_iff.1 h
  · rw [if_neg h1]
    rw [← neg_neg A] at h
    exact h.isWRTValue (by omega) hiso

end WRT

end

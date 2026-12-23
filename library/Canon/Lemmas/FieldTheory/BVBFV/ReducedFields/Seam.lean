/-
Classes of the pieces of a gluing on the seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ReducedFields.Restriction

/-!
# Classes on the seam

The classes of `H(M₁, ∂₁M₁)` and those of `H(M₂, ∂₂M₂)` restrict to the seam `Σ` of a gluing.
A class of the first kind comes from the glued manifold if and only if its restriction is
orthogonal, for the Poincaré pairing of `Σ`, to the restrictions from the second piece, and the
same with the pieces exchanged.

## Main results

* `BVBFV.BoundaryGluing.poincare_seam`: the pairing of two restrictions is an integral over `Σ`.
* `BVBFV.BoundaryGluing.exists_restrictA_eq_iff`, `exists_restrictB_eq_iff`
-/

open scoped Manifold ContDiff
open Manifold FurtherNotions.BVBFV

set_option maxSynthPendingDepth 3

namespace BVBFV.BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {p q : ℕ}

/-- The Poincaré pairing of the restrictions of two classes is the integral over the seam of the
wedge product of their forms. -/
theorem poincare_seam (β : P₂.closedB q) (α : P₁.closedA p) :
    G.poincare q p (G.seamB q (P₂.classB q β)) (G.seamA p (P₁.classA p α)) =
      integral (𝓡 n) G.seamOrientation
        (wedgeForms (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) β.1.1)
          (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) α.1.1)) :=
  rfl

/-- The Poincaré pairing vanishes unless the degrees add up to the dimension of the seam. -/
theorem poincare_eq_zero (h : q + p ≠ n) : G.poincare q p = 0 := by
  refine LinearMap.ext fun y => LinearMap.ext fun x => ?_
  suffices G.seamIntegral (q + p) = 0 from LinearMap.congr_fun this _
  refine LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun α => ?_
  exact dif_neg (by rwa [finrank_euclideanSpace_fin])

/-- A class on the first piece comes from the glued manifold if and only if its restriction to the
seam is orthogonal to those of the classes on the second piece. -/
theorem exists_restrictA_eq_iff {x : P₁.cohomologyA p} :
    (∃ x', G.restrictA p x' = x) ↔ G.seamA p x ∈ G.orthogonalA p := by
  obtain ⟨α, rfl⟩ := classA_surjective P₁ _ x
  simp only [orthogonalA, Submodule.mem_iInf, LinearMap.mem_ker]
  refine Iff.trans ⟨?_, ?_⟩ ((exists_restriction_eq_iffA G α).trans ⟨fun h q y => ?_,
    fun h q _ β => (G.poincare_seam β α).symm.trans (h q _)⟩)
  · rintro ⟨x, hx⟩
    obtain ⟨α', rfl⟩ := classA_surjective P _ x
    obtain ⟨α₁, hα₁⟩ := G.exists_restrictA α'
    exact ⟨α', α₁, hα₁, (G.restrictA_class α' α₁ hα₁).symm.trans hx⟩
  · rintro ⟨α', α₁, hα₁, h⟩
    exact ⟨_, (G.restrictA_class α' α₁ hα₁).trans h⟩
  · obtain ⟨β, rfl⟩ := classB_surjective P₂ _ y
    by_cases hpq : q + p = n
    · exact (G.poincare_seam β α).trans (h q hpq β)
    · rw [G.poincare_eq_zero hpq, LinearMap.zero_apply, LinearMap.zero_apply]

/-- A class on the second piece comes from the glued manifold if and only if its restriction to
the seam is orthogonal to those of the classes on the first piece. -/
theorem exists_restrictB_eq_iff {y : P₂.cohomologyB q} :
    (∃ y', G.restrictB q y' = y) ↔ G.seamB q y ∈ G.orthogonalB q := by
  obtain ⟨β, rfl⟩ := classB_surjective P₂ _ y
  simp only [orthogonalB, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.flip_apply]
  refine Iff.trans ⟨?_, ?_⟩ ((exists_restriction_eq_iffB G β).trans ⟨fun h p x => ?_,
    fun h p _ α => (G.poincare_seam β α).symm.trans (h p _)⟩)
  · rintro ⟨y, hy⟩
    obtain ⟨β', rfl⟩ := classB_surjective P _ y
    obtain ⟨β₂, hβ₂⟩ := G.exists_restrictB β'
    exact ⟨β', β₂, hβ₂, (G.restrictB_class β' β₂ hβ₂).symm.trans hy⟩
  · rintro ⟨β', β₂, hβ₂, h⟩
    exact ⟨_, (G.restrictB_class β' β₂ hβ₂).trans h⟩
  · obtain ⟨α, rfl⟩ := classA_surjective P₁ _ x
    by_cases hpq : q + p = n
    · exact (G.poincare_seam β α).trans (h p hpq α)
    · rw [G.poincare_eq_zero hpq, LinearMap.zero_apply, LinearMap.zero_apply]

end BVBFV.BoundaryGluing

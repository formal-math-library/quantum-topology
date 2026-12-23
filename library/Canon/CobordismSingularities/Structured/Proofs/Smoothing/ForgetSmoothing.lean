import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SimplexRetraction
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothFramesKan
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.DeformationCriterion

/-!
# Forgetting the smoothing is a weak equivalence

Smoothed frames on the boundary of a simplex over a family of frames on the simplex extend over
the family composed with the retraction onto the simplex and the hyperplanes, and this is
homotopic to the family relative to the boundary.

## Main results

* `CobordismSingularities.StrataSmoothing.isWeakEquivalence_forgetSmoothing`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
open CartesianMonoidalCategory (fst lift_fst_assoc)

namespace CobordismSingularities.StrataSmoothing

variable {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- **Forgetting the smoothing is a weak equivalence.** -/
theorem isWeakEquivalence_forgetSmoothing : Canon.IsWeakEquivalence X.forgetSmoothing := by
  have := kanComplex_smoothFrames X
  refine Canon.isWeakEquivalence_of_deformed_lifts _ (fst _ _) (fst _ _)
    (by simp [SSet.ι₀]) (by simp [SSet.ι₀]) rfl fun l σ τ hστ ↦ ?_
  obtain _ | l := l
  · obtain ⟨T, hT⟩ := exists_isSmoothing_zero (X := X) (SSet.yonedaEquiv τ)
    refine ⟨SSet.yonedaEquiv.symm ⟨(_, T), hT⟩, fst _ _ ≫ τ, fst _ _ ≫ σ,
      by simp [SSet.ι₀, SSet.ι₁], SSet.boundary.hom_ext₀, by simp [SSet.ι₀, SSet.ι₁], ?_,
      by simp [hστ]⟩
    rw [SSet.ι₁, lift_fst_assoc, Category.id_comp]
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp]
    exact (congrArg (X.forgetSmoothing.app (op ⦋0⦌))
      (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := X.smoothFrames)) ⟨(_, T), hT⟩)).symm
  · obtain ⟨p, hp, hext, hframe⟩ := exists_faceData_of_boundary X σ
    obtain ⟨r, hr, hr₁⟩ := ExtSimplex.exists_retraction_simplexAndHyperplanes (l + 1)
    obtain ⟨G, hG₀, hG₁, hG⟩ := ExtSimplex.exists_homotopy_comp τ r fun x hx ↦ hr₁ x (.inr hx)
    obtain ⟨P, hP₁, hP⟩ := exists_smoothFrame X (SSet.yonedaEquiv τ) Finset.univ r
      (fun a _ x hx ↦ hr₁ x (.inr ⟨a, hx⟩)) (.inr ⟨rfl, hr⟩) p
      (fun a _ b _ ↦ hp a trivial b trivial) (fun a _ ↦ hframe τ hστ a)
    have hext := hext P fun a ↦ hP a (Finset.mem_univ a)
    refine ⟨SSet.yonedaEquiv.symm P, G, fst _ _ ≫ σ, by simp [SSet.ι₀, SSet.ι₁],
      by simp [SSet.ι₁, hext], by simp [SSet.ι₁, hG₀],
      hG₁.trans (SSet.yonedaEquiv.injective ?_), ?_⟩
    · refine (Equiv.apply_symm_apply _ _).trans ?_
      rw [SSet.yonedaEquiv_comp]
      exact hP₁.symm.trans (congrArg (X.forgetSmoothing.app (op ⦋l + 1⦌))
        (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := X.smoothFrames)) P)).symm
    · rw [hG, ← hστ, Category.assoc]

end CobordismSingularities.StrataSmoothing

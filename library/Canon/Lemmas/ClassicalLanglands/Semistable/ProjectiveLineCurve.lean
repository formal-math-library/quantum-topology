import Canon.ClassicalLanglands.Curve
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineChart
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# The projective line as a curve

The two affine charts of the projective line over a field are connected and both contain the
generic point, so the projective line is a smooth projective connected curve; it has a closed
point.

## Main results

* `AlgebraicGeometry.projectiveLine.isSmoothProjectiveCurve_hom`.
* `AlgebraicGeometry.projectiveLine.nonempty_closedPoints`.
-/

noncomputable section

universe u

open CategoryTheory MvPolynomial TopologicalSpace

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.projectiveLine

variable (k : Type u) [Field k]

/-- The projective line over a field is a smooth projective connected curve. -/
theorem isSmoothProjectiveCurve_hom : IsSmoothProjectiveCurve (projectiveLine k).hom := by
  let 𝒜 := homogeneousSubmodule (Fin 2) k
  let η : ProjectiveSpectrum 𝒜 :=
    { asHomogeneousIdeal := ⊥
      isPrime := by
        rw [HomogeneousIdeal.toIdeal_bot]
        exact Ideal.isPrime_bot
      not_irrelevant_le := fun h ↦ by
        have hX : (X 0 : MvPolynomial (Fin 2) k) ∈ HomogeneousIdeal.irrelevant 𝒜 := by
          rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
            DirectSum.decompose_of_mem_ne _ (isHomogeneous_X k 0) one_ne_zero]
        have := h hX
        rw [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at this
        exact X_ne_zero _ this }
  have hη : ∀ i : Fin 2, η ∈ Set.range (chart k i) := fun i ↦ by
    have h : (chart k i).opensRange = Proj.basicOpen (grading 1 k) (X i) := by
      change (Spec.map (chartEquiv k i).symm.toCommRingCatIso.hom ≫
        Proj.awayι (grading 1 k) (X i) (coordinate_mem 1 k i) one_pos).opensRange = _
      rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]
    change η ∈ (chart k i).opensRange
    rw [h]
    show X i ∉ η.asHomogeneousIdeal
    intro hm
    change X i ∈ (⊥ : HomogeneousIdeal 𝒜).toIdeal at hm
    rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at hm
    exact X_ne_zero _ hm
  refine { toSmoothOfRelativeDimension := inferInstance, toIsProper := inferInstance,
           connectedSpace := connectedSpace_iff_univ.2 ?_ }
  have hcov : Set.range (chart k 0) ∪ Set.range (chart k 1) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have hx : x ∈ ⨆ i : Fin 2, (chart k i).opensRange := iSup_opensRange_chart k ▸ trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  exact hcov ▸ (isConnected_range (chart k 0).continuous).union ⟨η, hη 0, hη 1⟩
    (isConnected_range (chart k 1).continuous)

/-- The projective line has a closed point. -/
theorem nonempty_closedPoints : Nonempty (closedPoints (projectiveLine k).left) := by
  have := (isSmoothProjectiveCurve_hom k).connectedSpace
  have : CompactSpace (projectiveLine k).left :=
    QuasiCompact.compactSpace_of_compactSpace (projectiveLine k).hom
  obtain ⟨y, -, hy⟩ :=
    isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := (projectiveLine k).left))
  exact ⟨⟨y, hy⟩⟩

end AlgebraicGeometry.projectiveLine

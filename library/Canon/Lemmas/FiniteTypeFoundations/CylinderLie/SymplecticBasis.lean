import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Coordinates
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.SurfaceBasis

/-!
# The meridians and the parallels are a basis of the rational homology

## Main results

* `FiniteTypeFoundations.CylinderLie.exists_basis_rationalHomology`
-/

namespace FiniteTypeFoundations.CylinderLie

/-- **The classes `α_i` of the meridians and `β_i` of the parallels are a basis of `H_ℚ`**. -/
theorem exists_basis_rationalHomology (g : ℕ) :
    ∃ b : Module.Basis (Fin g ⊕ Fin g) ℚ (RationalHomology g),
      ∀ i, b (Sum.inl i) = rationalMeridian i ∧ b (Sum.inr i) = rationalParallel i := by
  have hs : ∀ x : RationalHomology g, x = ∑ i, meridianCoord i x • rationalMeridian i +
      ∑ i, parallelCoord i x • rationalParallel i := by
    refine fun x => LinearMap.congr_fun (f := LinearMap.id)
      (g := ∑ i, (meridianCoord i).smulRight (rationalMeridian i) +
        ∑ i, (parallelCoord i).smulRight (rationalParallel i))
      (hom_ext_rationalClasses (fun j => ?_) fun j => ?_) x |>.trans ?_ <;>
    simp [LinearMap.sum_apply, meridianCoord_meridian, meridianCoord_parallel,
      parallelCoord_meridian, parallelCoord_parallel]
  have hl : LinearIndependent ℚ
      (Sum.elim rationalMeridian rationalParallel : Fin g ⊕ Fin g → RationalHomology g) := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    rw [Fintype.sum_sum_type] at hc
    rintro (i | i)
    · simpa [meridianCoord_meridian, meridianCoord_parallel] using congrArg (meridianCoord i) hc
    · simpa [parallelCoord_meridian, parallelCoord_parallel] using congrArg (parallelCoord i) hc
  refine ⟨.mk hl fun x _ => ?_, fun i => by simp⟩
  rw [hs x]
  exact add_mem
    (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
    (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr i, rfl⟩))

end FiniteTypeFoundations.CylinderLie

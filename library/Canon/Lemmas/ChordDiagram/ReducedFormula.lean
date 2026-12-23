/-
The formula for the coproduct of unframed chord diagrams.
-/
import Canon.Lemmas.ChordDiagram.ReducedBialgebra

/-!
# The coproduct of unframed chord diagrams on the diagrams

The coproduct of unframed chord diagrams is determined by its values on the classes of diagrams.
The class of a diagram `D` goes to the sum of the tensors `D_J ⊗ D_J̄` over all sets `J` of chords
of `D`, where `D_J` retains the chords of `J` and `D_J̄` the others.

## Main results

* `ChordDiagram.ReducedSpace.comul_of_mk`: the formula.
* `ChordDiagram.ReducedSpace.eq_comul_iff`: the coproduct is the one linear map with this formula.
-/

noncomputable section

open scoped TensorProduct

namespace ChordDiagram.ReducedSpace

variable (R : Type*) [CommRing R] {k : ℕ}

/-- The coproduct of the class of an unframed chord diagram `D`, given by a Gauss code `w`: the sum
over all sets `J` of chords of `D` of the tensor of the classes of the diagram with the chords of
`J` and of the diagram with the other chords. -/
theorem comul_of_mk {w : Fin k → List ℕ} (hw : IsCode w) :
    ReducedSpace.comul R k (ReducedSpace.of R (OnCircles.mk w hw)) =
      ∑ J ∈ (flat w).toFinset.powerset,
        ReducedSpace.of R (OnCircles.mk (restrict w J) (hw.restrict J)) ⊗ₜ[R]
          ReducedSpace.of R
            (OnCircles.mk (restrict w ((flat w).toFinset \ J)) (hw.restrict _)) := by
  rw [← Space.toReduced_of, comul_toReduced, ChordDiagram.comul_of_mk R hw, map_sum]
  simp only [TensorProduct.map_tmul, Space.toReduced_of]

variable {R}

/-- **The coproduct of unframed chord diagrams** is the one linear map that sends the class of every
diagram `D` to the sum of the tensors `D_J ⊗ D_J̄` over all sets `J` of chords of `D`. -/
theorem eq_comul_iff {δ : ReducedSpace R k →ₗ[R] ReducedSpace R k ⊗[R] ReducedSpace R k} :
    δ = ReducedSpace.comul R k ↔ ∀ (w : Fin k → List ℕ) (hw : IsCode w),
      δ (ReducedSpace.of R (OnCircles.mk w hw)) =
        ∑ J ∈ (flat w).toFinset.powerset,
          ReducedSpace.of R (OnCircles.mk (restrict w J) (hw.restrict J)) ⊗ₜ[R]
            ReducedSpace.of R
              (OnCircles.mk (restrict w ((flat w).toFinset \ J)) (hw.restrict _)) := by
  refine ⟨fun h w hw => h ▸ comul_of_mk R hw, fun h => LinearMap.ext fun x => ?_⟩
  obtain ⟨x, rfl⟩ := Space.toReduced_surjective R x
  refine LinearMap.congr_fun (f := δ ∘ₗ Space.toReduced R k)
    (g := ReducedSpace.comul R k ∘ₗ Space.toReduced R k) (Space.hom_ext fun D => ?_) x
  obtain ⟨w, hw, rfl⟩ := OnCircles.exists_mk D
  simp only [LinearMap.comp_apply, Space.toReduced_of, h, comul_of_mk]

end ChordDiagram.ReducedSpace

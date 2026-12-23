/-
The peripheral pair of the great circle of the 3-sphere and the representations of its group.
-/
import Canon.Knot.PeripheralPair
import Canon.Lemmas.APolynomial.Examples
import Canon.Lemmas.Knot.GreatCircleGroup
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Knot.SphereTubeOrientation
import Canon.Lemmas.Knot.TubePreservesOrientation

/-!
# The peripheral pair of the great circle

The great circle of the 3-sphere is the unknot.  The untwisted standard tube `SphereTube.tube 0`
is zero-framed and preserves orientation, so its meridian class and its parallel class form a
peripheral pair; in the group of the great circle, which is infinite cyclic, the meridian class
is a generator and the parallel class is trivial.

* `Knot.SphereTube.isPeripheralPair_tube_zero`: the peripheral pair.
* `Knot.SphereTube.exists_hom_tube_zero_iff`: the pairs of upper left entries of the images of
  the parallel class and the meridian class under the representations in `SL₂(ℂ)` that make both
  upper triangular are the pairs `(1, m)` with `m ≠ 0`.  It is stated over Mathlib and the
  peripheral pair alone.
-/

open Matrix

namespace Knot.SphereTube

/-- The meridian class and the parallel class of the untwisted tube of the great circle form a
peripheral pair. -/
theorem isPeripheralPair_tube_zero :
    IsPeripheralPair greatCircle ((tube 0).meridianClass 0) ((tube 0).parallelClass 0) :=
  ⟨tube 0, (tube_isZeroFramed_iff 0).2 rfl,
    (Tube.preservesOrientation_sphere_iff _).2 fun i y => frameDet_tube_pos 0 i y, Path.refl _,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩

/-- In the group of the great circle, identified with the integers, the meridian class of the
untwisted tube is the generator `1`. -/
theorem groupEquiv_meridianClass_tube_zero :
    groupEquiv ((tube 0).basePoint 0) ((tube 0).meridianClass 0) = Multiplicative.ofAdd 1 := by
  have h : groupEquiv ((tube 0).basePoint 0) ((tube 0).meridianClass 0) =
      Multiplicative.ofAdd (1 + 0 * 0) :=
    groupEquiv_tubeLoop 0 1 0 ((tube 0).torusLoop 0 1 0) fun _ => rfl
  simpa using h

/-- The parallel class of the untwisted tube of the great circle is trivial: the longitude of the
unknot bounds a disc in the complement. -/
theorem parallelClass_tube_zero : (tube 0).parallelClass 0 = 1 := by
  have h : groupEquiv ((tube 0).basePoint 0) ((tube 0).parallelClass 0) =
      Multiplicative.ofAdd (0 + 0 * 1) :=
    groupEquiv_tubeLoop 0 0 1 ((tube 0).torusLoop 0 0 1) fun _ => rfl
  apply (groupEquiv ((tube 0).basePoint 0)).injective
  rw [h, map_one]
  rfl

/-- The pairs of upper left entries of the images of the longitude and the meridian of the great
circle under the representations of its group that make both upper triangular: the first entry is
one and the second is any non-zero number. -/
theorem exists_hom_tube_zero_iff (v : Fin 2 → ℂ) :
    (∃ ρ : FundamentalGroup greatCircle.complement ((tube 0).basePoint 0) →*
        SpecialLinearGroup (Fin 2) ℂ,
      (ρ ((tube 0).parallelClass 0)) 1 0 = 0 ∧ (ρ ((tube 0).meridianClass 0)) 1 0 = 0 ∧
        (ρ ((tube 0).parallelClass 0)) 0 0 = v 0 ∧ (ρ ((tube 0).meridianClass 0)) 0 0 = v 1) ↔
      v 0 = 1 ∧ v 1 ≠ 0 := by
  constructor
  · rintro ⟨ρ, -, h2, h3, h4⟩
    rw [parallelClass_tube_zero, map_one] at h3
    exact ⟨h3.symm.trans (by simp), h4 ▸ SL2Triangular.apply_zero_zero_ne_zero h2⟩
  · intro h
    obtain ⟨ρ, g1, g2, g3, g4⟩ := (SL2Triangular.exists_hom_int_iff v).2 h
    refine ⟨ρ.comp (groupEquiv ((tube 0).basePoint 0)).toMonoidHom, ?_, ?_, ?_, ?_⟩
    · show (ρ (groupEquiv _ _)) 1 0 = 0
      rw [parallelClass_tube_zero, map_one]
      exact g1
    · show (ρ (groupEquiv _ _)) 1 0 = 0
      rw [groupEquiv_meridianClass_tube_zero]
      exact g2
    · show (ρ (groupEquiv _ _)) 0 0 = v 0
      rw [parallelClass_tube_zero, map_one]
      exact g3
    · show (ρ (groupEquiv _ _)) 0 0 = v 1
      rw [groupEquiv_meridianClass_tube_zero]
      exact g4

end Knot.SphereTube

/-
The places of anyons in convex position may be counted from any of them.
-/
import Canon.Lemmas.Anyon.MeasurementOnly.HalfTwist
import Canon.Lemmas.Braid.BandRotation
import Canon.Lemmas.Braid.Mirror
import Canon.Lemmas.FurtherTheory.SegmentBraid

/-!
# The first place of anyons in convex position

Points in convex position have only a cyclic order, and their places begin at one of them. The braid
that carries the first point, outside the convex hull of the others, to the end of the row makes the
next point the first one. It takes the straight segment between two points to the straight segment
between the same two.

## Main result

* `Anyon.exists_rotate_segmentProj`: the measurements of two anyons in convex position do not depend
  on the anyon at which the places begin.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

open Braid (band)
open Braid.BraidGroup (σ mirror toPerm)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] [BraidedCategory C]

/-- The half twist of a segment is the inverse mirror image of a band generator. -/
theorem exists_curve_segmentProj {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    ∃ γ : PairCurve N, γ.1 * σ γ.2 * γ.1⁻¹ = (mirror N (band i j))⁻¹ ∧
      ∀ (c : SimpleClass C) (x : Fin N → C), segmentProj c x i j = curveProj c γ x := by
  refine ⟨_, ?_, fun c x => dif_neg hij⟩
  rcases hij.lt_or_gt with h | h
  · have h' := Fin.lt_def.1 h
    simp only [min_eq_left h'.le, max_eq_right h'.le]
    rw [Braid.band_comm, FurtherTheory.mirror_band h]
  · have h' := Fin.lt_def.1 h
    simp only [min_eq_right h'.le, max_eq_left h'.le]
    rw [FurtherTheory.mirror_band h]

variable [IsUnitaryBraidedFusion C]

/-- **The places of anyons in convex position may be counted from any of them.** A unitary between
the state spaces takes each measurement of two of the anyons to the measurement of the same two,
with their places counted from the anyon that had the place `m`. -/
theorem exists_rotate_segmentProj {n : ℕ} (x : Fin (n + 1) → C) (m : Fin (n + 1)) :
    ∃ e : chargeObj x ≅ chargeObj (fun k => x (k + m)), dagger e.hom = e.inv ∧
      ∀ (c : SimpleClass C) (i j : Fin (n + 1)),
        segmentProj c x (i + m) (j + m) ≫ e.hom =
          e.hom ≫ segmentProj c (fun k => x (k + m)) i j := by
  obtain ⟨g, hg, hb⟩ := Braid.exists_conj_band m
  have h₁ (k : Fin (n + 1)) : x (toPerm (n + 1) (mirror (n + 1) g) k + m) = x k := by
    have := hg (k - m)
    rw [sub_add_cancel] at this
    rw [Braid.BraidGroup.toPerm_mirror, this, sub_add_cancel]
  have h₂ (k : Fin (n + 1)) : x (toPerm (n + 1) (mirror (n + 1) g)⁻¹ k) = x (k + m) := by
    rw [map_inv, Braid.BraidGroup.toPerm_mirror, Equiv.Perm.inv_eq_iff_eq.2 (hg k).symm]
  refine ⟨⟨braidMor (mirror (n + 1) g) x _ h₁, braidMor (mirror (n + 1) g)⁻¹ _ x h₂,
    braidMor_comp_inv _ _ _ h₁ h₂, ?_⟩, dagger_braidMor _ _ _ h₁ h₂, fun c i j => ?_⟩
  · rw [← braidMor_congr (inv_inv (mirror (n + 1) g))]
    exact braidMor_comp_inv _ _ _ h₂ (by rwa [inv_inv])
  · rcases eq_or_ne i j with rfl | hij
    · rw [segmentProj, dif_pos rfl, segmentProj, dif_pos rfl, Limits.zero_comp, Limits.comp_zero]
    · obtain ⟨γ, hγ, h⟩ := exists_curve_segmentProj (C := C) hij
      obtain ⟨γ', hγ', h'⟩ := exists_curve_segmentProj (C := C) ((add_left_injective m).ne hij)
      rw [h, h', curveProj_comp_braidMor]
      congr 1
      refine curveProj_eq_of_halfTwist_eq ?_ c _
      have e := congrArg (fun b => (mirror (n + 1) b)⁻¹) (hb i j)
      simp only [map_mul, map_inv, mul_inv_rev, inv_inv, ← hγ', ← hγ] at e
      rw [← e]
      group

end Anyon

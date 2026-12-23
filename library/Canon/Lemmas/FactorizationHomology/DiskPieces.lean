/-
Open pieces of surfaces that are model disks.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Canon.Lemmas.FactorizationHomology.DiskProducts
import Canon.Lemmas.FactorizationHomology.OpensEmbedding
import Canon.Lemmas.Manifold.OpensDiffeomorph

/-!
# Pieces of surfaces diffeomorphic to model disks

An injective local diffeomorphism carries an open subset diffeomorphically onto its image.  An
open subset of a model disk cut out by letting each coordinate range in the whole line, above a
bound or below a bound, is diffeomorphic to a model disk.

## Main results

* `FactorizationHomology.Surface.exists_diffeomorph_image`.
* `FactorizationHomology.Surface.exists_diffeomorph_disk_of_product`.
-/

universe u

open Set TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology

namespace Surface

variable {s t : Bool}

/-- An injective local diffeomorphism carries an open subset diffeomorphically onto an open
subset, its image. -/
theorem exists_diffeomorph_image {N : Surface.{u} t} {M : Surface.{u} s} {f : N → M}
    (hf : IsLocalDiffeomorph N.corners M.corners ∞ f) (hinj : Function.Injective f) (W : Opens N) :
    ∃ V : Opens M, (V : Set M) = f '' W ∧
      Nonempty (W ≃ₘ^∞⟮N.corners, M.corners⟯ V) := by
  let V : Opens M := ⟨f '' W, hf.isOpenMap _ W.isOpen⟩
  obtain ⟨Φ, -⟩ := Manifold.exists_diffeomorph_opens (V := W) (U := V) (fun x _ => hf x)
    hinj.injOn rfl
  exact ⟨V, rfl, ⟨Φ⟩⟩

/-- A range of values of one coordinate: all real numbers, those above a bound or those below a
bound. -/
def IsRayLike (constrained : Prop) (A : Set ℝ) : Prop :=
  A = univ ∨ (∃ a, A = Ioi a ∧ (constrained → 0 ≤ a)) ∨ ∃ b, A = Iio b ∧ (constrained → 0 < b)

/-- A ray, cut by the constraint on its coordinate, has a smooth change of variable onto the line
or onto the closed half-line. -/
theorem IsRayLike.exists_coordinate {σ : Finset (Fin 2)} {i : Fin 2} {A : Set ℝ}
    (h : IsRayLike (i ∈ σ) A) :
    ∃ (c : Bool) (f g : ℝ → ℝ), ContDiffOn ℝ ∞ f A ∧ ContDiff ℝ ∞ g ∧
      (∀ x ∈ A, (i ∈ σ → 0 ≤ x) → (c → 0 ≤ f x) ∧ g (f x) = x) ∧
      ∀ y, (c → 0 ≤ y) → g y ∈ A ∧ (i ∈ σ → 0 ≤ g y) ∧ f (g y) = y := by
  rcases h with rfl | ⟨a, rfl, ha⟩ | ⟨b, rfl, hb⟩
  · refine ⟨decide (i ∈ σ), id, id, contDiffOn_id, contDiff_id, fun x _ hx => ⟨?_, rfl⟩,
      fun y hy => ⟨mem_univ _, ?_, rfl⟩⟩
    · simpa using hx
    · simpa using hy
  · refine ⟨false, fun x => Real.log (x - a), fun y => a + Real.exp y, ?_, by fun_prop,
      fun x hx _ => ⟨by simp, ?_⟩, fun y _ => ⟨?_, fun hi => ?_, ?_⟩⟩
    · exact Real.contDiffOn_log.comp (contDiffOn_id.sub contDiffOn_const)
        fun x hx => (sub_pos.2 hx).ne'
    · simp only
      rw [Real.exp_log (sub_pos.2 hx)]
      ring
    · exact lt_add_of_pos_right a (Real.exp_pos y)
    · exact add_nonneg (ha hi) (Real.exp_pos y).le
    · simp [Real.log_exp]
  · by_cases hi : i ∈ σ
    · have hb0 := hb hi
      refine ⟨true, fun x => -Real.log ((b - x) / b), fun y => b - b * Real.exp (-y), ?_,
        by fun_prop, fun x hx hx0 => ⟨fun _ => ?_, ?_⟩, fun y hy => ⟨?_, fun _ => ?_, ?_⟩⟩
      · exact (Real.contDiffOn_log.comp ((contDiffOn_const.sub contDiffOn_id).div_const b)
          fun x hx => (div_pos (sub_pos.2 hx) hb0).ne').neg
      · exact neg_nonneg.2 (Real.log_nonpos (div_pos (sub_pos.2 hx) hb0).le
          ((div_le_one hb0).2 (by linarith [hx0 hi])))
      · simp only [neg_neg]
        rw [Real.exp_log (div_pos (sub_pos.2 hx) hb0)]
        field_simp
        ring
      · exact sub_lt_self b (mul_pos hb0 (Real.exp_pos _))
      · exact sub_nonneg.2 (mul_le_of_le_one_right hb0.le
          (Real.exp_le_one_iff.2 (by linarith [hy rfl])))
      · simp only [sub_sub_cancel, mul_div_cancel_left₀ _ hb0.ne', Real.log_exp, neg_neg]
    · refine ⟨false, fun x => Real.log (b - x), fun y => b - Real.exp y, ?_, by fun_prop,
        fun x hx _ => ⟨by simp, ?_⟩, fun y _ => ⟨?_, fun h => absurd h hi, ?_⟩⟩
      · exact Real.contDiffOn_log.comp (contDiffOn_const.sub contDiffOn_id)
          fun x hx => (sub_pos.2 hx).ne'
      · simp only
        rw [Real.exp_log (sub_pos.2 hx)]
        ring
      · exact sub_lt_self b (Real.exp_pos y)
      · simp [Real.log_exp]

/-- An open subset of a model disk in which each coordinate ranges in a line or a ray is
diffeomorphic to a model disk. -/
theorem exists_diffeomorph_disk_of_product {σ : Finset (Fin 2)} (V : Opens (disk.{u} s σ))
    (A : Fin 2 → Set ℝ) (hV : ∀ p, p ∈ V ↔ ∀ i, (ModelDisk.down p).val i ∈ A i)
    (hA : ∀ i, IsRayLike (i ∈ σ) (A i)) :
    ∃ σ' : Finset (Fin 2),
      Nonempty (V ≃ₘ^∞⟮(disk.{u} s σ).corners, (disk.{u} t σ').corners⟯ disk.{u} t σ') := by
  choose c f g hf hg hfA hgA using fun i => (hA i).exists_coordinate
  refine ⟨Finset.univ.filter fun i => c i = true,
    nonempty_diffeomorph_disk_of_coordinates V A hV f g hf hg (fun i x hx hσ => ?_)
      fun i y hy => hgA i y fun h => hy (by simp [h])⟩
  exact ⟨fun h => (hfA i x hx hσ).1 (by simpa using h), (hfA i x hx hσ).2⟩

end Surface

end FactorizationHomology

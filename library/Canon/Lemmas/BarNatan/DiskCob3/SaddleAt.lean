/-
Saddles over a disc.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Reverse
import Canon.Lemmas.BarNatan.DiskCob3.SaddleDisc
import Canon.Lemmas.BranchedCover.ThreeFold.ArcShape

/-!
# Saddles over a disc

## Main definitions and results

* `BarNatan.DiskCob3.SaddleAt S S' C k a`: the cobordism `C` is a saddle over the disc `k`.
* `BarNatan.DiskCob3.SaddleAt.reverse`: a saddle upside down.
-/

open Set Metric

namespace BarNatan.DiskCob3

open EmbeddedCob3 (curtain)

variable {B : Set ℂ} {S S' : DiskCob3 B} {C : Set (ℂ × ℝ)} {k : ℂ ≃ₜ ℂ} {a : ℝ}

/-- The cobordism `C` is the curtain over `S`, except over the disc `k`, where it is a saddle. -/
structure SaddleAt (S S' : DiskCob3 B) (C : Set (ℂ × ℝ)) (k : ℂ ≃ₜ ℂ) (a : ℝ) : Prop where
  isCobordism : IsCobordism S S' C
  sq_eq_one : a ^ 2 = 1
  image_subset : k '' closedBall 0 1 ⊆ ball 0 1
  inside : ∀ w t, ‖w‖ ≤ 1 → t ∈ Icc (0 : ℝ) 1 →
    ((k w, t) ∈ C ↔ crossingFun (ramp a (-a) t) w = 0)
  outside : ∀ z t, z ∉ k '' ball 0 1 → ((z, t) ∈ C ↔ z ∈ S.curve ∧ t ∈ Icc (0 : ℝ) 1)

theorem ramp_one_sub (a t : ℝ) : ramp a (-a) (1 - t) = ramp (-a) (- -a) t := by
  have h2 : 3 * (1 - t) - 1 = 1 - (3 * t - 1) := by ring
  rw [ramp, ramp, h2, BranchedCover.smoothTransition_one_sub]
  ring

/-- **A saddle upside down** is a saddle. -/
theorem SaddleAt.reverse (h : SaddleAt S S' C k a) : SaddleAt S' S (flip ⁻¹' C) k (-a) := by
  have hI : ∀ t : ℝ, 1 - t ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1 := fun t => by
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  refine ⟨h.isCobordism.reverse, by rw [neg_sq, h.sq_eq_one], h.image_subset, fun w t hw ht => ?_,
    fun z t hz => ?_⟩
  · rw [mem_preimage, flip_apply, h.inside w _ hw ((hI t).2 ht), ramp_one_sub]
  · have h1 : z ∈ S.curve ↔ z ∈ S'.curve := by
      obtain ⟨ε, hε, htop⟩ := h.isCobordism.exists_top
      obtain ⟨δ, hδ, hbot⟩ := h.isCobordism.exists_bottom
      rw [← htop z 1 (by linarith) le_rfl, ← hbot z 0 le_rfl hδ, h.outside z _ hz, h.outside z _ hz]
      simp
    rw [mem_preimage, flip_apply, h.outside z _ hz, h1, hI]

end BarNatan.DiskCob3

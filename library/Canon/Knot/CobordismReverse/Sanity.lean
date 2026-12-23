/-
Tests for the reverse of a link cobordism.
-/
import Canon.Knot.CobordismReverse
import Canon.Knot.RibbonConcordance
import Canon.Lemmas.Knot.Cobordism.Cup
import Canon.Lemmas.Knot.Cobordism.Reverse

/-!
# Tests for the reverse of a link cobordism

* The reverse of a birth has the points of a death, and no point above the height `1 / 2`.
* Reversing twice gives the cobordism back, and a product cobordism is its own reverse.
* The reverse of a concordance from `L₀` to `L₁` is a concordance from `L₁` to `L₀`.
* The reversal carries positive parametrized pieces to positive ones once their two parameters are
  exchanged, and not before: the orientation that the reflection carries over is reversed.
-/

namespace Knot.CobordismReverseTest

open scoped Manifold ContDiff
open Set

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- Value. The reverse of the birth of a circle has exactly the points of the death of a
circle. -/
theorem reverse_cap_carrier : capCobordism.reverse.carrier = cupCobordism.carrier := by
  ext ⟨x, t⟩
  show (x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile (1 - t)) ↔ (x, t) ∈ capFlip '' capCarrier
  exact (mem_image_capFlip_iff x t).symm

/-- Value. The reverse of a birth has no point above the height `1 / 2`, although the birth has
some at every such height. -/
theorem reverse_cap_above (x : EuclideanSpace ℝ (Fin 3)) {t : ℝ} (ht : 1 / 2 < t) :
    (x, t) ∉ capCobordism.reverse.carrier := by
  rw [reverse_cap_carrier]
  intro h
  have h1 := ((mem_image_capFlip_iff x t).1 h).2
  have hneg := capProfile_neg (show 1 - t < 1 / 2 by linarith)
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Property. Reversing twice gives the cobordism back. -/
theorem reverse_reverse' (S : LinkCobordism L₀ L₁) : S.reverse.reverse = S :=
  S.reverse_reverse

/-- Value. The product cobordism of a link is its own reverse, orientation included. -/
theorem reverse_cylinder' {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    (LinkCobordism.cylinder L).reverse = LinkCobordism.cylinder L :=
  LinkCobordism.reverse_cylinder L

/-- Property. A positive parametrized piece, reflected and with its parameters exchanged, is a
positive piece of the reverse. -/
theorem isPositiveChart_reverse' {S : LinkCobordism L₀ L₁} {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (h : IsPositiveChart S.carrier S.coframe V φ) :
    IsPositiveChart S.reverse.carrier S.reverse.coframe (Prod.swap ⁻¹' V)
      (timeFlip ∘ φ ∘ Prod.swap) :=
  LinkCobordism.isPositiveChart_reverse h

/-- Non-example. A positive parametrized piece only reflected is not a positive piece of the
reverse: the orientation is not the one that the reflection carries over. -/
theorem not_isPositiveChart_timeFlip {S : LinkCobordism L₀ L₁} {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (h : IsPositiveChart S.carrier S.coframe V φ)
    {q : ℝ × ℝ} (hq : q ∈ V) :
    ¬ IsPositiveChart S.reverse.carrier S.reverse.coframe V (timeFlip ∘ φ) := by
  intro h'
  have h1 := h'.wedge_pos hq
  have h2 := h.wedge_pos hq
  rw [fderiv_comp q (contDiff_timeFlip.differentiable (by simp) _) (h.differentiableAt hq),
    fderiv_timeFlip] at h1
  rw [LinkCobordism.reverse_coframe, show ((timeFlip ∘ φ) q).1 = (φ q).1 from rfl,
    show 1 - ((timeFlip ∘ φ) q).2 = (φ q).2 by
      rw [Function.comp_apply, timeFlip_apply]
      exact sub_sub_cancel 1 _] at h1
  simp only [ContinuousLinearMap.comp_apply, wedge_rescaleCoframe_neg_one] at h1
  simp only [wedge_apply, neg_apply] at h1 h2
  linarith

/-- Property. The reverse of a concordance is a concordance in the opposite direction. -/
theorem reverse_isConcordance {C : LinkCobordism L₀ L₁} (hC : C.IsConcordance) :
    C.reverse.IsConcordance := by
  intro p hp
  rw [LinkCobordism.reverse_surface] at hp
  obtain ⟨p, hp, rfl⟩ := hp
  obtain ⟨⟨e⟩, ⟨a, ha, ha0⟩, b, hb, hb1⟩ := hC p hp
  have h : connectedComponentIn C.reverse.surface (timeFlip p) =
      timeFlip '' connectedComponentIn C.surface p := by
    rw [LinkCobordism.reverse_surface]
    exact (Homeomorph.image_connectedComponentIn _ hp).symm
  rw [h]
  refine ⟨⟨((timeFlip.image _).symm).trans e⟩, ⟨timeFlip b, ⟨b, hb, rfl⟩, ?_⟩,
    ⟨timeFlip a, ⟨a, ha, rfl⟩, ?_⟩⟩
  · rw [timeFlip_apply, hb1]
    norm_num
  · rw [timeFlip_apply, ha0]
    norm_num

end Knot.CobordismReverseTest

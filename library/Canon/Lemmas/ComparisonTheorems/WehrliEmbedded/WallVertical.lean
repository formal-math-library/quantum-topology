/-
A vertical cobordism near the side wall of the solid cylinder.
-/
import Canon.BarNatan.EmbeddedCob3
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Wall

/-!
# A vertical cobordism near the side wall

When a cobordism is vertical near the two discs, so are the strips of which it consists near the
side wall.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_wall_graphs_of_isVertical`: the strips.
-/

open Set Metric BarNatan.CylinderCobordism BarNatan.EmbeddedCob3
open scoped ContDiff

namespace ComparisonTheorems.WehrliEmbedded

/-- **A vertical cobordism near the side wall.**  Near the wall the cobordism consists of disjoint
strips `r p exp(i f(r, t))`, where `p` is one of the end points of the curves, and `f` is a smooth
function of the radius `r` and the level `t` which vanishes on the wall, is as small as one wishes,
and does not depend on the level near the bottom and near the top. -/
theorem exists_wall_graphs_of_isVertical {B T₀ T₁ : Set ℂ} {C : Set (ℂ × ℝ)}
    (hC : IsCobordism B T₀ T₁ C) (hv : IsVertical C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (f : ℂ → ℝ × ℝ → ℝ), 0 < δ ∧ δ < 1 ∧ (∀ p ∈ B, ContDiff ℝ ∞ (f p)) ∧
      (∀ p ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, f p (1, t) = 0) ∧
      (∀ p ∈ B, ∀ r ∈ Icc (1 - δ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |f p (r, t)| < ε) ∧
      (∃ η : ℝ, 0 < η ∧ ∀ p ∈ B, ∀ r ∈ Icc (1 - δ) 1,
        (∀ t, 0 ≤ t → t < η → f p (r, t) = f p (r, 0)) ∧
          ∀ t, 1 - η < t → t ≤ 1 → f p (r, t) = f p (r, 1)) ∧
      ∀ r ∈ Icc (1 - δ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ = 1 →
        (((r : ℂ) * w, t) ∈ C ↔ ∃ p ∈ B, w = p * Complex.exp (f p (r, t) * Complex.I)) := by
  obtain ⟨⟨hBf, -, -, -, hB⟩, -, -, -, -, -, -, -⟩ := id hC
  have hBn : ∀ p ∈ B, ‖p‖ = 1 := fun p hp => mem_sphere_zero_iff_norm.1 (hB.symm.subset hp).2
  obtain ⟨ε₀, hε₀, hsec⟩ := exists_sector hBf hBn
  obtain ⟨δ, f, hδ, hδ1, hf, hf1, hfε, hfC⟩ := exists_wall_graphs hC (lt_min hε hε₀)
  obtain ⟨η, hη, hηC⟩ := hv
  -- two levels with the same slice have the same strips
  have key : ∀ p ∈ B, ∀ r ∈ Icc (1 - δ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ z, (z, t) ∈ C ↔ (z, s) ∈ C) → f p (r, t) = f p (r, s) := fun p hp r hr s hs t ht h => by
    have hn : ‖p * Complex.exp (f p (r, t) * Complex.I)‖ = 1 := by
      rw [norm_mul, hBn p hp, Complex.norm_exp_ofReal_mul_I, one_mul]
    obtain ⟨q, hq, e⟩ := (hfC r hr s hs _ hn).1 ((h _).1 ((hfC r hr t ht _ hn).2 ⟨p, hp, rfl⟩))
    obtain ⟨rfl, e'⟩ := hsec p hp q hq _ _ ((hfε p hp r hr t ht).trans_le (min_le_right _ _))
      ((hfε q hq r hr s hs).trans_le (min_le_right _ _)) e
    exact e'
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨δ, f, hδ, hδ1, hf, hf1,
    fun p hp r hr t ht => (hfε p hp r hr t ht).trans_le (min_le_left _ _),
    ⟨min η 1, lt_min hη one_pos, fun p hp r hr => ⟨fun t ht0 ht => ?_, fun t ht ht1 => ?_⟩⟩, hfC⟩
  · exact key p hp r hr 0 h0 t ⟨ht0, (ht.trans_le (min_le_right _ _)).le⟩ fun z =>
      (hηC z t).1 ht0 (ht.trans_le (min_le_left _ _))
  · refine key p hp r hr 1 h1 t ⟨?_, ht1⟩ fun z => (hηC z t).2 ?_ ht1
    · linarith [min_le_right η 1]
    · linarith [min_le_left η 1]

end ComparisonTheorems.WehrliEmbedded

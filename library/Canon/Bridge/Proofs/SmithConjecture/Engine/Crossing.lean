/-
Crossings of a fixed chord with a moving one and what they save.
-/
import Canon.Bridge.Proofs.SmithConjecture.Engine.Plane
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-!
# Crossings

Two chords of a triangle cross where a point lies inside both of them; going round the corner
there instead of straight on saves length. When one chord moves and the distance of the starting
points is at least linear in the time, so are the distances of a crossing from all four ends, and
the angle between the chords stays away from zero.

## Main definitions

* `SmithConjecture.Engine.IsCrossing`, `SmithConjecture.Engine.saving`: crossings and savings.

## Main results

* `SmithConjecture.Engine.eventually_meet_bound`: crossings with a moving chord.
-/

open Filter Topology

noncomputable section

namespace SmithConjecture.Engine

variable {V : Type*}

/-- The point `q` lies inside the chord from `X` to `X'` and inside that from `Z` to `Z'`. -/
structure IsCrossing (F : Finset V) (X X' Z Z' q : V → ℝ) : Prop where
  mem_fst : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ v ∈ F, q v = (1 - a) * X v + a * X' v
  mem_snd : ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ v ∈ F, q v = (1 - b) * Z v + b * Z' v

/-- The cost of the corner at `q` on the way from `X` to `Z`. -/
def cornerCost (F : Finset V) (X q Z : V → ℝ) : ℝ :=
  chordLength F X q + chordLength F q Z - chordLength F X Z

/-- The least cost of the four corners at a crossing. -/
def saving (F : Finset V) (X X' Z Z' q : V → ℝ) : ℝ :=
  min (min (cornerCost F X q Z) (cornerCost F X q Z'))
    (min (cornerCost F X' q Z) (cornerCost F X' q Z'))

variable {F : Finset V} {X X' Z Z' q : V → ℝ}

/-- A crossing does not depend on the direction of the first chord. -/
theorem IsCrossing.swap_fst (h : IsCrossing F X X' Z Z' q) : IsCrossing F X' X Z Z' q := by
  obtain ⟨⟨a, h₀, h₁, e⟩, h'⟩ := h
  exact ⟨⟨1 - a, sub_pos.2 h₁, sub_lt_self _ h₀, fun v hv => by rw [e v hv]; ring⟩, h'⟩

/-- A crossing does not depend on the direction of the second chord. -/
theorem IsCrossing.swap_snd (h : IsCrossing F X X' Z Z' q) : IsCrossing F X X' Z' Z q := by
  obtain ⟨h', b, h₀, h₁, e⟩ := h
  exact ⟨h', 1 - b, sub_pos.2 h₁, sub_lt_self _ h₀, fun v hv => by rw [e v hv]; ring⟩

/-- The saving does not depend on the direction of the first chord. -/
theorem saving_swap_fst : saving F X' X Z Z' q = saving F X X' Z Z' q :=
  min_comm _ _

/-- The saving does not depend on the direction of the second chord. -/
theorem saving_swap_snd : saving F X X' Z' Z q = saving F X X' Z Z' q := by
  unfold saving
  rw [min_comm (cornerCost F X q Z'), min_comm (cornerCost F X' q Z')]

/-- Where two lines meet below the tops of both chords, the meeting is not at a top. -/
theorem meet_ne_top {ta u y tb u' y' : ℝ} (htb : 0 < tb) (htb' : tb < 1) (hz : IsSidePoint u y)
    (hw : IsSidePoint u' y') (hle : y ≤ y') (hfar : ¬ (u = u' ∧ y = y'))
    (h : ta + slope ta u y * y = tb + slope tb u' y' * y) : False := by
  rw [line_at_end hz] at h
  rcases hle.lt_or_eq with hlt | heq
  · have := line_mem_inside htb htb' hw hz.pos.le hlt
    rcases hz.side with e | e <;> linarith
  · rw [heq, line_at_end hw] at h
    exact hfar ⟨h, heq⟩

/-- **Crossings with a moving chord** keep a linear distance from the four ends and have an angle
bounded away from zero. -/
theorem eventually_meet_bound {ta u y tb u' y' : ℝ} {T U W : ℝ → ℝ} (hta : 0 < ta) (hta' : ta < 1)
    (htb : 0 < tb) (htb' : tb < 1) (hz : IsSidePoint u y) (hw : IsSidePoint u' y')
    (hT : Tendsto T (𝓝[>] 0) (𝓝 tb)) (hU : Tendsto U (𝓝[>] 0) (𝓝 u'))
    (hW : Tendsto W (𝓝[>] 0) (𝓝 y')) (hfar : ¬ (u = u' ∧ y = y'))
    (hshift : ta = tb → ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ |T η - ta|) :
    ∃ c > 0, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ Y, 0 < Y → Y < y → Y < W η →
      ta + slope ta u y * Y = T η + slope (T η) (U η) (W η) * Y →
        c * η ≤ Y ∧ c * η ≤ y - Y ∧ c * η ≤ W η - Y ∧
          |cosineBetween (slope ta u y) (slope (T η) (U η) (W η))| ≤ 1 - c := by
  set σ := slope ta u y with hσ
  set σ' := slope tb u' y' with hσ'
  have hS : Tendsto (fun η => slope (T η) (U η) (W η)) (𝓝[>] 0) (𝓝 σ') :=
    (hU.sub hT).div hW hw.pos.ne'
  have vac : (∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ Y, 0 < Y → Y < y → Y < W η →
      ta + σ * Y = T η + slope (T η) (U η) (W η) * Y → False) →
      ∃ c > 0, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ Y, 0 < Y → Y < y → Y < W η →
        ta + σ * Y = T η + slope (T η) (U η) (W η) * Y →
          c * η ≤ Y ∧ c * η ≤ y - Y ∧ c * η ≤ W η - Y ∧
            |cosineBetween σ (slope (T η) (U η) (W η))| ≤ 1 - c :=
    fun h => ⟨1, one_pos, h.mono fun η hη Y a b c d => (hη Y a b c d).elim⟩
  by_cases hδ : σ = σ'
  · have hne : ta ≠ tb := by
      rintro rfl
      exact hfar (eq_of_slope_eq hta hta' hz hw hδ)
    refine vac ?_
    have h0 : Tendsto (fun η => |σ - slope (T η) (U η) (W η)|) (𝓝[>] 0) (𝓝 0) := by
      simpa [hδ] using (hS.const_sub σ).abs
    filter_upwards [h0.eventually_lt (hT.const_sub ta).abs (abs_pos.2 (sub_ne_zero.2 hne))]
      with η hη Y hY₀ hYy _ hmeet
    have e : ta - T η = -(σ - slope (T η) (U η) (W η)) * Y := by linarith
    rw [e, abs_mul, abs_neg, abs_of_pos hY₀] at hη
    nlinarith [abs_nonneg (σ - slope (T η) (U η) (W η)), hz.lt_one]
  -- the lines meet at a level that converges
  set Y₀ := (tb - ta) / (σ - σ')
  have hd : σ - σ' ≠ 0 := sub_ne_zero.2 hδ
  have hlim : Tendsto (fun η => (T η - ta) / (σ - slope (T η) (U η) (W η))) (𝓝[>] 0) (𝓝 Y₀) :=
    (hT.sub_const ta).div (hS.const_sub σ) hd
  have hsol : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ Y, ta + σ * Y = T η + slope (T η) (U η) (W η) * Y →
      Y = (T η - ta) / (σ - slope (T η) (U η) (W η)) := by
    filter_upwards [(hS.const_sub σ).eventually_ne hd] with η hη Y hmeet
    rw [eq_div_iff hη]
    linarith
  have hout : Y₀ < 0 ∨ y < Y₀ ∨ y' < Y₀ → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ Y, 0 < Y → Y < y → Y < W η →
      ta + σ * Y = T η + slope (T η) (U η) (W η) * Y → False := by
    rintro (h | h | h)
    · filter_upwards [hsol, hlim.eventually_lt_const h] with η e l Y a _ _ m
      linarith [e Y m]
    · filter_upwards [hsol, hlim.eventually_const_lt h] with η e l Y _ a _ m
      linarith [e Y m]
    · filter_upwards [hsol, hW.eventually_lt hlim h] with η e l Y _ _ a m
      linarith [e Y m]
  by_cases ho : Y₀ < 0 ∨ y < Y₀ ∨ y' < Y₀
  · exact vac (hout ho)
  simp only [not_or, not_lt] at ho
  obtain ⟨h₀, h₁, h₂⟩ := ho
  have hmeet₀ : ta + σ * Y₀ = tb + σ' * Y₀ := by
    have : Y₀ * (σ - σ') = tb - ta := div_mul_cancel₀ _ hd
    linarith
  have hy : Y₀ < y := h₁.lt_of_ne fun e => meet_ne_top htb htb' hz hw (e ▸ h₂) hfar (by
    rw [← hσ, ← hσ', ← e]; exact hmeet₀)
  have hy' : Y₀ < y' := h₂.lt_of_ne fun e => meet_ne_top hta hta' hw hz (e ▸ h₁)
    (fun h => hfar ⟨h.1.symm, h.2.symm⟩) (by rw [← hσ, ← hσ', ← e]; exact hmeet₀.symm)
  -- a linear bound from below for the level
  obtain ⟨d, hd₀, hlow⟩ : ∃ d > 0, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      d * η ≤ |(T η - ta) / (σ - slope (T η) (U η) (W η))| := by
    have hη1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ η < 1 := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_lt_nhds one_pos)] with η a b using ⟨a, b⟩
    by_cases he : ta = tb
    · refine ⟨1 / (|σ - σ'| + 1), by positivity, ?_⟩
      filter_upwards [hshift he, (hS.const_sub σ).eventually_ne hd,
        (hS.const_sub σ).abs.eventually_lt_const (lt_add_one |σ - σ'|), hη1] with η hη hne hlt h01
      rw [abs_div, div_mul_eq_mul_div, one_mul]
      exact div_le_div₀ (abs_nonneg _) hη (abs_pos.2 hne) hlt.le
    · have hY : 0 < |Y₀| := abs_pos.2 (div_ne_zero (sub_ne_zero.2 (Ne.symm he)) hd)
      refine ⟨|Y₀| / 2, by positivity, ?_⟩
      filter_upwards [hlim.abs.eventually_const_lt (half_lt_self hY), hη1] with η hη h01
      nlinarith
  set k := |cosineBetween σ σ'|
  have hk : k < 1 := abs_cosineBetween_lt_one hδ
  have hcos : Tendsto (fun η => |cosineBetween σ (slope (T η) (U η) (W η))|) (𝓝[>] 0) (𝓝 k) := by
    refine Filter.Tendsto.abs ?_
    unfold cosineBetween
    refine (Tendsto.add_const _ (hS.const_mul σ)).div
      (((((hS.pow 2).add_const _).sqrt)).const_mul _) ?_
    positivity
  refine ⟨min (min d ((1 - k) / 2)) (min ((y - Y₀) / 2) ((y' - Y₀) / 2)), by
    simp [hd₀, hy, hy', hk], ?_⟩
  filter_upwards [hsol, hlow, hcos.eventually_le_const (show k < (1 + k) / 2 by linarith),
    (hlim.const_sub y).eventually_const_le (show (y - Y₀) / 2 < y - Y₀ by linarith),
    (hW.sub hlim).eventually_const_le (show (y' - Y₀) / 2 < y' - Y₀ by linarith),
    self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds one_pos)]
    with η e l hc hm hm' (hη : 0 < η) hη1 Y hY₀ _ _ hmeet
  set c := min (min d ((1 - k) / 2)) (min ((y - Y₀) / 2) ((y' - Y₀) / 2))
  have c₁ : c ≤ d := (min_le_left _ _).trans (min_le_left _ _)
  have c₂ : c ≤ (1 - k) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have c₃ : c ≤ (y - Y₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have c₄ : c ≤ (y' - Y₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  rw [← e Y hmeet] at l hm hm'
  rw [abs_of_pos hY₀] at l
  have hcη : c * η ≤ c := by
    have h0 : 0 ≤ c := by
      simp only [c, le_min_iff]
      exact ⟨⟨hd₀.le, by linarith⟩, by linarith, by linarith⟩
    exact mul_le_of_le_one_right h0 hη1.le
  exact ⟨(mul_le_mul_of_nonneg_right c₁ hη.le).trans l, by linarith, by linarith, by linarith⟩

end SmithConjecture.Engine

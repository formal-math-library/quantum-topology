/-
Times of columns along the middle coordinate.
-/
import Canon.Lemmas.DefectTQFT.Gray.Drawing.StepShare
import Canon.Lemmas.DefectTQFT.Gray.Frame.Master

/-!
# Times of columns

Sequences composed one after another are drawn in columns along the middle coordinate, the
column `l` at `[2 l, 2 l + 1]`. The time of a column frame reads them from the unit interval: it
increases, is a translation beyond the interval, does not depend on the level beyond the two
ends, and only sees the level clamped to the unit interval. A composite is drawn in two columns,
in each of which the piece has done its share of the steps, and there is such a time which reads
this at the bottom and at the top.

## Main definitions and results

* `DefectTQFT.StepSequence.columns`, `DefectTQFT.IsColumnTime`.
* `DefectTQFT.exists_timeBetween`: a time between two times of two windows.
* `DefectTQFT.StepSequence.exists_hcompTime`: the time of horizontal composition.
-/

noncomputable section

open Set Filter Topology

namespace DefectTQFT

universe u

/-- A time of `n + 1` columns: increasing from below the first to above the last, a translation
away from the unit interval, depending on the level only inside the interval and through the
level clamped to it. -/
structure IsColumnTime (n : ℕ) (τ : ℝ × ℝ → ℝ) : Prop where
  pa : IsPiecewiseAffine τ
  mono : ∀ z, StrictMono fun y => τ (y, z)
  low : ∀ y z, y ≤ -1 / 4 → τ (y, z) = y
  high : ∀ y z, 5 / 4 ≤ y → τ (y, z) = y + 2 * n
  ends : ∀ y z w, y ≤ 0 ∨ 1 ≤ y → τ (y, z) = τ (y, w)
  zero_lt : ∀ z, τ (0, z) < 0
  lt_one : ∀ z, 2 * n + 1 < τ (1, z)
  saturated : ∀ y z, τ (y, max 0 (min 1 z)) = τ (y, z)

/-- The time of a column frame takes every value. -/
theorem IsColumnTime.surjective {n : ℕ} {τ : ℝ × ℝ → ℝ} (h : IsColumnTime n τ) (z : ℝ) :
    Function.Surjective fun y => τ (y, z) := fun w =>
  mem_range_of_exists_le_of_exists_ge
    (h.pa.continuous.comp (Continuous.prodMk continuous_id continuous_const))
    ⟨min w (-1 / 4), (h.low _ z (min_le_right _ _)).trans_le (min_le_left _ _)⟩
    ⟨max w (5 / 4), by
      simp only [h.high _ z (le_max_right w (5 / 4))]
      linarith [le_max_left w (5 / 4), n.cast_nonneg (α := ℝ)]⟩

/-- The column coordinate of a time `V` of two windows `[1/4, 3/4]` and `[5/4, 7/4]`, turned into a
translation away from the unit interval. -/
def columnTime (V : ℝ → ℝ) (y : ℝ) : ℝ :=
  max 0 (min 3 (2 * V y - 1 / 2)) + (1 / 4) * min (2 * V y - 1 / 2) 0 +
    (1 / 4) * max (2 * V y - 1 / 2 - 3) 0 + (1 / 2) * min (y + 1 / 4) 0 +
    (1 / 2) * max (y - 5 / 4) 0

section

variable {V : ℝ → ℝ}

theorem isPiecewiseAffine_columnTime (hV : IsPiecewiseAffine V) :
    IsPiecewiseAffine (columnTime V) := by
  have hv : IsPiecewiseAffine fun y => 2 * V y - 1 / 2 :=
    (hV.const_mul 2).sub (IsPiecewiseAffine.const _)
  have c : ∀ r : ℝ, IsPiecewiseAffine fun _ : ℝ => r := fun r => IsPiecewiseAffine.const r
  exact (((((c 0).max ((c 3).min hv)).add ((hv.min (c 0)).const_mul _)).add
    (((hv.sub (c 3)).max (c 0)).const_mul _)).add
    (((IsPiecewiseAffine.id.add (c _)).min (c 0)).const_mul _)).add
    (((IsPiecewiseAffine.id.sub (c _)).max (c 0)).const_mul _)

theorem strictMono_columnTime (hV : StrictMono V) : StrictMono (columnTime V) := fun y y' h => by
  have := hV h
  simp only [columnTime]
  grind

theorem columnTime_low (hV : ∀ y ≤ 0, V y = y) {y : ℝ} (hy : y ≤ -1 / 4) :
    columnTime V y = y := by
  simp only [columnTime, hV y (by linarith)]
  grind

theorem columnTime_high (hV : ∀ y, 1 ≤ y → V y = y + 1) {y : ℝ} (hy : 5 / 4 ≤ y) :
    columnTime V y = y + 2 := by
  simp only [columnTime, hV y (by linarith)]
  grind

/-- Beyond the unit interval the column time is the same for all times of two windows. -/
theorem columnTime_outside (h₀ : ∀ y ≤ 0, V y = y) (h₁ : ∀ y, 1 ≤ y → V y = y + 1) {y : ℝ}
    (hy : y ≤ 0 ∨ 1 ≤ y) : columnTime V y = columnTime (fun y => y + max 0 (min 1 y)) y := by
  rcases hy with hy | hy
  · simp only [columnTime, h₀ y hy]
    grind
  · simp only [columnTime, h₁ y hy]
    grind

theorem columnTime_zero (hV : V 0 = 0) : columnTime V 0 = -1 / 8 := by
  norm_num [columnTime, hV]

theorem columnTime_one (hV : V 1 = 2) : columnTime V 1 = 25 / 8 := by
  norm_num [columnTime, hV]

end

/-- Two increasing times that agree beyond the unit interval make a column time that reads the
first at the bottom and the second at the top. -/
theorem exists_twoTimes {A C : ℝ → ℝ} (A1 : IsPiecewiseAffine A) (Am : StrictMono A)
    (C1 : IsPiecewiseAffine C) (Cm : StrictMono C) (low : ∀ y ≤ -1 / 4, A y = y)
    (high : ∀ y, 5 / 4 ≤ y → A y = y + 2) (out : ∀ y, y ≤ 0 ∨ 1 ≤ y → C y = A y) (h₀ : A 0 < 0)
    (h₁ : 3 < A 1) :
    ∃ τ : ℝ × ℝ → ℝ, IsColumnTime 1 τ ∧ (∀ y z, z ≤ 1 / 4 → τ (y, z) = A y) ∧
      (∀ y z, 3 / 4 ≤ z → τ (y, z) = C y) ∧
      ∃ y₀ : ℝ, 0 < y₀ ∧ ∀ z, τ (y₀, z) ≤ 0 ∧ 3 ≤ τ (1 - y₀, z) := by
  set τ : ℝ × ℝ → ℝ := fun p => blend 4 (2 * p.2 - 1 / 2) (A p.1) (C p.1) with hτ
  have gap : ∀ y, |A y - C y| ≤ 4 := fun y => by
    have h := abs_sub_le_of_eq_outside (y₀ := (-1 / 4 : ℝ)) (y₁ := 5 / 4) (by norm_num) Am.monotone
      Cm.monotone (fun y hy => (out y (.inl (by linarith))).symm)
      (fun y hy => (out y (.inr (by linarith))).symm) y
    rw [low _ le_rfl, high _ le_rfl] at h
    exact h.trans (by norm_num)
  have bottom : ∀ y z, z ≤ 1 / 4 → τ (y, z) = A y := fun y z hz =>
    blend_eq_left ((gap y).trans (by nlinarith))
  have top : ∀ y z, 3 / 4 ≤ z → τ (y, z) = C y := fun y z hz => by
    show blend 4 (2 * z - 1 / 2) (A y) (C y) = C y
    rw [blend, max_eq_right (show 4 * (1 - (2 * z - 1 / 2)) ≤ 0 by linarith)]
    simp
  have outside : ∀ y z, y ≤ 0 ∨ 1 ≤ y → τ (y, z) = A y := fun y z hy => by
    simp only [hτ, out y hy, blend_self]
  have hmono : ∀ z, StrictMono fun y => τ (y, z) := fun z =>
    blend_strictMono (f := A) (g := C) 4 (2 * z - 1 / 2) Am Cm
  refine ⟨τ, ⟨?_, hmono, fun y z hy => ?_, fun y z hy => ?_,
    fun y z w hy => by rw [outside y z hy, outside y w hy], fun z => ?_, fun z => ?_,
    fun y z => ?_⟩, bottom, top, ?_⟩
  · exact IsPiecewiseAffine.blend 4 ((IsPiecewiseAffine.snd.const_mul 2).sub
      (IsPiecewiseAffine.const _)) (A1.comp IsPiecewiseAffine.fst) (C1.comp IsPiecewiseAffine.fst)
  · rw [outside y z (.inl (by linarith)), low y hy]
  · rw [outside y z (.inr (by linarith)), high y hy, Nat.cast_one, mul_one]
  · rw [outside 0 z (.inl le_rfl)]
    exact h₀
  · rw [outside 1 z (.inr le_rfl)]
    norm_num
    exact h₁
  · rcases le_or_gt z 0 with h | h
    · rw [max_eq_left ((min_le_right _ _).trans h), bottom y 0 (by norm_num),
        bottom y z (by linarith)]
    rcases le_or_gt 1 z with h' | h'
    · rw [min_eq_left h', max_eq_right zero_le_one, top y 1 (by norm_num), top y z (by linarith)]
    · rw [min_eq_right h'.le, max_eq_right h.le]
  · have hc : ∀ {P : ℝ → ℝ}, Continuous P → P 0 < 0 → 3 < P 1 →
        ∀ᶠ y in 𝓝[>] (0 : ℝ), P y < 0 ∧ 3 < P (1 - y) := fun {P} hP h0 h1 => by
      refine nhdsWithin_le_nhds (Filter.Eventually.and
        ((hP.tendsto 0).eventually_lt_const h0) ?_)
      have : Tendsto (fun y => P (1 - y)) (𝓝 0) (𝓝 (P 1)) := by
        simpa [Function.comp_def] using (hP.comp (continuous_const.sub continuous_id)).tendsto 0
      exact this.eventually_const_lt h1
    obtain ⟨y₀, ⟨⟨a₀, a₁⟩, c₀, c₁⟩, hy₀⟩ :=
      (((hc A1.continuous h₀ h₁).and (hc C1.continuous ((out 0 (.inl le_rfl)).trans_lt h₀)
        (h₁.trans_eq (out 1 (.inr le_rfl)).symm))).and self_mem_nhdsWithin).exists
    refine ⟨y₀, hy₀, fun z => ⟨?_, ?_⟩⟩
    · exact ((blend_lt_blend a₀ c₀).trans_eq (by rw [blend_self])).le
    · exact ((blend_lt_blend a₁ c₁).trans_eq' (by rw [blend_self])).le

/-- Two times of two windows make a column time that reads the first up to the level `1/4` and
the second from the level `3/4` on. -/
theorem exists_timeBetween {V W : ℝ → ℝ} (V1 : IsPiecewiseAffine V) (V2 : StrictMono V)
    (V3 : ∀ y ≤ 0, V y = y) (V4 : ∀ y, 1 ≤ y → V y = y + 1) (W1 : IsPiecewiseAffine W)
    (W2 : StrictMono W) (W3 : ∀ y ≤ 0, W y = y) (W4 : ∀ y, 1 ≤ y → W y = y + 1) :
    ∃ τ : ℝ × ℝ → ℝ, IsColumnTime 1 τ ∧ (∀ y z, z ≤ 1 / 4 → τ (y, z) = columnTime V y) ∧
      (∀ y z, 3 / 4 ≤ z → τ (y, z) = columnTime W y) ∧
      (∀ y z z', (z ≤ 1 / 4 ∧ z' ≤ 1 / 4) ∨ (3 / 4 ≤ z ∧ 3 / 4 ≤ z') → τ (y, z) = τ (y, z')) ∧
      ∃ y₀ : ℝ, 0 < y₀ ∧ ∀ z, τ (y₀, z) ≤ 0 ∧ 3 ≤ τ (1 - y₀, z) := by
  obtain ⟨τ, hτ, bottom, top, hy₀⟩ := exists_twoTimes
    (isPiecewiseAffine_columnTime V1) (strictMono_columnTime V2)
    (isPiecewiseAffine_columnTime W1) (strictMono_columnTime W2)
    (fun y hy => columnTime_low V3 hy) (fun y hy => columnTime_high V4 hy)
    (fun y hy => by rw [columnTime_outside V3 V4 hy, columnTime_outside W3 W4 hy])
    (by rw [columnTime_zero (V3 0 le_rfl)]; norm_num)
    (by rw [columnTime_one ((V4 1 le_rfl).trans (by norm_num))]; norm_num)
  refine ⟨τ, hτ, bottom, top, fun y z z' h => ?_, hy₀⟩
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [bottom y z h, bottom y z' h']
  · rw [top y z h, top y z' h']

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f g h : SurfaceWord A.data a b}

namespace StepSequence

/-- `X` in the column at `[2, 3]` and `Y` in that at `[0, 1]`. -/
def columns (X : StepSequence G f g) (Y : StepSequence G g h) (x v : ℝ) : Mark D.Label :=
  if 3 / 2 ≤ v then X.drawing glyph x (v - 2) else Y.drawing glyph x v

/-- The drawing of a composite is that of its columns read at a column time, and in its column
each piece has done its share of the steps. -/
theorem exists_columnTime (X : StepSequence G f g) (Y : StepSequence G g h) :
    ∃ V : ℝ → ℝ, IsPiecewiseAffine V ∧ StrictMono V ∧ (∀ y ≤ 0, V y = y) ∧
      (∀ y, 1 ≤ y → V y = y + 1) ∧
      (∀ x y, (X.comp Y).drawing glyph x y = X.columns glyph Y x (columnTime V y)) ∧
      ∀ y, stepShare X.gens.length ((1 - (columnTime V y - 2)) * X.gens.length) =
          stepShare X.gens.length ((1 - y) * (X.gens.length + Y.gens.length)) ∧
        stepShare Y.gens.length ((1 - columnTime V y) * Y.gens.length) =
          stepShare Y.gens.length
            ((1 - y) * (X.gens.length + Y.gens.length) - X.gens.length) := by
  obtain ⟨V, V1, V2, V3, V4, hV, hs⟩ := exists_drawing_shareColumns glyph X Y
  have hcl : ∀ y, (0 ≤ y → 0 ≤ V y) ∧ (y ≤ 1 → V y ≤ 2) := fun y =>
    ⟨fun h => (V3 0 le_rfl).symm.trans_le (V2.monotone h),
      fun h => (V2.monotone h).trans_eq (by rw [V4 1 le_rfl]; norm_num)⟩
  have same : ∀ y, max 0 (min 1 (columnTime V y - 2)) = max 0 (min 1 (innerCoord (V y - 1))) ∧
      max 0 (min 1 (columnTime V y)) = max 0 (min 1 (innerCoord (V y))) := fun y => by
    simp only [columnTime, innerCoord]
    have top : ∀ {u : ℝ}, 1 ≤ u → max 0 (min 1 u) = 1 := fun hu => by
      rw [min_eq_left hu, max_eq_right zero_le_one]
    have bot : ∀ {u : ℝ}, u ≤ 0 → max 0 (min 1 u) = 0 := fun hu =>
      max_eq_left ((min_le_right _ _).trans hu)
    rcases le_or_gt y 0 with hy | hy
    · rw [V3 y hy, min_eq_right (by linarith : 2 * y - 1 / 2 ≤ 3),
        max_eq_left (by linarith : 2 * y - 1 / 2 ≤ 0),
        max_eq_right (by linarith : 2 * y - 1 / 2 - 3 ≤ 0),
        max_eq_right (by linarith : y - 5 / 4 ≤ 0)]
      have h₀ := min_le_right (2 * y - 1 / 2) (0 : ℝ)
      have h₁ := min_le_right (y + 1 / 4) (0 : ℝ)
      constructor <;> (rw [bot, bot] <;> linarith)
    rcases le_or_gt 1 y with hy' | hy'
    · rw [V4 y hy', min_eq_left (by linarith : (3 : ℝ) ≤ 2 * (y + 1) - 1 / 2),
        max_eq_right (by norm_num : (0 : ℝ) ≤ 3),
        min_eq_right (by linarith : 2 * (y + 1) - 1 / 2 ≥ 0),
        min_eq_right (by linarith : y + 1 / 4 ≥ 0)]
      have h₀ := le_max_right (2 * (y + 1) - 1 / 2 - 3) (0 : ℝ)
      have h₁ := le_max_right (y - 5 / 4) (0 : ℝ)
      constructor <;> (rw [top, top] <;> linarith)
    have h₀ := (hcl y).1 hy.le
    have h₁ := (hcl y).2 hy'.le
    rw [min_eq_right (by linarith : y + 1 / 4 ≥ 0), max_eq_right (by linarith : y - 5 / 4 ≤ 0)]
    rcases le_or_gt (2 * V y - 1 / 2) 0 with ht | ht
    · rw [min_eq_right (by linarith : 2 * V y - 1 / 2 ≤ 3), max_eq_left ht, min_eq_left ht,
        max_eq_right (by linarith : 2 * V y - 1 / 2 - 3 ≤ 0)]
      constructor <;> (rw [bot, bot] <;> linarith)
    rw [min_eq_right (ht.le : (0 : ℝ) ≤ 2 * V y - 1 / 2)]
    rcases le_or_gt 3 (2 * V y - 1 / 2) with ht' | ht'
    · rw [min_eq_left ht', max_eq_right (by norm_num : (0 : ℝ) ≤ 3), max_eq_left (sub_nonneg.2 ht')]
      constructor <;> (rw [top, top] <;> linarith)
    · rw [min_eq_right ht'.le, max_eq_right ht.le,
        max_eq_right (by linarith : 2 * V y - 1 / 2 - 3 ≤ 0)]
      constructor <;> ring_nf
  refine ⟨V, V1, V2, V3, V4, fun x y => ?_, fun y => ⟨?_, ?_⟩⟩
  rotate_left
  · rw [← stepShare_clamp, (same y).1, stepShare_clamp]
    exact (hs y).1
  · rw [← stepShare_clamp, (same y).2, stepShare_clamp]
    exact (hs y).2
  clear hs same hcl
  have hVy : (y ≤ 0 → V y = y) ∧ (1 ≤ y → V y = y + 1) ∧ (0 ≤ y → 0 ≤ V y) ∧ (y ≤ 1 → V y ≤ 2) :=
    ⟨V3 y, V4 y, fun h => (V3 0 le_rfl).symm.trans_le (V2.monotone h),
      fun h => (V2.monotone h).trans_eq (by rw [V4 1 le_rfl]; norm_num)⟩
  rw [hV, StepSequence.columns]
  by_cases h : 1 ≤ V y
  · rw [if_pos h, if_pos (by simp only [columnTime]; grind)]
    refine ((X.drawing_clamp glyph x _).symm.trans (congrArg _ ?_)).trans
      (X.drawing_clamp glyph x _)
    simp only [columnTime, innerCoord]
    grind
  · rw [if_neg h, if_neg (by simp only [columnTime]; grind)]
    refine ((Y.drawing_clamp glyph x _).symm.trans (congrArg _ ?_)).trans
      (Y.drawing_clamp glyph x _)
    simp only [columnTime, innerCoord]
    grind

/-- The time of horizontal composition: the columns of the composites at the bottom and at the
top. -/
theorem exists_hcompTime (X X' : StepSequence G f g) (Y Y' : StepSequence G g h) :
    ∃ τ : ℝ × ℝ → ℝ, IsColumnTime 1 τ ∧
      (∀ x y z, z ≤ 1 / 4 → (X.comp Y).drawing glyph x y = X.columns glyph Y x (τ (y, z))) ∧
      (∀ x y z, 3 / 4 ≤ z → (X'.comp Y').drawing glyph x y = X'.columns glyph Y' x (τ (y, z))) ∧
      (∀ y z z', (z ≤ 1 / 4 ∧ z' ≤ 1 / 4) ∨ (3 / 4 ≤ z ∧ 3 / 4 ≤ z') → τ (y, z) = τ (y, z')) ∧
      (∀ y, stepShare X.gens.length ((1 - (τ (y, 0) - 2)) * X.gens.length) =
          stepShare X.gens.length ((1 - y) * (X.gens.length + Y.gens.length)) ∧
        stepShare Y.gens.length ((1 - τ (y, 0)) * Y.gens.length) =
          stepShare Y.gens.length ((1 - y) * (X.gens.length + Y.gens.length) - X.gens.length) ∧
        stepShare X'.gens.length ((1 - (τ (y, 1) - 2)) * X'.gens.length) =
          stepShare X'.gens.length ((1 - y) * (X'.gens.length + Y'.gens.length)) ∧
        stepShare Y'.gens.length ((1 - τ (y, 1)) * Y'.gens.length) =
          stepShare Y'.gens.length
            ((1 - y) * (X'.gens.length + Y'.gens.length) - X'.gens.length)) ∧
      ∃ y₀ : ℝ, 0 < y₀ ∧ ∀ z, τ (y₀, z) ≤ 0 ∧ 3 ≤ τ (1 - y₀, z) := by
  obtain ⟨V, V1, V2, V3, V4, hV, hVs⟩ := exists_columnTime glyph X Y
  obtain ⟨W, W1, W2, W3, W4, hW, hWs⟩ := exists_columnTime glyph X' Y'
  obtain ⟨τ, hτ, bottom, top, hz, hy₀⟩ := exists_timeBetween V1 V2 V3 V4 W1 W2 W3 W4
  refine ⟨τ, hτ, fun x y z hz => by rw [bottom y z hz, hV],
    fun x y z hz => by rw [top y z hz, hW], hz, fun y => ?_, hy₀⟩
  rw [bottom y 0 (by norm_num), top y 1 (by norm_num)]
  exact ⟨(hVs y).1, (hVs y).2, (hWs y).1, (hWs y).2⟩

end StepSequence

end DefectTQFT

end

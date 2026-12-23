/-
The families of functions between the two sides of a linear move.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.Relation

/-!
# Between the two sides of a linear move

The coordinates of the two sides of a linear move are the ends of the segments of all convex weights
on its points. A height cuts these segments, and gives functions between the two sides.

## Main definitions

* `DefectTQFT.Linear.IsSide`: the coordinates of one side.
* `DefectTQFT.Linear.cut`, `DefectTQFT.Linear.between`: the functions at a given height.

## Main result

* `DefectTQFT.Linear.IsSide.isIndependentAt`: the largest ones of these functions are independent,
  except at one point and one height.
-/

open Set Filter Topology Module Manifold
open scoped ContDiff NNReal

noncomputable section

namespace DefectTQFT.Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

/-- On the set where `bot ≤ top` the functions `F` are the weights on the points `p i`, `i ∈ Q`, at
the first end of the segments of all weights. -/
structure IsSide (p : Fin N → E) (Q : Finset (Fin N)) (c : Fin N → ℝ) (a : Fin N → E →L[ℝ] ℝ)
    (bot top : E → ℝ) (F : E → Fin N → ℝ) : Prop extends IsDual p Q c a where
  isEnd_bot : IsEnd (weight p Q a) c bot
  isEnd_top : IsEnd (weight p Q a) (-c) (-top)
  exists_lipschitzWith_bot : ∃ K, LipschitzWith K bot
  exists_lipschitzWith_top : ∃ K, LipschitzWith K top
  isCompact : IsCompact {z | bot z ≤ top z}
  eq : ∀ z, bot z ≤ top z → F z = weight p Q a z + bot z • c
  hasVerticesAt : ∀ z, bot z ≤ top z → HasVerticesAt p F z
  isLipschitzAt : ∀ z, bot z ≤ top z → IsLipschitzAt 𝓘(ℝ, E) F z

namespace IsSide

variable {p : Fin N → E} {Q : Finset (Fin N)} {c : Fin N → ℝ} {a : Fin N → E →L[ℝ] ℝ}
  {bot top : E → ℝ} {F : E → Fin N → ℝ} (h : IsSide p Q c a bot top F)

include h

theorem continuous_bot : Continuous bot :=
  let ⟨_, h⟩ := h.exists_lipschitzWith_bot
  h.continuous

theorem continuous_top : Continuous top :=
  let ⟨_, h⟩ := h.exists_lipschitzWith_top
  h.continuous

/-- The first end moves along a vector as its vanishing coordinates do. -/
theorem eventually_bot {x : E} {e : Fin N → ℝ} (he : ∀ i ∉ Q, e i = 0) (he₀ : ∑ i, e i = 0)
    (hx : ∀ i, 0 < c i → weight p Q a x i + bot x * c i = 0 → e i = 0) :
    ∀ᶠ q : E × ℝ in 𝓝 (x, 0), bot (q.1 + q.2 • ∑ i, e i • p i) =
      bot q.1 + q.2 * ((∑ j, e j * c j) / ∑ j, c j ^ 2) :=
  h.isEnd_bot.eventually_add h.continuous_bot continuous_weight
    (a := fun i => a i (∑ i, e i • p i)) (fun y t i => weight_add y _ t i) fun i hi hi₀ => by
      rw [h.apply_sum_smul he he₀, hx i hi hi₀]
      ring

/-- The last end moves along a vector as its vanishing coordinates do. -/
theorem eventually_top {x : E} {e : Fin N → ℝ} (he : ∀ i ∉ Q, e i = 0) (he₀ : ∑ i, e i = 0)
    (hx : ∀ i, c i < 0 → weight p Q a x i + top x * c i = 0 → e i = 0) :
    ∀ᶠ q : E × ℝ in 𝓝 (x, 0), top (q.1 + q.2 • ∑ i, e i • p i) =
      top q.1 + q.2 * ((∑ j, e j * c j) / ∑ j, c j ^ 2) := by
  have := h.isEnd_top.eventually_add (x := x) (r := -((∑ j, e j * c j) / ∑ j, c j ^ 2))
    h.continuous_top.neg continuous_weight
    (a := fun i => a i (∑ i, e i • p i)) (fun y t i => weight_add y _ t i) fun i hi hi₀ => by
      rw [h.apply_sum_smul he he₀, hx i (by simpa using hi) (by simpa using hi₀)]
      simp
  filter_upwards [this] with q hq
  simp only [Pi.neg_apply] at hq
  linarith

/-- The part of `F` that is orthogonal to the relation. -/
theorem eventually_sub {x : E} (hx : bot x ≤ top x) {e : Fin N → ℝ} (he : ∀ i ∉ Q, e i = 0)
    (he₀ : ∑ i, e i = 0) (hex : bot x = top x → ∀ i, e i ≠ 0 → 0 < F x i) :
    ∀ᶠ q : E × ℝ in 𝓝 (x, 0), ∀ i, F (q.1 + q.2 • ∑ i, e i • p i) i -
      bot (q.1 + q.2 • ∑ i, e i • p i) * c i = F q.1 i - bot q.1 * c i +
        q.2 * (e i - (∑ j, e j * c j) / (∑ j, c j ^ 2) * c i) := by
  rcases hx.lt_or_eq with hlt | heq
  · have h₁ : ∀ᶠ y in 𝓝 x, bot y < top y :=
      h.continuous_bot.continuousAt.eventually_lt h.continuous_top.continuousAt hlt
    have h₂ : Tendsto (fun q : E × ℝ => q.1) (𝓝 (x, 0)) (𝓝 x) :=
      continuous_fst.tendsto (x, (0 : ℝ))
    filter_upwards [h₂.eventually h₁, (tendsto_add_smul x (∑ i, e i • p i)).eventually h₁]
      with q hq hq' i
    rw [h.eq _ hq.le, h.eq _ hq'.le]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_right, weight_add,
      h.apply_sum_smul he he₀]
  · have h₁ := h.eventually_bot (x := x) he he₀ fun i _ hi₀ => by
      by_contra hne
      have := hex heq i hne
      rw [h.eq x hx] at this
      exact this.ne' hi₀
    filter_upwards [h₁, h.hasVerticesAt x hx e he₀ (hex heq)] with q hq hq' i
    rw [hq, hq']
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem sum_weight_add (x : E) (s : ℝ) : ∑ j ∈ Q, (weight p Q a x j + s * c j) = 1 := by
  rw [Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
    rw [h.weight_of_notMem x hj, h.eq_zero hj, mul_zero, add_zero]]
  rw [Finset.sum_add_distrib, h.sum_weight, ← Finset.mul_sum, h.sum_eq_zero, mul_zero, add_zero]

/-- The largest weight. -/
theorem one_le_card_mul {x : E} {s : ℝ} {i : Fin N}
    (hi : ∀ j, weight p Q a x j + s * c j ≤ weight p Q a x i + s * c i) :
    1 ≤ Q.card * (weight p Q a x i + s * c i) := by
  rw [← h.sum_weight_add x s, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun j _ => hi j

/-- Only at the centre all weights can be equal. -/
theorem eq_centre {x : E} {s : ℝ}
    (hi : ∀ i ∈ Q, ∀ j, weight p Q a x j + s * c j ≤ weight p Q a x i + s * c i) :
    x = centre p Q ∧ s = 0 := by
  have h₁ : ∀ i ∈ Q, weight p Q a x i + s * c i = (Q.card : ℝ)⁻¹ := fun i hiQ => by
    have h₂ := h.one_le_card_mul (hi i hiQ)
    have h₃ : Q.card * (weight p Q a x i + s * c i) ≤ 1 := by
      rw [← h.sum_weight_add x s, ← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun j hj => hi j hj i
    exact eq_inv_of_mul_eq_one_right (le_antisymm h₃ h₂)
  have h₂ : x = centre p Q := by
    have h₃ : ∑ i, (weight p Q a x i + s * c i) • p i = x := by
      simp only [add_smul, Finset.sum_add_distrib, h.sum_weight_smul, mul_smul, ← Finset.smul_sum,
        h.sum_smul_eq_zero, smul_zero, add_zero]
    rw [← h₃, centre, Finset.smul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ Q) fun j _ hj => by
      rw [h.weight_of_notMem x hj, h.eq_zero hj, mul_zero, add_zero, zero_smul]]
    exact Finset.sum_congr rfl fun i hi => by rw [h₁ i hi]
  obtain ⟨i, hi'⟩ := h.nonempty
  have h₃ := h₁ i hi'
  rw [h₂, weight_centre hi', add_eq_left] at h₃
  exact ⟨h₂, (mul_eq_zero.1 h₃).resolve_right ((h.ne_zero_iff i).2 hi')⟩

end IsSide

/-- The number that `φ` cuts out of the segment from `bot z` to `top z`. -/
def cut (bot top φ : E → ℝ) (z : E) : ℝ := max (bot z) (min (top z) (φ z))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem abs_cut_sub_cut_le (bot top φ₁ φ₂ : E → ℝ) (x : E) :
    |cut bot top φ₁ x - cut bot top φ₂ x| ≤ |φ₁ x - φ₂ x| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]

/-- The functions between the two sides of a linear move, at the height `f`. -/
def between (F : E → Fin N → ℝ) (c : Fin N → ℝ) (bot f : E → ℝ) (z : E) : Fin N → ℝ :=
  F z + (f z - bot z) • c

namespace IsSide

variable {p : Fin N → E} {Q : Finset (Fin N)} {c : Fin N → ℝ} {a : Fin N → E →L[ℝ] ℝ}
  {bot top : E → ℝ} {F : E → Fin N → ℝ} (h : IsSide p Q c a bot top F)

include h

/-- The cut grows, if the vanishing coordinates at the ends do not move. -/
theorem growsIn_cut {φ : E → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) {x : E} {e : Fin N → ℝ}
    (he : ∀ i ∉ Q, e i = 0) (he₀ : ∑ i, e i = 0)
    (hb : min (top x) (φ x) ≤ bot x → ∀ i, 0 < c i → weight p Q a x i + bot x * c i = 0 → e i = 0)
    (ht : bot x ≤ top x → top x ≤ φ x →
      ∀ i, c i < 0 → weight p Q a x i + top x * c i = 0 → e i = 0) :
    GrowsIn (cut bot top φ) x (∑ i, e i • p i)
      (min 0 ((∑ j, e j * c j) / ∑ j, c j ^ 2) - K * ‖∑ i, e i • p i‖)
      (max 0 ((∑ j, e j * c j) / ∑ j, c j ^ 2) + K * ‖∑ i, e i • p i‖) := by
  have hK : 0 ≤ K * ‖∑ i, e i • p i‖ := by positivity
  refine .max h.continuous_bot.continuousAt
    (h.continuous_top.min hφ.continuous).continuousAt (fun hx => ?_) fun hx => ?_
  · exact (growsIn_of_eventually (h.eventually_bot he he₀ (hb hx))).mono
      (by linarith [min_le_right 0 ((∑ j, e j * c j) / ∑ j, c j ^ 2)])
      (by linarith [le_max_right 0 ((∑ j, e j * c j) / ∑ j, c j ^ 2)])
  · refine .min h.continuous_top.continuousAt hφ.continuous.continuousAt (fun hx' => ?_)
      fun _ => ?_
    · exact (growsIn_of_eventually (h.eventually_top he he₀
        (ht (hx.trans (min_le_left _ _)) hx'))).mono
        (by linarith [min_le_right 0 ((∑ j, e j * c j) / ∑ j, c j ^ 2)])
        (by linarith [le_max_right 0 ((∑ j, e j * c j) / ∑ j, c j ^ 2)])
    · exact (growsIn_of_lipschitzWith hφ).mono
        (by linarith [min_le_left 0 ((∑ j, e j * c j) / ∑ j, c j ^ 2)])
        (by linarith [le_max_left 0 ((∑ j, e j * c j) / ∑ j, c j ^ 2)])

/-- Between two cuts at nearly the same height the largest functions are independent, but for one
point and one height. -/
theorem isIndependentAt {φ₁ φ₂ : E → ℝ} {K : ℝ≥0} (h₁ : LipschitzWith K φ₁)
    (h₂ : LipschitzWith K φ₂) {x : E} (hx : bot x ≤ top x)
    (hδ : ∀ i, Q.card * (|φ₁ x - φ₂ x| * |c i|) < 1)
    (hK : ∀ e : Fin N → ℝ, e ≠ 0 → (∀ i ∉ Q, e i = 0) → (∃ i ∈ Q, e i = 0) →
      K * ‖∑ i, e i • p i‖ * |∑ i, e i * c i| <
        ∑ i, e i ^ 2 - (∑ i, e i * c i) ^ 2 / ∑ i, c i ^ 2)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hne : x ≠ centre p Q ∨ (1 - s) * cut bot top φ₁ x + s * cut bot top φ₂ x ≠ 0) :
    IsIndependentAt 𝓘(ℝ, E)
      (between F c bot fun z => (1 - s) * cut bot top φ₁ z + s * cut bot top φ₂ z) x := by
  set f : E → ℝ := fun z => (1 - s) * cut bot top φ₁ z + s * cut bot top φ₂ z with hf
  intro e he he₀ hmax
  have hG : ∀ i, between F c bot f x i = weight p Q a x i + f x * c i := fun i => by
    rw [between, h.eq x hx]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [hG] at hmax
  have hpos : ∀ i, e i ≠ 0 → 1 ≤ Q.card * (weight p Q a x i + f x * c i) := fun i hi =>
    h.one_le_card_mul (hmax i hi)
  have heQ : ∀ i ∉ Q, e i = 0 := fun i hi => by
    by_contra hei
    have := hpos i hei
    rw [h.weight_of_notMem x hi, h.eq_zero hi] at this
    simp at this
    linarith
  have hex : ∃ i ∈ Q, e i = 0 := by
    by_contra! hall
    obtain ⟨h₃, h₄⟩ := h.eq_centre fun i hi => hmax i (hall i hi)
    exact hne.elim (fun h => h h₃) fun h => h h₄
  have hcut := abs_cut_sub_cut_le bot top φ₁ φ₂ x
  have hf₁ : |f x - cut bot top φ₁ x| ≤ |φ₁ x - φ₂ x| := by
    have : f x - cut bot top φ₁ x = -s * (cut bot top φ₁ x - cut bot top φ₂ x) := by
      simp only [hf]; ring
    rw [this, abs_mul, abs_neg, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans hcut
  have hf₂ : |f x - cut bot top φ₂ x| ≤ |φ₁ x - φ₂ x| := by
    have : f x - cut bot top φ₂ x = (1 - s) * (cut bot top φ₁ x - cut bot top φ₂ x) := by
      simp only [hf]; ring
    rw [this, abs_mul, abs_of_nonneg (sub_nonneg.2 hs.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hs.1])).trans hcut
  -- coordinates that vanish at an end are not the largest ones
  have hsmall : ∀ t i, |f x - t| ≤ |φ₁ x - φ₂ x| → weight p Q a x i + t * c i = 0 → e i = 0 :=
    fun t i ht hi => by
      by_contra hei
      have h₃ := hpos i hei
      have h₄ : weight p Q a x i + f x * c i = (f x - t) * c i := by linear_combination hi
      have h₅ : weight p Q a x i + f x * c i ≤ |φ₁ x - φ₂ x| * |c i| := by
        rw [h₄]
        exact (le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_right ht (abs_nonneg _)))
      exact (h₃.trans (mul_le_mul_of_nonneg_left h₅ h.card_pos.le)).not_gt (hδ i)
  have hg : ∀ φ : E → ℝ, LipschitzWith K φ → |f x - cut bot top φ x| ≤ |φ₁ x - φ₂ x| →
      GrowsIn (cut bot top φ) x (∑ i, e i • p i)
        (min 0 ((∑ j, e j * c j) / ∑ j, c j ^ 2) - K * ‖∑ i, e i • p i‖)
        (max 0 ((∑ j, e j * c j) / ∑ j, c j ^ 2) + K * ‖∑ i, e i • p i‖) := fun φ hφ hfφ =>
    h.growsIn_cut hφ heQ he₀
      (fun h₃ i _ => hsmall _ i (by rwa [← show cut bot top φ x = bot x from max_eq_left h₃]))
      fun h₃ h₄ i _ => hsmall _ i (by
        rwa [← show cut bot top φ x = top x by rw [cut, min_eq_left h₄, max_eq_right h₃]])
  set u := ∑ i, e i • p i with hu
  set B := ∑ i, e i * c i with hB
  set C := ∑ i, c i ^ 2 with hC
  have hC₀ : 0 < C := h.sum_sq_pos
  have hsub := h.eventually_sub hx heQ he₀ fun h₃ i hi => by
    have h₄ : f x = bot x := by
      have : ∀ φ : E → ℝ, cut bot top φ x = bot x := fun φ =>
        max_eq_left ((min_le_left _ _).trans h₃.ge)
      simp only [hf, this]; ring
    have h₅ := hpos i hi
    rw [h₄] at h₅
    rw [h.eq x hx]
    exact (pos_iff_pos_of_mul_pos (zero_lt_one.trans_le h₅)).1 h.card_pos
  refine ⟨u, show ∃ κ > (0 : ℝ), ∀ᶠ q : E × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, κ * q.2 ≤
    ∑ i, e i * between F c bot f (q.1 + q.2 • u) i - ∑ i, e i * between F c bot f q.1 i from
      ⟨∑ i, e i ^ 2 - B ^ 2 / C - K * ‖u‖ * |B|, sub_pos.2 (hK e he heQ hex), ?_⟩⟩
  have h₀ : ∀ᶠ q : E × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, 0 < q.2 :=
    tendsto_snd.eventually self_mem_nhdsWithin
  have key : ∀ z, ∑ i, e i * between F c bot f z i = ∑ i, e i * (F z i - bot z * c i) + f z * B :=
    fun z => by
      rw [hB, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [between, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  filter_upwards [prod_le_nhds x hsub, hg φ₁ h₁ hf₁, hg φ₂ h₂ hf₂, h₀] with q hq hq₁ hq₂ hq₀
  rw [key, key]
  have h₃ : ∑ i, e i * (F (q.1 + q.2 • u) i - bot (q.1 + q.2 • u) * c i) =
      ∑ i, e i * (F q.1 i - bot q.1 * c i) + q.2 * (∑ i, e i ^ 2 - B ^ 2 / C) := by
    have : ∀ i, e i * (F (q.1 + q.2 • u) i - bot (q.1 + q.2 • u) * c i) =
        e i * (F q.1 i - bot q.1 * c i) + q.2 * (e i ^ 2 - B / C * (e i * c i)) := fun i => by
      rw [hq i]; ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← hB]
    ring
  rw [h₃]
  have hK₀ : 0 ≤ K * ‖u‖ := by positivity
  have h₄ : ∀ d : ℝ, d ∈ Icc (q.2 * (min 0 (B / C) - K * ‖u‖)) (q.2 * (max 0 (B / C) + K * ‖u‖)) →
      -(q.2 * (K * ‖u‖ * |B|)) ≤ d * B := fun d hd => by
    rcases le_total 0 B with hB₀ | hB₀
    · rw [min_eq_left (div_nonneg hB₀ hC₀.le)] at hd
      rw [abs_of_nonneg hB₀]
      nlinarith [mul_le_mul_of_nonneg_right hd.1 hB₀]
    · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hB₀ hC₀.le)] at hd
      rw [abs_of_nonpos hB₀]
      nlinarith [mul_le_mul_of_nonpos_right hd.2 hB₀]
  have h₅ := h₄ _ hq₁
  have h₆ := h₄ _ hq₂
  have h₇ := mul_le_mul_of_nonneg_left h₅ (sub_nonneg.2 hs.2)
  have h₈ := mul_le_mul_of_nonneg_left h₆ hs.1
  simp only [hf]
  linarith

end IsSide

end DefectTQFT.Linear

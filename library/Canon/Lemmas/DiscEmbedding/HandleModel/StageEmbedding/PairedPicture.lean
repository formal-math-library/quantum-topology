import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.PairedBand
import Canon.Lemmas.DiscEmbedding.HandleModel.Cone
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.Straighten
import Mathlib.Order.Monotone.Odd

/-!
# The picture of a couple

In the first sheet the halves of the tube of a couple are annuli shrinking into the two holes.
The meridian band then leaves two round discs about the ends of the segment and the band along
the tube a strip joining them.  Their union is cut out by a profile over the segment, so a
homeomorphism along vertical and then horizontal lines takes it onto a round disc.

## Main results

* `DiscEmbedding.StageEmbedding.exists_verticalMove`: profiles are moved along vertical lines.
* `DiscEmbedding.StageEmbedding.exists_pairPicture`: the two discs and the strip onto a disc.
-/

open Set Metric Function Complex
open scoped Topology

noncomputable section

namespace DiscEmbedding.StageEmbedding

open PairTube

/-- The move of the height `y` taking `H` to `H'`, linearly up to there and on to `T`. -/
def profileMove (T H H' y : ℝ) : ℝ :=
  H' * max (-1) (min 1 (y / H)) +
    (T - H') / (T - H) * (max 0 (min (y - H) (T - H)) + min 0 (max (y + H) (-(T - H)))) +
      (max 0 (y - T) + min 0 (y + T))

theorem profileMove_neg {T H : ℝ} (H' y : ℝ) :
    profileMove T H H' (-y) = -profileMove T H H' y := by
  have h1 : ∀ u : ℝ, max (-1) (min 1 (-u)) = -max (-1) (min 1 u) := fun u => by grind
  have hc : ∀ u b : ℝ, max 0 (min (-u) b) = -min 0 (max u (-b)) := fun u b => by
    rw [← max_neg_neg, neg_zero, ← min_neg_neg, neg_neg]
  have h2 : ∀ a b : ℝ, max 0 (min (-y - a) b) + min 0 (max (-y + a) (-b)) =
      -(max 0 (min (y - a) b) + min 0 (max (y + a) (-b))) := fun a b => by
    rw [show -y - a = -(y + a) by ring, hc (y + a) b, show y - a = -(-y + a) by ring, hc (-y + a) b]
    ring
  have h3 : max 0 (-y - T) + min 0 (-y + T) = -(max 0 (y - T) + min 0 (y + T)) := by grind
  simp only [profileMove, neg_div, h1, h2, h3]
  ring

theorem profileMove_cases {T H H' y : ℝ} (hH : H ∈ Ico 0 T) (h0 : H = 0 → H' = 0) (hy : 0 ≤ y) :
    (y ≤ H ∧ profileMove T H H' y * H = H' * y) ∨
      (H < y ∧ y ≤ T ∧ profileMove T H H' y = H' + (T - H') / (T - H) * (y - H)) ∨
      (T < y ∧ profileMove T H H' y = y) := by
  obtain ⟨hH0, hHT⟩ := hH
  simp only [profileMove]
  rcases le_or_gt y H with h | h
  · refine Or.inl ⟨h, ?_⟩
    rcases hH0.eq_or_lt with rfl | hpos
    · simp [h0 rfl]
    rw [min_eq_right ((div_le_one hpos).2 h),
      max_eq_right ((by norm_num : (-1 : ℝ) ≤ 0).trans (by positivity)),
      max_eq_left (min_le_of_left_le (by linarith)),
      min_eq_left (le_max_of_le_left (by linarith)), max_eq_left (by linarith),
      min_eq_left (by linarith)]
    field_simp
    ring
  have hclamp : H' * max (-1) (min 1 (y / H)) = H' := by
    rcases hH0.eq_or_lt with rfl | hpos
    · simp [h0 rfl]
    · rw [min_eq_left ((one_le_div hpos).2 h.le), max_eq_right (by norm_num), mul_one]
  rw [hclamp]
  rcases le_or_gt y T with h' | h'
  · refine Or.inr (Or.inl ⟨h, h', ?_⟩)
    rw [min_eq_left (by linarith), max_eq_right (by linarith),
      min_eq_left (le_max_of_le_left (by linarith)), max_eq_left (by linarith : y - T ≤ 0),
      min_eq_left (by linarith : 0 ≤ y + T)]
    ring
  · refine Or.inr (Or.inr ⟨h', ?_⟩)
    rw [min_eq_right (by linarith), max_eq_right (by linarith),
      min_eq_left (le_max_of_le_left (by linarith)), max_eq_right (by linarith : 0 ≤ y - T),
      min_eq_left (by linarith : 0 ≤ y + T), add_zero, add_zero,
      div_mul_cancel₀ _ (by linarith : T - H ≠ 0)]
    ring

/-- **Profiles move along vertical lines.** -/
theorem exists_verticalMove {T : ℝ} {H H' : ℝ → ℝ} (hH : Continuous H) (hH' : Continuous H')
    (hm : ∀ x, H x ∈ Ico 0 T) (hm' : ∀ x, H' x ∈ Ico 0 T) (h0 : ∀ x, H x = 0 ↔ H' x = 0) :
    ∃ v : ℂ ≃ₜ ℂ, ∀ z, (v z).re = z.re ∧ ((T ≤ |z.im| ∨ H z.re = 0) → v z = z) ∧
      (|(v z).im| ≤ H' z.re ↔ |z.im| ≤ H z.re) ∧ (|(v z).im| = H' z.re ↔ |z.im| = H z.re) ∧
      (0 < (v z).im ↔ 0 < z.im) ∧ ((v z).im < 0 ↔ z.im < 0) := by
  set f : ℝ → ℝ → ℝ := fun x => profileMove T (H x) (H' x)
  have hT : 0 < T := (hm 0).1.trans_lt (hm 0).2
  have hne : ∀ x, T - H x ≠ 0 := fun x => by linarith [(hm x).2]
  have hc : Continuous fun q : ℝ × ℝ => f q.1 q.2 := by
    have hu : Continuous fun q : ℝ × ℝ => H' q.1 * max (-1) (min 1 (q.2 / H q.1)) := by
      refine continuous_iff_continuousAt.2 fun q => ?_
      rcases (hm q.1).1.eq_or_lt with h | h
      · have hz : H' q.1 = 0 := (h0 _).1 h.symm
        rw [ContinuousAt, hz, zero_mul]
        refine squeeze_zero_norm (fun p => ?_)
          (((hH'.comp continuous_fst).tendsto' q 0 (by simp [hz])))
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hm' p.1).1]
        refine mul_le_of_le_one_right (hm' p.1).1 (abs_le.2 ⟨le_max_left _ _, ?_⟩)
        exact max_le (by norm_num) (min_le_left _ _)
      · exact ((hH'.comp continuous_fst).continuousAt).mul (continuousAt_const.max
          (continuousAt_const.min (continuousAt_snd.div
            (hH.comp continuous_fst).continuousAt h.ne')))
    refine (hu.add (Continuous.mul ?_ (by fun_prop))).add (by fun_prop)
    exact (continuous_const.sub (hH'.comp continuous_fst)).div
      (continuous_const.sub (hH.comp continuous_fst)) fun q => hne _
  have hnonneg : ∀ x y, 0 ≤ y → (y ≤ H x ∧ f x y ∈ Icc 0 (H' x) ∧ (f x y = H' x → y = H x)) ∨
      (H x < y ∧ H' x < f x y) := by
    intro x y hy
    obtain ⟨a1, a2⟩ := hm x
    obtain ⟨b1, b2⟩ := hm' x
    have hr : 0 < (T - H' x) / (T - H x) := div_pos (by linarith) (by linarith)
    rcases profileMove_cases (hm x) (fun h => (h0 x).1 h) hy with ⟨h, e⟩ | ⟨h, -, e⟩ | ⟨h, e⟩
    · refine Or.inl ⟨h, ?_⟩
      rcases a1.eq_or_lt with h' | h'
      · have hy0 : y = 0 := le_antisymm (h.trans h'.ge) hy
        have hf : f x y = 0 := by simp [f, profileMove, hy0, ← h', (h0 x).1 h'.symm, hT.le]
        exact ⟨⟨hf.ge, hf.trans_le b1⟩, fun _ => by rw [hy0, ← h']⟩
      · refine ⟨⟨?_, ?_⟩, fun he => ?_⟩
        · exact (mul_nonneg_iff_of_pos_right h').1 (by rw [e]; positivity)
        · exact le_of_mul_le_mul_right (by rw [e]; gcongr) h'
        · rw [show profileMove T (H x) (H' x) y = H' x from he] at e
          exact (mul_left_cancel₀ (fun hz => h'.ne' ((h0 x).2 hz)) e).symm
    · exact Or.inr ⟨h, by rw [show f x y = _ from e]; nlinarith⟩
    · exact Or.inr ⟨by linarith, by rw [show f x y = _ from e]; linarith⟩
  have hodd : ∀ x y, f x (-y) = -f x y := fun x y => profileMove_neg _ _
  have hmono : ∀ x, StrictMono (f x) := by
    intro x
    refine strictMono_of_odd_strictMonoOn_nonneg (hodd x) fun y (hy : 0 ≤ y) y' _ hyy => ?_
    obtain ⟨a1, a2⟩ := hm x
    obtain ⟨b1, b2⟩ := hm' x
    have hd : 0 < T - H x := by linarith
    have hr : 0 < (T - H' x) / (T - H x) := div_pos (by linarith) hd
    have hrT : (T - H' x) / (T - H x) * (T - H x) = T - H' x := div_mul_cancel₀ _ hd.ne'
    have hy' : 0 ≤ y' := hy.trans hyy.le
    rcases profileMove_cases (hm x) (fun h => (h0 x).1 h) hy' with ⟨h, e⟩ | ⟨h, hT', e⟩ | ⟨h, e⟩
    · rcases profileMove_cases (hm x) (fun h => (h0 x).1 h) hy with
        ⟨-, e'⟩ | ⟨k, -, -⟩ | ⟨k, -⟩
      · have hpos : 0 < H x := hy.trans_lt hyy |>.trans_le h
        refine lt_of_mul_lt_mul_right (a := H x) ?_ hpos.le
        rw [show f x y * H x = _ from e', show f x y' * H x = _ from e]
        exact mul_lt_mul_of_pos_left hyy (b1.lt_of_ne fun hz => hpos.ne' ((h0 x).2 hz.symm))
      all_goals linarith
    · rw [show f x y' = _ from e]
      rcases hnonneg x y hy with ⟨-, k, -⟩ | ⟨k, -⟩
      · nlinarith [k.2]
      · rcases profileMove_cases (hm x) (fun h => (h0 x).1 h) hy with
          ⟨k', -⟩ | ⟨-, -, e'⟩ | ⟨k', -⟩
        · linarith
        · rw [show f x y = _ from e']; nlinarith
        · linarith
    · rw [show f x y' = _ from e]
      rcases profileMove_cases (hm x) (fun h => (h0 x).1 h) hy with
        ⟨k, -⟩ | ⟨-, k, e'⟩ | ⟨-, e'⟩
      · rcases hnonneg x y hy with ⟨-, k', -⟩ | ⟨k', -⟩ <;> [linarith [k'.2]; linarith]
      · rw [show f x y = _ from e']; nlinarith
      · rw [show f x y = _ from e']; linarith
  have hsurj : ∀ x, Surjective (f x) := fun x => by
    refine surjective_of_abs_sub_le (hc.comp (continuous_const.prodMk continuous_id)) (C := T)
      fun y => ?_
    wlog hy : 0 ≤ y generalizing y
    · have := this (-y) (by linarith [not_le.1 hy])
      rwa [show f x (-y) = -f x y from hodd x y, neg_sub_neg, abs_sub_comm] at this
    obtain ⟨a1, a2⟩ := hm x
    obtain ⟨b1, b2⟩ := hm' x
    rcases profileMove_cases (hm x) (fun h => (h0 x).1 h) hy with ⟨h, -⟩ | ⟨h, h', -⟩ | ⟨-, e⟩
    · rcases hnonneg x y hy with ⟨-, k, -⟩ | ⟨k, -⟩
      · exact abs_le.2 ⟨by linarith [k.1], by linarith [k.2]⟩
      · linarith
    · have hd : 0 < T - H x := by linarith
      have k1 : f x y ≤ f x T := (hmono x).monotone h'
      have k2 : f x T = T := by
        rcases profileMove_cases (hm x) (fun h => (h0 x).1 h) hT.le with
          ⟨k, -⟩ | ⟨-, -, e⟩ | ⟨-, e⟩
        · linarith
        · rw [show f x T = _ from e, div_mul_cancel₀ _ hd.ne']; ring
        · exact e
      rcases hnonneg x y hy with ⟨k, -⟩ | ⟨-, k⟩
      · linarith
      · exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [show f x y = y from e, sub_self, abs_zero]; exact hT.le
  let e := equivRealProdCLM.toHomeomorph
  refine ⟨e.trans ((fibreHomeomorph f hc hmono hsurj).trans e.symm), fun z => ?_⟩
  have hv : ((e.trans ((fibreHomeomorph f hc hmono hsurj).trans e.symm)) z) =
      ⟨z.re, f z.re z.im⟩ := by
    simp [e, fibreHomeomorph, Complex.ext_iff]
  rw [hv]
  have hz : f z.re 0 = 0 := by linarith [hodd z.re 0, congrArg (f z.re) (neg_zero (G := ℝ))]
  have hpos : 0 < f z.re z.im ↔ 0 < z.im := by
    simpa [hz] using (hmono z.re).lt_iff_lt (a := 0) (b := z.im)
  have hneg : f z.re z.im < 0 ↔ z.im < 0 := by
    simpa [hz] using (hmono z.re).lt_iff_lt (b := 0) (a := z.im)
  have habs : |f z.re z.im| = f z.re |z.im| := by
    rcases lt_trichotomy z.im 0 with h | h | h
    · rw [abs_of_neg (hneg.2 h), abs_of_neg h, hodd]
    · rw [h, hz, abs_zero, hz]
    · rw [abs_of_pos (hpos.2 h), abs_of_pos h]
  refine ⟨rfl, fun h => Complex.ext rfl ?_, ?_, ?_, hpos, hneg⟩
  · have key : ∀ y, 0 ≤ y → (T ≤ y ∨ H z.re = 0) → f z.re y = y := fun y hy h => by
      have hd : 0 < T - H z.re := by linarith [(hm z.re).2]
      rcases profileMove_cases (hm z.re) (fun h => (h0 _).1 h) hy with
        ⟨k, e'⟩ | ⟨k, k', e'⟩ | ⟨-, e'⟩
      · rcases h with h | h
        · linarith [(hm z.re).2]
        · obtain rfl : y = 0 := le_antisymm (k.trans h.le) hy
          exact hz
      · rw [show f z.re y = _ from e']
        rcases h with h | h
        · obtain rfl : y = T := le_antisymm k' h
          rw [div_mul_cancel₀ _ hd.ne']; ring
        · simp [h, (h0 _).1 h, hT.ne']
      · exact e'
    rcases le_total 0 z.im with hy | hy
    · exact key _ hy (by rwa [abs_of_nonneg hy] at h)
    · have := key (-z.im) (neg_nonneg.2 hy) (by rwa [abs_of_nonpos hy] at h)
      rwa [hodd, neg_inj] at this
  all_goals
    simp only
    rw [habs]
    rcases hnonneg z.re |z.im| (abs_nonneg _) with ⟨k, k', k''⟩ | ⟨k, k'⟩
  · exact iff_of_true k'.2 k
  · exact iff_of_false k'.not_ge k.not_ge
  · refine ⟨k'', fun h => ?_⟩
    rw [h]
    rcases profileMove_cases (hm z.re) (fun h => (h0 _).1 h) (hm z.re).1 with
      ⟨-, e'⟩ | ⟨h', -, -⟩ | ⟨h', -⟩
    · rcases eq_or_ne (H z.re) 0 with hH0 | hH0
      · rw [hH0, hz, (h0 _).1 hH0]
      · exact mul_right_cancel₀ hH0 e'
    · exact absurd h' (lt_irrefl _)
    · linarith [(hm z.re).2]
  · exact iff_of_false k'.ne' k.ne'

/-- **A region under a profile goes onto a round disc**, by moves along vertical and horizontal
lines inside a box, which keep the quadrants. -/
theorem exists_profileDisc {H : ℝ → ℝ} {A B T X : ℝ} (hH : Continuous H)
    (hm : ∀ x, H x ∈ Ico 0 T) (hH0 : ∀ x, H x = 0 ↔ A ≤ |x|) (hA : 0 < A) (hAX : A < X)
    (hB : 0 < B) (hBT : B < T) (hBX : B < X) :
    ∃ K : ℂ ≃ₜ ℂ, (∀ z, (X ≤ |z.re| ∨ T ≤ |z.im|) → K z = z) ∧
      (∀ z, ‖K z‖ ≤ B ↔ |z.re| ≤ A ∧ |z.im| ≤ H z.re) ∧
      (∀ z, ‖K z‖ = B ↔ |z.re| ≤ A ∧ |z.im| = H z.re) ∧
      ∀ z, (0 < (K z).re ↔ 0 < z.re) ∧ ((K z).re < 0 ↔ z.re < 0) ∧
        (0 < (K z).im ↔ 0 < z.im) ∧ ((K z).im < 0 ↔ z.im < 0) := by
  set H₁ : ℝ → ℝ := fun x => B * Real.sqrt (1 - (x / A) ^ 2) with hH₁
  set G : ℝ → ℝ := fun y => A * Real.sqrt (1 - (y / B) ^ 2) with hG
  set G' : ℝ → ℝ := fun y => Real.sqrt (B ^ 2 - y ^ 2)
  have hsq : ∀ {a x : ℝ}, 0 < a → (Real.sqrt (1 - (x / a) ^ 2) = 0 ↔ a ≤ |x|) := by
    intro a x ha
    rw [Real.sqrt_eq_zero', sub_nonpos, one_le_sq_iff_one_le_abs, abs_div, abs_of_pos ha,
      one_le_div ha]
  have hsq1 : ∀ {a x : ℝ}, Real.sqrt (1 - (x / a) ^ 2) ≤ 1 := fun {a x} =>
    Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (x / a)])
  obtain ⟨v, hv⟩ := exists_verticalMove hH (show Continuous H₁ by fun_prop) hm
    (fun x => ⟨mul_nonneg hB.le (Real.sqrt_nonneg _),
      (mul_le_of_le_one_right hB.le hsq1).trans_lt hBT⟩)
    fun x => by rw [hH0, hH₁, mul_eq_zero_iff_left hB.ne', hsq hA]
  obtain ⟨u, hu⟩ := exists_verticalMove (T := X) (H := G) (H' := G') (by fun_prop) (by fun_prop)
    (fun y => ⟨mul_nonneg hA.le (Real.sqrt_nonneg _),
      (mul_le_of_le_one_right hA.le hsq1).trans_lt hAX⟩)
    (fun y => ⟨Real.sqrt_nonneg _, lt_of_le_of_lt ((Real.sqrt_le_sqrt (by nlinarith)).trans
      (Real.sqrt_sq hB.le).le) hBX⟩)
    fun y => by
      rw [hG, mul_eq_zero_iff_left hA.ne', hsq hB, Real.sqrt_eq_zero', sub_nonpos, sq_le_sq,
        abs_of_pos hB]
  let swap : ℂ ≃ₜ ℂ :=
    { toFun := fun z => ⟨z.im, z.re⟩
      invFun := fun z => ⟨z.im, z.re⟩
      left_inv := fun z => rfl
      right_inv := fun z => rfl
      continuous_toFun := by simp only [Complex.mk_eq_add_mul_I]; fun_prop
      continuous_invFun := by simp only [Complex.mk_eq_add_mul_I]; fun_prop }
  set K := v.trans (swap.trans (u.trans swap))
  have hK : ∀ z, K z = ⟨(u ⟨(v z).im, (v z).re⟩).im, (v z).im⟩ := fun z => by
    show (⟨(u ⟨(v z).im, (v z).re⟩).im, (u ⟨(v z).im, (v z).re⟩).re⟩ : ℂ) = _
    rw [(hu _).1]
  -- the two coordinates of a point of the ellipse
  have hell : ∀ x y : ℝ, ((|x| ≤ A ∧ |y| ≤ H₁ x) ↔ (|y| ≤ B ∧ |x| ≤ G y)) ∧
      ((|x| ≤ A ∧ |y| = H₁ x) ↔ (|y| ≤ B ∧ |x| = G y)) := by
    have side : ∀ {a b x y : ℝ}, 0 < a → 0 < b →
        ((|x| ≤ a ∧ |y| ≤ b * Real.sqrt (1 - (x / a) ^ 2)) ↔ (x / a) ^ 2 + (y / b) ^ 2 ≤ 1) ∧
        ((|x| ≤ a ∧ |y| = b * Real.sqrt (1 - (x / a) ^ 2)) ↔ (x / a) ^ 2 + (y / b) ^ 2 = 1) := by
      intro a b x y ha hb
      have hx : |x| ≤ a ↔ (x / a) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos ha, div_le_one ha]
      have hy : |y| = b * |y / b| := by rw [abs_div, abs_of_pos hb]; field_simp
      rw [hx, hy, mul_le_mul_iff_of_pos_left hb, mul_right_inj' hb.ne']
      constructor <;> constructor
      · rintro ⟨h1, h2⟩
        rw [Real.le_sqrt (abs_nonneg _) (by linarith), sq_abs] at h2
        linarith
      · intro h
        have h1 : (x / a) ^ 2 ≤ 1 := by linarith [sq_nonneg (y / b)]
        refine ⟨h1, ?_⟩
        rw [Real.le_sqrt (abs_nonneg _) (by linarith), sq_abs]
        linarith
      · rintro ⟨h1, h2⟩
        have := congrArg (· ^ 2) h2
        simp only [sq_abs, Real.sq_sqrt (show 0 ≤ 1 - (x / a) ^ 2 by linarith)] at this
        linarith
      · intro h
        refine ⟨by linarith [sq_nonneg (y / b)], ?_⟩
        rw [show 1 - (x / a) ^ 2 = (y / b) ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    exact fun x y => ⟨by rw [(side hA hB).1, (side hB hA).1, add_comm],
      by rw [(side hA hB).2, (side hB hA).2, add_comm]⟩
  have hdisc : ∀ x y : ℝ, (‖(⟨x, y⟩ : ℂ)‖ ≤ B ↔ |y| ≤ B ∧ |x| ≤ G' y) ∧
      (‖(⟨x, y⟩ : ℂ)‖ = B ↔ |y| ≤ B ∧ |x| = G' y) := by
    intro x y
    have hn : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, normSq_apply]; ring
    have hy : |y| ≤ B ↔ y ^ 2 ≤ B ^ 2 := by rw [sq_le_sq, abs_of_pos hB]
    rw [← sq_le_sq₀ (norm_nonneg _) hB.le, ← sq_eq_sq₀ (norm_nonneg _) hB.le, hn, hy]
    constructor <;> constructor
    · intro h
      refine ⟨by linarith [sq_nonneg x], ?_⟩
      rw [Real.le_sqrt (abs_nonneg _) (by linarith [sq_nonneg x]), sq_abs]
      linarith
    · rintro ⟨h1, h2⟩
      rw [Real.le_sqrt (abs_nonneg _) (by linarith), sq_abs] at h2
      linarith
    · intro h
      refine ⟨by linarith [sq_nonneg x], ?_⟩
      show |x| = Real.sqrt _
      rw [show B ^ 2 - y ^ 2 = x ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    · rintro ⟨h1, h2⟩
      have := congrArg (· ^ 2) h2
      simp only [G', sq_abs, Real.sq_sqrt (show 0 ≤ B ^ 2 - y ^ 2 by linarith)] at this
      linarith
  refine ⟨K, fun z hz => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · obtain ⟨hre, hfix, -⟩ := hv z
    have hvz : v z = z := hfix (hz.elim (fun h => Or.inr ((hH0 _).2 (hAX.le.trans h))) Or.inl)
    rw [hK, hvz]
    have hu' : u ⟨z.im, z.re⟩ = ⟨z.im, z.re⟩ := (hu _).2.1 (hz.elim Or.inl fun h => Or.inr (by
      show A * Real.sqrt (1 - (z.im / B) ^ 2) = 0
      rw [(hsq hB).2 (by linarith), mul_zero]))
    rw [hu']
  · obtain ⟨hre, -, hle, -⟩ := hv z
    rw [hK, (hdisc _ _).1, (hu ⟨(v z).im, (v z).re⟩).2.2.1, ← (hell _ _).1, hre, hle]
  · obtain ⟨hre, -, -, heq, -⟩ := hv z
    rw [hK, (hdisc _ _).2, (hu ⟨(v z).im, (v z).re⟩).2.2.2.1, ← (hell _ _).2, hre, heq]
  · obtain ⟨hre, -, -, -, h1, h2⟩ := hv z
    obtain ⟨-, -, -, -, k1, k2⟩ := hu ⟨(v z).im, (v z).re⟩
    rw [hK]
    exact ⟨by rw [← hre]; exact k1, by rw [← hre]; exact k2, h1, h2⟩

variable {ε l : ℝ}

/-- The ends of a line of the band and where it starts to blend. -/
theorem re_sheetBand_values (ε l t : ℝ) :
    (sheetBand ε l (0, t)).re = l - ε * Real.cos (2 * Real.pi * t) ∧
      (sheetBand ε l (1, t)).re = -l + ε * Real.cos (2 * Real.pi * t) ∧
      (sheetBand ε l (3 / 8, t)).re = l - 10 * ε * Real.cos (2 * Real.pi * t) ∧
      (sheetBand ε l (5 / 8, t)).re = -l + 10 * ε * Real.cos (2 * Real.pi * t) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [re_sheetBand] <;> dsimp only
  · rw [blend_eq_zero (by norm_num), rightRadius]; ring
  · rw [blend_eq_one (by norm_num), leftRadius]; ring
  · rw [blend_eq_zero le_rfl, rightRadius]; ring
  · rw [blend_eq_one le_rfl, leftRadius]; ring

/-- Near its ends the band is polar about them. -/
theorem exists_band_end (hε : 0 < ε) (hl : 26 * ε < l) {q : ℝ × ℝ} (hq : q ∈ bandBox)
    (h : l - |(sheetBand ε l q).re| < 10 * ε * Real.cos (2 * Real.pi * q.2)) :
    bandReach ε q.1 * Real.cos (2 * Real.pi * q.2) = l - |(sheetBand ε l q).re| := by
  obtain ⟨-, -, e3, e4⟩ := re_sheetBand_values ε l q.2
  have hanti := strictAntiOn_re_sheetBand hε hl (abs_le.2 hq.2)
  rcases le_or_gt 0 (sheetBand ε l q).re with hx | hx
  · rw [abs_of_nonneg hx] at h ⊢
    have hs : q.1 < 3 / 8 :=
      (hanti.lt_iff_gt (a := 3 / 8) (b := q.1) ⟨by norm_num, by norm_num⟩ hq.1).1
        (by rw [e3, Prod.mk.eta]; linarith)
    rw [re_sheetBand, bandReach, blend_eq_zero hs.le]
    ring
  · rw [abs_of_neg hx] at h ⊢
    have hs : 5 / 8 < q.1 :=
      (hanti.lt_iff_gt (a := q.1) (b := 5 / 8) hq.1 ⟨by norm_num, by norm_num⟩).1
        (by rw [e4, Prod.mk.eta]; linarith)
    rw [re_sheetBand, bandReach, blend_eq_one hs.le]
    ring

theorem cos_le_cos_turn {d t : ℝ} (hd : d ≤ 1 / 2) (ht : |t| ≤ d) :
    Real.cos (2 * Real.pi * d) ≤ Real.cos (2 * Real.pi * t) := by
  rw [← Real.cos_abs (2 * Real.pi * t), abs_mul, abs_of_pos Real.two_pi_pos]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg Real.two_pi_pos.le (abs_nonneg t))
    (by nlinarith [Real.pi_pos]) (mul_le_mul_of_nonneg_left ht Real.two_pi_pos.le)

/-- The top of the band over the segment, continued to the ends by straight lines. -/
theorem exists_bandTop (hε : 0 < ε) (hl : 26 * ε < l) {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 256) :
    ∃ H : ℝ → ℝ, Continuous H ∧ (∀ x, H x ∈ Icc 0 ε) ∧ (∀ x, l ≤ |x| → H x = 0) ∧
      (∀ x, |x| ≤ l - ε * Real.cos (2 * Real.pi * d) → 0 < H x) ∧
      (∀ x, 0 < l - |x| → l - |x| < 10 * ε * Real.cos (2 * Real.pi * d) →
        H x * Real.cos (2 * Real.pi * d) = Real.sin (2 * Real.pi * d) * (l - |x|)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, |t| ≤ d →
        |(sheetBand ε l (s, t)).re| ≤ l - ε * Real.cos (2 * Real.pi * d) →
          |(sheetBand ε l (s, t)).im| ≤ H (sheetBand ε l (s, t)).re) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, |t| = d →
        H (sheetBand ε l (s, t)).re = |(sheetBand ε l (s, t)).im| := by
  set c := Real.cos (2 * Real.pi * d) with hc
  set sn := Real.sin (2 * Real.pi * d) with hsn
  have hd64 : |d| ≤ 1 / 64 := by rw [abs_of_pos hd0]; linarith
  obtain ⟨⟨hc78, hc1⟩, -⟩ := cos_mem_of_abs_le hd64
  rw [← hc] at hc78 hc1
  have hangle : 2 * Real.pi * d ≤ 1 / 32 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hsn0 : 0 < sn := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.two_pi_pos hd0)
    (by linarith [Real.two_le_pi])
  have hsn1 : sn ≤ 1 / 32 := (Real.sin_le (mul_pos Real.two_pi_pos hd0).le).trans hangle
  have hεc : 0 < ε * c := mul_pos hε (by linarith)
  have hbox : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → (s, d) ∈ bandBox := fun hs =>
    ⟨hs, abs_le.1 hd64⟩
  set X : ℝ → ℝ := fun s => (sheetBand ε l (s, d)).re
  have hanti : StrictAntiOn X (Icc 0 1) := strictAntiOn_re_sheetBand hε hl hd64
  obtain ⟨hx0, hx1, -, -⟩ := re_sheetBand_values ε l d
  set x₀ := l - ε * c with hx₀
  have hx₀0 : 0 ≤ x₀ := by nlinarith
  have hXc : Continuous X :=
    continuous_re.comp ((continuous_sheetBand ε l).comp (continuous_id.prodMk continuous_const))
  have hKc : Continuous (bandReach ε) :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_bandReach ε s).continuousAt
  -- the place along the edge of the band over a point of the segment
  obtain ⟨g, hg, -, hgv⟩ := exists_bijOn_of_graph (G := (fun s => (X s, s)) '' Icc 0 1)
    (isCompact_Icc.image (hXc.prodMk continuous_id))
    (by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ he
      rw [hanti.injOn hs ht he])
    (by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ (rfl : s = t)
      rfl)
  have hrange : ∀ x, |x| ≤ x₀ → ∃ s ∈ Icc (0 : ℝ) 1, X s = x ∧ g x = s := by
    intro x hx
    obtain ⟨s, hs, hsx⟩ := intermediate_value_Icc' zero_le_one hXc.continuousOn
      (show x ∈ Icc (X 1) (X 0) by
        simp only [X, hx0, hx1]; obtain ⟨h1, h2⟩ := abs_le.1 hx; exact ⟨by linarith, by linarith⟩)
    exact ⟨s, hs, hsx, hsx ▸ hgv _ ⟨s, hs, rfl⟩⟩
  set cl : ℝ → ℝ := fun x => max (-x₀) (min x₀ x)
  set wgt : ℝ → ℝ := fun x => max 0 (min 1 ((l - |x|) / (ε * c)))
  have hcl : ∀ x, |cl x| ≤ x₀ := fun x =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hin : ∀ x, |x| ≤ x₀ → cl x = x ∧ wgt x = 1 := fun x hx => by
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    have : 1 ≤ (l - |x|) / (ε * c) := (one_le_div hεc).2 (by linarith)
    exact ⟨by simp only [cl, min_eq_right h2, max_eq_right h1],
      by simp only [wgt, min_eq_left this, max_eq_right zero_le_one]⟩
  have hgI : ∀ x, g (cl x) ∈ Icc (0 : ℝ) 1 := fun x => by
    obtain ⟨s, hs, -, e⟩ := hrange _ (hcl x); rwa [e]
  have hgc : Continuous fun x => g (cl x) := hg.comp_continuous (by fun_prop) fun x => by
    obtain ⟨s, hs, hsx, -⟩ := hrange _ (hcl x)
    exact ⟨_, ⟨s, hs, rfl⟩, hsx⟩
  have hpos : ∀ x, 0 < sn * bandReach ε (g (cl x)) := fun x =>
    mul_pos hsn0 (hε.trans_le (bandReach_mem hε (hgI x)).1)
  have hw : ∀ x, wgt x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have him : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, |t| = d →
      |(sheetBand ε l (s, t)).im| = sn * bandReach ε s ∧ (sheetBand ε l (s, t)).re = X s := by
    intro s hs t ht
    have hK : (0 : ℝ) < bandReach ε s := hε.trans_le (bandReach_mem hε hs).1
    simp only [X, re_sheetBand, im_sheetBand]
    rcases (abs_eq hd0.le).1 ht with rfl | rfl
    · exact ⟨by rw [abs_mul, abs_neg, abs_of_pos hK, ← hsn, abs_of_pos hsn0, mul_comm], rfl⟩
    · rw [mul_neg, Real.sin_neg, Real.cos_neg, ← hsn, abs_mul, abs_neg, abs_neg, abs_of_pos hK,
        abs_of_pos hsn0, mul_comm]
      exact ⟨rfl, rfl⟩
  refine ⟨fun x => sn * bandReach ε (g (cl x)) * wgt x,
    (continuous_const.mul (hKc.comp hgc)).mul (show Continuous wgt by fun_prop),
    fun x => ⟨mul_nonneg (hpos x).le (hw x).1, (mul_le_of_le_one_right (hpos x).le (hw x).2).trans
      (by nlinarith [(bandReach_mem hε (hgI x)).2])⟩,
    fun x hx => ?_, fun x hx => ?_, fun x hv0 hv10 => ?_, fun s hs t ht hx => ?_,
    fun s hs t ht => ?_⟩
  · dsimp only
    rw [show wgt x = 0 from max_eq_left (min_le_of_right_le
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hεc.le)), mul_zero]
  · simp only [(hin x hx).2, mul_one]
    exact hpos x
  · set v := l - |x| with hv
    obtain ⟨s, hs, hsx, hgs⟩ := hrange _ (hcl x)
    simp only [X] at hsx
    rcases le_or_gt (ε * c) v with hvc | hvc
    · obtain ⟨hclx, hwx⟩ := hin x (by linarith)
      rw [hclx] at hsx hgs
      have e := exists_band_end hε hl (hbox hs) (by rw [hsx]; exact hv10)
      simp only [hclx, hwx, hgs, mul_one]
      rw [mul_assoc, e, hsx]
    · have hclv : |cl x| = x₀ := by
        rcases le_total 0 x with h | h
        · rw [abs_of_nonneg h] at hv
          simp [cl, min_eq_left (show x₀ ≤ x by linarith), abs_of_nonneg hx₀0,
            show -x₀ ≤ x₀ by linarith]
        · rw [abs_of_nonpos h] at hv
          simp [cl, min_eq_right (show x ≤ x₀ by linarith),
            max_eq_left (show x ≤ -x₀ by linarith), abs_of_nonneg hx₀0]
      have e := exists_band_end hε hl (hbox hs) (by rw [hsx, hclv, ← hc]; linarith)
      rw [hsx, hclv] at e
      simp only [hgs]
      rw [show wgt x = v / (ε * c) by
        simp only [wgt, ← hv, min_eq_right ((div_le_one hεc).2 hvc.le)]
        exact max_eq_right (div_nonneg hv0.le hεc.le)]
      rw [show sn * bandReach ε s * (v / (ε * c)) * c =
        sn * (v * ((bandReach ε s * c) / (ε * c))) by ring, hc, e, ← hc,
        show l - x₀ = ε * c by simp [hx₀], div_self hεc.ne', mul_one]
  · obtain ⟨s', hs', hsx, hgs⟩ := hrange _ hx
    simp only [(hin _ hx).1, (hin _ hx).2, hgs, mul_one]
    rw [← (him s' hs' d (abs_of_pos hd0)).1]
    exact (abs_im_sheetBand_le hε hl ⟨hs, abs_le.1 (ht.trans (by linarith))⟩ (hbox hs') hsx.symm
      (by rwa [abs_of_pos hd0])).1
  · obtain ⟨h1, h2⟩ := him s hs t ht
    have hx : |X s| ≤ x₀ := abs_le.2
      ⟨by linarith [hanti.antitoneOn hs (right_mem_Icc.2 zero_le_one) hs.2,
        show X 1 = -l + ε * c from hx1],
        by linarith [hanti.antitoneOn (left_mem_Icc.2 zero_le_one) hs hs.1,
        show X 0 = l - ε * c from hx0]⟩
    obtain ⟨s', hs', hsx, hgs⟩ := hrange _ hx
    obtain rfl := hanti.injOn hs' hs hsx
    rw [h1, h2]
    simp only [(hin _ hx).1, (hin _ hx).2, hgs, mul_one]

/-- Under the circle about an end the band ends within the arc beside it. -/
theorem bandTop_le_circle {c sn r h v y : ℝ} (hc : 0 < c) (hsn : 0 ≤ sn)
    (hsc : sn ^ 2 + c ^ 2 = 1) (hv : 0 ≤ v) (hvr : v ≤ r * c) (hh : h * c = sn * v)
    (hy : y ^ 2 = r ^ 2 - v ^ 2) : h ≤ |y| := by
  refine le_of_mul_le_mul_right (a := c) ?_ hc
  rw [hh]
  refine (sq_le_sq₀ (mul_nonneg hsn hv) (mul_nonneg (abs_nonneg _) hc.le)).1 ?_
  have hv2 : v ^ 2 ≤ (r * c) ^ 2 := pow_le_pow_left₀ hv hvr 2
  rw [mul_pow |y|, sq_abs, hy, mul_pow, show sn ^ 2 = 1 - c ^ 2 by linarith]
  linear_combination hv2

/-- **The picture of a couple**: the discs of radius `ε * (1 + a ^ 2)` about `± l` and the band
between them out to `± d` across it go onto the disc of radius `ε` about `0` by a homeomorphism
which keeps the quadrants and is the identity outside a thin box. -/
theorem exists_pairPicture (hε : 0 < ε) (hl : 26 * ε < l) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 256) :
    ∃ K : ℂ ≃ₜ ℂ, (∀ z : ℂ, (l + 3 * ε ≤ |z.re| ∨ 2 * ε ≤ |z.im|) → K z = z) ∧
      (∀ z : ℂ, ∀ σ : ℝ, |σ| = 1 → ‖z - (σ * l : ℝ)‖ < ε * (1 + a ^ 2) → ‖K z‖ < ε) ∧
      (∀ z : ℂ, ∀ σ : ℝ, |σ| = 1 → ‖z - (σ * l : ℝ)‖ ≤ ε * (1 + a ^ 2) → ‖K z‖ ≤ ε) ∧
      (∀ z : ℂ, ∀ σ : ℝ, |σ| = 1 → ‖z - (σ * l : ℝ)‖ = ε * (1 + a ^ 2) →
        l - |z.re| ≤ ε * (1 + a ^ 2) * Real.cos (2 * Real.pi * d) → ‖K z‖ = ε) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, |t| ≤ d → ‖K (sheetBand ε l (s, t))‖ ≤ ε) ∧
      (∀ s ∈ Icc (a / 8) (1 - a / 8), ∀ t : ℝ, |t| = d → ‖K (sheetBand ε l (s, t))‖ = ε) ∧
      ∀ z, (0 < (K z).re ↔ 0 < z.re) ∧ ((K z).re < 0 ↔ z.re < 0) ∧
        (0 < (K z).im ↔ 0 < z.im) ∧ ((K z).im < 0 ↔ z.im < 0) := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨Hb, hHbc, hHb, hHb0, hHbpos, hHbend, hHbin, hHbedge⟩ := exists_bandTop hε hl hd0 hd
  have hd64 : |d| ≤ 1 / 64 := by rw [abs_of_pos hd0]; linarith
  obtain ⟨⟨hc78, hc1⟩, -⟩ := cos_mem_of_abs_le hd64
  set r := ε * (1 + a ^ 2) with hr
  set c := Real.cos (2 * Real.pi * d) with hc
  set sn := Real.sin (2 * Real.pi * d) with hsn
  have hsn0 : 0 ≤ sn := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.two_pi_pos.le hd0.le)
    (by nlinarith [Real.pi_pos])
  have hsc : sn ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hr0 : ε < r ∧ r < 2 * ε := by
    constructor <;>
      nlinarith [mul_pos hε (mul_pos ha0 ha0),
        mul_lt_mul_of_pos_left (show a ^ 2 < 1 by nlinarith) hε]
  have hεc : 0 < ε * c := mul_pos hε (by linarith)
  have hε78 : 7 / 8 * ε ≤ ε * c := by linarith [mul_le_mul_of_nonneg_left hc78 hε.le]
  have hrc : ε * c < r * c ∧ r * c < 10 * ε * c := by constructor <;> nlinarith
  set Hd : ℝ → ℝ := fun x => Real.sqrt (r ^ 2 - (|x| - l) ^ 2)
  have hHdc : Continuous Hd := by fun_prop
  have hHd : ∀ x, Hd x ≤ r := fun x => by
    refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_sq (by linarith)).le
    nlinarith [sq_nonneg (|x| - l)]
  set H : ℝ → ℝ := fun x => max (Hd x) (Hb x)
  have hH0 : ∀ x, H x = 0 ↔ l + r ≤ |x| := fun x => by
    constructor
    · intro h
      by_contra! hlt
      rcases lt_or_ge (l - r) |x| with hd | hb
      · have : 0 < Hd x := Real.sqrt_pos.2 (by nlinarith)
        linarith [le_max_left (Hd x) (Hb x)]
      · linarith [hHbpos x (by nlinarith), le_max_right (Hd x) (Hb x)]
    · intro h
      have h1 : Hd x = 0 := Real.sqrt_eq_zero'.2 (by nlinarith)
      simp [H, h1, hHb0 x (by linarith)]
  obtain ⟨K, hfix, hle, heq, hquad⟩ := exists_profileDisc (A := l + r) (B := ε) (T := 2 * ε)
    (X := l + 3 * ε) (H := H) (hHdc.max hHbc)
    (fun x => ⟨le_max_of_le_left (Real.sqrt_nonneg _),
      max_lt ((hHd x).trans_lt hr0.2) ((hHb x).2.trans_lt (by linarith))⟩)
    hH0 (by linarith) (by linarith) hε (by linarith) (by linarith)
  -- the discs
  have hside : ∀ z : ℂ, ∀ σ : ℝ, |σ| = 1 → ‖z - (σ * l : ℝ)‖ ≤ r →
      (|z.re| - l) ^ 2 + z.im ^ 2 = ‖z - (σ * l : ℝ)‖ ^ 2 ∧ |z.re| ≤ l + r := by
    intro z σ hσ hz
    have h1 := abs_le.1 ((abs_re_le_norm _).trans hz)
    simp only [sub_re, ofReal_re] at h1
    rw [Complex.sq_norm, normSq_apply]
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
    rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
    · rw [abs_of_pos (by linarith : 0 < z.re)]
      exact ⟨by ring, by linarith⟩
    · rw [abs_of_neg (by linarith : z.re < 0)]
      exact ⟨by ring, by linarith⟩
  have hdle : ∀ z : ℂ, ∀ σ : ℝ, |σ| = 1 → ‖z - (σ * l : ℝ)‖ ≤ r →
      |z.re| ≤ l + r ∧ |z.im| ≤ H z.re := by
    intro z σ hσ hz
    obtain ⟨h1, h2⟩ := hside z σ hσ hz
    refine ⟨h2, le_max_of_le_left ?_⟩
    rw [← Real.sqrt_sq_eq_abs z.im]
    exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (z - (σ * l : ℝ))])
  refine ⟨K, fun z h => hfix z h, fun z σ hσ hz => ?_, fun z σ hσ hz => ?_,
    fun z σ hσ hz hzc => ?_, fun s hs t ht => ?_, fun s hs t ht => ?_, hquad⟩
  · obtain ⟨h1, h2⟩ := hside z σ hσ hz.le
    refine lt_of_le_of_ne ((hle z).2 (hdle z σ hσ hz.le)) fun he => ?_
    have h3 : Hd z.re ≤ |z.im| := ((heq z).1 he).2 ▸ le_max_left _ _
    have h4 : r ^ 2 - (|z.re| - l) ^ 2 ≤ z.im ^ 2 := by
      rw [← sq_abs z.im]
      rcases le_or_gt (r ^ 2 - (|z.re| - l) ^ 2) 0 with h | h
      · exact h.trans (sq_nonneg _)
      · calc _ = Hd z.re ^ 2 := (Real.sq_sqrt h.le).symm
          _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
    nlinarith [norm_nonneg (z - (σ * l : ℝ))]
  · exact (hle z).2 (hdle z σ hσ hz)
  · obtain ⟨h1, h2⟩ := hside z σ hσ hz.le
    rw [hz] at h1
    refine (heq z).2 ⟨h2, ?_⟩
    have hd' : Hd z.re = |z.im| := by
      simp only [Hd]
      rw [← Real.sqrt_sq_eq_abs z.im]; congr 1; linarith
    refine ((max_eq_left (hd'.symm ▸ ?_)).trans hd').symm
    rcases le_or_gt (l - |z.re|) 0 with hv0 | hv0
    · rw [hHb0 _ (by linarith)]; exact abs_nonneg _
    · exact bandTop_le_circle (by linarith) hsn0 hsc hv0.le hzc
        (hHbend _ hv0 (by linarith)) (by linear_combination h1)
  · have hcd := cos_le_cos_turn (show d ≤ 1 / 2 by linarith) ht
    have hq : t ∈ Icc (-(1 / 64) : ℝ) (1 / 64) := abs_le.1 (ht.trans (by linarith))
    rw [← hc] at hcd
    set w := sheetBand ε l (s, t) with hw
    have hbox : (s, t) ∈ bandBox := ⟨hs, hq⟩
    have hca : Real.cos (2 * Real.pi * t) ≤ 1 := Real.cos_le_one _
    have hcp : 0 < Real.cos (2 * Real.pi * t) := by linarith
    have hanti := strictAntiOn_re_sheetBand hε hl (abs_le.2 hq)
    obtain ⟨hb0, hb1, -⟩ := re_sheetBand_values ε l t
    have hxl : |w.re| ≤ l - ε * Real.cos (2 * Real.pi * t) := abs_le.2
      ⟨by linarith [hanti.antitoneOn hs (right_mem_Icc.2 zero_le_one) hs.2],
        by linarith [hanti.antitoneOn (left_mem_Icc.2 zero_le_one) hs hs.1]⟩
    refine (hle w).2 ⟨by linarith [mul_pos hε hcp], ?_⟩
    rcases le_or_gt (l - |w.re|) (r * Real.cos (2 * Real.pi * t)) with hend | hend
    · refine le_max_of_le_left ?_
      have e := exists_band_end hε hl hbox (by nlinarith)
      rw [← hw] at e
      have hwr : bandReach ε s ≤ r := le_of_mul_le_mul_right (e.trans_le hend) hcp
      refine Real.le_sqrt_of_sq_le ?_
      rw [hw, im_sheetBand, ← hw, neg_mul, abs_neg, sq_abs, mul_pow,
        show (|w.re| - l) ^ 2 = (bandReach ε s * Real.cos (2 * Real.pi * t)) ^ 2 by rw [e]; ring,
        mul_pow]
      linear_combination pow_le_pow_left₀ (hε.le.trans (bandReach_mem hε hs).1) hwr 2 +
        bandReach ε s ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    · refine le_max_of_le_right (hHbin s hs t ht ?_)
      rw [← hw]
      linarith [mul_le_mul hr0.1.le hcd (by linarith) (by linarith)]
  · have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    set w := sheetBand ε l (s, t) with hw
    have hcost : Real.cos (2 * Real.pi * t) = c := by
      rw [hc, ← ht, ← Real.cos_abs (2 * Real.pi * t), abs_mul, abs_of_pos Real.two_pi_pos]
    have hanti := strictAntiOn_re_sheetBand (t := t) hε hl (by rw [ht]; linarith)
    have ha8 : (sheetBand ε l (a / 8, t)).re = l - r * c ∧
        (sheetBand ε l (1 - a / 8, t)).re = -l + r * c := by
      constructor <;> rw [re_sheetBand] <;> dsimp only
      · rw [blend_eq_zero (by linarith), rightRadius, hcost, hr]; ring
      · rw [blend_eq_one (by linarith), leftRadius, hcost, hr]; ring
    have hxl : |w.re| ≤ l - r * c := abs_le.2
      ⟨by linarith [hanti.antitoneOn hs01 (b := 1 - a / 8) ⟨by linarith, by linarith⟩ hs.2],
        by linarith [hanti.antitoneOn (a := a / 8) ⟨by linarith, by linarith⟩ hs01 hs.1]⟩
    refine (heq w).2 ⟨by linarith, ?_⟩
    have hb : Hb w.re = |w.im| := hHbedge s hs01 t ht
    refine ((max_eq_right (hb.symm ▸ ?_)).trans hb).symm
    refine Real.sqrt_le_iff.2 ⟨abs_nonneg _, ?_⟩
    rcases lt_or_ge (l - |w.re|) (10 * ε * c) with h | h
    · have e := exists_band_end hε hl (q := (s, t))
        ⟨hs01, abs_le.1 (by rw [ht]; linarith)⟩ (by rw [hcost]; exact h)
      rw [← hw, hcost] at e
      dsimp only at e
      have hrw : r ≤ bandReach ε s := le_of_mul_le_mul_right
        (show r * c ≤ bandReach ε s * c by rw [e]; linarith) (by linarith : (0 : ℝ) < c)
      rw [sq_abs, hw, im_sheetBand, ← hw, neg_mul, neg_sq, mul_pow,
        show (|w.re| - l) ^ 2 = (bandReach ε s * c) ^ 2 by rw [e]; ring, mul_pow, ← hcost]
      linear_combination pow_le_pow_left₀ (hε.le.trans hr0.1.le) hrw 2 -
        bandReach ε s ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    · refine (sub_nonpos.2 ?_).trans (sq_nonneg _)
      rw [sq_le_sq, abs_of_pos (hε.trans hr0.1)]
      exact le_trans (by linarith) (neg_le_abs _)

end DiscEmbedding.StageEmbedding

/-
Discs sweeping the preimage of a set into a neighbourhood of it.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiscMotions
import Mathlib.Topology.Path

/-!
# Squeezing a disc into a neighbourhood

Let a map of the closed disc meet a set `A` only at finitely many points of the real axis, which
go to an open set `W`, and let paths off `A` with ends in `W` be homotopic off `A` into `W`.
Then the map is homotopic relative to the circle to one that sends a smaller concentric disc
into `W` and meets `A` only inside it: the axis is swept into `W` in a band that pinches at the
points of `A`, and the smaller disc is squeezed onto the axis.

## Main definitions

* `FloerAnalysis.DivisorAvoid.CanPush`: paths off `A` can be pushed into `W`.

## Main results

* `FloerAnalysis.DivisorAvoid.exists_sweep`: the homotopy of the axis.
* `FloerAnalysis.DivisorAvoid.exists_squeeze`: the disc in the neighbourhood.
-/

noncomputable section

namespace FloerAnalysis.DivisorAvoid

open Set Metric Filter
open scoped unitInterval Topology

variable {X : Type*} [TopologicalSpace X] {A W : Set X}

/-- Paths off `A` with ends in `W` are homotopic into `W`, off `A` and relative to the ends. -/
def CanPush (A W : Set X) : Prop :=
  ∀ (x y : X) (γ : Path x y), x ∈ W → y ∈ W → (∀ t, γ t ∉ A) →
    ∃ G : C(I × I, X), (∀ t, G (0, t) = γ t) ∧ (∀ r, G (r, 0) = x ∧ G (r, 1) = y) ∧
      (∀ q, G q ∉ A) ∧ ∀ t, G (1, t) ∈ W

/-- Between two points of `W`, with no point of `A` strictly between, the line is swept into
`W`, fixing everything outside. -/
theorem exists_sweep_gap (hWo : IsOpen W) (hpush : CanPush A W) (ℓ : C(ℝ, X)) {b a : ℝ}
    (hba : b < a) (hb : ℓ b ∈ W) (ha : ℓ a ∈ W) (hfree : ∀ x ∈ Ioo b a, ℓ x ∉ A) :
    ∃ K : C(ℝ × ℝ, X), (∀ x, K (x, 0) = ℓ x) ∧
      (∀ x t, x ≤ b ∨ a ≤ x → K (x, t) = ℓ x) ∧ (∀ x ∈ Ioo b a, ∀ t, K (x, t) ∉ A) ∧
      ∀ x ∈ Icc b a, K (x, 1) ∈ W := by
  obtain ⟨η, hη, hηW⟩ := Metric.isOpen_iff.1 (hWo.preimage ℓ.continuous) b hb
  obtain ⟨η', hη', hηW'⟩ := Metric.isOpen_iff.1 (hWo.preimage ℓ.continuous) a ha
  set δ := min (min η η') (a - b) / 3 with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]; exact div_pos (lt_min (lt_min hη hη') (sub_pos.2 hba)) (by norm_num)
  have hδb : 3 * δ ≤ η ∧ 3 * δ ≤ η' ∧ 3 * δ ≤ a - b := by
    rw [hδ, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  obtain ⟨h1, h2, h3⟩ := hδb
  have hnb : ∀ x ∈ Icc b (b + δ), ℓ x ∈ W := fun x hx => hηW (by
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hx.1)]; linarith [hx.2])
  have hna : ∀ x ∈ Icc (a - δ) a, ℓ x ∈ W := fun x hx => hηW' (by
    rw [mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hx.2)]; linarith [hx.1])
  set L := a - δ - (b + δ) with hL
  have hL0 : 0 < L := by rw [hL]; linarith
  let γ : Path (ℓ (b + δ)) (ℓ (a - δ)) :=
    { toFun := fun t => ℓ (b + δ + L * t)
      continuous_toFun := ℓ.continuous.comp (by fun_prop)
      source' := by simp
      target' := by simp [hL] }
  obtain ⟨G, hG0, hGe, hGA, hGW⟩ := hpush _ _ γ (hnb _ ⟨by linarith, le_rfl⟩)
    (hna _ ⟨le_rfl, by linarith⟩) fun t => hfree _
      ⟨by nlinarith [t.2.1], by nlinarith [t.2.2, hL]⟩
  set k : ℝ × ℝ → X := fun q => if q.1 ≤ b + δ then ℓ q.1 else if a - δ ≤ q.1 then ℓ q.1 else
    G (projIcc 0 1 zero_le_one q.2, projIcc 0 1 zero_le_one ((q.1 - (b + δ)) / L)) with hk
  have hkc : Continuous k := by
    refine (ℓ.continuous.comp continuous_fst).if_le ((ℓ.continuous.comp continuous_fst).if_le
      (G.continuous.comp (by fun_prop)) continuous_const continuous_fst fun q hq => ?_)
      continuous_fst continuous_const fun q hq => ?_
    · show ℓ q.1 = G (_, projIcc 0 1 zero_le_one ((q.1 - (b + δ)) / L))
      rw [← hq, ← hL, div_self hL0.ne', projIcc_right]
      exact (hGe _).2.symm
    · show ℓ q.1 = if a - δ ≤ q.1 then ℓ q.1 else _
      split_ifs
      · rfl
      · show ℓ q.1 = G (_, projIcc 0 1 zero_le_one ((q.1 - (b + δ)) / L))
        rw [hq, sub_self, zero_div, projIcc_left]
        exact (hGe _).1.symm
  refine ⟨⟨k, hkc⟩, fun x => ?_, fun x t hx => ?_, fun x hx t => ?_, fun x hx => ?_⟩
  · show k (x, 0) = ℓ x
    simp only [hk]
    split_ifs with c1 c2
    · rfl
    · rfl
    · rw [projIcc_left]
      refine (hG0 _).trans (congrArg ℓ ?_)
      rw [projIcc_of_mem zero_le_one ⟨div_nonneg (by linarith) hL0.le,
        (div_le_one hL0).2 (by linarith)⟩]
      show b + δ + L * ((x - (b + δ)) / L) = x
      rw [mul_div_cancel₀ _ hL0.ne']
      ring
  · show k (x, t) = ℓ x
    simp only [hk]
    rcases hx with hx | hx
    · rw [if_pos (by linarith)]
    · split_ifs
      · rfl
      · rfl
      · linarith
  · show k (x, t) ∉ A
    simp only [hk]
    split_ifs
    exacts [hfree x hx, hfree x hx, hGA _]
  · show k (x, 1) ∈ W
    simp only [hk]
    split_ifs with c1 c2
    · exact hnb x ⟨hx.1, c1⟩
    · exact hna x ⟨c2, hx.2⟩
    · rw [projIcc_right]
      exact hGW _

/-- The line is swept into `W`, fixing the finitely many points that lie on `A`. -/
theorem exists_sweep (hWo : IsOpen W) (hpush : CanPush A W) (ℓ : C(ℝ, X)) {T : Finset ℝ}
    (hT : ∀ x, ℓ x ∈ A ↔ x ∈ T) (hTW : ∀ x ∈ T, ℓ x ∈ W) (hne : T.Nonempty) :
    ∃ H : C(ℝ × ℝ, X), (∀ x, H (x, 0) = ℓ x) ∧ (∀ x ∈ T, ∀ t, H (x, t) = ℓ x) ∧
      (∀ x t, H (x, t) ∈ A → x ∈ T) ∧ ∀ x, H (x, 1) ∈ W := by
  classical
  have hleft : ∀ n : ℕ, ∀ b ∈ T, (T.filter (· < b)).card = n → ∃ H : C(ℝ × ℝ, X),
      (∀ x, H (x, 0) = ℓ x) ∧ (∀ x t, b ≤ x → H (x, t) = ℓ x) ∧
      (∀ x ∈ T, ∀ t, H (x, t) = ℓ x) ∧ (∀ x t, H (x, t) ∈ A → x ∈ T) ∧
      ∀ x ≤ b, H (x, 1) ∈ W := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro b hb hn
    rcases (T.filter (· < b)).eq_empty_or_nonempty with he | he
    · have hmin : ∀ x ∈ T, b ≤ x := fun x hx => not_lt.1 fun h =>
        Finset.eq_empty_iff_forall_notMem.1 he x (Finset.mem_filter.2 ⟨hx, h⟩)
      obtain ⟨η, hη, hηW⟩ := Metric.isOpen_iff.1 (hWo.preimage ℓ.continuous) b (hTW b hb)
      set m := b - η / 2 with hm
      refine ⟨⟨fun q => ℓ (q.1 + projIcc (0 : ℝ) 1 zero_le_one q.2 * max 0 (m - q.1)),
        ℓ.continuous.comp (by fun_prop)⟩, fun x => ?_, fun x t hx => ?_, fun x hx t => ?_,
        fun x t hA => ?_, fun x hx => ?_⟩
      · simp [projIcc_left]
      · show ℓ _ = ℓ x
        rw [max_eq_left (by linarith), mul_zero, add_zero]
      · show ℓ _ = ℓ x
        rw [max_eq_left (by linarith [hmin x hx]), mul_zero, add_zero]
      · have hy := (hT _).1 hA
        have hbx := hmin _ hy
        rcases le_total (m - x) 0 with h | h
        · rwa [max_eq_left h, mul_zero, add_zero] at hy
        · rw [max_eq_right h] at hbx
          have := mul_le_mul_of_nonneg_right (projIcc (0 : ℝ) 1 zero_le_one t).2.2 h
          simp only at hbx
          linarith
      · show ℓ _ ∈ W
        refine hηW ?_
        simp only [projIcc_right, one_mul]
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> rcases le_total (m - x) 0 with h | h <;>
          simp only [max_eq_left h, max_eq_right h] <;> linarith
    · obtain ⟨b', hb', hmax⟩ := (T.filter (· < b)).exists_max_image id he
      obtain ⟨hb'T, hb'b⟩ := Finset.mem_filter.1 hb'
      obtain ⟨H', h0, hright, hfix, hA, hW'⟩ := ih _ (by
        rw [← hn]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun x hx => ?_) |>.2
          ⟨b', hb', fun h => lt_irrefl _ (Finset.mem_filter.1 h).2⟩)
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨hx1, hx2.trans hb'b⟩) b' hb'T rfl
      have hfree : ∀ x ∈ Ioo b' b, ℓ x ∉ A := fun x hx h =>
        (hmax x (Finset.mem_filter.2 ⟨(hT x).1 h, hx.2⟩)).not_gt hx.1
      obtain ⟨K, hK0, hKout, hKA, hKW⟩ :=
        exists_sweep_gap hWo hpush ℓ hb'b (hTW b' hb'T) (hTW b hb) hfree
      refine ⟨⟨fun q => if q.1 ≤ b' then H' q else K q, H'.continuous.if_le K.continuous
        continuous_fst continuous_const fun q hq => ?_⟩, fun x => ?_, fun x t hx => ?_,
        fun x hx t => ?_, fun x t hA' => ?_, fun x hx => ?_⟩
      · rw [show q = (q.1, q.2) from rfl, hright _ _ hq.ge, hKout _ _ (Or.inl hq.le)]
      · show (if x ≤ b' then H' (x, 0) else K (x, 0)) = ℓ x
        split_ifs
        exacts [h0 x, hK0 x]
      · show (if x ≤ b' then H' (x, t) else K (x, t)) = ℓ x
        rw [if_neg (by linarith)]
        exact hKout x t (Or.inr hx)
      · show (if x ≤ b' then H' (x, t) else K (x, t)) = ℓ x
        split_ifs with h
        · exact hfix x hx t
        · exact hKout x t (Or.inr (not_lt.1 fun hlt =>
            hfree x ⟨not_le.1 h, hlt⟩ ((hT x).2 hx)))
      · change (if x ≤ b' then H' (x, t) else K (x, t)) ∈ A at hA'
        split_ifs at hA' with h
        · exact hA x t hA'
        · by_cases hxb : x < b
          · exact absurd hA' (hKA x ⟨not_le.1 h, hxb⟩ t)
          · rw [hKout x t (Or.inr (not_lt.1 hxb))] at hA'
            exact (hT x).1 hA'
      · show (if x ≤ b' then H' (x, 1) else K (x, 1)) ∈ W
        split_ifs with h
        exacts [hW' x h, hKW x ⟨(not_le.1 h).le, hx⟩]
  obtain ⟨b, hb, hmax⟩ := T.exists_max_image id hne
  obtain ⟨H', h0, hright, hfix, hA, hW'⟩ := hleft _ b hb rfl
  obtain ⟨η, hη, hηW⟩ := Metric.isOpen_iff.1 (hWo.preimage ℓ.continuous) b (hTW b hb)
  set m := b + η / 2 with hm
  refine ⟨⟨fun q => if q.1 ≤ b then H' q else
      ℓ (q.1 - projIcc (0 : ℝ) 1 zero_le_one q.2 * max 0 (q.1 - m)),
    H'.continuous.if_le (ℓ.continuous.comp (by fun_prop)) continuous_fst continuous_const
      fun q hq => ?_⟩, fun x => ?_, fun x hx t => ?_, fun x t hA' => ?_, fun x => ?_⟩
  · rw [show q = (q.1, q.2) from rfl, hright _ _ hq.ge]
    show ℓ q.1 = ℓ _
    rw [max_eq_left (by linarith), mul_zero, sub_zero]
  · show (if x ≤ b then H' (x, 0) else _) = ℓ x
    split_ifs
    · exact h0 x
    · simp [projIcc_left]
  · show (if x ≤ b then H' (x, t) else _) = ℓ x
    rw [if_pos (show x ≤ b from hmax x hx)]
    exact hfix x hx t
  · change (if x ≤ b then H' (x, t) else _) ∈ A at hA'
    split_ifs at hA' with h
    · exact hA x t hA'
    · have hy := (hT _).1 hA'
      have hyb : _ ≤ b := hmax _ hy
      rcases le_total (x - m) 0 with h' | h'
      · rwa [max_eq_left h', mul_zero, sub_zero] at hy
      · simp only [id_eq, max_eq_right h'] at hyb
        have := mul_le_mul_of_nonneg_right (projIcc (0 : ℝ) 1 zero_le_one t).2.2 h'
        linarith
  · show (if x ≤ b then H' (x, 1) else _) ∈ W
    split_ifs with h
    · exact hW' x h
    · refine hηW ?_
      simp only [projIcc_right, one_mul]
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> rcases le_total (x - m) 0 with h' | h' <;>
        simp only [max_eq_left h', max_eq_right h'] <;> linarith

/-- **The disc squeezed into the neighbourhood.** -/
theorem exists_squeeze (hWo : IsOpen W) (hpush : CanPush A W)
    (u : C(closedBall (0 : ℂ) 1, X)) {T : Finset ℝ} (hT1 : ∀ x ∈ T, |x| < 1)
    (hAT : ∀ z : closedBall (0 : ℂ) 1, u z ∈ A →
      (z : ℂ).im = 0 ∧ (z : ℂ).re ∈ T ∧ u z ∈ W) (hA : ∃ z, u z ∈ A) :
    ∃ (v : C(closedBall (0 : ℂ) 1, X)) (R : ℝ),
      u.HomotopicRel v {z | ‖(z : ℂ)‖ = 1} ∧ 0 < R ∧ R < 1 ∧
      ∀ z : closedBall (0 : ℂ) 1,
        (v z ∈ A → ‖(z : ℂ)‖ < R) ∧ (‖(z : ℂ)‖ ≤ R → v z ∈ W) := by
  classical
  have hmem : ∀ x : ℝ, ((projIcc (-1 : ℝ) 1 (by norm_num) x : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 1 :=
    fun x => by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.2 (projIcc (-1 : ℝ) 1 _ x).2
  set ℓ : C(ℝ, X) := ⟨fun x => u ⟨_, hmem x⟩, u.continuous.comp (by fun_prop)⟩ with hs
  have hseq : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ).im = 0 → ℓ (z : ℂ).re = u z := fun z hz => by
    refine congrArg u (Subtype.ext ?_)
    have hre := Complex.abs_re_le_norm (z : ℂ)
    have hz1 := mem_closedBall_zero_iff.1 z.2
    show ((projIcc (-1 : ℝ) 1 _ (z : ℂ).re : ℝ) : ℂ) = z
    rw [projIcc_of_mem _ ⟨by linarith [(abs_le.1 (hre.trans hz1)).1],
      (abs_le.1 (hre.trans hz1)).2⟩]
    exact Complex.ext (by simp) (by simp [hz])
  set T' := T.filter fun x => ℓ x ∈ A with hT'
  have hT'A : ∀ x, ℓ x ∈ A ↔ x ∈ T' := fun x => by
    refine ⟨fun h => ?_, fun h => (Finset.mem_filter.1 h).2⟩
    obtain ⟨-, hre, -⟩ := hAT _ h
    rw [Complex.ofReal_re] at hre
    have hx : (projIcc (-1 : ℝ) 1 (by norm_num) x : ℝ) = x := by
      have h1 := hT1 _ hre
      rw [coe_projIcc] at h1 ⊢
      obtain ⟨l1, l2⟩ := abs_lt.1 h1
      rcases le_total x 1 with hx1 | hx1
      · rw [min_eq_right hx1] at l1 ⊢
        rcases le_total (-1) x with hx2 | hx2
        · rw [max_eq_right hx2]
        · rw [max_eq_left hx2] at l1; linarith
      · rw [min_eq_left hx1, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)] at l2; linarith
    exact Finset.mem_filter.2 ⟨hx ▸ hre, h⟩
  have hzeros : ∀ z, u z ∈ A → (z : ℂ).im = 0 ∧ (z : ℂ).re ∈ T' := fun z hz => by
    obtain ⟨him, -, -⟩ := hAT z hz
    exact ⟨him, (hT'A _).1 (by rwa [hseq z him])⟩
  have hne : T'.Nonempty := hA.elim fun z hz => ⟨_, (hzeros z hz).2⟩
  obtain ⟨H, hH0, hHfix, hHA, hH1⟩ := exists_sweep hWo hpush ℓ hT'A
    (fun x hx => (hAT _ ((hT'A x).2 hx)).2.2) hne
  -- the small disc
  obtain ⟨x₀, hx₀, hmax⟩ := T'.exists_max_image (fun x => |x|) hne
  set R := (1 + |x₀|) / 2 with hR
  have hx₀1 := hT1 x₀ (Finset.mem_filter.1 hx₀).1
  have hR0 : 0 < R := by positivity
  have hR1 : R < 1 := by rw [hR]; linarith
  have hTR : ∀ x ∈ T', |x| < R := fun x hx => by rw [hR]; linarith [hmax x hx]
  -- the band, pinched at the points of `A`
  set w : ℝ → ℝ := fun x => min (1 / 2) (∏ t ∈ T', |x - t|) with hw
  have hw0 : ∀ x, 0 ≤ w x := fun x =>
    le_min (by norm_num) (Finset.prod_nonneg fun t _ => abs_nonneg _)
  have hw1 : ∀ x, w x < 1 := fun x => (min_le_left _ _).trans_lt (by norm_num)
  have hwT : ∀ x ∈ T', w x = 0 := fun x hx => by
    show min (1 / 2) (∏ t ∈ T', |x - t|) = 0
    rw [Finset.prod_eq_zero hx (by rw [sub_self, abs_zero])]
    norm_num
  have hwpos : ∀ x ∉ T', 0 < w x := fun x hx => lt_min (by norm_num)
    (Finset.prod_pos fun t ht => abs_pos.2 (sub_ne_zero.2 fun h => hx (h ▸ ht)))
  set c : ℝ → ℝ := fun x => √(1 - x ^ 2) with hc
  -- a height at which every point of the inner axis is swept
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℝ, 0 < N ∧ ∀ x, |x| ≤ R → ∀ t, H (x, t) ∉ W → t ∈ Icc (0 : ℝ) 1 →
      1 ≤ N * (w x * c x) := by
    set C := Prod.fst '' ((Icc (-R) R ×ˢ Icc (0 : ℝ) 1) ∩ H ⁻¹' Wᶜ) with hC
    have hCc : IsCompact C := (((isCompact_Icc.prod isCompact_Icc).inter_right
      (hWo.isClosed_compl.preimage H.continuous))).image continuous_fst
    have hpos : ∀ x ∈ C, 0 < w x * c x := by
      rintro _ ⟨⟨x, t⟩, ⟨⟨hx, -⟩, hW'⟩, rfl⟩
      refine mul_pos (hwpos x fun hxT => hW' ?_)
        (Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2, hR1]))
      show H (x, t) ∈ W
      rw [hHfix x hxT]
      exact (hAT _ ((hT'A x).2 hxT)).2.2
    obtain ⟨e, he, hle⟩ := hCc.exists_forall_le'
      (f := fun x => w x * c x) (by simp only [hw, hc]; fun_prop) hpos
    refine ⟨1 / e, by positivity, fun x hx t hW' ht => ?_⟩
    rw [one_div_mul_eq_div, one_le_div he]
    exact hle x ⟨(x, t), ⟨⟨abs_le.1 hx, ht⟩, hW'⟩, rfl⟩
  set τ : closedBall (0 : ℂ) 1 → ℝ := fun z =>
    max 0 (min 1 (N * (w (z : ℂ).re * c (z : ℂ).re - |(z : ℂ).im|))) with hτ
  have hτc : Continuous τ := by simp only [hτ, hw, hc]; fun_prop
  obtain ⟨φ, hφfix, hφ⟩ := exists_vertical
    (h := fun z : closedBall (0 : ℂ) 1 => flatten (w (z : ℂ).re) (c (z : ℂ).re) (z : ℂ).im)
    (continuous_flatten (by simp only [hw]; fun_prop) (by simp only [hc]; fun_prop) (by fun_prop)
      fun z => hw1 _)
    (fun z => (abs_flatten_le (hw0 _) (hw1 _) (abs_im_le_chord z)).trans (abs_im_le_chord z))
    fun z hz => flatten_of_abs_eq (hw0 _) (hw1 _) (abs_im_eq_chord hz)
  have hband : ∀ z : closedBall (0 : ℂ) 1, |(z : ℂ).im| ≤ w (z : ℂ).re * c (z : ℂ).re →
      u (φ z) = ℓ (z : ℂ).re := fun z hz => by
    rw [← hseq (φ z) (by rw [(hφ z).2]; exact flatten_of_abs_le hz), (hφ z).1]
  set f : I × closedBall (0 : ℂ) 1 → X := fun q =>
    if |(q.2 : ℂ).im| ≤ w (q.2 : ℂ).re * c (q.2 : ℂ).re then
      H ((q.2 : ℂ).re, (q.1 : ℝ) * τ q.2) else u (φ q.2) with hf
  have hfc : Continuous f := by
    refine (H.continuous.comp (by fun_prop)).if_le
      (u.continuous.comp (φ.continuous.comp continuous_snd)) (by fun_prop)
      (by simp only [hw, hc]; fun_prop) fun q hq => ?_
    show H (_, _) = u (φ q.2)
    rw [hband q.2 hq.le, show τ q.2 = 0 by simp [hτ, hq], mul_zero, hH0]
  set u₃ : C(closedBall (0 : ℂ) 1, X) :=
    ⟨fun z => f (1, z), hfc.comp (by fun_prop)⟩ with hu₃
  have hHom : (u.comp φ).HomotopicRel u₃ {z | ‖(z : ℂ)‖ = 1} :=
    ⟨{ toFun := f
       continuous_toFun := hfc
       map_zero_left := fun z => by
        simp only [hf, Icc.coe_zero, zero_mul, ContinuousMap.comp_apply]
        split_ifs with h
        · rw [hH0, hband z h]
        · rfl
       map_one_left := fun z => rfl
       prop' := fun r z hz => by
        show f (r, z) = u (φ z)
        simp only [hf]
        split_ifs with h
        · have hcy : w (z : ℂ).re * c (z : ℂ).re ≤ |(z : ℂ).im| := by
            rw [abs_im_eq_chord hz]
            exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (hw1 _).le
          rw [hband z h, show τ z = 0 by
            simp only [hτ]
            exact max_eq_left ((min_le_right _ _).trans
              (mul_nonpos_of_nonneg_of_nonpos hN0.le (sub_nonpos.2 hcy))), mul_zero, hH0]
        · rfl }⟩
  have hu₃A : ∀ z, u₃ z ∈ A → (z : ℂ).im = 0 ∧ (z : ℂ).re ∈ T' := fun z hz => by
    change f (1, z) ∈ A at hz
    simp only [hf, Icc.coe_one, one_mul] at hz
    split_ifs at hz with h
    · have hx := hHA _ _ hz
      rw [hwT _ hx, zero_mul, abs_nonpos_iff] at h
      exact ⟨h, hx⟩
    · obtain ⟨him, hre⟩ := hzeros _ hz
      rw [(hφ z).1] at hre
      rw [(hφ z).2] at him
      refine absurd (abs_le_of_flatten_eq_zero (hw1 _) (mul_nonneg (hw0 _) (Real.sqrt_nonneg _))
        him) h
  have hu₃W : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ).im = 0 → |(z : ℂ).re| ≤ R → u₃ z ∈ W := by
    intro z him hre
    show f (1, z) ∈ W
    simp only [hf, Icc.coe_one, one_mul]
    rw [if_pos (by rw [him, abs_zero]; exact mul_nonneg (hw0 _) (Real.sqrt_nonneg _))]
    by_contra hW'
    have h1 := hN _ hre _ hW' ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    apply hW'
    rw [show τ z = 1 by simp [hτ, him, min_eq_left h1]]
    exact hH1 _
  -- the squeeze onto the axis
  obtain ⟨e, he0, he⟩ : ∃ e : ℝ, 0 < e ∧ ∀ z : closedBall (0 : ℂ) 1, |(z : ℂ).re| ≤ R →
      |(z : ℂ).im| < e → u₃ z ∈ W := by
    have hK : IsCompact {z : closedBall (0 : ℂ) 1 | |(z : ℂ).re| ≤ R ∧ u₃ z ∉ W} :=
      ((isClosed_le (f := fun z : closedBall (0 : ℂ) 1 => |(z : ℂ).re|) (by fun_prop)
        continuous_const).inter
        (hWo.isClosed_compl.preimage u₃.continuous)).isCompact
    obtain ⟨e, he, hle⟩ := hK.exists_forall_le'
      (f := fun z : closedBall (0 : ℂ) 1 => |(z : ℂ).im|) (a := 0) (by fun_prop)
      fun z hz => abs_pos.2 fun h => hz.2 (hu₃W z h hz.1)
    exact ⟨e, he, fun z h1 h2 => by_contra fun h => (hle z ⟨h1, h⟩).not_gt h2⟩
  set ε := min (e / 2) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨ψ, hψfix, hψ⟩ := exists_vertical
    (h := fun z : closedBall (0 : ℂ) 1 =>
      ε * (z : ℂ).im + (1 - ε) * flatten R (c (z : ℂ).re) (z : ℂ).im)
    (continuous_const.mul (by fun_prop) |>.add (continuous_const.mul
      (continuous_flatten continuous_const (by simp only [hc]; fun_prop) (by fun_prop)
        fun _ => hR1)))
    (fun z => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hε0, abs_of_nonneg (sub_nonneg.2 hε1)]
      nlinarith [abs_flatten_le hR0.le hR1 (abs_im_le_chord z), abs_im_le_chord z])
    fun z hz => by
      rw [flatten_of_abs_eq hR0.le hR1 (abs_im_eq_chord hz)]
      ring
  refine ⟨u₃.comp ψ, R, ((homotopicRel_comp u φ hφfix).trans hHom).trans
    (homotopicRel_comp u₃ ψ hψfix), hR0, hR1, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · obtain ⟨him, hre⟩ := hu₃A _ hz
    rw [(hψ z).1] at hre
    rw [(hψ z).2] at him
    have hnn := mul_flatten_nonneg (y := (z : ℂ).im) hR1
      (mul_nonneg hR0.le (Real.sqrt_nonneg (1 - (z : ℂ).re ^ 2)))
    have h0 : (z : ℂ).im = 0 := by
      by_contra h
      have h2 : 0 < ε * ((z : ℂ).im * (z : ℂ).im) := mul_pos hε0 (mul_self_pos.2 h)
      nlinarith [mul_nonneg (sub_nonneg.2 hε1) hnn, congrArg (fun t => (z : ℂ).im * t) him]
    rw [show (z : ℂ) = ((z : ℂ).re : ℂ) from Complex.ext (by simp) (by simp [h0]),
      Complex.norm_real, Real.norm_eq_abs]
    exact hTR _ hre
  · refine he _ (by rw [(hψ z).1]; exact (Complex.abs_re_le_norm _).trans hz) ?_
    rw [(hψ z).2, flatten_of_abs_le (abs_im_le_mul_chord hR1.le hz), mul_zero, add_zero, abs_mul,
      abs_of_pos hε0]
    calc ε * |(z : ℂ).im| ≤ ε * 1 := mul_le_mul_of_nonneg_left
          ((Complex.abs_im_le_norm _).trans (hz.trans hR1.le)) hε0.le
      _ < e := by rw [mul_one]; exact (min_le_left _ _).trans_lt (by linarith)

end FloerAnalysis.DivisorAvoid

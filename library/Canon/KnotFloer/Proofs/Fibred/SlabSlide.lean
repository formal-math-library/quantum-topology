/-
The bottom of a slab slides into the germ of the rounded cuts.
-/
import Canon.KnotFloer.Proofs.Fibred.SlabBottom
import Canon.Lemmas.FloerApplications.FibredDetection.Slide

/-!
# The slide of the bottom of a slab

Every compact part of the bottom of a slab slides inside it into the germ of the rounded cuts:
first down the band of the sutures until the suture function is negative off the collar, then down
the height next to `R₋` until it is as small as wished, then down to the sheet.  So when the germ
of the cuts is an equivalence into the piece less the sheet, so is the bottom of the slab.

## Main results

* `FarFloer.FibredDetection.exists_slide_into_cutGerm`
* `FarFloer.FibredDetection.isGroupoidEquiv_slabBottom`
-/

noncomputable section

open Set Filter Topology Function Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

/-- One slide after another. -/
theorem exists_slide_trans {X : Type*} [TopologicalSpace X] [T2Space X] {K W : Set X}
    (hK : IsCompact K) {F G : ℝ × X → X} (hF : ContinuousOn F (Icc 0 1 ×ˢ K))
    (hF0 : ∀ x ∈ K, F (0, x) = x) (hFW : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, F (u, x) ∈ W)
    (hG : ContinuousOn G (Icc 0 1 ×ˢ ((fun x => F (1, x)) '' K)))
    (hG0 : ∀ x ∈ K, G (0, F (1, x)) = F (1, x))
    (hGW : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, G (u, F (1, x)) ∈ W) :
    ∃ H : ℝ × X → X, ContinuousOn H (Icc 0 1 ×ˢ K) ∧ (∀ x ∈ K, H (0, x) = x) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, H (u, x) ∈ W) ∧ ∀ x ∈ K, H (1, x) = G (1, F (1, x)) := by
  classical
  let H : ℝ × X → X := fun p =>
    if p.1 ≤ 1 / 2 then F (2 * p.1, p.2) else G (2 * p.1 - 1, F (1, p.2))
  have hA : EqOn H (fun p => F (2 * p.1, p.2)) (Icc 0 (1 / 2) ×ˢ K) := fun p hp => if_pos hp.1.2
  have hB : EqOn H (fun p => G (2 * p.1 - 1, F (1, p.2))) (Icc (1 / 2) 1 ×ˢ K) := fun p hp => by
    rcases hp.1.1.eq_or_lt with h | h
    · simp only [H, ← h, le_refl, if_true]
      norm_num
      exact (hG0 p.2 hp.2).symm
    · exact if_neg (not_le.2 h)
  refine ⟨H, ?_, fun x hx => ?_, fun u hu x hx => ?_, fun x _ => ?_⟩
  · have h1 : ContinuousOn H (Icc 0 (1 / 2) ×ˢ K) :=
      (hF.comp (by fun_prop) fun p hp =>
        ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩).congr hA
    have h2 : ContinuousOn H (Icc (1 / 2) 1 ×ˢ K) := by
      refine ContinuousOn.congr ?_ hB
      refine hG.comp (((continuousOn_const.mul continuousOn_fst).sub continuousOn_const).prodMk
        (hF.comp (continuousOn_const.prodMk continuousOn_snd) fun p hp =>
          ⟨right_mem_Icc.2 zero_le_one, hp.2⟩)) fun p hp => ?_
      exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, p.2, hp.2, rfl⟩
    rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num), union_prod]
    exact h1.union_of_isClosed h2 (isClosed_Icc.prod hK.isClosed)
      (isClosed_Icc.prod hK.isClosed)
  · simpa [H] using hF0 x hx
  · simp only [H]
    split_ifs with h
    · exact hFW _ ⟨by linarith [hu.1], by linarith⟩ x hx
    · exact hGW _ ⟨by linarith [not_le.1 h], by linarith [hu.2]⟩ x hx
  · norm_num [H]

/-- A positive function on a compact set is bounded below by a positive number. -/
theorem exists_pos_le {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f : X → ℝ} (hf : ContinuousOn f K) (hpos : ∀ x ∈ K, 0 < f x) :
    ∃ c > (0 : ℝ), ∀ x ∈ K, c ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => hx.elim⟩
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne hf
  exact ⟨f z, hpos z hz, fun x hx => hmin hx⟩

/-- A number cut off at zero and at one. -/
private theorem clamp_eq_zero {t : ℝ} (h : t ≤ 0) : max 0 (min 1 t) = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

private theorem clamp_eq_one {t : ℝ} (h : 1 ≤ t) : max 0 (min 1 t) = 1 := by
  rw [min_eq_left h, max_eq_right zero_le_one]

private theorem clamp_mem (t : ℝ) : max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- The bottom of a slab with negative suture function off the collar. -/
def strictBottom (P : Piece N) (φ : N → ℂ) (η a : ℝ) : Set N :=
  (collarAbove P φ a ∪ {x | 0 < P.height x ∧ P.height x < η ∧ P.sign x < 0}) ∩ cutInterior P φ

omit [IsManifold (𝓡 3) ∞ N] in
theorem strictBottom_subset {η a : ℝ} (hη : 0 < η) :
    strictBottom P φ η a ⊆ slabBottom P φ η a :=
  inter_subset_inter_left _ (union_subset_union_right _
    fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.trans hη⟩)

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- A point whose value is kept where either value is near one does not reach the sheet. -/
private theorem ne_one_of_eq {x y : N} {e : ℝ} (he : 0 < e) (hx : φ x ≠ 1)
    (h : |(φ x).im| < e ∧ 0 < (φ x).re ∨ |(φ y).im| < e ∧ 0 < (φ y).re → φ y = φ x) : φ y ≠ 1 :=
  fun hy => hx ((h (Or.inr (by simp [hy, he]))).symm.trans hy)

variable [T2Space N] [SigmaCompactSpace N]

/-- First slide: down the band of the sutures. -/
theorem exists_slide_band (hφ : P.IsSheet φ) :
    ∃ e > (0 : ℝ), ∀ η ∈ Ioc 0 e, ∀ a ∈ Ioc 0 e, ∀ K : Set N, K ⊆ slabBottom P φ η a →
      ∃ F : ℝ × N → N, Continuous F ∧ (∀ x, F (0, x) = x) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, F (u, x) ∈ slabBottom P φ η a) ∧
        ∀ x ∈ K, F (1, x) ∈ strictBottom P φ η a := by
  obtain ⟨Φ, hc, h0, e, he, h⟩ := exists_sutureFlow hφ
  refine ⟨e / 4, by linarith, fun η hη a ha K hK => ?_⟩
  obtain ⟨hη0, hηe⟩ := hη
  set r : N → ℝ := fun x => 2 * η * max 0 (min 1 (1 - max |P.sign x| (P.height x) / (2 * η)))
  have hr : ∀ x, r x ∈ Icc 0 (2 * η) := fun x =>
    ⟨mul_nonneg (by linarith) (clamp_mem _).1,
      mul_le_of_le_one_right (by linarith) (clamp_mem _).2⟩
  have hrc : Continuous r := continuous_const.mul (continuous_const.max (continuous_const.min
    (continuous_const.sub ((P.continuous_sign.abs.max P.continuous_height).div_const _))))
  have key : ∀ x, 0 ≤ P.height x → ∀ u ∈ Icc (0 : ℝ) 1,
      P.height (Φ (u * r x) x) = P.height x ∧ P.sign (Φ (u * r x) x) = P.sign x - u * r x ∧
      (|(φ x).im| < e ∧ 0 < (φ x).re ∨
        |(φ (Φ (u * r x) x)).im| < e ∧ 0 < (φ (Φ (u * r x) x)).re → φ (Φ (u * r x) x) = φ x) := by
    intro x hx u hu
    rcases (hr x).1.eq_or_lt with h' | h'
    · simp [← h', h0]
    have hlt : max |P.sign x| (P.height x) < 2 * η := by
      by_contra hge
      rw [not_lt] at hge
      have h'' : r x = 0 := by
        simp only [r]
        rw [clamp_eq_zero, mul_zero]
        rw [sub_nonpos, le_div_iff₀ (by linarith)]
        linarith
      linarith
    obtain ⟨hs, hh⟩ := max_lt_iff.1 hlt
    exact h x hx (by linarith) (by linarith) _ ⟨mul_nonneg hu.1 h'.le,
      by linarith [(abs_lt.1 hs).1, (hr x).2, mul_le_of_le_one_left h'.le hu.2]⟩
  refine ⟨fun p => Φ (p.1 * r p.2) p.2,
    hc.comp ((continuous_fst.mul (hrc.comp continuous_snd)).prodMk continuous_snd),
    fun x => by simp [h0], fun u hu x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨hx', hxh, hxφ⟩ := hK hx
    obtain ⟨e1, e2, e3⟩ := key x hxh.le u hu
    refine ⟨hx'.imp (fun hB => ?_) (fun hU => ?_), e1.symm ▸ hxh, ne_one_of_eq he hxφ e3⟩
    · have := e3 (Or.inl ⟨by rw [abs_of_pos hB.2.2.1]; linarith [hB.2.2.2, ha.2], hB.2.1⟩)
      exact ⟨e1.symm ▸ hxh, this.symm ▸ hB.2.1, this.symm ▸ hB.2.2⟩
    · exact ⟨e1.symm ▸ hxh, e1.symm ▸ hU.2.1,
        show P.sign (Φ (u * r x) x) < η by linarith [hU.2.2, mul_nonneg hu.1 (hr x).1]⟩
  obtain ⟨hx', hxh, hxφ⟩ := hK hx
  obtain ⟨e1, e2, e3⟩ := key x hxh.le 1 (right_mem_Icc.2 zero_le_one)
  refine ⟨hx'.imp (fun hB => ?_) (fun hU => ?_), e1.symm ▸ hxh, ne_one_of_eq he hxφ e3⟩
  · have := e3 (Or.inl ⟨by rw [abs_of_pos hB.2.2.1]; linarith [hB.2.2.2, ha.2], hB.2.1⟩)
    exact ⟨e1.symm ▸ hxh, this.symm ▸ hB.2.1, this.symm ▸ hB.2.2⟩
  refine ⟨e1.symm ▸ hxh, e1.symm ▸ hU.2.1, ?_⟩
  show P.sign (Φ (1 * r x) x) < 0
  rw [e2, one_mul]
  rcases le_or_gt (P.sign x) (-η) with hs | hs
  · linarith [(hr x).1]
  have h4 : max |P.sign x| (P.height x) / (2 * η) < 1 / 2 := by
    rw [div_lt_iff₀ (by linarith)]
    exact max_lt (by rw [abs_lt]; constructor <;> linarith [hU.2.2]) (by linarith [hU.2.1])
  have h5 : η < r x :=
    calc η = 2 * η * (1 / 2) := by ring
      _ < 2 * η * min 1 (1 - max |P.sign x| (P.height x) / (2 * η)) :=
        mul_lt_mul_of_pos_left (lt_min (by norm_num) (by linarith)) (by linarith)
      _ ≤ r x := mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
  linarith [hU.2.2]

/-- Second slide: down the height next to `R₋`, as far as wished. -/
theorem exists_slide_height (hφ : P.IsSheet φ) :
    ∃ e > (0 : ℝ), ∀ η ∈ Ioc 0 e, ∀ a ∈ Ioc 0 e, ∀ K : Set N, IsCompact K →
      K ⊆ strictBottom P φ η a → ∀ ν > (0 : ℝ), ∃ F : ℝ × N → N, Continuous F ∧
        (∀ x, F (0, x) = x) ∧ (∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, F (u, x) ∈ strictBottom P φ η a) ∧
        ∃ b ∈ Ioo 0 a, ∃ σ ∈ Ioc 0 e, ∃ τ ∈ Ioo 0 η, τ ≤ σ * σ / 2 ∧ τ ≤ ν ∧ ∀ x ∈ K,
          (F (1, x) ∈ collarAbove P φ a ∧ (φ (F (1, x))).im < b) ∨
            (P.height (F (1, x)) ≤ τ ∧ P.sign (F (1, x)) ≤ -σ ∧
              σ ≤ cutGauge φ (F (1, x))) := by
  obtain ⟨Φ, hc, h0, e₂, he₂, h⟩ := exists_heightFlow hφ
  set E := min e₂ (1 / 2)
  have hE : 0 < E := lt_min he₂ one_half_pos
  have hE₂ : E ≤ e₂ := min_le_left _ _
  have hE1 : E ≤ 1 / 2 := min_le_right _ _
  refine ⟨E / 2, half_pos hE, fun η hη a ha K hK hKW ν hν => ?_⟩
  obtain ⟨hη0, hηE⟩ := hη
  obtain ⟨ha0, haE⟩ := ha
  have hcφ := hφ.contMDiff.continuous
  have him : Continuous fun x => (φ x).im := Complex.continuous_im.comp hcφ
  have hre : Continuous fun x => (φ x).re := Complex.continuous_re.comp hcφ
  have hg : Continuous fun x => cutGauge φ x :=
    Complex.continuous_normSq.comp (hcφ.sub continuous_const)
  have hh := P.continuous_height
  have hs := P.continuous_sign
  -- a bound in the collar for the points that are not next to `R₋`
  obtain ⟨b, hb, hbK⟩ : ∃ b ∈ Ioo 0 a, ∀ x ∈ K,
      ¬ (P.height x < η ∧ P.sign x < 0) → (φ x).im < b := by
    have hT : IsCompact (K ∩ {x | η ≤ P.height x ∨ 0 ≤ P.sign x}) :=
      hK.inter_right ((isClosed_le continuous_const hh).union (isClosed_le continuous_const hs))
    obtain ⟨c, hc', hcT⟩ := exists_pos_le hT
      (f := fun x => a - (φ x).im) (continuous_const.sub him).continuousOn fun x hx => by
      rcases (hKW hx.1).1 with h | h
      · linarith [h.2.2.2]
      · rcases hx.2 with h' | h'
        exacts [absurd h.2.1 h'.not_gt, absurd h.2.2 h'.not_gt]
    refine ⟨max (a / 2) (a - c / 2), ⟨lt_max_of_lt_left (half_pos ha0),
      max_lt (by linarith) (by linarith)⟩, fun x hx hn => ?_⟩
    have hxT : η ≤ P.height x ∨ 0 ≤ P.sign x :=
      (not_and_or.1 hn).imp not_lt.1 not_lt.1
    have := hcT x ⟨hx, hxT⟩
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  set low : Set N := {x | 0 < (φ x).re ∧ (φ x).im ∈ Ioo 0 b}
  have hlow : IsOpen low := (isOpen_lt continuous_const hre).inter (isOpen_Ioo.preimage him)
  have hKu : IsCompact (K \ low) := hK.diff hlow
  have hKuU : ∀ x ∈ K \ low, P.height x < η ∧ P.sign x < 0 := by
    intro x hx
    by_contra hn
    rcases (hKW hx.1).1 with h | h
    · exact hx.2 ⟨h.2.1, h.2.2.1, hbK x hx.1 hn⟩
    · exact hn ⟨h.2.1, h.2.2⟩
  obtain ⟨σ, hσ, hσK⟩ := exists_pos_le hKu (f := fun x => min (-P.sign x) (cutGauge φ x))
    (hs.neg.min hg).continuousOn fun x hx =>
      lt_min (neg_pos.2 (hKuU x hx).2) (cutGauge_pos_of_ne (hKW hx.1).2.2)
  set σ₁ := min σ (min (E ^ 2) (E / 2))
  have hσ₁ : 0 < σ₁ := lt_min hσ (lt_min (by positivity) (half_pos hE))
  have hσ₁E : σ₁ ≤ E / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set τ := min (η / 2) (min (σ₁ * σ₁ / 2) ν)
  have hτ : 0 < τ := lt_min (half_pos hη0) (lt_min (by positivity) hν)
  have hEη : 0 < E - η := by linarith
  set c : N → ℝ := fun x => max 0 (min 1 (-P.sign x / σ)) *
    max 0 (min 1 ((E - P.height x) / (E - η)))
  set r : N → ℝ := fun x => max (P.height x - τ) 0 * c x
  have hrc : Continuous r := ((hh.sub continuous_const).max continuous_const).mul
    ((continuous_const.max (continuous_const.min (hs.neg.div_const _))).mul
      (continuous_const.max (continuous_const.min ((continuous_const.sub hh).div_const _))))
  have hc01 : ∀ x, c x ∈ Icc (0 : ℝ) 1 := fun x => ⟨mul_nonneg (clamp_mem _).1 (clamp_mem _).1,
    mul_le_one₀ (clamp_mem _).2 (clamp_mem _).1 (clamp_mem _).2⟩
  have key : ∀ x, 0 < P.height x → ∀ u ∈ Icc (0 : ℝ) 1,
      (P.height (Φ (u * r x) x) = P.height x - u * r x ∧
        min (P.height x) τ ≤ P.height (Φ (u * r x) x) ∧
        P.height (Φ (u * r x) x) ≤ P.height x) ∧
      (P.sign (Φ (u * r x) x) = P.sign x ∨
        P.sign x ≤ -e₂ ∧ P.sign (Φ (u * r x) x) ≤ -e₂) ∧
      (|(φ x).im| < e₂ ∧ 0 < (φ x).re ∨
        |(φ (Φ (u * r x) x)).im| < e₂ ∧ 0 < (φ (Φ (u * r x) x)).re →
          φ (Φ (u * r x) x) = φ x) := by
    intro x hx u hu
    have hr0 : 0 ≤ r x := mul_nonneg (le_max_right _ _) (hc01 x).1
    rcases hr0.eq_or_lt with h' | h'
    · simp [← h', h0]
    have hcx : 0 < c x := pos_of_mul_pos_right h' (le_max_right _ _)
    have hxs : P.sign x < 0 := by
      by_contra hn
      simp only [c, clamp_eq_zero (div_nonpos_of_nonpos_of_nonneg
        (show -P.sign x ≤ 0 by linarith [not_lt.1 hn]) hσ.le), zero_mul] at hcx
      exact lt_irrefl _ hcx
    have hxE : P.height x < E := by
      by_contra hn
      simp only [c, clamp_eq_zero (div_nonpos_of_nonpos_of_nonneg
        (show E - P.height x ≤ 0 by linarith [not_lt.1 hn]) hEη.le), mul_zero] at hcx
      exact lt_irrefl _ hcx
    have hrle : u * r x ≤ max (P.height x - τ) 0 :=
      (mul_le_of_le_one_left hr0 hu.2).trans
        (mul_le_of_le_one_right (le_max_right _ _) (hc01 x).2)
    obtain ⟨e1, e2, e3⟩ := h x (by linarith) hxs.le _
      ⟨mul_nonneg hu.1 hr0, hrle.trans (max_le (by linarith) hx.le)⟩
    refine ⟨⟨e1, ?_, by rw [e1]; linarith [mul_nonneg hu.1 hr0]⟩, e2, e3⟩
    rw [e1]
    rcases le_total (P.height x) τ with h'' | h''
    · rw [max_eq_right (by linarith)] at hrle
      linarith [min_le_left (P.height x) τ]
    · rw [max_eq_left (by linarith)] at hrle
      linarith [min_le_right (P.height x) τ]
  refine ⟨fun p => Φ (p.1 * r p.2) p.2,
    hc.comp ((continuous_fst.mul (hrc.comp continuous_snd)).prodMk continuous_snd),
    fun x => by simp [h0], fun u hu x hx => ?_, b, hb, σ₁, ⟨hσ₁, hσ₁E⟩, τ,
    ⟨hτ, (min_le_left _ _).trans_lt (half_lt_self hη0)⟩,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
    fun x hx => ?_⟩
  · obtain ⟨hx', hxh, hxφ⟩ := hKW hx
    obtain ⟨⟨-, e1, e1'⟩, e2, e3⟩ := key x hxh u hu
    have hpos : 0 < P.height (Φ (u * r x) x) := (lt_min hxh hτ).trans_le e1
    refine ⟨hx'.imp (fun hB => ?_) (fun hU => ⟨hpos, e1'.trans_lt hU.2.1, ?_⟩), hpos,
      ne_one_of_eq he₂ hxφ e3⟩
    · have := e3 (Or.inl ⟨by rw [abs_of_pos hB.2.2.1]; linarith [hB.2.2.2], hB.2.1⟩)
      exact ⟨hpos, this.symm ▸ hB.2.1, this.symm ▸ hB.2.2⟩
    · rcases e2 with h' | h'
      · exact h'.symm ▸ hU.2.2
      · exact lt_of_le_of_lt h'.2 (neg_lt_zero.2 he₂)
  obtain ⟨-, hxh, -⟩ := hKW hx
  obtain ⟨⟨e1, e1', -⟩, e2, e3⟩ := key x hxh 1 (right_mem_Icc.2 zero_le_one)
  simp only [one_mul] at e1 e1' e2 e3 ⊢
  have hpos : 0 < P.height (Φ (r x) x) := (lt_min hxh hτ).trans_le e1'
  by_cases hl : x ∈ low
  · have := e3 (Or.inl ⟨by rw [abs_of_pos hl.2.1]; linarith [hl.2.2, hb.2], hl.1⟩)
    refine Or.inl ⟨⟨hpos, this.symm ▸ hl.1, ?_⟩, this.symm ▸ hl.2.2⟩
    rw [this]
    exact ⟨hl.2.1, hl.2.2.trans hb.2⟩
  obtain ⟨hxη, -⟩ := hKuU x ⟨hx, hl⟩
  obtain ⟨hσs, hσg⟩ := le_min_iff.1 (hσK x ⟨hx, hl⟩)
  have hcx : c x = 1 := by
    simp only [c, clamp_eq_one ((one_le_div hσ).2 hσs),
      clamp_eq_one ((one_le_div hEη).2 (show E - η ≤ E - P.height x by linarith)), mul_one]
  refine Or.inr ⟨?_, ?_, ?_⟩
  · rw [e1]
    simp only [r, hcx, mul_one]
    linarith [le_max_left (P.height x - τ) 0]
  · rcases e2 with h' | ⟨-, h'⟩
    · rw [h']
      linarith [min_le_left σ (min (E ^ 2) (E / 2))]
    · linarith
  · obtain ⟨-, hb1, -, hb3, -⟩ := cutGauge_bounds hφ hpos.le
    by_cases hz : |(φ (Φ (r x) x)).im| < e₂ ∧ 0 < (φ (Φ (r x) x)).re
    · simp only [cutGauge, e3 (Or.inr hz)]
      exact (min_le_left _ _).trans hσg
    rcases not_and_or.1 hz with h' | h'
    · refine ((min_le_right _ _).trans (min_le_left _ _)).trans (le_trans ?_ hb1)
      rw [← sq_abs (φ (Φ (r x) x)).im]
      exact pow_le_pow_left₀ hE.le (hE₂.trans (not_lt.1 h')) 2
    · rw [hb3]
      linarith [not_lt.1 h']

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- Next to the sheet on the positive side the germ of the cuts is where the imaginary part is
small beside the height. -/
theorem mem_cutGerm_of_collar (hφ : P.IsSheet φ) {z : N} {lam B H h₀ δ : ℝ}
    (hz : 0 < P.height z) (hr : 0 < (φ z).re) (hv : 0 < (φ z).im) (hvl : (φ z).im ≤ lam)
    (hl : lam ≤ 1) (hh : h₀ ≤ P.height z) (hB : P.sign z ≤ B) (hB0 : 0 ≤ B) (hH : P.height z ≤ H)
    (hlB : 2 * lam * B < h₀) (hlH : 2 * lam * H < δ) : z ∈ cutGerm P φ δ := by
  have hg := cutGauge_pos_of_ne (φ := φ) (x := z) fun h => by simp [h] at hv
  have hgap := cutGauge_le_two_mul_sq hφ hz.le hr.le
  have hv2 : (φ z).im ^ 2 ≤ (φ z).im * lam := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hvl hv.le
  refine ⟨⟨mul_pos hg hz, ?_⟩, ?_⟩
  · calc cutGauge φ z * P.height z ≤ 2 * lam * H := by
          refine mul_le_mul ?_ hH hz.le (by linarith)
          nlinarith
      _ < δ := hlH
  · unfold cutSign
    have e1 : cutGauge φ z * P.sign z ≤ cutGauge φ z * B := mul_le_mul_of_nonneg_left hB hg.le
    have e2 : cutGauge φ z * B ≤ (φ z).im * (2 * lam * B) := by
      calc cutGauge φ z * B ≤ 2 * ((φ z).im * lam) * B :=
            mul_le_mul_of_nonneg_right (by linarith) hB0
        _ = _ := by ring
    have e3 : (φ z).im * (2 * lam * B) < P.height z * (φ z).im := by
      rw [mul_comm (P.height z)]
      exact mul_lt_mul_of_pos_left (hlB.trans_le hh) hv
    linarith

/-- Third slide: down to the sheet, into the germ of the cuts. -/
theorem exists_slide_collar (hφ : P.IsSheet φ) :
    ∃ e > (0 : ℝ), ∀ η ∈ Ioc 0 e, ∀ a ∈ Ioc 0 e, ∀ K : Set N, IsCompact K →
      K ⊆ strictBottom P φ η a → ∀ b ∈ Ioo 0 a, ∀ σ ∈ Ioc 0 e, ∀ τ ∈ Ioo 0 η, τ ≤ σ * σ / 2 →
      ∀ δ, 4 * τ < δ →
      (∀ x ∈ K, (x ∈ collarAbove P φ a ∧ (φ x).im < b) ∨
        (P.height x ≤ τ ∧ P.sign x ≤ -σ ∧ σ ≤ cutGauge φ x)) →
      ∃ F : ℝ × N → N, Continuous F ∧ (∀ x, F (0, x) = x) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, F (u, x) ∈ strictBottom P φ η a) ∧
        ∀ x ∈ K, F (1, x) ∈ cutGerm P φ δ := by
  obtain ⟨Φ, hc, h0, e₃, he₃, h⟩ := exists_collarFlow hφ
  refine ⟨min e₃ (1 / 2), lt_min he₃ one_half_pos,
    fun η hη a ha K hK hKW b hb σ hσ τ hτ hτσ δ hτδ hclass => ?_⟩
  have hae : a ≤ e₃ := ha.2.trans (min_le_left _ _)
  have ha2 : a ≤ 1 / 2 := ha.2.trans (min_le_right _ _)
  have hσe : σ ≤ e₃ := hσ.2.trans (min_le_left _ _)
  have hηe : η ≤ e₃ := hη.2.trans (min_le_left _ _)
  have hcφ := hφ.contMDiff.continuous
  have him : Continuous fun x => (φ x).im := Complex.continuous_im.comp hcφ
  have hre : Continuous fun x => (φ x).re := Complex.continuous_re.comp hcφ
  have hh := P.continuous_height
  obtain ⟨h₀, hh₀, hh₀K⟩ := exists_pos_le hK hh.continuousOn fun y hy => (hKW hy).2.1
  obtain ⟨B, hB⟩ := P.isCompact_side.exists_bound_of_continuousOn P.continuous_sign.continuousOn
  obtain ⟨H, hH⟩ := P.isCompact_side.exists_bound_of_continuousOn hh.continuousOn
  set B₁ := max B 1
  set H₁ := max H 1
  have hB₁ : 0 < B₁ := lt_max_of_lt_right one_pos
  have hH₁ : 0 < H₁ := lt_max_of_lt_right one_pos
  have hδ : 0 < δ := lt_trans (by linarith [hτ.1]) hτδ
  set m := min h₀ e₃
  have hm : 0 < m := lt_min hh₀ he₃
  set lam := min (b / 2) (min (m / (4 * B₁)) (min 1 (δ / (4 * H₁))))
  have hlam : 0 < lam := lt_min (half_pos hb.1)
    (lt_min (div_pos hm (by positivity)) (lt_min one_pos (by positivity)))
  have hl1 : lam ≤ m / (4 * B₁) := (min_le_right _ _).trans (min_le_left _ _)
  have hl2 : lam ≤ δ / (4 * H₁) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hl3 : lam ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlB : 2 * lam * B₁ < m := by
    rw [le_div_iff₀ (by positivity)] at hl1
    linarith [mul_pos hlam hB₁]
  have hlH : 2 * lam * H₁ < δ := by
    rw [le_div_iff₀ (by positivity)] at hl2
    linarith [mul_pos hlam hH₁]
  have hab : 0 < a - b := by linarith [hb.2]
  set c : N → ℝ := fun x => max 0 (min 1 ((a - (φ x).im) / (a - b))) *
    max 0 (min 1 (4 * (φ x).re - 1))
  set r : N → ℝ := fun x => max ((φ x).im - lam) 0 * c x
  have hrc : Continuous r := ((him.sub continuous_const).max continuous_const).mul
    ((continuous_const.max (continuous_const.min ((continuous_const.sub him).div_const _))).mul
      (continuous_const.max (continuous_const.min ((continuous_const.mul hre).sub
        continuous_const))))
  have hc01 : ∀ x, c x ∈ Icc (0 : ℝ) 1 := fun x => ⟨mul_nonneg (clamp_mem _).1 (clamp_mem _).1,
    mul_le_one₀ (clamp_mem _).2 (clamp_mem _).1 (clamp_mem _).2⟩
  have key : ∀ x, 0 < P.height x → ∀ u ∈ Icc (0 : ℝ) 1, u * r x = 0 ∨
      (φ (Φ (u * r x) x)).im = (φ x).im - u * r x ∧
      lam ≤ (φ (Φ (u * r x) x)).im ∧ (φ (Φ (u * r x) x)).im ≤ (φ x).im ∧
      0 < (φ (Φ (u * r x) x)).re ∧
      (P.height (Φ (u * r x) x) = P.height x ∨
        e₃ ≤ P.height x ∧ e₃ ≤ P.height (Φ (u * r x) x)) ∧
      (P.height x < e₃ → P.sign (Φ (u * r x) x) = P.sign x ∨
        (e₃ ≤ P.sign x ∧ e₃ ≤ P.sign (Φ (u * r x) x)) ∨
          P.sign x ≤ -e₃ ∧ P.sign (Φ (u * r x) x) ≤ -e₃) := by
    intro x hx u hu
    by_cases h' : u * r x = 0
    · exact Or.inl h'
    refine Or.inr ?_
    obtain ⟨-, hr0⟩ := mul_ne_zero_iff.1 h'
    obtain ⟨hm', hc'⟩ := mul_ne_zero_iff.1 hr0
    obtain ⟨hc1, hc2⟩ := mul_ne_zero_iff.1 hc'
    have hv : lam < (φ x).im := by
      by_contra hn
      exact hm' (max_eq_right (by linarith [not_lt.1 hn]))
    have hva : (φ x).im < a := by
      by_contra hn
      exact hc1 (clamp_eq_zero
        (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hn]) hab.le))
    have hxr : 0 < (φ x).re := by
      by_contra hn
      exact hc2 (clamp_eq_zero (by linarith [not_lt.1 hn]))
    have hr0' : 0 ≤ r x := mul_nonneg (le_max_right _ _) (hc01 x).1
    have hrle : u * r x ≤ (φ x).im - lam :=
      (mul_le_of_le_one_left hr0' hu.2).trans ((mul_le_of_le_one_right (le_max_right _ _)
        (hc01 x).2).trans (max_le le_rfl (by linarith)))
    obtain ⟨e1, e2, e3, e4⟩ := h x hx.le hxr (by linarith) _
      ⟨mul_nonneg hu.1 hr0', by linarith⟩
    exact ⟨e1, by rw [e1]; linarith, by rw [e1]; linarith [mul_nonneg hu.1 hr0'], e2, e3, e4⟩
  refine ⟨fun p => Φ (p.1 * r p.2) p.2,
    hc.comp ((continuous_fst.mul (hrc.comp continuous_snd)).prodMk continuous_snd),
    fun x => by simp [h0], fun u hu x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨hx', hxh, hxφ⟩ := hKW hx
    rcases key x hxh u hu with h' | ⟨-, e1, e1', e2, e3, e4⟩
    · simpa only [h', h0] using hKW hx
    have hpos : 0 < P.height (Φ (u * r x) x) := e3.elim (fun h => h.symm ▸ hxh)
      fun h => he₃.trans_le h.2
    refine ⟨hx'.imp (fun hB' => ⟨hpos, e2, hlam.trans_le e1,
      e1'.trans_lt hB'.2.2.2⟩) (fun hU => ⟨hpos, ?_, ?_⟩), hpos, fun h' => ?_⟩
    · rcases e3 with h' | h'
      · exact h'.symm ▸ hU.2.1
      · linarith [hU.2.1, h'.1]
    · rcases e4 (by linarith [hU.2.1]) with h' | h' | h'
      · exact h'.symm ▸ hU.2.2
      · exact absurd hU.2.2 (not_lt.2 (he₃.le.trans h'.1))
      · exact lt_of_le_of_lt h'.2 (neg_lt_zero.2 he₃)
    · rw [h', Complex.one_im] at e1
      linarith
  obtain ⟨-, hxh, hxφ⟩ := hKW hx
  show Φ (1 * r x) x ∈ cutGerm P φ δ
  rcases hclass x hx with ⟨hB', hvb⟩ | ⟨hxτ, hxs, hxg⟩
  · have hx2 : (1 / 2 : ℝ) ≤ (φ x).re := by
      obtain ⟨-, -, -, -, hn⟩ := cutGauge_bounds hφ hxh.le
      nlinarith [hB'.2.1, hB'.2.2.1, hB'.2.2.2]
    have hcx : c x = 1 := by
      simp only [c, clamp_eq_one ((one_le_div hab).2 (show a - b ≤ a - (φ x).im by linarith)),
        clamp_eq_one (show 1 ≤ 4 * (φ x).re - 1 by linarith), mul_one]
    rcases key x hxh 1 (right_mem_Icc.2 zero_le_one) with h' | ⟨e1, -, -, e2, e3, -⟩
    · rw [h', h0]
      refine mem_cutGerm_of_collar hφ hxh hB'.2.1 hB'.2.2.1 ?_ hl3 (hh₀K x hx)
        (((le_abs_self _).trans (hB x hxh.le)).trans (le_max_left B 1)) hB₁.le
        (((le_abs_self _).trans (hH x hxh.le)).trans (le_max_left H 1))
        (hlB.trans_le (min_le_left _ _)) hlH
      simp only [one_mul, r, hcx, mul_one] at h'
      linarith [le_max_left ((φ x).im - lam) 0]
    set z := Φ (1 * r x) x
    have hzh : m ≤ P.height z := e3.elim (fun h => h.symm ▸ (min_le_left _ _).trans (hh₀K x hx))
      fun h => (min_le_right _ _).trans h.2
    have hzpos : 0 < P.height z := hm.trans_le hzh
    have hzv : (φ z).im = (φ x).im - max ((φ x).im - lam) 0 := by
      rw [e1, one_mul]
      simp only [r, hcx, mul_one]
    have hzv' : (φ z).im = min (φ x).im lam := by
      rcases le_total ((φ x).im) lam with h'' | h''
      · rw [hzv, max_eq_right (by linarith), min_eq_left h'', sub_zero]
      · rw [hzv, max_eq_left (by linarith), min_eq_right h'']
        ring
    exact mem_cutGerm_of_collar hφ hzpos e2 (hzv'.symm ▸ lt_min hB'.2.2.1 hlam)
      (hzv'.symm ▸ min_le_right _ _) hl3 hzh
      (((le_abs_self _).trans (hB z hzpos.le)).trans (le_max_left B 1)) hB₁.le
      (((le_abs_self _).trans (hH z hzpos.le)).trans (le_max_left H 1)) hlB hlH
  -- next to `R₋`
  rcases key x hxh 1 (right_mem_Icc.2 zero_le_one) with h' | ⟨-, e1, -, e2, e3, e4⟩
  · rw [h', h0]
    obtain ⟨hv1, -, hg4, -⟩ := cutGauge_bounds hφ hxh.le
    refine ⟨⟨mul_pos (cutGauge_pos_of_ne hxφ) hxh, ?_⟩, ?_⟩
    · exact lt_of_le_of_lt (mul_le_mul hg4 hxτ hxh.le (by norm_num)) hτδ
    · unfold cutSign
      have e5 : σ * σ ≤ cutGauge φ x * -P.sign x :=
        mul_le_mul hxg (by linarith) hσ.1.le (cutGauge_pos_of_ne hxφ).le
      have e6 : P.height x * |(φ x).im| ≤ τ * 1 :=
        mul_le_mul hxτ hv1 (abs_nonneg _) hτ.1.le
      have e7 : -(P.height x * (φ x).im) ≤ P.height x * |(φ x).im| := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_le_abs _) hxh.le
      nlinarith [mul_pos hσ.1 hσ.1]
  set z := Φ (1 * r x) x
  have hzh : P.height z = P.height x := e3.elim id fun h => absurd h.1 (by linarith [hτ.2])
  have hzs : P.sign z < 0 := by
    rcases e4 (by linarith [hτ.2]) with h' | ⟨h', -⟩ | ⟨-, h'⟩
    · rw [h']
      linarith [hσ.1]
    · linarith [hσ.1]
    · linarith
  have hzv : 0 < (φ z).im := hlam.trans_le e1
  have hzg : 0 < cutGauge φ z := cutGauge_pos_of_ne fun h' => by simp [h'] at hzv
  have hzpos : 0 < P.height z := hzh.symm ▸ hxh
  refine ⟨⟨mul_pos hzg hzpos, ?_⟩, ?_⟩
  · rw [hzh]
    exact lt_of_le_of_lt
      (mul_le_mul (cutGauge_bounds hφ hzpos.le).2.2.1 hxτ hxh.le (by norm_num)) hτδ
  · unfold cutSign
    linarith [mul_pos hzpos hzv, mul_neg_of_pos_of_neg hzg hzs]

/-- **The slide.**  For small `η` and `a` every compact part of the bottom of a slab slides inside
it into the germ of the rounded cuts, however small. -/
theorem exists_slide_into_cutGerm (hφ : P.IsSheet φ) :
    ∃ e > (0 : ℝ), ∀ η ∈ Ioc 0 e, ∀ a ∈ Ioc 0 e, ∀ δ > (0 : ℝ), ∀ K, IsCompact K →
      K ⊆ slabBottom P φ η a → ∃ F : ℝ × N → N, ContinuousOn F (Icc 0 1 ×ˢ K) ∧
        (∀ x ∈ K, F (0, x) = x) ∧ (∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, F (u, x) ∈ slabBottom P φ η a) ∧
        ∀ x ∈ K, F (1, x) ∈ cutGerm P φ δ := by
  obtain ⟨e₁, he₁, h₁⟩ := exists_slide_band hφ
  obtain ⟨e₂, he₂, h₂⟩ := exists_slide_height hφ
  obtain ⟨e₃, he₃, h₃⟩ := exists_slide_collar hφ
  -- the second slide is run with the bound of the third
  refine ⟨min e₁ (min e₂ e₃), lt_min he₁ (lt_min he₂ he₃), fun η hη a ha δ hδ K hK hKW => ?_⟩
  have hle : ∀ {t : ℝ}, t ∈ Ioc 0 (min e₁ (min e₂ e₃)) →
      t ∈ Ioc 0 e₁ ∧ t ∈ Ioc 0 e₂ ∧ t ∈ Ioc 0 e₃ := fun ht =>
    ⟨⟨ht.1, ht.2.trans (min_le_left _ _)⟩,
      ⟨ht.1, ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩,
      ⟨ht.1, ht.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩⟩
  obtain ⟨hη1, hη2, hη3⟩ := hle hη
  obtain ⟨ha1, ha2, ha3⟩ := hle ha
  obtain ⟨F₁, hc₁, h₁0, h₁W, h₁'⟩ := h₁ η hη1 a ha1 K hKW
  set K₁ := (fun x => F₁ (1, x)) '' K
  have hK₁ : IsCompact K₁ := hK.image (hc₁.comp (continuous_const.prodMk continuous_id))
  have hK₁W : K₁ ⊆ strictBottom P φ η a := image_subset_iff.2 h₁'
  obtain ⟨F₂, hc₂, h₂0, h₂W, b, hb, σ, hσ, τ, hτ, hτσ, hτν, hclass⟩ :=
    h₂ η hη2 a ha2 K₁ hK₁ hK₁W (min (δ / 8) (e₃ * e₃ / 2)) (lt_min (by linarith) (by positivity))
  set K₂ := (fun x => F₂ (1, x)) '' K₁
  have hK₂ : IsCompact K₂ := hK₁.image (hc₂.comp (continuous_const.prodMk continuous_id))
  have hσ' : min σ e₃ ∈ Ioc 0 e₃ := ⟨lt_min hσ.1 he₃, min_le_right _ _⟩
  have hτσ' : τ ≤ min σ e₃ * min σ e₃ / 2 := by
    rcases le_total σ e₃ with h | h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]
      exact hτν.trans (min_le_right _ _)
  obtain ⟨F₃, hc₃, h₃0, h₃W, h₃'⟩ := h₃ η hη3 a ha3 K₂ hK₂
    (image_subset_iff.2 fun x hx => h₂W 1 (right_mem_Icc.2 zero_le_one) x hx) b hb _ hσ' τ hτ
    hτσ' δ (by linarith [hτν.trans (min_le_left _ _)]) (by
      rintro _ ⟨x, hx, rfl⟩
      refine (hclass x hx).imp id fun h => ⟨h.1, h.2.1.trans ?_, (min_le_left _ _).trans h.2.2⟩
      exact neg_le_neg (min_le_left _ _))
  obtain ⟨G, hGc, hG0, hGW, hG1⟩ := exists_slide_trans hK₁ hc₂.continuousOn (fun x _ => h₂0 x)
    (fun u hu x hx => strictBottom_subset hη.1 (h₂W u hu x hx)) hc₃.continuousOn
    (fun x _ => h₃0 _) fun u hu x hx =>
      strictBottom_subset hη.1 (h₃W u hu _ (mem_image_of_mem _ hx))
  obtain ⟨F, hFc, hF0, hFW, hF1⟩ := exists_slide_trans hK hc₁.continuousOn (fun x _ => h₁0 x)
    h₁W hGc (fun x hx => hG0 _ (mem_image_of_mem _ hx))
    fun u hu x hx => hGW u hu _ (mem_image_of_mem _ hx)
  refine ⟨F, hFc, hF0, hFW, fun x hx => ?_⟩
  rw [hF1 x hx, hG1 _ (mem_image_of_mem _ hx)]
  exact h₃' _ (mem_image_of_mem _ (mem_image_of_mem _ hx))

/-- **The slab step from the germ of the cuts.**  For small `η` and `a`, if small germs of the
cuts are equivalences into the piece less the sheet, so is the bottom of the slab. -/
theorem isGroupoidEquiv_slabBottom (hφ : P.IsSheet φ) :
    ∃ e > (0 : ℝ), ∀ η ∈ Ioc 0 e, ∀ a ∈ Ioc 0 e,
      (∀ δ₀ > (0 : ℝ), ∃ δ ∈ Ioc 0 δ₀, IsGroupoidEquiv (cutGerm P φ δ) (cutInterior P φ)) →
        IsGroupoidEquiv (slabBottom P φ η a) (cutInterior P φ) := by
  obtain ⟨e, he, hslide⟩ := exists_slide_into_cutGerm hφ
  refine ⟨e, he, fun η hη a ha h => ?_⟩
  obtain ⟨δ₀, hδ₀, hsub⟩ := exists_cutGerm_subset hφ hη.1 ha.1
  obtain ⟨δ, hδ, hequiv⟩ := h δ₀ hδ₀
  exact hequiv.of_slide (hsub δ hδ) (slabBottom_subset_cutInterior η a)
    fun K hK hKW => hslide η hη a ha δ hδ.1 K hK hKW

end FarFloer.FibredDetection

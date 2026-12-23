/-
Curves of bounded area in the cotangent bundle of three-space stay in a compact part.
-/
import Canon.Lemmas.BareCurves.Path.KnotPrimitive
import Canon.Lemmas.BareCurves.Path.PhaseSlope

/-!
# Confinement in the cotangent bundle of three-space

## Main result

* `BareCurves.exists_isCompact_phase`
-/

open Function KnotContact Manifold Metric Set SkeinCount
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- The slopes of a family grow at most linearly. -/
theorem IsSlopeFamily.exists_forall_le {J : ℝ → EndoField Phase Phase} {f : ℝ → Phase → ℝ}
    {r R m κ : ℝ} (hJ : IsSlopeFamily J f r R m κ) (hr : 0 ≤ r) :
    ∃ F, ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, f t q ≤ F + κ * ‖q.2‖ := by
  obtain ⟨e, he⟩ : ∃ e : Space, ‖e‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let x : Phase := (r • e, 0)
  have hx : ‖x.1‖ = r := by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr]
  obtain ⟨A, hA⟩ : ∃ A : ℝ → Phase →L[ℝ] Phase, A = fun t => J t x := ⟨_, rfl⟩
  have hAc : ContinuousOn A (Icc 0 1) := fun t _ => by
    rw [hA]
    exact (ContinuousAt.comp (f := fun t => (t, x)) ((hJ.isSmoothFamily t).continuousAt x)
      (by fun_prop)).continuousWithinAt
  have hAx (t) : A t = slopeStructure (f t x) := hA ▸ hJ.apply_eq t x (Or.inl hx.ge)
  obtain ⟨F, hF⟩ := isCompact_Icc.exists_bound_of_continuousOn hAc
  refine ⟨F, fun t ht q => ?_⟩
  have h1 : f t x ≤ F := by
    have h2 := (A t).le_of_opNorm_le (hF t ht) (e, 0)
    rw [hAx] at h2
    have h3 := (norm_snd_le _).trans h2
    have h4 : ‖((e, 0) : Phase)‖ = 1 := by rw [Prod.norm_mk, he, norm_zero, max_eq_left zero_le_one]
    have h5 : ‖(slopeStructure (f t x) (e, 0)).2‖ = |f t x| := by
      show ‖-(f t x • e)‖ = _
      rw [norm_neg, norm_smul, he, mul_one, Real.norm_eq_abs]
    rw [h4, mul_one, h5] at h3
    exact (le_abs_self _).trans h3
  have h2 := (abs_le.1 (hJ.abs_sub_le t q x)).2
  rw [sub_zero] at h2
  linarith

/-- **The area far from the knot**, for curves with boundary on the zero section and on the shifted
conormal of a knot. -/
theorem exists_forall_le_area_of_lt_norm_fst : ∃ c > 0, ∀ {K : SpaceKnot} {b : ℝ → ℝ}
    {J : ℝ → EndoField Phase Phase} {f : ℝ → Phase → ℝ} {r R m κ : ℝ}, (∀ t, ‖K 0 t‖ ≤ r) →
    IsSlopeFamily J f r R m κ → 0 < m → 0 < κ → ∀ (t : ℝ)
      (u : BareMap ({q | q.2 = 0} ∪ knotConormal K b)) (J' : u.carrier → EndoField Phase Phase)
      (p : u.carrier), u.IsHolomorphic J' → (∀ q, 0 ≤ areaDensity phase u q) →
      (∀ q, IsWithin phase (J t) (1 / 2) (u.toFun q) (J' q (u.toFun q)) (J t (u.toFun q))) →
      r + 1 / (4 * κ) < ‖(u.toFun p).1‖ → c * m ≤ area u phase * κ ^ 2 := by
  obtain ⟨c, hc, h⟩ := exists_forall_mul_le_area one_pos
  obtain ⟨G, hG, hG1, hG2⟩ := exists_zeroPrimitive
  refine ⟨c / 16, by positivity, fun {K b J f r R m κ} hK hJ hm hκ t u J' p hu hσ hJ' hp => ?_⟩
  have hδ : κ * (1 / (4 * κ)) = 1 / 4 := by field_simp
  have h1 := h hJ hm hκ t _ u J' G (1 / (4 * κ)) p hu hσ hJ' (by positivity) hδ.le hG
    fun x hx _ => by
      have h3 : r < ‖x.1‖ := by
        have := norm_sub_norm_le (u.toFun p).1 x.1
        rw [norm_sub_rev] at this
        linarith
      refine ⟨Or.inl h3.le, fun v w => (hG1 x v w).trans ?_,
        fun hxL => hG2 x (hxL.resolve_right ?_)⟩
      · rw [one_mul]
        exact le_add_of_nonneg_right (mul_nonneg (hm.le.trans (hJ.le_apply t _)) (by positivity))
      · rintro ⟨s, hs, -⟩
        exact (hs ▸ hK s).not_gt h3
  refine le_trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left (hJ.le_apply t (u.toFun p))
    (by positivity : 0 ≤ c / 16)) ?_) (mul_le_mul_of_nonneg_right h1 (sq_nonneg κ))
  field_simp
  ring

/-- **The area far from the zero section**, for curves with boundary on the zero section and on the
conormal of a knot with a smaller shift. -/
theorem exists_forall_le_area_of_lt_norm_snd {K : SpaceKnot} {b : ℝ → ℝ}
    {J : ℝ → EndoField Phase Phase} {f : ℝ → Phase → ℝ} {r R m κ : ℝ} (hr : 0 ≤ r)
    (hb : ContDiff ℝ ∞ b) (hb' : b.Periodic (2 * Real.pi)) (hJ : IsSlopeFamily J f r R m κ)
    (hm : 0 < m) (hκ : 0 < κ) (r' : ℝ) : ∃ R', ∃ c > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ (L : Set Phase) (u : BareMap L) (J' : u.carrier → EndoField Phase Phase) (p : u.carrier),
      L ⊆ {q | q.2 = 0} ∪ knotConormal K (s • b) → u.IsHolomorphic J' →
      (∀ q, 0 ≤ areaDensity phase u q) →
      (∀ q, IsWithin phase (J t) (1 / 2) (u.toFun q) (J' q (u.toFun q)) (J t (u.toFun q))) →
      ‖(u.toFun p).1‖ ≤ r' → R' < ‖(u.toFun p).2‖ →
        c * f t (u.toFun p) ≤ area u phase ∧ κ / 2 * ‖(u.toFun p).2‖ ≤ f t (u.toFun p) := by
  obtain ⟨F, hF⟩ := hJ.exists_forall_le hr
  obtain ⟨δ, hδ, C, hC, hG⟩ := exists_forall_knotPrimitive K hb hb'
    (isCompact_closedBall (0 : Space) r')
  obtain ⟨c, hc, h⟩ := exists_forall_mul_le_area (C := C * (1 + 1 / m + 3 / κ)) (by positivity)
  obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = min δ (1 / (4 * κ)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ' := hδ' ▸ lt_min hδ (by positivity)
  have hδκ : κ * δ' ≤ 1 / 4 := (mul_le_mul_of_nonneg_left (hδ' ▸ min_le_right _ _) hκ.le).trans_eq
    (by field_simp)
  refine ⟨max (F / κ) (2 * R), c * δ' ^ 2, by positivity,
    fun t ht s hs L u J' p hL hu hσ hJ' hp hp' => ?_⟩
  rw [max_lt_iff, div_lt_iff₀ hκ] at hp'
  obtain ⟨h3, h4⟩ := hp'
  obtain ⟨G, hG1, hG2, hG3⟩ := hG (u.toFun p).1 (mem_closedBall_zero_iff.2 hp) s hs
  have hf1 := hF t ht (u.toFun p)
  have hf2 := hJ.mul_norm_le t (u.toFun p) (by linarith [norm_nonneg (u.toFun p).2])
  have hf3 := hJ.le_apply t (u.toFun p)
  have hf0 := hm.le.trans hf3
  refine ⟨(mul_assoc _ _ _).trans_le (h hJ hm hκ t _ u J' G δ' p hu hσ hJ' hδ0 hδκ hG1
    fun x hx hx' => ?_), hf2⟩
  have h6 : δ' * f t (u.toFun p) ≤ ‖(u.toFun p).2‖ / 2 :=
    calc _ ≤ δ' * (2 * (κ * ‖(u.toFun p).2‖)) := by
          gcongr
          linarith
      _ = κ * δ' * (2 * ‖(u.toFun p).2‖) := by ring
      _ ≤ 1 / 4 * (2 * ‖(u.toFun p).2‖) := by gcongr
      _ = _ := by ring
  have h7 := abs_lt.1 ((abs_norm_sub_norm_le x.2 (u.toFun p).2).trans_lt hx')
  have hx1 : x.1 ∈ ball (u.toFun p).1 δ :=
    mem_ball_iff_norm.2 (hx.trans_le (hδ' ▸ min_le_left _ _))
  refine ⟨Or.inr (by linarith), fun v w => (hG2 x hx1 v w).trans ?_, fun hxL =>
    hG3 x ((hL hxL).resolve_left fun h => ?_) hx1⟩
  · have h8 : 1 + ‖x.2‖ ≤ (1 / m + 3 / κ) * f t (u.toFun p) := by
      have h9 : 1 ≤ 1 / m * f t (u.toFun p) := by
        rwa [one_div, inv_mul_eq_div, one_le_div hm]
      have h10 : ‖x.2‖ ≤ 3 / κ * f t (u.toFun p) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
        nlinarith
      linarith
    have h9 : 0 ≤ (1 / m + 3 / κ) * (‖v.1‖ * ‖w.2‖ + ‖v.2‖ * ‖w.1‖) := by positivity
    have h10 : 0 ≤ f t (u.toFun p) * (‖v.1‖ * ‖w.1‖) := by positivity
    have h11 := mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ ‖v.1‖ * ‖w.1‖)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    linarith
  · rw [show x.2 = 0 from h, norm_zero] at h7
    linarith [h7.1]

/-- **Confinement in the cotangent bundle**: curves of bounded area with boundary on the zero
section and on the shifted conormal of a knot stay in a compact part. -/
theorem exists_isCompact_phase : ∃ c > 0, ∀ {K : SpaceKnot} {b : ℝ → ℝ}
    {J : ℝ → EndoField Phase Phase} {f : ℝ → Phase → ℝ} {r R m κ A : ℝ}, (∀ t, ‖K 0 t‖ ≤ r) →
    ContDiff ℝ ∞ b → b.Periodic (2 * Real.pi) → IsSlopeFamily J f r R m κ → 0 < m → 0 < κ →
    A * κ ^ 2 ≤ c * m → ∃ K₀, IsCompact K₀ ∧ ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ (u : BareMap ({q | q.2 = 0} ∪ knotConormal K b)) (J' : u.carrier → EndoField Phase Phase),
        (∀ p, IsWithin phase (J t) ε (u.toFun p) (J' p (u.toFun p)) (J t (u.toFun p))) →
        u.IsHolomorphic J' → area u phase ≤ A → ∀ p, u.toFun p ∈ K₀ := by
  obtain ⟨c, hc, h⟩ := exists_forall_le_area_of_lt_norm_fst
  refine ⟨c / 2, half_pos hc, fun {K b J f r R m κ A} hK hb hb' hJ hm hκ hA => ?_⟩
  obtain ⟨ε, hε, hε2, hσ⟩ := hJ.exists_forall_density_nonneg hm
  obtain ⟨R', c', hc', h'⟩ := exists_forall_le_area_of_lt_norm_snd (K := K)
    ((norm_nonneg _).trans (hK 0)) hb hb' hJ hm hκ (r + 1 / (4 * κ))
  refine ⟨closedBall 0 (r + 1 / (4 * κ)) ×ˢ closedBall 0 (max R' (2 * A / (c' * κ))),
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _), ε, hε,
      fun t ht u J' hJ' hu hAu p => ?_⟩
  have hσ' := hσ t ht _ u J' hJ' hu
  have hJ2 (q) := isWithin_mono (hJ.isTamed t) hε.le hε2 (hJ' q)
  have h1 : ‖(u.toFun p).1‖ ≤ r + 1 / (4 * κ) := by
    by_contra! h1
    have h2 := h hK hJ hm hκ t u J' p hu hσ' hJ2 h1
    linarith [mul_le_mul_of_nonneg_right hAu (sq_nonneg κ), mul_pos hc hm]
  refine ⟨mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2 ?_⟩
  by_contra! h2
  rw [max_lt_iff, div_lt_iff₀ (by positivity)] at h2
  obtain ⟨h3, h4⟩ := h' t ht 1 ⟨zero_le_one, le_rfl⟩ _ u J' p (by rw [one_smul]) hu hσ' hJ2 h1 h2.1
  have h5 := mul_le_mul_of_nonneg_left h4 hc'.le
  linarith [h2.2]

end BareCurves

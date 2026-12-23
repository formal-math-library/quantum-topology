/-
Coordinates around a square in which arcs leaving it are rays.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.PlaneShear

/-!
# Coordinates around a square

Around the square `[-1, 1]²` there are coordinates which map it to itself, send finitely many
transversal arcs leaving it through the bottom and the top to the rays through their ends, and
take all values in a disc as large as wished, however small the neighbourhood.

## Main results

* `DefectTQFT.Plane.exists_squareCoords`: the coordinates.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.Plane

/-- The square around the origin. -/
def closedSquare : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1

theorem isCompact_closedSquare : IsCompact closedSquare := isCompact_Icc.prod isCompact_Icc

/-- The factor of the inflation: `1` on the square. -/
def inflation (K : ℝ) (q : ℝ × ℝ) : ℝ :=
  1 + K * (expNegInvGlue (q.1 ^ 2 - 1) + expNegInvGlue (q.2 ^ 2 - 1))

variable {K : ℝ}

theorem contDiff_inflation (K : ℝ) : ContDiff ℝ ∞ (inflation K) :=
  contDiff_const.add (contDiff_const.mul
    ((expNegInvGlue.contDiff.comp ((contDiff_fst.pow 2).sub contDiff_const)).add
      (expNegInvGlue.contDiff.comp ((contDiff_snd.pow 2).sub contDiff_const))))

theorem one_le_inflation (hK : 0 ≤ K) (q : ℝ × ℝ) : 1 ≤ inflation K q :=
  le_add_of_nonneg_right (mul_nonneg hK (add_nonneg (expNegInvGlue.nonneg _)
    (expNegInvGlue.nonneg _)))

theorem inflation_of_mem {q : ℝ × ℝ} (hq : q ∈ closedSquare) : inflation K q = 1 := by
  have h : ∀ x ∈ Icc (-1 : ℝ) 1, expNegInvGlue (x ^ 2 - 1) = 0 := fun x hx =>
    expNegInvGlue.zero_of_nonpos (by nlinarith [hx.1, hx.2])
  rw [inflation, h _ hq.1, h _ hq.2]
  simp

/-- The factor increases along rays. -/
theorem inflation_le_smul (hK : 0 ≤ K) (q : ℝ × ℝ) {t : ℝ} (ht : 1 ≤ t) :
    inflation K q ≤ inflation K (t • q) := by
  have h : ∀ x : ℝ, expNegInvGlue (x ^ 2 - 1) ≤ expNegInvGlue ((t * x) ^ 2 - 1) := fun x =>
    expNegInvGlue.monotone (by nlinarith [mul_le_mul ht ht zero_le_one (by linarith), sq_nonneg x])
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (h q.1) (h q.2)) hK)

/-- The inflation is injective. -/
theorem injective_inflate (hK : 0 ≤ K) : Injective fun q => inflation K q • q := by
  intro q q' h
  wlog hle : inflation K q' ≤ inflation K q generalizing q q'
  · exact (this h.symm (not_le.1 hle).le).symm
  have h1 := zero_lt_one.trans_le (one_le_inflation hK q)
  have h2 := zero_lt_one.trans_le (one_le_inflation hK q')
  set t := inflation K q / inflation K q' with ht
  have hq' : q' = t • q := by
    rw [ht, div_eq_inv_mul, mul_smul]
    exact ((inv_smul_eq_iff₀ h2.ne').2 h).symm
  have h3 : inflation K q ≤ inflation K q' :=
    hq' ▸ inflation_le_smul hK q ((one_le_div h2).2 hle)
  have : t = 1 := by rw [ht, le_antisymm h3 hle, div_self h2.ne']
  rw [hq', this, one_smul]

/-- Its differentials are bijective. -/
theorem bijective_fderiv_inflate (hK : 0 ≤ K) (q : ℝ × ℝ) :
    Bijective (fderiv ℝ (fun q => inflation K q • q) q) := by
  set L := fderiv ℝ (inflation K) q
  have hd : HasFDerivAt (inflation K) L q :=
    (contDiff_inflation K).differentiable (by simp) q |>.hasFDerivAt
  have hf := hd.smul (hasFDerivAt_id q)
  rw [show (fun q => inflation K q • q) = inflation K • id from rfl, hf.fderiv]
  have hrad : 0 ≤ L q := by
    have hline : HasDerivAt (fun t : ℝ => inflation K (t • q)) (L q) 1 := by
      have h1 : HasFDerivAt (inflation K) L ((1 : ℝ) • q) := by rwa [one_smul]
      have h2 : HasDerivAt (fun t : ℝ => t • q) q 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const q
      exact h1.comp_hasDerivAt (1 : ℝ) h2
    refine ge_of_tendsto (hline.tendsto_slope.mono_left
      (nhdsWithin_mono (1 : ℝ) (s := Ioi 1) fun t (ht : 1 < t) => ht.ne')) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (1 : ℝ) < t := ht
    rw [slope_def_field, one_smul]
    exact div_nonneg (sub_nonneg.2 (inflation_le_smul hK q ht'.le)) (by linarith)
  have hinj : Injective
      (inflation K q • ContinuousLinearMap.id ℝ (ℝ × ℝ) + L.smulRight (id q)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, id_eq] at hv
    have h1 := zero_lt_one.trans_le (one_le_inflation hK q)
    have h2 : L (inflation K q • v + L v • q) = 0 := by rw [hv, map_zero]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
    have h3 : L v = 0 := by
      have : L v * (inflation K q + L q) = 0 := by linear_combination h2
      exact (mul_eq_zero.1 this).resolve_right (by linarith)
    rw [h3, zero_smul, add_zero] at hv
    exact (smul_eq_zero.1 hv).resolve_left h1.ne'
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (inflation K q •
    ContinuousLinearMap.id ℝ (ℝ × ℝ) + L.smulRight (id q)).toLinearMap)).1 hinj⟩

/-- **Coordinates around the square.**  The arcs are the graphs of `c i` near the heights `e i`;
one through the middle of a side is vertical over the square.  Inside any neighbourhood of the
square some coordinates take all values in the disc of radius `R`, map the square to itself,
keeping the sides of the vertical axis, and send the parts of the arcs outside the square exactly
to the parts of the rays through their ends outside it. -/
theorem exists_squareCoords {ι : Type*} [Finite ι] {e x : ι → ℝ} {c : ι → ℝ → ℝ}
    (he : ∀ i, e i = 1 ∨ e i = -1) (hx : ∀ i, x i ∈ Ioo (-1 : ℝ) 1)
    (hsep : ∀ i j, i ≠ j → e i = e j → x i ≠ x j) (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hce : ∀ i, c i (e i) = x i) (hline : ∀ i, x i = 0 → ∀ b ∈ Icc (-1 : ℝ) 1, c i b = 0)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hQO : closedSquare ⊆ O) {R : ℝ} (hR : 1 ≤ R) :
    ∃ (S : Set (ℝ × ℝ)) (Φ : ℝ × ℝ → ℝ × ℝ), IsOpen S ∧ closedSquare ⊆ S ∧ S ⊆ O ∧
      ContDiffOn ℝ ∞ Φ S ∧ InjOn Φ S ∧ (∀ q ∈ S, Bijective (fderiv ℝ Φ q)) ∧
      Icc (-R) R ×ˢ Icc (-R) R ⊆ Φ '' S ∧
      (∀ q ∈ S, Φ q ∈ closedSquare ↔ q ∈ closedSquare) ∧
      (∀ q ∈ closedSquare, (Φ q).2 = q.2 ∧ ((Φ q).1 = 0 ↔ q.1 = 0) ∧
        (0 < (Φ q).1 ↔ 0 < q.1) ∧ (q.1 = 0 → Φ q = q)) ∧
      ∀ i, ∀ q ∈ S, (1 ≤ q.2 * e i ∧ q.1 = c i q.2) ↔
        (1 ≤ (Φ q).2 * e i ∧ (Φ q).1 = x i * (e i * (Φ q).2)) := by
  classical
  cases nonempty_fintype ι
  set l : ι → ℝ → ℝ := fun i b => x i * (e i * b)
  have he2 : ∀ i, e i * e i = 1 := fun i => by rcases he i with h | h <;> simp [h]
  have hle : ∀ i, l i (e i) = x i := fun i => by simp [l, he2 i]
  -- the half width of the strips
  obtain ⟨d₀, hd₀, hd₀'⟩ : ∃ d > (0 : ℝ), ∀ i j, i ≠ j → e i = e j → d ≤ |x i - x j| := by
    obtain ⟨d, hd, hds⟩ := exists_separation x
    exact ⟨d, hd, fun i j hij hee => hds i j (hsep i j hij hee)⟩
  obtain ⟨ρ, hρ, hρd, hρx⟩ : ∃ ρ > (0 : ℝ), 2 * ρ ≤ d₀ ∧
      ∀ i, ρ ≤ 1 - |x i| ∧ (x i ≠ 0 → ρ ≤ |x i|) := by
    set S : Finset ℝ := (Finset.univ.image fun i => 1 - |x i|) ∪
      (((Finset.univ.filter fun i => x i ≠ 0)).image fun i => |x i|) ∪ {d₀ / 2}
    have hS : S.Nonempty := ⟨d₀ / 2, by simp [S]⟩
    refine ⟨S.min' hS, ?_, ?_, fun i => ⟨S.min'_le _ (by simp [S]), fun hi =>
      S.min'_le _ ?_⟩⟩
    · refine (S.lt_min'_iff hS).2 fun y hy => ?_
      simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton] at hy
      rcases hy with (⟨i, rfl⟩ | ⟨i, hi, rfl⟩) | rfl
      · linarith [abs_lt.2 ⟨(hx i).1, (hx i).2⟩]
      · exact abs_pos.2 hi
      · linarith
    · linarith [S.min'_le (d₀ / 2) (by simp [S])]
    · simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
  obtain ⟨H, H', hH, hH', hl, hr, hH2, hHm, hHfix, η, hη, hHc⟩ := exists_shear (e := e) (x := x)
    (c := c) (l := l) hc (fun i => contDiff_const.mul (contDiff_const.mul contDiff_id)) hce hle
    hρ fun i j hij hee => hρd.trans (hd₀' i j hij hee)
  -- over the square the shear keeps the square and the sides of the axis
  have hax : ∀ b ∈ Icc (-1 : ℝ) 1,
      H (1, b) = (1, b) ∧ H (-1, b) = (-1, b) ∧ H (0, b) = (0, b) := fun b hb => by
    refine ⟨hHfix _ fun i => Or.inr ?_, hHfix _ fun i => Or.inr ?_, hHfix _ fun i => ?_⟩
    · refine (hρx i).1.trans ((sub_le_sub_left (le_abs_self (x i)) 1).trans ?_)
      exact le_abs_self (1 - x i)
    · refine (hρx i).1.trans ((sub_le_sub_left (neg_abs_le (x i) |> neg_le.1) 1).trans ?_)
      show 1 - -x i ≤ |-1 - x i|
      linarith [neg_le_abs (-1 - x i)]
    · by_cases hi : x i = 0
      · refine Or.inl ?_
        show c i b = l i b
        rw [hline i hi b hb]
        simp [l, hi]
      · exact Or.inr (by simpa using (hρx i).2 hi)
  have hHQ : ∀ q, H q ∈ closedSquare ↔ q ∈ closedSquare := by
    rintro ⟨a, b⟩
    simp only [closedSquare, mem_prod, hH2]
    refine and_congr_left fun hb => ?_
    have h1 := congrArg Prod.fst (hax b hb).1
    have h2 := congrArg Prod.fst (hax b hb).2.1
    simp only [mem_Icc] at *
    constructor <;> intro h
    · exact ⟨(hHm b).le_iff_le.1 (h2.trans_le h.1), (hHm b).le_iff_le.1 (h.2.trans h1.ge)⟩
    · exact ⟨h2 ▸ (hHm b).monotone h.1, h1 ▸ (hHm b).monotone h.2⟩
  -- a small box in the neighbourhood
  obtain ⟨δ, hδ, hδO⟩ := isCompact_closedSquare.exists_thickening_subset_open
    (hO.preimage hH'.continuous) fun q hq => hQO ((hHQ (H' q)).1 (by rw [hr q]; exact hq))
  set ε := min (min δ η) 1 / 2 with hεdef
  have hε : 0 < ε := half_pos (lt_min (lt_min hδ hη) one_pos)
  have hεδ : ε < δ ∧ ε < η ∧ ε < 1 := by
    have := min_le_left (min δ η) 1; have := min_le_right (min δ η) 1
    have := min_le_left δ η; have := min_le_right δ η
    refine ⟨?_, ?_, ?_⟩ <;> rw [hεdef] <;> linarith
  set B : Set (ℝ × ℝ) := Ioo (-1 - ε) (1 + ε) ×ˢ Ioo (-1 - ε) (1 + ε)
  have hBO : B ⊆ H' ⁻¹' O := fun q hq => hδO <| by
    rw [Metric.mem_thickening_iff]
    refine ⟨(max (-1) (min q.1 1), max (-1) (min q.2 1)),
      ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩,
        le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩, ?_⟩
    have key : ∀ t ∈ Ioo (-1 - ε) (1 + ε), |t - max (-1) (min t 1)| ≤ ε := fun t ht => by
      rcases le_total t 1 with h | h
      · rw [min_eq_left h]
        rcases le_total t (-1) with h' | h'
        · rw [max_eq_left h', abs_le]; constructor <;> linarith [ht.1]
        · rw [max_eq_right h', sub_self, abs_zero]; exact hε.le
      · rw [min_eq_right h, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1), abs_le]
        constructor <;> linarith [ht.2]
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact (max_le (key _ hq.1) (key _ hq.2)).trans_lt hεδ.1
  set T := 1 + ε / 2 with hT
  obtain ⟨K, hK, hKR⟩ : ∃ K ≥ 0, R ≤ 1 + K * expNegInvGlue (T ^ 2 - 1) := by
    have h := expNegInvGlue.pos_of_pos (show 0 < T ^ 2 - 1 by nlinarith)
    exact ⟨R / expNegInvGlue (T ^ 2 - 1), div_nonneg (by linarith) h.le,
      by rw [div_mul_cancel₀ _ h.ne']; linarith⟩
  set Λ : ℝ × ℝ → ℝ × ℝ := fun q => inflation K q • q with hΛ
  have hΛs : ContDiff ℝ ∞ Λ := (contDiff_inflation K).smul contDiff_id
  have hΛfix : ∀ q ∈ closedSquare, Λ q = q := fun q hq => by
    simp [hΛ, inflation_of_mem hq]
  have hΛsq : ∀ q, Λ q ∈ closedSquare ↔ q ∈ closedSquare := fun q => by
    refine ⟨fun h => ?_, fun h => (hΛfix q h).symm ▸ h⟩
    exact injective_inflate hK (hΛfix _ h) ▸ h
  refine ⟨H ⁻¹' B, Λ ∘ H, (isOpen_Ioo.prod isOpen_Ioo).preimage hH.continuous, fun q hq => ?_,
    fun q hq => hl q ▸ hBO hq, (hΛs.comp hH).contDiffOn,
    ((injective_inflate hK).comp hl.injective).injOn, fun q _ => ?_, fun z hz => ?_,
    fun q _ => (hΛsq _).trans (hHQ q), fun q hq => ?_, fun i q hq => ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (hHQ q).2 hq
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rw [fderiv_comp q (hΛs.differentiable (by simp) _) (hH.differentiable (by simp) q)]
    refine (bijective_fderiv_inflate hK _).comp ?_
    have h1 : (fderiv ℝ H' (H q)).comp (fderiv ℝ H q) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      rw [← fderiv_comp q (hH'.differentiable (by simp) _) (hH.differentiable (by simp) q),
        show H' ∘ H = id from funext hl, fderiv_id]
    have hinj : Injective (fderiv ℝ H q) := fun v w h => by
      have e1 := DFunLike.congr_fun h1 v
      have e2 := DFunLike.congr_fun h1 w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
      rw [← e1, ← e2, h]
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ H q).toLinearMap)).1 hinj⟩
  · -- all values are taken
    suffices h : ∃ p ∈ B, Λ p = z by
      obtain ⟨p, hp, rfl⟩ := h
      exact ⟨H' p, show H (H' p) ∈ B by rwa [hr p], congrArg Λ (hr p)⟩
    by_cases hzQ : z ∈ closedSquare
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hzQ
      exact ⟨z, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
        hΛfix z ⟨⟨h1, h2⟩, h3, h4⟩⟩
    set m := max |z.1| |z.2|
    have hm1 : 1 < m := by
      by_contra hn
      exact hzQ ⟨abs_le.1 ((le_max_left _ _).trans (not_lt.1 hn)),
        abs_le.1 ((le_max_right _ _).trans (not_lt.1 hn))⟩
    have hmR : m ≤ R := max_le (abs_le.2 hz.1) (abs_le.2 hz.2)
    set t₁ := T / m
    have ht₁ : 0 < t₁ := div_pos (by linarith) (by linarith)
    have htm : t₁ * m = T := div_mul_cancel₀ _ (by linarith)
    have h1 : (1 : ℝ) ≤ t₁ * inflation K (t₁ • z) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (show R ≤ inflation K (t₁ • z) from
        hKR.trans ?_) ht₁.le)
      · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        nlinarith
      · refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hK)
        have key : ∀ w : ℝ, |w| = m →
            expNegInvGlue (T ^ 2 - 1) = expNegInvGlue ((t₁ * w) ^ 2 - 1) := fun w hw => by
          rw [mul_pow t₁, ← sq_abs w, hw, ← mul_pow, htm]
        rcases max_choice |z.1| |z.2| with h | h
        · exact (key _ h.symm).trans_le (le_add_of_nonneg_right (expNegInvGlue.nonneg _))
        · exact (key _ h.symm).trans_le (le_add_of_nonneg_left (expNegInvGlue.nonneg _))
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc (f := fun t : ℝ => t * inflation K (t • z)) ht₁.le
      (continuous_id.mul ((contDiff_inflation K).continuous.comp
        (continuous_id.smul continuous_const))).continuousOn
      (show (1 : ℝ) ∈ Icc _ _ from ⟨by simp, h1⟩)
    refine ⟨t • z, ⟨?_, ?_⟩, ?_⟩
    · have := (mul_le_mul_of_nonneg_left (le_max_left |z.1| |z.2|) ht.1).trans
        ((mul_le_mul_of_nonneg_right ht.2 (by linarith)).trans_eq htm)
      rw [← abs_of_nonneg ht.1, ← abs_mul] at this
      obtain ⟨a1, a2⟩ := abs_le.1 this
      constructor <;> simp only [Prod.smul_fst, smul_eq_mul] <;> linarith
    · have := (mul_le_mul_of_nonneg_left (le_max_right |z.1| |z.2|) ht.1).trans
        ((mul_le_mul_of_nonneg_right ht.2 (by linarith)).trans_eq htm)
      rw [← abs_of_nonneg ht.1, ← abs_mul] at this
      obtain ⟨a1, a2⟩ := abs_le.1 this
      constructor <;> simp only [Prod.smul_snd, smul_eq_mul] <;> linarith
    · show inflation K (t • z) • (t • z) = z
      rw [smul_smul, mul_comm, show t * inflation K (t • z) = 1 from e, one_smul]
  · -- over the square
    have hHq := (hHQ q).2 hq
    simp only [comp_apply]
    rw [hΛfix _ hHq]
    obtain ⟨a, b⟩ := q
    have h0 := congrArg Prod.fst (hax b hq.2).2.2
    refine ⟨hH2 _, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
    · exact (hHm b).injective (h.trans h0.symm)
    · simp only at h; subst h; exact h0
    · exact (hHm b).lt_iff_lt.1 (h0.trans_lt h)
    · simpa [h0] using hHm b h
    · simp only at h; subst h; exact (hax b hq.2).2.2
  · -- the arcs
    obtain ⟨a, b⟩ := q
    obtain ⟨hqa, hqb⟩ : H (a, b) ∈ B := hq
    have hsnd : (H (a, b)).2 = b := hH2 _
    rw [hsnd] at hqb
    have hinf := one_le_inflation hK (H (a, b))
    simp only [comp_apply, hΛ, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, hsnd]
    constructor
    · rintro ⟨h1, h2⟩
      have hbe : |b - e i| < η := by
        rcases he i with h | h <;> rw [h] at h1 ⊢ <;> rw [abs_lt] <;>
          constructor <;> linarith [hqb.1, hqb.2, hεδ.2.1]
      have hinf' := one_le_inflation hK (H (c i b, b))
      rw [h2, congrArg Prod.fst (hHc i b hbe)]
      exact ⟨by nlinarith, by simp only [l]; ring⟩
    · rintro ⟨h1, h2⟩
      have h3 : (H (a, b)).1 = x i * (e i * b) :=
        mul_left_cancel₀ (show inflation K (H (a, b)) ≠ 0 by linarith) (by rw [h2]; ring)
      have h4 : 1 ≤ b * e i := by
        by_contra hn
        have hb0 : 0 < b * e i := by
          by_contra hb0
          nlinarith [mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ inflation K (H (a, b)) by
            linarith) (not_lt.1 hb0)]
        have hQ : H (a, b) ∈ closedSquare := by
          refine ⟨?_, ?_⟩
          · rw [h3, mem_Icc, ← abs_le, abs_mul]
            exact mul_le_one₀ (abs_lt.2 ⟨(hx i).1, (hx i).2⟩).le (abs_nonneg _)
              (by rw [mul_comm, abs_of_pos hb0]; linarith)
          · rw [hsnd]
            rcases he i with h | h <;> rw [h] at hb0 hn <;> constructor <;> linarith
        rw [inflation_of_mem hQ, one_mul] at h1
        exact hn h1
      have hbe : |b - e i| < η := by
        rcases he i with h | h <;> rw [h] at h4 ⊢ <;> rw [abs_lt] <;>
          constructor <;> linarith [hqb.1, hqb.2, hεδ.2.1]
      refine ⟨h4, ?_⟩
      have h5 : H (a, b) = H (c i b, b) := by rw [hHc i b hbe]; exact Prod.ext h3 hsnd
      exact congrArg Prod.fst (hl.injective h5)

end DefectTQFT.Plane

end

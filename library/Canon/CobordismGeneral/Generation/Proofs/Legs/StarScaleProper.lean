import Canon.CobordismGeneral.Generation.Proofs.Legs.StarScale

/-!
# Scaled times are proper

Over squeezed intervals and a compact set of scales in `[0, 1]` and factors at least one the
scaled points lie over a compact set of the given times, as the old times are convex combinations
of the new ones and those of the axis.  So the parts scaled across the axis are bounded, and as
the rows and the scaled last time see every direction across the axis, so are the new coordinates,
down to scale zero.

## Main results

* `CobordismGeneral.Generation.IsAxisPatch.isCompact_scaledTimes`: properness.
-/

open Set Filter Function Canon.Bordism CobordismLow CobordismLow.Sites
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {j : ℕ}

/-- A vector without rows and without a part along the axis lives on one side of it. -/
theorem before_or_after_of_rowPart_eq_zero (p : Fin (j + 2)) {v : Coord (j + 2)}
    (hv : rowPart p v = 0) : (∀ i, i < p → v i = 0) ∨ ∀ i, p < i → v i = 0 := by
  rcases Nat.lt_or_ge j (p : ℕ) with hp | hp
  · refine Or.inr fun i hi ↦ ?_
    have := Fin.lt_def.1 hi
    omega
  · refine Or.inl fun i hi ↦ ?_
    have hi' := Fin.lt_def.1 hi
    have e := congrFun hv (⟨i + j - p, by omega⟩ : Fin (j + 2))
    rw [rowPart_apply p (show (i : ℕ) + j - p < j by omega)
      (show j ≤ (i : ℕ) + j - p + p by omega), Pi.zero_apply] at e
    exact (congrArg v (Fin.ext (show (i : ℕ) + j - p + p - j = i by omega))).symm.trans e

variable {P : Type} [TopologicalSpace P] [T2Space P] {k : Fin (j + 2) → ℕ}

namespace IsAxisPatch

variable {p : Fin (j + 2)} {B D : MovingGrid P k} {dom : Set (Coord (j + 2) × P)}
  {T : Coord (j + 2) × P → Coord (j + 2)} {F : Coord (j + 2) × P → ℝ}
  (h : IsAxisPatch p B dom T F) (hD : IsAxisSqueeze p B D dom F)

omit [T2Space P] in
include h in
/-- The times of a scaled point are combinations of the scaled times and the times of the axis. -/
theorem time_axisScale {q : Coord (j + 2) × P × ℝ × ℝ} (hq : q ∈ scaledDom p dom)
    (hc : q.2.2.2 ≠ 0) :
    let t := scaledTimes p T F q
    let a := T (Pi.single p (q.1 p), q.2.1)
    T (axisScale p q.2.2.1 q.1, q.2.1) = fun r ↦
      if r = Fin.last (j + 1) then
        a r + q.2.2.1 ^ 2 / q.2.2.2 * (t r - a r)
      else if (r : ℕ) < j ∧ j ≤ (r : ℕ) + p then a r + q.2.2.1 * (t r - a r) else t r := by
  intro t a
  ext r
  obtain ⟨u, s, l, c⟩ := q
  rcases eq_or_ne r (Fin.last (j + 1)) with rfl | hr
  · rw [if_pos rfl, h.last _ hq.2]
    simp only [t, a, scaledTimes_last, h.last _ hq.1]
    have hsq := sq_mul_axisZoom p h.smooth_func h.isAxisFunction u s l
    have hc' : c ≠ 0 := hc
    field_simp
    linear_combination -hsq * c
  · rw [if_neg hr]
    by_cases hrow : (r : ℕ) < j ∧ j ≤ (r : ℕ) + p
    · rw [if_pos hrow, h.row _ hq.2 (by simpa using hq.1) r hrow.1 hrow.2]
      simp only [t, a, h.scaledTimes_row hq hrow.1 hrow.2, rowPart_axisScale, axisScale_self,
        Pi.smul_apply, smul_eq_mul]
      ring
    · rw [if_neg hrow]
      simp [t, scaledTimes_of_ne hr, rowPart_of_not p hrow]

omit [T2Space P] in
include hD in
/-- A time of the span before the last has the axis in the domain. -/
theorem axis_mem_of_mem_span {s : P} {t : Coord (j + 2)} (ht : t ∈ D.span s) :
    (Pi.single p (t (Fin.last j).castSucc), s) ∈ dom :=
  hD.axis_mem s _ ⟨(ht _).1.le, (ht _).2.le⟩

include h hD

omit [T2Space P] in
/-- Combinations of times in the span and times of the axis lie in the given span. -/
theorem combination_mem_span {s : P} {t : Coord (j + 2)} (ht : t ∈ D.span s) {l c : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) (hc : 1 ≤ c) :
    (fun r ↦
      if r = Fin.last (j + 1) then
        T (Pi.single p (t (Fin.last j).castSucc), s) r +
          l ^ 2 / c * (t r - T (Pi.single p (t (Fin.last j).castSucc), s) r)
      else if (r : ℕ) < j ∧ j ≤ (r : ℕ) + p then
        T (Pi.single p (t (Fin.last j).castSucc), s) r +
          l * (t r - T (Pi.single p (t (Fin.last j).castSucc), s) r)
      else t r) ∈ B.span s := fun r ↦ by
  have hta : ∀ r, t r ∈ Ioo (B.lo r 0 s) (B.hi r (Fin.last _) s) := fun r ↦
    ⟨(hD.span_subset r s).1.trans_lt (ht r).1, (ht r).2.trans_le (hD.span_subset r s).2⟩
  have ha := h.mem_span _ (axis_mem_of_mem_span hD ht)
  have hlc : l ^ 2 / c ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_one (by linarith)]
    nlinarith [hl.1, hl.2]⟩
  have key : ∀ θ ∈ Icc (0 : ℝ) 1, T (Pi.single p (t (Fin.last j).castSucc), s) r +
      θ * (t r - T (Pi.single p (t (Fin.last j).castSucc), s) r) ∈
        Ioo (B.lo r 0 s) (B.hi r (Fin.last _) s) := fun θ hθ ↦
    (convex_Ioo _ _).add_smul_sub_mem (ha r) (hta r) hθ
  dsimp only
  split_ifs
  · exact key _ hlc
  · exact key _ hl
  · exact hta r

omit [T2Space P] hD in
/-- The zoom and the rows see every unit vector across the axis. -/
theorem abs_axisZoom_add_norm_rowPart_pos (X ρ : ℝ) (s : P) {w : Coord (j + 2)} (hwp : w p = 0)
    (hw : w ≠ 0) :
    0 < |axisZoom p F (Pi.single p X + w, s, ρ)| + ‖rowPart p w‖ := by
  refine lt_of_le_of_ne (by positivity) fun e ↦ ?_
  obtain ⟨e₁, e₂⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (norm_nonneg _)).1 e.symm
  have hne : axisCross p ((Pi.single p X : Coord (j + 2)) + w) ≠ 0 := by
    rwa [map_add, axisCross_single, zero_add, axisCross_eq_self p hwp]
  rcases before_or_after_of_rowPart_eq_zero p (norm_eq_zero.1 e₂) with hb | hb
  · exact (axisZoom_pos p h.smooth_func h.isAxisFunction
      (fun i hi ↦ by simpa [hi.ne] using hb i hi) hne).ne' (abs_eq_zero.1 e₁)
  · exact (axisZoom_neg p h.smooth_func h.isAxisFunction
      (fun i hi ↦ by simpa [hi.ne'] using hb i hi) hne).ne (abs_eq_zero.1 e₁)

omit [T2Space P] hD in
/-- Over compact sets of points of the axis and of radii the zoom and the rows are bounded below
on the unit vectors across the axis. -/
theorem exists_le_abs_axisZoom_add_norm_rowPart {A : Set (Coord (j + 2) × P)} (hA : IsCompact A)
    (haxis : ∀ z ∈ A, ∃ X, z.1 = Pi.single p X) {I : Set ℝ} (hI : IsCompact I) :
    ∃ μ > 0, ∀ z ∈ A, ∀ ρ ∈ I, ∀ w : Coord (j + 2), w p = 0 → ‖w‖ = 1 →
      μ ≤ |axisZoom p F (z.1 + w, z.2, ρ)| + ‖rowPart p w‖ := by
  set W : Set (Coord (j + 2) × (Coord (j + 2) × P) × ℝ) :=
    ({w | w p = 0} ∩ Metric.sphere 0 1) ×ˢ (A ×ˢ I)
  have hWc : IsCompact W := ((isCompact_sphere _ _).inter_left
    (isClosed_eq (continuous_apply p) continuous_const)).prod (hA.prod hI)
  have hZ : Continuous (axisZoom p F) :=
    continuousOn_univ.1 (isSmoothAlongFibres_axisZoom p h.smooth_func).continuousOn
  obtain ⟨μ, hμ, hμW⟩ := hWc.exists_forall_le' (a := 0)
    (f := fun z ↦ |axisZoom p F (z.2.1.1 + z.1, z.2.1.2, z.2.2)| + ‖rowPart p z.1‖)
    (by fun_prop) fun z hz ↦ by
      obtain ⟨X, hX⟩ := haxis _ hz.2.1
      rw [hX]
      exact h.abs_axisZoom_add_norm_rowPart_pos _ _ _ hz.1.1
        (ne_zero_of_mem_unit_sphere ⟨z.1, hz.1.2⟩)
  exact ⟨μ, hμ, fun z hz ρ hρ w hwp hw ↦
    hμW (w, z, ρ) ⟨⟨hwp, mem_sphere_zero_iff_norm.2 hw⟩, hz, hρ⟩⟩

omit [T2Space P] hD in
/-- Bounded scaled times, less those of the axis, bound the part across the axis where zoom and
rows are bounded below on unit vectors. -/
theorem norm_axisCross_le {u : Coord (j + 2)} {s : P} {l c M μ : ℝ}
    (hq : (u, s, l, c) ∈ scaledDom p dom) (hc : 1 ≤ c) (hμ : 0 < μ)
    (hd : ∀ r, |scaledTimes p T F (u, s, l, c) r - T (Pi.single p (u p), s) r| ≤ M)
    (hlow : ∀ w : Coord (j + 2), w p = 0 → ‖w‖ = 1 →
      μ ≤ |axisZoom p F (Pi.single p (u p) + w, s, l * ‖axisCross p u‖)| + ‖rowPart p w‖) :
    ‖axisCross p u‖ ≤ max 1 (2 * M / μ) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hd p)
  rcases le_or_gt ‖axisCross p u‖ 1 with hn | hn
  · exact hn.trans (le_max_left _ _)
  refine le_max_of_le_right ?_
  set n := ‖axisCross p u‖
  set w := n⁻¹ • axisCross p u
  have hn₀ : 0 < n := one_pos.trans hn
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, n, inv_mul_cancel₀ hn₀.ne']
  have hwp : w p = 0 := by simp [w]
  have hu : axisScale p n (Pi.single p (u p) + w) = u := by
    have e : n • w = axisCross p u := smul_inv_smul₀ hn₀.ne' _
    rw [axisScale_apply, map_add, axisCross_single, zero_add, axisCross_eq_self p hwp, e,
      Pi.add_apply, Pi.single_eq_same, hwp, add_zero, single_add_axisCross]
  have hz : n ^ 2 * |axisZoom p F (Pi.single p (u p) + w, s, l * n)| ≤ M := by
    have e := axisZoom_axisScale p h.smooth_func (Pi.single p (u p) + w) s l n
    rw [hu] at e
    have h' := hd (Fin.last (j + 1))
    rw [scaledTimes_last, h.last _ hq.1] at h'
    simp only [add_sub_cancel_left, abs_mul] at h'
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg n)] at h'
    have hc₁ : 1 ≤ |c| := hc.trans (le_abs_self c)
    nlinarith [mul_nonneg (sub_nonneg.2 hc₁) (mul_nonneg (sq_nonneg n)
      (abs_nonneg (axisZoom p F (Pi.single p (u p) + w, s, l * n))))]
  have hr : n * ‖rowPart p w‖ ≤ M := by
    have e : n • rowPart p w = rowPart p u := by
      rw [← map_smul]
      refine rowPart_congr p fun i hi ↦ ?_
      simp [w, axisCross_apply, hi.ne, mul_inv_cancel_left₀ hn₀.ne']
    rw [← Real.norm_of_nonneg hn₀.le, ← norm_smul, e]
    refine (pi_norm_le_iff_of_nonneg hM).2 fun r ↦ ?_
    by_cases hrow : (r : ℕ) < j ∧ j ≤ (r : ℕ) + p
    · have h' := hd r
      rwa [h.scaledTimes_row hq hrow.1 hrow.2, add_sub_cancel_right, ← Real.norm_eq_abs] at h'
    · simpa [rowPart_of_not p hrow] using hM
  rw [le_div_iff₀ hμ]
  nlinarith [mul_le_mul_of_nonneg_left (hlow w hwp hw) hn₀.le,
    mul_nonneg (mul_nonneg hn₀.le (sub_nonneg.2 hn.le))
      (abs_nonneg (axisZoom p F (Pi.single p (u p) + w, s, l * n)))]

omit [T2Space P] hD in
/-- The points whose scaled times lie in a closed set and which lie over closed sets of the
domain form a closed set. -/
theorem isClosed_scaledTimes_preimage {C₀ A : Set (Coord (j + 2) × P)} (hC₀ : IsClosed C₀)
    (hA : IsClosed A) (hC₀d : C₀ ⊆ dom) (hAd : A ⊆ dom)
    {K : Set (Coord (j + 2) × P × ℝ × ℝ)} (hK : IsClosed K)
    (hmem : ∀ q ∈ scaledDom p dom, (scaledTimes p T F q, q.2) ∈ K →
      (axisScale p q.2.2.1 q.1, q.2.1) ∈ C₀ ∧ (Pi.single p (q.1 p), q.2.1) ∈ A) :
    IsClosed {q | q ∈ scaledDom p dom ∧ (scaledTimes p T F q, q.2) ∈ K} := by
  have hSc : Continuous fun q : Coord (j + 2) × P × ℝ × ℝ ↦
      (axisScale p q.2.2.1 q.1, q.2.1) := by
    refine Continuous.prodMk ?_ (continuous_fst.comp continuous_snd)
    change Continuous fun q : Coord (j + 2) × P × ℝ × ℝ ↦
      axisPart p q.1 + q.2.2.1 • axisCross p q.1
    fun_prop
  have hE : IsClosed {q : Coord (j + 2) × P × ℝ × ℝ |
      (axisScale p q.2.2.1 q.1, q.2.1) ∈ C₀ ∧ (Pi.single p (q.1 p), q.2.1) ∈ A} :=
    (hC₀.preimage hSc).inter (hA.preimage
      (((continuous_single p).comp ((continuous_apply p).comp continuous_fst)).prodMk
        (continuous_fst.comp continuous_snd)))
  have e : {q | q ∈ scaledDom p dom ∧ (scaledTimes p T F q, q.2) ∈ K} =
      {q : Coord (j + 2) × P × ℝ × ℝ |
        (axisScale p q.2.2.1 q.1, q.2.1) ∈ C₀ ∧ (Pi.single p (q.1 p), q.2.1) ∈ A} ∩
        (fun q ↦ (scaledTimes p T F q, q.2)) ⁻¹' K :=
    Set.ext fun q ↦ ⟨fun hq ↦ ⟨hmem q hq.1 hq.2, hq.2⟩,
      fun hq ↦ ⟨⟨hAd hq.1.2, hC₀d hq.1.1⟩, hq.2⟩⟩
  rw [e]
  exact ((h.isSmoothAlongFibres_scaledTimes.continuousOn.mono fun q hq ↦
    ⟨hAd hq.2, hC₀d hq.1⟩).prodMk continuousOn_snd).preimage_isClosed_of_isClosed hE hK

/-- **Properness**: over a compact set of times in the squeezed span, with scales in `[0, 1]` and
factors at least one, the coordinates form a compact set, down to scale zero. -/
theorem isCompact_scaledTimes {K : Set (Coord (j + 2) × P × ℝ × ℝ)} (hK : IsCompact K)
    (hspan : ∀ q ∈ K, q.1 ∈ D.span q.2.1) (hl : ∀ q ∈ K, q.2.2.1 ∈ Icc (0 : ℝ) 1)
    (hc : ∀ q ∈ K, 1 ≤ q.2.2.2) :
    IsCompact {q | q ∈ scaledDom p dom ∧ (scaledTimes p T F q, q.2) ∈ K} := by
  set pen := (Fin.last j).castSucc
  -- the compact set of the axis and that of the scaled points
  set ax := fun q : Coord (j + 2) × P × ℝ × ℝ ↦
    ((Pi.single p (q.1 pen) : Coord (j + 2)), q.2.1) with hax
  have hAdom : ax '' K ⊆ dom := image_subset_iff.2 fun q hq ↦ axis_mem_of_mem_span hD (hspan q hq)
  have hcax : Continuous ax :=
    ((continuous_single p).comp ((continuous_apply pen).comp continuous_fst)).prodMk
      (continuous_fst.comp continuous_snd)
  have hA : IsCompact (ax '' K) := hK.image hcax
  have hTax : ContinuousOn (fun q ↦ T (ax q)) K :=
    h.smooth.continuousOn.comp hcax.continuousOn fun q hq ↦ hAdom (mem_image_of_mem ax hq)
  set old := fun q : Coord (j + 2) × P × ℝ × ℝ ↦ (fun r ↦
    if r = Fin.last (j + 1) then T (ax q) r + q.2.2.1 ^ 2 / q.2.2.2 * (q.1 r - T (ax q) r)
    else if (r : ℕ) < j ∧ j ≤ (r : ℕ) + p then T (ax q) r + q.2.2.1 * (q.1 r - T (ax q) r)
    else q.1 r, q.2.1) with hold
  have hK₀ : IsCompact (old '' K) := hK.image_of_continuousOn <|
    (continuousOn_pi.2 fun r ↦ by
      have hr : ContinuousOn (fun q ↦ T (ax q) r) K := continuousOn_pi.1 hTax r
      have hq : ContinuousOn (fun q : Coord (j + 2) × P × ℝ × ℝ ↦ q.1 r) K := by fun_prop
      have hdiv : ContinuousOn (fun q : Coord (j + 2) × P × ℝ × ℝ ↦ q.2.2.1 ^ 2 / q.2.2.2) K :=
        ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq ↦ by linarith [hc q hq]
      have hθ : ContinuousOn (fun q : Coord (j + 2) × P × ℝ × ℝ ↦ q.2.2.1) K := by fun_prop
      split_ifs
      · exact hr.add (hdiv.mul (hq.sub hr))
      · exact hr.add (hθ.mul (hq.sub hr))
      · exact hq).prodMk (by fun_prop)
  have hC₀ : IsCompact {z | z ∈ dom ∧ (T z, z.2) ∈ old '' K} := h.proper _ hK₀ <|
    forall_mem_image.2 fun q hq ↦ h.combination_mem_span hD (hspan q hq) (hl q hq) (hc q hq)
  set C₀ := {z | z ∈ dom ∧ (T z, z.2) ∈ old '' K}
  set A := ax '' K
  set S := {q | q ∈ scaledDom p dom ∧ (scaledTimes p T F q, q.2) ∈ K}
  have hmem : ∀ q ∈ S, (axisScale p q.2.2.1 q.1, q.2.1) ∈ C₀ ∧
      (Pi.single p (q.1 p), q.2.1) ∈ A := fun q hq ↦ by
    have hpen := h.scaledTimes_pen hq.1
    refine ⟨⟨hq.1.2, _, hq.2, Prod.ext ?_ rfl⟩, _, hq.2, by simp only [ax, pen, hpen]⟩
    rw [h.time_axisScale hq.1 (by linarith [hc _ hq.2])]
    simp only [old, ax, pen, hpen]
  have hclosed : IsClosed S := h.isClosed_scaledTimes_preimage hC₀.isClosed hA.isClosed
    (fun _ hz ↦ hz.1) hAdom hK.isClosed fun q h₁ h₂ ↦ hmem q ⟨h₁, h₂⟩
  -- bounds
  obtain ⟨R₀, hR₀⟩ := hC₀.exists_bound_of_continuousOn
    (f := fun z ↦ axisCross p z.1) (by fun_prop)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun q ↦ q.1 - T (ax q))
    (continuousOn_fst.sub hTax)
  obtain ⟨R₁, hR₁⟩ := hK.exists_bound_of_continuousOn (f := fun q ↦ q.1) continuousOn_fst
  obtain ⟨μ, hμ, hμW⟩ := h.exists_le_abs_axisZoom_add_norm_rowPart hA
    (forall_mem_image.2 fun q _ ↦ ⟨q.1 pen, rfl⟩) (isCompact_Icc (a := (0 : ℝ)) (b := R₀))
  have hbound : ∀ q ∈ S, ‖q.1‖ ≤ |R₁| + max 1 (2 * |M| / μ) := by
    rintro ⟨u, s, l, c⟩ hq
    have hpen := h.scaledTimes_pen hq.1
    have hX : |u p| ≤ |R₁| := by
      have h' := (norm_le_pi_norm _ pen).trans ((hR₁ _ hq.2).trans (le_abs_self R₁))
      simp only [pen, hpen, Real.norm_eq_abs] at h'
      exact h'
    have hsplit : ‖u‖ ≤ |u p| + ‖axisCross p u‖ := by
      conv_lhs => rw [← single_add_axisCross p u]
      refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
      rw [Pi.norm_single, Real.norm_eq_abs]
    refine hsplit.trans (add_le_add hX (h.norm_axisCross_le hq.1 (hc _ hq.2) hμ (fun r ↦ ?_)
      fun w hwp hw ↦ hμW (Pi.single p (u p), s) (hmem _ hq).2 _
        ⟨mul_nonneg (hl _ hq.2).1 (norm_nonneg _), ?_⟩ w hwp hw))
    · have h' := (norm_le_pi_norm _ r).trans ((hM _ hq.2).trans (le_abs_self M))
      rwa [Pi.sub_apply, show ax (scaledTimes p T F (u, s, l, c), s, l, c) =
        (Pi.single p (u p), s) from congrArg (fun X ↦ ((Pi.single p X : Coord (j + 2)), s)) hpen,
        Real.norm_eq_abs] at h'
    · have h' := hR₀ _ (hmem _ hq).1
      rwa [axisCross_axisScale, norm_smul, Real.norm_of_nonneg (hl _ hq.2).1] at h'
  refine ((isCompact_closedBall (0 : Coord (j + 2)) (|R₁| + max 1 (2 * |M| / μ))).prod
    (hK.image continuous_snd)).of_isClosed_subset hclosed fun q hq ↦
      ⟨mem_closedBall_zero_iff.2 (hbound q hq), _, hq.2, rfl⟩

end IsAxisPatch

end CobordismGeneral.Generation

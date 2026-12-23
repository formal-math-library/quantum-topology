import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.FaceTurn

/-!
# The slots in the boundary of a cone and their common reflection

The centres of the four slots lie on the circle of radius `1/3` in the bottom of the boundary of
a cone.  So one circle about the middle meets the four slot circles orthogonally, and the
inversion in it, continued over the side, is a reflection of the boundary of the cone that keeps
each slot disc and its circle.

## Main definitions

* `Canon.CraneYetter.slotDisc`, `slotOpenDisc`: the discs of the slots;
* `Canon.CraneYetter.slotHoles`: the boundary of the cone less the open discs of some slots;
* `Canon.CraneYetter.coneFlip`: the reflection.

## Main results

* `Canon.CraneYetter.coneFlip_coneFlip`, `continuousOn_coneFlip`, `keepsSlot_coneFlip`.
-/

open Set Metric
open scoped ComplexConjugate

noncomputable section

namespace Canon.CraneYetter

/-- The square of the radius of the circle orthogonal to the circles of the slots. -/
def orthoSq : ℝ := 609 / 5625

/-- The closed disc of a slot in the bottom of the boundary of a cone. -/
def slotDisc (m : Fin 4) : Set (ℂ × ℝ) := {x | x.2 = -1 ∧ ‖x.1 - slotPoint m 0‖ ≤ 4 / 75}

/-- The open disc of a slot. -/
def slotOpenDisc (m : Fin 4) : Set (ℂ × ℝ) := {x | x.2 = -1 ∧ ‖x.1 - slotPoint m 0‖ < 4 / 75}

/-- The boundary of the cone less the open discs of the slots in `S`. -/
def slotHoles (S : Finset (Fin 4)) : Set (ℂ × ℝ) :=
  {x | x ∈ coneBoundaryModel false ∧ ∀ m ∈ S, x ∉ slotOpenDisc m}

theorem slotPoint_eq (m : Fin 4) (e : ℂ) :
    slotPoint m e = slotPoint m 0 + (4 / 75 : ℝ) • e := by
  apply Complex.ext <;> simp [slotPoint, tubeRadius] <;> ring

theorem normSq_slotPoint_zero (m : Fin 4) : Complex.normSq (slotPoint m 0) = 1 / 9 := by
  have h := (strandPlace_circle m).2
  simp only [slotPoint, Complex.normSq_apply, Complex.zero_re, Complex.zero_im, mul_zero, add_zero]
  linear_combination (40 / 3) ^ 2 * h

theorem norm_slotPoint_zero (m : Fin 4) : ‖slotPoint m 0‖ = 1 / 3 := by
  rw [Complex.norm_def, normSq_slotPoint_zero,
    show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The discs of two slots are apart. -/
theorem eq_of_mem_slotDisc {m n : Fin 4} {x : ℂ × ℝ} (hm : x ∈ slotDisc m) (hn : x ∈ slotDisc n) :
    m = n := by
  by_contra hne
  have hmn : |(slotPoint m 0).re - (slotPoint n 0).re| ≤ 4 / 75 + 4 / 75 := by
    refine (Complex.abs_re_le_norm (slotPoint m 0 - slotPoint n 0)).trans ?_
    refine (norm_sub_le_norm_sub_add_norm_sub _ x.1 _).trans (add_le_add ?_ hn.2)
    rw [norm_sub_rev]
    exact hm.2
  obtain ⟨h1, h2⟩ := abs_le.1 hmn
  revert h1 h2
  fin_cases m <;> fin_cases n <;>
    first
    | exact absurd rfl hne
    | (simp [slotPoint, strandPlace]; norm_num)

theorem mem_cone_bottom {z : ℂ} :
    (z, (-1 : ℝ)) ∈ coneBoundaryModel false ↔ ‖z‖ ≤ 1 / 2 := by
  simp only [coneBoundaryModel, sideSign, cond_false, mem_ofPred_eq]
  constructor
  · rintro ⟨h, -, -⟩; linarith
  · exact fun h => ⟨by linarith, by norm_num, .inr (by norm_num)⟩

/-- A point of the boundary of the cone is in the bottom or on the side. -/
theorem mem_cone_cases {x : ℂ × ℝ} (hx : x ∈ coneBoundaryModel false) :
    ‖x.1‖ ≤ 1 / 2 ∧ (x.2 = -1 ∨ x.2 = -‖x.1‖ - 1 / 2) := by
  simp only [coneBoundaryModel, sideSign, cond_false, mem_ofPred_eq] at hx
  obtain ⟨h1, h2, h3 | h3⟩ := hx
  · exact ⟨by linarith, .inr (by linarith)⟩
  · exact ⟨by linarith, .inl (by linarith)⟩

theorem mem_cone_side {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    (u, -‖u‖ - 1 / 2) ∈ coneBoundaryModel false := by
  simp only [coneBoundaryModel, sideSign, cond_false, mem_ofPred_eq]
  exact ⟨by linarith, by linarith, .inl (by ring)⟩

theorem slotDisc_subset (m : Fin 4) :
    slotDisc m ⊆
      {x | x ∈ coneBoundaryModel false ∧ x.2 = -1 ∧ 7 / 25 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 29 / 75} := by
  rintro ⟨z, y⟩ ⟨hy : y = -1, hz : ‖z - slotPoint m 0‖ ≤ 4 / 75⟩
  subst hy
  have h1 := abs_norm_sub_norm_le z (slotPoint m 0)
  rw [norm_slotPoint_zero, abs_le] at h1
  exact ⟨mem_cone_bottom.2 (by linarith), rfl, by linarith, by linarith⟩

/-- The points of the disc of a slot are those of `slotPoint`. -/
theorem mem_slotDisc_iff {m : Fin 4} {x : ℂ × ℝ} :
    x ∈ slotDisc m ↔ ∃ e : ℂ, ‖e‖ ≤ 1 ∧ x = (slotPoint m e, -1) := by
  constructor
  · rintro ⟨hy, hz⟩
    refine ⟨(75 / 4 : ℝ) • (x.1 - slotPoint m 0), ?_, Prod.ext ?_ hy⟩
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    · rw [slotPoint_eq, smul_smul, show (4 / 75 : ℝ) * (75 / 4) = 1 by norm_num, one_smul,
        add_sub_cancel]
  · rintro ⟨e, he, rfl⟩
    refine ⟨rfl, ?_⟩
    rw [slotPoint_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith

theorem mem_slotOpenDisc_iff {m : Fin 4} {x : ℂ × ℝ} :
    x ∈ slotOpenDisc m ↔ ∃ e : ℂ, ‖e‖ < 1 ∧ x = (slotPoint m e, -1) := by
  constructor
  · intro hx
    obtain ⟨e, -, rfl⟩ := mem_slotDisc_iff.1 (show x ∈ slotDisc m from ⟨hx.1, hx.2.le⟩)
    refine ⟨e, ?_, rfl⟩
    have h := hx.2
    rw [slotPoint_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num)] at h
    linarith
  · rintro ⟨e, he, rfl⟩
    refine ⟨rfl, ?_⟩
    rw [slotPoint_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith

theorem slotOpenDisc_subset (m : Fin 4) : slotOpenDisc m ⊆ slotDisc m :=
  fun _ hx => ⟨hx.1, hx.2.le⟩

theorem isCompact_coneBoundaryModel_false : IsCompact (coneBoundaryModel false) := by
  refine ((isCompact_closedBall (0 : ℂ) (1 / 2)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := -1 / 2))).of_isClosed_subset ?_ fun x hx => ?_
  · simp only [coneBoundaryModel, ofPred_and, ofPred_or]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) continuous_const).inter
        ((isClosed_eq (by fun_prop) (by fun_prop)).union
          (isClosed_eq (by fun_prop) continuous_const)))
  · obtain ⟨h1, h2⟩ := mem_cone_cases hx
    have := norm_nonneg x.1
    refine ⟨mem_closedBall_zero_iff.2 h1, ?_⟩
    rcases h2 with h2 | h2 <;> rw [h2] <;> constructor <;> linarith

theorem isCompact_slotHoles (S : Finset (Fin 4)) : IsCompact (slotHoles S) := by
  let U : Fin 4 → Set (ℂ × ℝ) := fun m => {x | ‖x.1 - slotPoint m 0‖ < 4 / 75 ∧ x.2 < -(9 / 10)}
  have hU : IsOpen (⋃ m ∈ S, U m) := isOpen_biUnion fun m _ =>
    ((isOpen_lt (f := fun x : ℂ × ℝ => ‖x.1 - slotPoint m 0‖) (by fun_prop) continuous_const)).inter
      (isOpen_lt continuous_snd continuous_const)
  have h : slotHoles S = coneBoundaryModel false \ ⋃ m ∈ S, U m := by
    ext x
    simp only [slotHoles, mem_ofPred_eq, mem_sdiff, mem_iUnion, not_exists]
    refine and_congr_right fun hx => forall₂_congr fun m _ => not_congr ⟨fun h => ?_, fun h => ?_⟩
    · exact ⟨h.2, by rw [h.1]; norm_num⟩
    · refine ⟨(mem_cone_cases hx).2.resolve_right fun hs => ?_, h.1⟩
      have h1 := norm_le_norm_add_norm_sub' x.1 (slotPoint m 0)
      rw [norm_slotPoint_zero] at h1
      linarith [h.1, h.2]
  rw [h]
  exact isCompact_coneBoundaryModel_false.diff hU

/-- The reflection of the boundary of the cone that keeps every slot. -/
def coneFlip (x : ℂ × ℝ) : ℂ × ℝ :=
  if x.2 = -1 then
    if 2 * orthoSq ≤ ‖x.1‖ then ((orthoSq : ℂ) / conj x.1, -1)
    else ((1 / (4 * orthoSq) : ℝ) • x.1, -(‖x.1‖ / (4 * orthoSq)) - 1 / 2)
  else ((4 * orthoSq : ℝ) • x.1, -1)

theorem norm_orthoSq_div_conj (z : ℂ) : ‖(orthoSq : ℂ) / conj z‖ = orthoSq / ‖z‖ := by
  rw [norm_div, Complex.norm_real, Complex.norm_conj,
    Real.norm_of_nonneg (by norm_num [orthoSq])]

/-- On the side the reflection is a scaling onto the inner disc of the bottom. -/
theorem coneFlip_side {x : ℂ × ℝ} (hx : x.2 = -‖x.1‖ - 1 / 2) (h1 : ‖x.1‖ ≤ 1 / 2) :
    coneFlip x = ((4 * orthoSq : ℝ) • x.1, -1) := by
  by_cases h : x.2 = -1
  · have hn : ‖x.1‖ = 1 / 2 := by linarith
    rw [coneFlip, if_pos h, if_pos (by rw [hn]; norm_num [orthoSq])]
    refine Prod.ext ?_ rfl
    have hz : x.1 ≠ 0 := fun e => by simp [e] at hn
    have hsq : x.1 * conj x.1 = ((1 / 4 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
    dsimp only
    rw [div_eq_iff (by simpa using hz), Complex.real_smul, mul_assoc, hsq]
    push_cast; ring
  · rw [coneFlip, if_neg h]

theorem coneFlip_mem {x : ℂ × ℝ} (hx : x ∈ coneBoundaryModel false) :
    coneFlip x ∈ coneBoundaryModel false := by
  obtain ⟨h1, h2 | h2⟩ := mem_cone_cases hx
  · rw [coneFlip, if_pos h2]
    split_ifs with h
    · refine mem_cone_bottom.2 ?_
      have : 0 < ‖x.1‖ := lt_of_lt_of_le (by norm_num [orthoSq]) h
      rw [norm_orthoSq_div_conj, div_le_iff₀ this]
      linarith
    · have hn : ‖(1 / (4 * orthoSq) : ℝ) • x.1‖ = ‖x.1‖ / (4 * orthoSq) := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num [orthoSq])]; ring
      rw [← hn]
      refine mem_cone_side ?_
      rw [hn, div_le_iff₀ (by norm_num [orthoSq])]
      linarith [not_le.1 h]
  · rw [coneFlip_side h2 h1]
    refine mem_cone_bottom.2 ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num [orthoSq])]
    norm_num [orthoSq] at *
    nlinarith [norm_nonneg x.1]

theorem coneFlip_coneFlip {x : ℂ × ℝ} (hx : x ∈ coneBoundaryModel false) :
    coneFlip (coneFlip x) = x := by
  have hq : (0 : ℝ) < orthoSq := by norm_num [orthoSq]
  obtain ⟨h1, h2⟩ := mem_cone_cases hx
  rcases h2 with h2 | h2
  · by_cases h : 2 * orthoSq ≤ ‖x.1‖
    · have hpos : 0 < ‖x.1‖ := lt_of_lt_of_le (by linarith) h
      rw [coneFlip.eq_def x, if_pos h2, if_pos h, coneFlip, if_pos rfl,
        if_pos (by rw [norm_orthoSq_div_conj, le_div_iff₀ hpos]; nlinarith)]
      refine Prod.ext ?_ h2.symm
      dsimp only
      rw [map_div₀, Complex.conj_ofReal, Complex.conj_conj]
      have : (orthoSq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
      field_simp
    · have hn : ‖(1 / (4 * orthoSq) : ℝ) • x.1‖ = ‖x.1‖ / (4 * orthoSq) := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
      rw [coneFlip.eq_def x, if_pos h2, if_neg h, coneFlip_side (by rw [hn]) (by
        rw [hn, div_le_iff₀ (by positivity)]; linarith [not_le.1 h]), smul_smul,
        mul_one_div_cancel (by positivity), one_smul, ← h2]
  · have hn : ‖(4 * orthoSq : ℝ) • x.1‖ = 4 * orthoSq * ‖x.1‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [coneFlip_side h2 h1, coneFlip, if_pos rfl]
    split_ifs with h
    · rw [hn] at h
      have hh : ‖x.1‖ = 1 / 2 := le_antisymm h1 (by nlinarith)
      have hz : x.1 ≠ 0 := fun e => by simp [e] at hh
      have hsq : x.1 * conj x.1 = ((1 / 4 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hh]; norm_num
      refine Prod.ext ?_ (by rw [h2, hh]; norm_num)
      dsimp only
      rw [div_eq_iff (by simp [hq.ne', hz]), Complex.real_smul, map_mul, Complex.conj_ofReal,
        mul_left_comm, hsq]
      push_cast; ring
    · refine Prod.ext ?_ ?_
      · rw [smul_smul, one_div_mul_cancel (by positivity), one_smul]
      · rw [hn, h2, mul_div_cancel_left₀ _ (by positivity)]

theorem continuousOn_coneFlip : ContinuousOn coneFlip (coneBoundaryModel false) := by
  let A : Set (ℂ × ℝ) := {x | x.2 = -1 ∧ 2 * orthoSq ≤ ‖x.1‖}
  let B : Set (ℂ × ℝ) := {x | x.2 = -1 ∧ ‖x.1‖ ≤ 2 * orthoSq}
  let C : Set (ℂ × ℝ) := {x | x.2 = -‖x.1‖ - 1 / 2 ∧ ‖x.1‖ ≤ 1 / 2}
  have hAc : IsClosed A := (isClosed_eq continuous_snd continuous_const).inter
    (isClosed_le continuous_const continuous_fst.norm)
  have hBc : IsClosed B := (isClosed_eq continuous_snd continuous_const).inter
    (isClosed_le continuous_fst.norm continuous_const)
  have hCc : IsClosed C := (isClosed_eq continuous_snd
    (continuous_fst.norm.neg.sub continuous_const)).inter
    (isClosed_le continuous_fst.norm continuous_const)
  have hA : ContinuousOn coneFlip A := by
    refine (((continuousOn_const (c := (orthoSq : ℂ))).div
      (Complex.continuous_conj.comp continuous_fst).continuousOn fun x hx => ?_).prodMk
        (continuousOn_const (c := (-1 : ℝ)))).congr fun x hx => ?_
    · have : 0 < ‖x.1‖ := lt_of_lt_of_le (by norm_num [orthoSq]) hx.2
      simpa using norm_pos_iff.1 this
    · rw [coneFlip, if_pos hx.1, if_pos hx.2]
      rfl
  have hB : ContinuousOn coneFlip B := by
    refine (Continuous.continuousOn (f := fun x : ℂ × ℝ => ((1 / (4 * orthoSq) : ℝ) • x.1,
      -(‖x.1‖ / (4 * orthoSq)) - 1 / 2)) (by fun_prop)).congr fun x hx => ?_
    rw [coneFlip, if_pos hx.1]
    split_ifs with h
    · have hn : ‖x.1‖ = 2 * orthoSq := le_antisymm hx.2 h
      refine Prod.ext ?_ ?_
      · have hz : x.1 ≠ 0 := fun e => by simp [e, orthoSq] at hn
        have hsq : x.1 * conj x.1 = (((2 * orthoSq) ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
        dsimp only
        rw [div_eq_iff (by simpa using hz), Complex.real_smul, mul_assoc, hsq]
        norm_num [orthoSq]
      · dsimp only
        rw [hn]; norm_num [orthoSq]
    · rfl
  have hC : ContinuousOn coneFlip C := (Continuous.continuousOn
    (f := fun x : ℂ × ℝ => ((4 * orthoSq : ℝ) • x.1, (-1 : ℝ))) (by fun_prop)).congr
      fun x hx => coneFlip_side hx.1 hx.2
  refine (((hA.union_of_isClosed hB hAc hBc).union_of_isClosed hC (hAc.union hBc) hCc)).mono
    fun x hx => ?_
  obtain ⟨h1, h2 | h2⟩ := mem_cone_cases hx
  · rcases le_total (2 * orthoSq) ‖x.1‖ with h | h
    exacts [.inl (.inl ⟨h2, h⟩), .inl (.inr ⟨h2, h⟩)]
  · exact .inr ⟨h2, h1⟩

/-- **Each slot is kept.** -/
theorem keepsSlot_coneFlip (m : Fin 4) : KeepsSlot coneFlip m := by
  intro e he
  have hx : (slotPoint m e, (-1 : ℝ)) ∈ slotDisc m := mem_slotDisc_iff.2 ⟨e, he, rfl⟩
  obtain ⟨-, -, hlo, -⟩ := slotDisc_subset m hx
  simp only at hlo
  set z := slotPoint m e with hzdef
  set c := slotPoint m 0 with hc
  have hq : orthoSq = 609 / 5625 := rfl
  have hz : 0 < Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith
  have key : ∀ w : ℂ, Complex.normSq (w - c) - (4 / 75) ^ 2 =
      Complex.normSq w + orthoSq - 2 * (w * conj c).re := fun w => by
    rw [Complex.normSq_sub, normSq_slotPoint_zero, hq]; ring
  set w : ℂ := (orthoSq : ℂ) / conj z
  have hw : w = ((orthoSq / Complex.normSq z : ℝ) : ℂ) * z := by
    have h0 : conj z ≠ 0 := by simpa using Complex.normSq_pos.1 hz
    have h1 : (Complex.normSq z : ℂ) = z * conj z := (Complex.mul_conj z).symm
    rw [Complex.ofReal_div, h1]
    have h2 : z ≠ 0 := Complex.normSq_pos.1 hz
    simp only [w]
    field_simp
  have hscale : Complex.normSq (w - c) - (4 / 75) ^ 2 =
      orthoSq / Complex.normSq z * (Complex.normSq (z - c) - (4 / 75) ^ 2) := by
    rw [key, key, hw, Complex.normSq_mul, Complex.normSq_ofReal, mul_assoc (_ : ℂ) z,
      Complex.re_ofReal_mul]
    field_simp
    ring
  have hflip : coneFlip (z, -1) = (w, -1) := by
    rw [coneFlip, if_pos rfl, if_pos (by rw [hq]; norm_num at *; linarith)]
  have hze : ‖z - c‖ = 4 / 75 * ‖e‖ := by
    rw [hzdef, hc, slotPoint_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hfac : 0 < orthoSq / Complex.normSq z := div_pos (by norm_num [orthoSq]) hz
  have hwd : ‖w - c‖ ≤ 4 / 75 ∧ (‖e‖ = 1 → ‖w - c‖ = 4 / 75) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq (z - c), hze] at hscale
    refine ⟨?_, fun h1 => ?_⟩
    · refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
      nlinarith [norm_nonneg e, mul_nonneg hfac.le (by nlinarith [norm_nonneg e] :
        (0 : ℝ) ≤ (4 / 75) ^ 2 - (4 / 75 * ‖e‖) ^ 2)]
    · rw [h1, mul_one, sub_self, mul_zero, sub_eq_zero] at hscale
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 hscale
  refine ⟨(75 / 4 : ℝ) • (w - c), ?_, fun h1 => ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [hwd.1]
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num), hwd.2 h1]; norm_num
  · rw [hflip, slotPoint_eq, ← hc, smul_smul, show (4 / 75 : ℝ) * (75 / 4) = 1 by norm_num,
      one_smul, add_sub_cancel]

end Canon.CraneYetter

end

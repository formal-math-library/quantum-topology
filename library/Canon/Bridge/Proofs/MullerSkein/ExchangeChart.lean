import Canon.Bridge.Proofs.MullerSkein.ExchangeBox
import Canon.Bridge.Proofs.MullerSkein.ExchangeChartFrame
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftExchange

/-!
# The box at two ends in positive order exists

Two ends at one marked point in positive order leave it in two directions.  A map of a small
half-square of a boundary box carries the lines of slope `∓ 1` to the two curves; shrunk, it is a
chart in which the two windows are straight and every other point of the link is high or low.

## Main results

* `Canon.MarkedSurface.exists_exchangeBox`: the box.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open _root_.Skein.KRel (fromEnd fromEnd_fromEnd fromEnd_mem_Icc)

variable {S : MarkedSurface} {L : Link S}

/-- The parameter at distance `0` from an end is the parameter of the end. -/
lemma fromEnd_zero_eq_endParam (e : Bool) : fromEnd e 0 = endParam e := by
  cases e <;> simp [endParam]

/-- An arc read in a box at one of its ends: a smooth germ with the coordinates of the inward
velocity as derivative. -/
lemma exists_endGerm (z : L.ends) {p : S.carrier} (B : BoundaryBox S p)
    (hz : L.curve z.1.1 (endParam z.1.2) = p) :
    ∃ η ∈ Ioc (0 : ℝ) 1, (∀ τ ∈ Ico 0 η, L.curve z.1.1 (fromEnd z.1.2 τ) ∈ B.nbhd) ∧
      ContDiffOn ℝ ∞ (fun τ => B.coord (L.curve z.1.1 (fromEnd z.1.2 τ))) (Ico 0 η) ∧
      HasDerivWithinAt (fun τ => B.coord (L.curve z.1.1 (fromEnd z.1.2 τ)))
        (differential (𝓡∂ 2) (𝓡 2) B.coord p (L.endVec z)) (Ico 0 η) 0 := by
  have hpd : paramDomain (L.isArc z.1.1) = Icc (0 : ℝ) 1 := by
    rw [CurveDiagram.isArc_of_mem_ends z]
    rfl
  have hc := L.isTransverse.contMDiffOn z.1.1
  rw [hpd] at hc
  set τ₀ : ℝ → ℝ := fromEnd z.1.2 with hτ₀
  have hs : ContDiff ℝ ∞ τ₀ := by
    rw [hτ₀]
    cases z.1.2
    · exact contDiff_id
    · exact contDiff_const.sub contDiff_id
  have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun τ => L.curve z.1.1 (τ₀ τ)) (Icc 0 1) :=
    hc.comp hs.contMDiff.contMDiffOn fun τ hτ => fromEnd_mem_Icc _ hτ
  have hp : L.curve z.1.1 (τ₀ 0) = p := by rw [hτ₀, fromEnd_zero_eq_endParam, hz]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hcomp.continuousOn 0 ⟨le_rfl, zero_le_one⟩).preimage_mem_nhdsWithin
      (B.isOpen_nbhd.mem_nhds (hp ▸ B.mem_nbhd)))
  set η := min δ 1 with hη
  have hη0 : 0 < η := lt_min hδ one_pos
  have hsub : Ico 0 η ⊆ Icc (0 : ℝ) 1 := fun τ hτ =>
    ⟨hτ.1, (hτ.2.trans_le (min_le_right _ _)).le⟩
  have hN : ∀ τ ∈ Ico 0 η, L.curve z.1.1 (τ₀ τ) ∈ B.nbhd := fun τ hτ => by
    refine hball ⟨?_, hsub hτ⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
    exact hτ.2.trans_le (min_le_left _ _)
  refine ⟨η, ⟨hη0, min_le_right _ _⟩, hN,
    contMDiffOn_iff_contDiffOn.1 (B.contMDiffOn_coord.comp (hcomp.mono hsub) hN), ?_⟩
  have hd := B.hasDerivWithinAt_coord (a := true) (c := L.curve z.1.1) (t := τ₀ 0)
    ((hc _ (fromEnd_mem_Icc _ ⟨le_rfl, zero_le_one⟩)).mdifferentiableWithinAt (by simp))
    (hp ▸ B.mem_nbhd)
  rw [hp] at hd
  have hτd : HasDerivWithinAt τ₀ (cond z.1.2 (-1) 1) (Ico 0 η) 0 := by
    rw [hτ₀]
    cases z.1.2
    · exact hasDerivWithinAt_id _ _
    · exact ((hasDerivWithinAt_id 0 (Ico 0 η)).const_sub 1)
  refine (hd.scomp 0 hτd fun τ hτ => fromEnd_mem_Icc _ (hsub hτ)).congr_deriv ?_
  rw [hτ₀, fromEnd_zero_eq_endParam, CurveDiagram.endVec, endVelocity, map_smul]

/-- Heights near an end which are small at the end stay small. -/
lemma eventually_abs_height_le {h : Fin L.numCurves → ℝ → ℝ} (H : IsLinkHeight L h) (z : L.ends)
    (hz : |h z.1.1 (endParam z.1.2)| < 2) :
    ∀ᶠ τ in 𝓝[>] 0, ∀ s ∈ Icc 0 τ, |h z.1.1 (fromEnd z.1.2 s)| ≤ 2 := by
  have hpd : paramDomain (L.isArc z.1.1) = Icc (0 : ℝ) 1 := by
    rw [CurveDiagram.isArc_of_mem_ends z]
    rfl
  have hc := (H.contDiffOn z.1.1).continuousOn
  rw [hpd] at hc
  have hf : ContinuousOn (fun s => |h z.1.1 (fromEnd z.1.2 s)|) (Icc 0 1) :=
    (hc.comp (by cases z.1.2 <;> simp only [fromEnd, cond_true, cond_false] <;> fun_prop)
      fun s hs => fromEnd_mem_Icc _ hs).abs
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hf 0 ⟨le_rfl, zero_le_one⟩).eventually
    (eventually_le_nhds (by dsimp only; rwa [fromEnd_zero_eq_endParam])))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with τ hτ s hs
  refine hball ⟨?_, hs.1, hs.2.trans (hτ.2.le.trans (min_le_right _ _))⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
  exact hs.2.trans_lt (hτ.2.trans_le (min_le_left _ _))

/-- **The box at two ends in positive order.** For heights `0` at the lower, `1` at the upper end
and of absolute value at least `6` at the other ends at their marked point, there is a box. -/
theorem exists_exchangeBox (hS : S.BoundaryMarked) {h : Fin L.numCurves → ℝ → ℝ}
    (H : IsLinkHeight L h) {a b : L.ends} (hp : L.endPoint a = L.endPoint b)
    (hf : IsPositiveFrame (L.endPoint a) (L.endVec a) (L.endVec b))
    (ha : h a.1.1 (endParam a.1.2) = 0) (hb : h b.1.1 (endParam b.1.2) = 1)
    (hother : ∀ z : L.ends, L.endPoint z = L.endPoint a → z ≠ a → z ≠ b →
      6 ≤ |h z.1.1 (endParam z.1.2)|) :
    Nonempty (ExchangeBox L h a b) := by
  classical
  obtain ⟨SB⟩ := exists_shiftBoxes hS
  set p : S.marked := ⟨L.endPoint a, L.endPoint_mem_marked a⟩ with hpdef
  set B := SB.box p
  set e : Bool → L.ends := fun k => cond k b a with he
  have hep : ∀ k, L.curve (e k).1.1 (endParam (e k).1.2) = p.1 := fun k => by
    cases k
    · rfl
    · exact hp.symm
  have hh : ∀ k, |h (e k).1.1 (endParam (e k).1.2)| < 2 := fun k => by
    cases k <;> simp [he, ha, hb]
  -- the germs
  choose η hη hN hc hd using fun k => exists_endGerm (e k) B (hep k)
  set w : Bool → (EuclideanSpace ℝ (Fin 2)) := fun k => differential (𝓡∂ 2)
      (𝓡 2) B.coord p.1 (L.endVec (e k))
  have hw : ∀ k, 0 < w k 0 := fun k =>
    SB.differential_endVelocity_pos (p := p)
      (SB.isArcFamily (CurveDiagram.isArc_of_mem_ends (e k))) 0 (e k).1.2 (hep k)
  set q : Bool → ℝ := fun k => w k 0
  have hq : ∀ k, q k ≠ 0 := fun k => (hw k).ne'
  set U : Bool → ℝ → (EuclideanSpace ℝ (Fin 2)) := fun k X =>
    B.coord (L.curve (e k).1.1 (fromEnd (e k).1.2 (X / q k)))
  set η₀ := min (η false * q false) (η true * q true) with hη₀
  have hη₀0 : 0 < η₀ := lt_min (mul_pos (hη false).1 (hw false)) (mul_pos (hη true).1 (hw true))
  have hmaps : ∀ k, MapsTo (fun X => X / q k) (Ico 0 η₀) (Ico 0 (η k)) := fun k X hX => by
    refine ⟨div_nonneg hX.1 (hw k).le, (div_lt_iff₀ (hw k)).2 (hX.2.trans_le ?_)⟩
    cases k
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hU : ∀ k, ContDiffOn ℝ ∞ (U k) (Ico 0 η₀) := fun k =>
    (hc k).comp (contDiff_id.div_const _).contDiffOn (hmaps k)
  have hU0 : ∀ k, U k 0 = 0 := fun k => by
    simp only [U, zero_div, fromEnd_zero_eq_endParam, hep k]
    exact B.coord_self
  have hUd : ∀ k, derivWithin (U k) (Ico 0 η₀) 0 = !₂[1, w k 1 / q k] := fun k => by
    have h' := ((hd k).scomp_of_eq (0 : ℝ) ((hasDerivWithinAt_id 0 (Ico 0 η₀)).div_const (q k))
      (hmaps k) (by simp)).derivWithin (uniqueDiffOn_Ico 0 η₀ 0 ⟨le_rfl, hη₀0⟩)
    refine h'.trans ?_
    ext i
    fin_cases i <;> simp [w, q, (hw k).ne', div_eq_inv_mul]
  have hσ : w false 1 / q false < w true 1 / q true := by
    rw [div_lt_div_iff₀ (hw false) (hw true)]
    have := (B.isPositiveFrame_iff p.1 B.mem_nbhd (L.endVec (e false)) (L.endVec (e true))).1 hf
    simp only [w]
    linarith
  obtain ⟨ρ, hρ, hρη, Φ, hΦs, hΦi, hΦd, hΦe, hΦle, hΦ0, hΦU⟩ :=
    exists_straightening hη₀0 hU hU0 hUd hσ
  have himg : ∀ z ∈ edgeSquare ρ, Φ z ∈ B.coord '' B.nbhd := fun z hz =>
    B.mem_image _ (hΦe z hz).1 (hΦle z hz)
  -- the windows
  obtain ⟨τs, hτ⟩ : ∃ τs, ∀ k, 0 < τs ∧ τs ≤ 1 / 3 ∧ q k * τs ≤ ρ ∧
      ∀ s ∈ Icc 0 τs, |h (e k).1.1 (fromEnd (e k).1.2 s)| ≤ 2 := by
    refine Filter.Eventually.exists (f := 𝓝[>] (0 : ℝ)) (eventually_all.2 fun k => ?_)
    have h1 : Ioo (0 : ℝ) (min (1 / 3) (ρ / q k)) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (lt_min (by norm_num) (div_pos hρ (hw k)))
    filter_upwards [h1, eventually_abs_height_le H (e k) (hh k)] with τ hτ hs
    refine ⟨hτ.1, hτ.2.le.trans (min_le_left _ _), ?_, hs⟩
    rw [mul_comm, ← le_div_iff₀ (hw k)]
    exact hτ.2.le.trans (min_le_right _ _)
  have hτ0 : 0 < τs := (hτ false).1
  have hline : ∀ k, ∀ τ ∈ Icc 0 τs, !₂[q k * τ, cond k (q k * τ) (-(q k * τ))] ∈ edgeSquare ρ ∧
      L.curve (e k).1.1 (fromEnd (e k).1.2 τ) ∈ B.nbhd ∧
      B.coord (L.curve (e k).1.1 (fromEnd (e k).1.2 τ)) =
        Φ !₂[q k * τ, cond k (q k * τ) (-(q k * τ))] := by
    intro k τ hτk
    have hX : q k * τ ∈ Icc (0 : ℝ) ρ := ⟨mul_nonneg (hw k).le hτk.1,
      (mul_le_mul_of_nonneg_left hτk.2 (hw k).le).trans (hτ k).2.2.1⟩
    have hdiv : q k * τ / q k = τ := mul_div_cancel_left₀ τ (hw k).ne'
    refine ⟨⟨by simpa using hX, by cases k <;> simp [abs_of_nonneg hX.1, hX.2]⟩, ?_, ?_⟩
    · have := hN k _ (hmaps k ⟨hX.1, hX.2.trans_lt hρη⟩)
      dsimp only at this
      rwa [hdiv] at this
    · rw [hΦU k _ hX]
      simp [U, hdiv]
  -- the far points of small height
  set T : Fin L.numCurves → Set ℝ := fun i => {t ∈ Icc (0 : ℝ) 1 | |h i t| ≤ 5} ∩
    {t | ∀ k, i = (e k).1.1 → τs ≤ fromEnd (e k).1.2 t}
  have hI : ∀ i, Icc (0 : ℝ) 1 ⊆ paramDomain (L.isArc i) := fun i => by
    cases L.isArc i
    · exact subset_univ _
    · exact subset_rfl
  have hT : ∀ i, IsCompact (T i) := fun i => by
    refine isCompact_Icc.of_isClosed_subset (IsClosed.inter ?_ ?_) fun t ht => ht.1.1
    · exact (((H.contDiffOn i).continuousOn.mono (hI i)).abs).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    · simp only [ofPred_forall]
      refine isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_le continuous_const ?_
      cases (e k).1.2
      · exact continuous_id
      · exact continuous_const.sub continuous_id
  set K : Set S.carrier := ⋃ i, L.curve i '' T i
  have hK : IsClosed K := (isCompact_iUnion fun i => (hT i).image_of_continuousOn
    ((L.isTransverse.contMDiffOn i).continuousOn.mono fun t ht => hI i ht.1.1)).isClosed
  have hpK : p.1 ∉ K := by
    simp only [K, mem_iUnion, mem_image, not_exists, not_and]
    intro i t ht e'
    obtain ⟨hi, c, rfl⟩ := (L.isTransverse.mem_marked_iff (hI i ht.1.1)).1 (e'.symm ▸ p.2)
    let z : L.ends := ⟨(i, c), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    by_cases hk : ∃ k, z = e k
    · obtain ⟨k, hk⟩ := hk
      have h1 := ht.2 k (congrArg (fun z : L.ends => z.1.1) hk)
      rw [← congrArg (fun z : L.ends => z.1.2) hk] at h1
      rw [show endParam c = fromEnd c 0 from (fromEnd_zero_eq_endParam c).symm,
        fromEnd_fromEnd] at h1
      linarith
    · have := hother z e' (fun h' => hk ⟨false, h'⟩) fun h' => hk ⟨true, h'⟩
      linarith [show |h i (endParam c)| ≤ 5 from ht.1.2]
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 0, ∀ z ∈ edgeSquare ρ, ‖z‖ < δ → B.point (Φ z) ∉ K := by
    have hc : ContinuousOn (fun z => B.point (Φ z)) (edgeSquare ρ) :=
      B.contMDiffOn_point.continuousOn.comp hΦs.continuousOn himg
    have h0 : B.point (Φ 0) = p.1 := by
      rw [hΦ0, ← B.coord_self]
      exact B.point_coord _ B.mem_nbhd
    obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhdsWithin_iff.1
      ((hc 0 ⟨by simp [hρ.le], by simp [hρ.le]⟩).preimage_mem_nhdsWithin
        (hK.isOpen_compl.mem_nhds (by rw [h0]; exact hpK)))
    exact ⟨δ, hδ, fun z hz hn => hs ⟨by simpa using hn, hz⟩⟩
  -- the chart
  set ε := min (min (ρ / 12) (δ / 13)) (min (q false * τs / 4) (q true * τs / 4)) with hεdef
  have hε : 0 < ε :=
    lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by linarith [mul_pos (hw false) hτ0]) (by linarith [mul_pos (hw true) hτ0]))
  have hερ : 12 * ε ≤ ρ := by
    linarith [min_le_left (min (ρ / 12) (δ / 13)) (min (q false * τs / 4) (q true * τs / 4)),
      min_le_left (ρ / 12) (δ / 13)]
  have hεδ : 12 * ε < δ := by
    linarith [min_le_left (min (ρ / 12) (δ / 13)) (min (q false * τs / 4) (q true * τs / 4)),
      min_le_right (ρ / 12) (δ / 13)]
  have hlen : ∀ k, 4 * ε / q k ≤ τs := fun k => by
    rw [div_le_iff₀ (hw k)]
    have := min_le_right (min (ρ / 12) (δ / 13)) (min (q false * τs / 4) (q true * τs / 4))
    cases k
    · linarith [min_le_left (q false * τs / 4) (q true * τs / 4), mul_comm (q false) τs]
    · linarith [min_le_right (q false * τs / 4) (q true * τs / 4), mul_comm (q true) τs]
  obtain ⟨f, hfs, hfp, hfi, hfb, hfe⟩ := B.exists_chart hΦs hΦi hΦd hΦe hΦle hε hερ
  have hbox : ∀ x : EuclideanHalfSpace 2, x.1 0 ≤ 4 → |x.1 1| ≤ 8 →
      ε • x.1 ∈ edgeSquare ρ ∧ ‖ε • x.1‖ < δ ∧ f x = B.point (Φ (ε • x.1)) := by
    intro x h0 h1
    have hx0 : 0 ≤ x.1 0 := x.2
    have hsh : shrinkHalfPlane ε x.1 = ε • x.1 := shrinkHalfPlane_eq ε fun k => by
      fin_cases k
      · exact (abs_of_nonneg hx0).le.trans (by linarith)
      · exact h1.trans (by norm_num)
    refine ⟨hsh ▸ (shrinkHalfPlane_mem hε hερ hx0).1, ?_, by rw [hfe, hsh]⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_le_abs_add_abs x.1) hε.le) ?_
    rw [abs_of_nonneg hx0]
    linarith [mul_le_mul_of_nonneg_left (add_le_add h0 h1) hε.le]
  refine ⟨⟨f, hfs, hfp, hfi, hfb, fun k => 4 * ε / q k, fun k => ⟨?_, ?_⟩,
    fun k τ => q k * τ / ε, fun k => ?_, fun k => by simp, fun k => ?_, fun k τ hτk => ?_,
    fun k τ hτk => ?_, fun k τ hτk => (hτ k).2.2.2 τ ⟨hτk.1, hτk.2.trans (hlen k)⟩,
    fun i t ht hit => ?_⟩⟩
  · exact div_pos (by linarith) (hw k)
  · exact (hlen k).trans (hτ k).2.1
  · exact (by fun_prop : ContDiff ℝ ∞ fun τ => q k * τ / ε).contDiffOn
  · field_simp [hq k, hε.ne']
  · have hd' : HasDerivWithinAt (fun τ => q k * τ / ε) (q k / ε) (Icc 0 (4 * ε / q k)) τ := by
      simpa using (((hasDerivWithinAt_id τ (Icc 0 (4 * ε / q k))).const_mul (q k)).div_const ε)
    rw [hd'.derivWithin (uniqueDiffOn_Icc (div_pos (by linarith) (hw k)) τ hτk),
      show 4 * ε / q k * (q k / ε) = 4 by field_simp [hq k, hε.ne']]
    norm_num
  · obtain ⟨hz, hn, hcrd⟩ := hline k τ ⟨hτk.1, hτk.2.trans (hlen k)⟩
    have hX : q k * τ / ε ∈ Icc (0 : ℝ) 4 := by
      refine ⟨div_nonneg (mul_nonneg (hw k).le hτk.1) hε.le, (div_le_iff₀ hε).2 ?_⟩
      linarith [(le_div_iff₀ (hw k)).1 hτk.2, mul_comm (q k) τ]
    set x := _root_.Skein.HalfPlaneBand.pt (q k * τ / ε) (cond k (1 : ℝ) (-1) * (q k * τ / ε))
    have hx1 : x.1 = !₂[q k * τ / ε, cond k (1 : ℝ) (-1) * (q k * τ / ε)] := by
      rw [_root_.Skein.HalfPlaneBand.pt_val, max_eq_left hX.1]
    have h8 : |x.1 1| ≤ 8 := by
      rw [hx1]
      cases k <;> simp [abs_of_nonneg hX.1] <;> linarith [hX.2]
    obtain ⟨-, -, hfx⟩ := hbox x (by rw [hx1]; simpa using hX.2) h8
    have hεx : ε • x.1 = !₂[q k * τ, cond k (q k * τ) (-(q k * τ))] := by
      rw [hx1]
      ext j
      fin_cases j <;> cases k <;> simp [mul_div_cancel₀ _ hε.ne']
    show L.curve (e k).1.1 (fromEnd (e k).1.2 τ) = f x
    rw [hfx, hεx, ← hcrd]
    exact (B.point_coord _ hn).symm
  · by_contra hnot
    push Not at hnot
    obtain ⟨hwin, h5⟩ := hnot
    obtain ⟨x, ⟨hx0, hx1⟩, hxe⟩ := hit
    obtain ⟨hzx, hnx, hfx⟩ := hbox x hx0 hx1
    obtain ⟨t', ht', het, hht, htt⟩ : ∃ t' ∈ Icc (0 : ℝ) 1,
        L.curve i t' = L.curve i t ∧ h i t' = h i t ∧ (L.isArc i = true → t' = t) := by
      cases hi : L.isArc i
      · refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_, ?_, by simp⟩
        · rw [show Int.fract t = t - ⌊t⌋ * 1 by rw [mul_one]; rfl]
          exact (L.isTransverse.periodic hi).sub_int_mul_eq _
        · rw [show Int.fract t = t - ⌊t⌋ * 1 by rw [mul_one]; rfl]
          exact (H.periodic i hi).sub_int_mul_eq _
      · rw [hi] at ht
        exact ⟨t, ht, rfl, rfl, fun _ => rfl⟩
    by_cases hnear : ∃ k, i = (e k).1.1 ∧ fromEnd (e k).1.2 t' < τs
    · obtain ⟨k, hik, hlt⟩ := hnear
      have htt' : t' = t := htt (hik ▸ CurveDiagram.isArc_of_mem_ends (e k))
      subst htt'
      set τ := fromEnd (e k).1.2 t'
      have hτI : τ ∈ Icc (0 : ℝ) 1 := fromEnd_mem_Icc _ ht'
      obtain ⟨hz, hn, hcrd⟩ := hline k τ ⟨hτI.1, hlt.le⟩
      have hti : t' = fromEnd (e k).1.2 τ := (fromEnd_fromEnd _ _).symm
      have heq : Φ !₂[q k * τ, cond k (q k * τ) (-(q k * τ))] = Φ (ε • x.1) := by
        rw [← hcrd, ← hti, ← hik, ← hxe, hfx, (B.point_mem (himg _ hzx)).2]
      have h0 : q k * τ = ε * x.1 0 := by
        simpa using congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => v 0) (hΦi hz hzx heq)
      refine hwin k hik τ ⟨hτI.1, (le_div_iff₀ (hw k)).2 ?_⟩ hti
      linarith [mul_le_mul_of_nonneg_left hx0 hε.le, mul_comm (q k) τ]
    · push Not at hnear
      refine hδK _ hzx hnx (mem_iUnion.2 ⟨i, t', ⟨⟨ht', ?_⟩, hnear⟩, ?_⟩)
      · show |h i t'| ≤ 5
        rw [hht]
        exact h5.le
      · rw [het, ← hxe, hfx]

end Canon.MarkedSurface

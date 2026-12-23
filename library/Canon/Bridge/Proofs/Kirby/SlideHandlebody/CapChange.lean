/-
Band sums by different caps are isotopic off the spectators and the far edge.
-/
import Canon.Bridge.Proofs.Kirby.SlideSumIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Exists

/-!
# A change of caps

In the chart of the band squeezed to three quarters along the sides two band sums with the same
sides differ inside the flat square only, so an ambient isotopy that fixes the spectators and the
far edge of the annulus carries one to the other.

## Main results

* `Kirby.SlideHandlebody.exists_ambientIsotopy_caps`: the isotopy.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein.Slide
open scoped Topology ContDiff

namespace Kirby.SlideHandlebody

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The squeeze of the coordinate along the sides. -/
def squeezeSides (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  q - ((1 / 4 : ℝ) * q 1) • EuclideanSpace.single 1 1

/-- The coordinates of a squeezed point. -/
theorem squeezeSides_apply (q : E3) :
    squeezeSides q 0 = q 0 ∧ squeezeSides q 1 = 3 / 4 * q 1 ∧ squeezeSides q 2 = q 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [squeezeSides]
  ring

/-- A flat point is squeezed to one. -/
theorem squeezeSides_flat (x y : ℝ) :
    squeezeSides !₂[x, y, 0] = (!₂[x, 3 / 4 * y, 0] : E3) := by
  obtain ⟨h0, h1, h2⟩ := squeezeSides_apply !₂[x, y, 0]
  ext k
  fin_cases k
  · simpa using h0
  · simpa using h1
  · simpa using h2

/-- The squeezed chart is a chart. -/
theorem isBandChart_squeezed {S : Set E3} (D : SlideData S) :
    IsBandChart fun q => D.φ (squeezeSides q) := by
  set A : E3 →L[ℝ] E3 := ContinuousLinearMap.id ℝ E3 -
    ((1 / 4 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (EuclideanSpace.single 1 1)
  have hA : squeezeSides = A := funext fun q => by simp [A, squeezeSides]
  have hinj : Injective A := (injective_iff_map_eq_zero A).2 fun q h => by
    rw [← congrFun hA q] at h
    obtain ⟨h0, h1, h2⟩ := squeezeSides_apply q
    rw [h] at h0 h1 h2
    simp only [PiLp.zero_apply] at h0 h1 h2
    ext k
    fin_cases k
    exacts [by simpa using h0.symm, by simpa using h1.symm, by simpa using h2.symm]
  have hd : ∀ q, HasFDerivAt (fun q => D.φ (squeezeSides q))
      ((fderiv ℝ D.φ (A q)).comp A) q := fun q => by
    simp only [hA]
    exact (D.smooth_chart.differentiable (by simp) _).hasFDerivAt.comp q A.hasFDerivAt
  refine ⟨by simp only [hA]; exact D.smooth_chart.comp A.contDiff,
    fun p q e => hinj (by simpa only [hA] using D.injective_chart e), fun q => ?_⟩
  rw [(hd q).fderiv]
  exact (D.injective_fderiv _).comp hinj

/-- **A change of caps.** Two band sums with the same sides are carried to each other by an
ambient isotopy that fixes the spectators and the far edge of the annulus. -/
theorem exists_ambientIsotopy_caps {S : Set (EuclideanSpace ℝ (Fin 3))} (D : SlideData S)
    {c d c' d' : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : IsBandCap c) (hd : IsBandCap d)
    (hc' : IsBandCap c') (hd' : IsBandCap d') :
    ∃ Φ : AmbientIsotopy, (∀ t, Φ.toFun 1 (D.sumCurve c d t) = D.sumCurve c' d' t) ∧
      ∀ x, x ∈ S ∪ range (fun t => D.b t - D.width • D.vb t) → Φ.toFun 1 x = x := by
  set far : ℝ → E3 := fun t => D.b t - D.width • D.vb t
  have hfar : Continuous far := (D.smooth_b.sub (D.smooth_vb.const_smul _)).continuous
  have hfarp : Periodic far 1 := fun t => by simp only [far, D.periodic_b t, D.periodic_vb t]
  have hfc : IsCompact (range far) := hfarp.compact_of_continuous one_ne_zero hfar
  -- the height of the box
  obtain ⟨η, hη, hη', hbox⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧
      ∀ q ∈ bandCube, |q 2| ≤ η → D.φ q ∉ range far := by
    set Z := D.φ ⁻¹' range far ∩ bandCube
    have hZ : IsCompact Z := isCompact_bandCube.inter_left
      (hfc.isClosed.preimage D.smooth_chart.continuous)
    have hpos : ∀ q ∈ Z, (0 : ℝ) < |q 2| := fun q ⟨⟨t, ht⟩, hq⟩ => abs_pos.2 fun h2 =>
      D.annulus_ne_band D.width (right_mem_Ioc.2 D.width_pos) t q hq h2 ht.symm
    obtain ⟨m, hm, hmle⟩ := hZ.exists_forall_le' (f := fun q : E3 => |q 2|) (by fun_prop) hpos
    exact ⟨min (1 / 4) (m / 2), lt_min (by norm_num) (by linarith), min_le_left _ _,
      fun q hq hle hr => by linarith [hmle q ⟨hr, hq⟩, min_le_right (1 / 4 : ℝ) (m / 2)]⟩
  set ψ : E3 → E3 := fun q => D.φ (squeezeSides q)
  have hψ : IsBandChart ψ := isBandChart_squeezed D
  have hflat : ∀ x y : ℝ, D.φ !₂[x, y, 0] = ψ !₂[x, 4 / 3 * y, 0] := fun x y => by
    simp only [ψ, squeezeSides_flat]
    ring_nf
  have hmem : ∀ q ∈ thinBandBox η, squeezeSides q ∈ bandCube ∧ |squeezeSides q 2| ≤ η ∧
      |squeezeSides q 1| < 2 := by
    rintro q ⟨h0, h1, h2⟩
    obtain ⟨e0, e1, e2⟩ := squeezeSides_apply q
    have h1' : |squeezeSides q 1| < 2 := by
      rw [e1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
      linarith
    refine ⟨fun k => ?_, by rwa [e2], h1'⟩
    fin_cases k
    · exact e0 ▸ h0
    · exact h1'.le
    · exact (e2 ▸ h2).trans (by linarith)
  have hF : IsClosed (S ∪ range far) := D.isClosed_spectators.union hfc.isClosed
  have hFbox : Disjoint (S ∪ range far) (ψ '' thinBandBox η) := by
    refine disjoint_left.2 ?_
    rintro _ hx ⟨q, hq, rfl⟩
    obtain ⟨hc₁, h2, -⟩ := hmem q hq
    rcases hx with h | h
    · exact disjoint_left.1 D.spectators_cube (mem_image_of_mem _ hc₁) h
    · exact hbox _ hc₁ h2 h
  -- the two sums
  have hloop : ∀ {c d : ℝ → E3}, IsBandCap c → IsBandCap d → IsEmbeddedLoop (D.sumCurve c d) :=
    fun hc hd =>
      { smooth := D.contDiff_sumCurve hc hd
        periodic := D.periodic_sumCurve
        deriv_ne_zero := fun t => (D.linearIndependent_sum hc hd t).ne_zero 0
        eq_imp := D.sumCurve_eq_imp hc hd }
  set ν := η / 40 with hν
  have hν0 : 0 < ν := by positivity
  -- the lower window
  have hlow : ∀ {c : ℝ → E3} (d : ℝ → E3), IsBandCap c → ∀ t ∈ Icc (13 / 30 : ℝ) (16 / 30),
      (t < 14 / 30 → D.sumCurve c d t = ψ !₂[-1, 40 * t + -20, 0]) ∧
      (15 / 30 ≤ t → D.sumCurve c d t = ψ !₂[1, 56 / 3 - 40 * t, 0]) ∧
      (t ∈ Icc (9 / 20 : ℝ) (31 / 60) → ∃ x y : ℝ, |x| ≤ 2 ∧ |y| ≤ 2 ∧
        D.sumCurve c d t = ψ !₂[x, y, 0]) := fun {c} d hc t ht => by
    obtain ⟨z0, z1, z2, z3, z4⟩ := bandCap_window hc (10 * t - 13 / 3)
    have e : D.sumCurve c d t = D.φ (c (3 * (10 * t - 13 / 3) / 16 - 1 / 16)) := by
      conv_lhs => rw [show t = 13 / 30 + (10 * t - 13 / 3) / 10 by ring]
      exact sumCurve_first D hc d ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [e, z1 (by linarith), hflat]; ring_nf
    · rw [e, z2 (by linarith), hflat]; ring_nf
    · obtain ⟨hx, -⟩ := z3 ⟨by linarith [h.1], by linarith [h.2]⟩
      have hy := z4 ⟨by linarith [h.1], by linarith [h.2]⟩
      refine ⟨_, _, hx, ?_, (e.trans (congrArg D.φ z0)).trans (hflat _ _)⟩
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
      linarith
  obtain ⟨αA, βA, hαA, hβA, hA, eA, fA⟩ := exists_bottomArcs hψ (η := η)
    (a := 9 / 20 - ν) (t₁ := 9 / 20) (t₂ := 31 / 60) (b := 31 / 60 + ν) (lo := 13 / 30)
    (hi := 16 / 30) (by linarith) (by linarith) (by norm_num) (by linarith) (by linarith)
    (by linarith) (m := 40) (p := -20) (r := 56 / 3) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (hloop hc hd).smooth (hloop hc' hd').smooth
    (fun t ht h => by
      obtain ⟨l, r, -⟩ := hlow d hc t ⟨ht.1.le, ht.2.le⟩
      obtain ⟨l', r', -⟩ := hlow d' hc' t ⟨ht.1.le, ht.2.le⟩
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
      rcases h with h | h
      · rw [l (by linarith), l' (by linarith)]
      · rw [r (by linarith), r' (by linarith)])
    (fun t ht => (hlow d hc t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1 (by linarith [ht.2]))
    (fun t ht => (hlow d hc t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.1 (by linarith [ht.1]))
    (fun t ht => (hlow d hc t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2 ht)
    (fun t ht => (hlow d' hc' t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2 ht)
  -- the upper window, seen from below
  set ψ' : E3 → E3 := fun q => ψ (-q)
  have hψ' : IsBandChart ψ' := by
    refine ⟨hψ.smooth.comp contDiff_neg, fun p q e => neg_injective (hψ.injective e),
      fun q => ?_⟩
    have hd : HasFDerivAt ψ' ((fderiv ℝ ψ (-q)).comp (-ContinuousLinearMap.id ℝ E3)) q :=
      (hψ.smooth.differentiable (by simp) _).hasFDerivAt.comp q ((hasFDerivAt_id q).neg)
    rw [hd.fderiv]
    exact (hψ.deriv_injective _).comp neg_injective
  have hneg : ∀ x y : ℝ, ψ !₂[x, y, 0] = ψ' !₂[-x, -y, 0] := fun x y => by
    show _ = ψ _
    congr 1
    ext k
    fin_cases k <;> simp
  have hup : ∀ (c : ℝ → E3) {d : ℝ → E3}, IsBandCap d → ∀ t ∈ Icc (14 / 15 : ℝ) (31 / 30),
      (t < 29 / 30 → D.sumCurve c d t = ψ' !₂[-1, 40 * t + -40, 0]) ∧
      (1 ≤ t → D.sumCurve c d t = ψ' !₂[1, 116 / 3 - 40 * t, 0]) ∧
      (t ∈ Icc (19 / 20 : ℝ) (61 / 60) → ∃ x y : ℝ, |x| ≤ 2 ∧ |y| ≤ 2 ∧
        D.sumCurve c d t = ψ' !₂[x, y, 0]) := fun c {d} hd t ht => by
    obtain ⟨z0, z1, z2, z3, z4⟩ := bandCap_window hd (10 * t - 28 / 3)
    have e : D.sumCurve c d t = D.φ (-d (3 * (10 * t - 28 / 3) / 16 - 1 / 16)) := by
      conv_lhs => rw [show t = 14 / 15 + (10 * t - 28 / 3) / 10 by ring]
      exact sumCurve_second D c hd ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hflat' : ∀ x y : ℝ, D.φ (-!₂[x, y, 0]) = ψ' !₂[x, 4 / 3 * y, 0] := fun x y => by
      rw [show -(!₂[x, y, 0] : E3) = !₂[-x, -y, 0] by ext i; fin_cases i <;> simp, hflat, hneg]
      simp
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [e, z1 (by linarith), hflat']; ring_nf
    · rw [e, z2 (by linarith), hflat']; ring_nf
    · obtain ⟨hx, -⟩ := z3 ⟨by linarith [h.1], by linarith [h.2]⟩
      have hy := z4 ⟨by linarith [h.1], by linarith [h.2]⟩
      refine ⟨_, _, hx, ?_, (e.trans (congrArg (fun q => D.φ (-q)) z0)).trans (hflat' _ _)⟩
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
      linarith
  obtain ⟨αB, βB, hαB, hβB, hB, eB, fB⟩ := exists_bottomArcs hψ' (η := η)
    (a := 19 / 20 - ν) (t₁ := 19 / 20) (t₂ := 61 / 60) (b := 61 / 60 + ν) (lo := 14 / 15)
    (hi := 31 / 30) (by linarith) (by linarith) (by norm_num) (by linarith) (by linarith)
    (by linarith) (m := 40) (p := -40) (r := 116 / 3) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (hloop hc hd).smooth (hloop hc' hd').smooth
    (fun t ht h => by
      obtain ⟨l, r, -⟩ := hup c hd t ⟨ht.1.le, ht.2.le⟩
      obtain ⟨l', r', -⟩ := hup c' hd' t ⟨ht.1.le, ht.2.le⟩
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
      rcases h with h | h
      · rw [l (by linarith), l' (by linarith)]
      · rw [r (by linarith), r' (by linarith)])
    (fun t ht => (hup c hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1 (by linarith [ht.2]))
    (fun t ht => (hup c hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.1 (by linarith [ht.1]))
    (fun t ht => (hup c hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2 ht)
    (fun t ht => (hup c' hd' t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2 ht)
  -- outside the windows
  have hside : ∀ x y, ψ !₂[x, y, 0] ∈ ψ '' thinBandBox η → |y| ≤ 2 + η := by
    rintro x y ⟨q, hq, e⟩
    rw [hψ.injective e] at hq
    simpa using hq.2.1
  have hstrand : ∀ t, t ∈ Icc (1 / 30 : ℝ) (13 / 30) ∨ t ∈ Icc (16 / 30 : ℝ) (14 / 15) →
      D.sumCurve c' d' t = D.sumCurve c d t ∧ D.sumCurve c d t ∉ ψ '' thinBandBox η := by
    have hb0 : ∀ t, D.b t - (0 : ℝ) • D.vb t = D.b t := fun t => by simp
    intro t ht
    rcases ht with ht | ht
    · rw [sumCurve_eq_side_a D c' d' ht, sumCurve_eq_side_a D c d ht]
      refine ⟨rfl, fun ⟨q, hq, e⟩ => ?_⟩
      obtain ⟨hc₁, -, hlt⟩ := hmem q hq
      obtain ⟨s0, s1, s2⟩ := D.cube_a _ _ hc₁ e
      obtain ⟨y0, y1⟩ := abs_lt.1 hlt
      have he : (squeezeSides q : E3) = !₂[-1, 16 * ((squeezeSides q 1 + 2) / 16) - 2, 0] := by
        ext k
        fin_cases k
        · simpa using s0
        · simp; ring
        · simpa using s2
      have hv := (D.side_a ((squeezeSides q 1 + 2) / 16) ⟨by linarith, by linarith⟩).1
      rw [← he] at hv
      obtain ⟨k, hk⟩ := D.injective_a _ _ (e.symm.trans hv.symm)
      have k0 : (-1 : ℝ) < k := by linarith [ht.2]
      have k1 : (k : ℝ) < 0 := by linarith [ht.1]
      have k0' : (-1 : ℤ) < k := by exact_mod_cast k0
      have k1' : k < 0 := by exact_mod_cast k1
      omega
    · rw [sumCurve_eq_side_b D c' d' ht, sumCurve_eq_side_b D c d ht]
      refine ⟨rfl, fun ⟨q, hq, e⟩ => ?_⟩
      obtain ⟨hc₁, -, hlt⟩ := hmem q hq
      obtain ⟨s0, s1, s2⟩ := D.cube_b _ _ hc₁ e
      obtain ⟨y0, y1⟩ := abs_lt.1 hlt
      have he : (squeezeSides q : E3) = !₂[1, 2 - 16 * ((2 - squeezeSides q 1) / 16), 0] := by
        ext k
        fin_cases k
        · simpa using s0
        · simp; ring
        · simpa using s2
      have hv := (D.side_b ((2 - squeezeSides q 1) / 16) ⟨by linarith, by linarith⟩).1
      rw [← he] at hv
      obtain ⟨-, k, hk⟩ := D.injective_annulus 0 (left_mem_Icc.2 D.width_pos.le) 0
        (left_mem_Icc.2 D.width_pos.le) _ _
        ((hb0 _).trans ((e.symm.trans hv.symm).trans (hb0 _).symm))
      have k0 : (-1 : ℝ) < k := by linarith [ht.2]
      have k1 : (k : ℝ) < 0 := by linarith [ht.1]
      have k0' : (-1 : ℤ) < k := by exact_mod_cast k0
      have k1' : k < 0 := by exact_mod_cast k1
      omega
  refine exists_ambientIsotopy_of_flat_arcs hψ hη
    (show 31 / 60 + ν < 19 / 20 - ν by linarith)
    (show 61 / 60 + ν < 9 / 20 - ν + 1 by linarith) hαA hβA hA hαB hβB hB (hloop hc hd)
    (hloop hc' hd') eA (fun t ht => eB t ht) fA (fun t ht => fB t ht) (fun t ht => ?_) hF hFbox
  have hper : ∀ (c d : ℝ → E3) (t : ℝ), D.sumCurve c d t = D.sumCurve c d (t - 1) :=
    fun c d t => (D.periodic_sumCurve (c := c) (d := d)).sub_eq t |>.symm
  rcases ht with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rcases le_or_gt t (16 / 30) with h | h
    · obtain ⟨-, r, -⟩ := hlow d hc t ⟨by linarith, h⟩
      obtain ⟨-, r', -⟩ := hlow d' hc' t ⟨by linarith, h⟩
      rw [r (by linarith), r' (by linarith)]
      refine ⟨rfl, fun hx => ?_⟩
      linarith [(abs_le.1 (hside _ _ hx)).1]
    rcases le_or_gt t (14 / 15) with h' | h'
    · exact hstrand t (.inr ⟨h.le, h'⟩)
    · obtain ⟨l, -, -⟩ := hup c hd t ⟨h'.le, by linarith⟩
      obtain ⟨l', -, -⟩ := hup c' hd' t ⟨h'.le, by linarith⟩
      rw [l (by linarith), l' (by linarith)]
      refine ⟨rfl, ?_⟩
      have e : (!₂[-1, 40 * t + -40, 0] : E3) = !₂[-1, -(40 - 40 * t), 0] := by ring_nf
      rw [e, ← hneg]
      intro hx
      linarith [(abs_le.1 (hside _ _ hx)).2]
  · rcases le_or_gt t (31 / 30) with h | h
    · obtain ⟨-, r, -⟩ := hup c hd t ⟨by linarith, h⟩
      obtain ⟨-, r', -⟩ := hup c' hd' t ⟨by linarith, h⟩
      rw [r (by linarith), r' (by linarith)]
      refine ⟨rfl, ?_⟩
      have e : (!₂[1, 116 / 3 - 40 * t, 0] : E3) = !₂[-(-1), -(40 * t - 116 / 3), 0] := by ring_nf
      rw [e, ← hneg]
      intro hx
      linarith [(abs_le.1 (hside _ _ hx)).2]
    rw [hper c' d' t, hper c d t]
    rcases le_or_gt (t - 1) (13 / 30) with h' | h'
    · exact hstrand _ (.inl ⟨by linarith, h'⟩)
    · obtain ⟨l, -, -⟩ := hlow d hc (t - 1) ⟨h'.le, by linarith⟩
      obtain ⟨l', -, -⟩ := hlow d' hc' (t - 1) ⟨h'.le, by linarith⟩
      rw [l (by linarith), l' (by linarith)]
      refine ⟨rfl, fun hx => ?_⟩
      linarith [(abs_le.1 (hside _ _ hx)).1]

end Kirby.SlideHandlebody

end

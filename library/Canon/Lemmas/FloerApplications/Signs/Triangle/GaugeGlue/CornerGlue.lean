/-
Gauges of triangles with a strip spliced at the middle corner.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.SidesGlue
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Corner

/-!
# Glued gauges at the middle corner

A gauge of a strip read in the coordinates of the middle corner and a gauge of a triangle turned
there by the shift of the strip glue to a gauge of the glued representative, and in it the
potential of the strip is the one rewritten in the coordinates of the triangle.

## Main results

* `FarFloer.Signs.exists_forall_cornerCoordinate_small`: deep points of the middle corner are
  small.
* `FarFloer.Signs.exists_gauge_glueCorner`: gauges at the middle corner.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter HeegaardFloer FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerCoordinate cornerDerivative
  cornerRep scaleBy IsOverTriangle IsTriangleStatic exists_forall_norm_cornerPoint_lt
  cornerCoordinate_cornerPoint)
open FarFloer.ContactIndependence.TriangleOrientation (glueCorner stripPointAtCorner)

noncomputable section

namespace FarFloer.Signs

/-- Points of the triangle deep in the middle corner are small and have coordinates in the half
strip. -/
theorem exists_forall_cornerCoordinate_small :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ p ∈ triangleStrip, (cornerCoordinate p).2 ≤ -R →
      cornerCoordinate p ∈ strip ∧ cornerPoint (cornerCoordinate p) = p ∧ |p.1| < 1 / 8 ∧
        |p.2| < 1 / 8 := by
  obtain ⟨R₀, hR₀⟩ := exists_forall_norm_cornerPoint_lt (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨max R₀ 1, le_max_right _ _, fun p hp hq => ?_⟩
  have hs := fst_lt_half_of_snd_cornerCoordinate_neg hp (by linarith [le_max_right R₀ 1])
  have e := cornerPoint_cornerCoordinate hp hs
  have hn := hR₀ (cornerCoordinate p) (by linarith [le_max_left R₀ 1])
  rw [e] at hn
  exact ⟨(cornerCoordinate_mem hp hs).1, e, (norm_fst_le p).trans_lt hn,
    (norm_snd_le p).trans_lt hn⟩

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y' y v : X} {r r' : StripRep d X}
  {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}
  {Jab Jbc Jac J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {F : FramedTriple (d := d) Tα Tβ Tγ}
  {k k' : ℤ} {G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {R R' : ℝ}

/-- **Gauges at the middle corner.**  The gauge of the triangle is turned there by the shift of the
strip; in the glued gauge the potential is glued from the potentials. -/
theorem exists_gauge_glueCorner {φ : WhitneyClass Tβ Tγ y' y} (hr : IsOverTriangle r K ψ)
    (hr' : r'.IsOver φ) (hK : IsComplexFamily K)
    (hJ : ∀ (s : ℝ) (q : X) (w : Fin d → ℂ),
      (show Fin d → ℂ from J s q w) = Complex.I • w)
    (hG : IsTriangleGauge F r x y v k G) (hG' : IsGauge F.bc r' y' y k' G')
    (hst : IsTriangleStatic r K Jab Jbc Jac R) (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r'.frame (s, R) = (cornerRep r K).frame (s, -R))
    (hGst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R', G (s, t) = G (s, -R') ∧ G (s, -t) = G (s, R') ∧
      G (cornerPoint (s, t)) = G (cornerPoint (s, -R')))
    (hG'st : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → R' ≤ |t| → R' ≤ |t'| →
      G' (s, t) = G' (s, t')) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      IsTriangleGauge F (glueCorner r r' J T) x y' v (k + k')
        (fun p => if (cornerCoordinate p).2 ≤ -T then G' (stripPointAtCorner T p)
          else G p * phaseField middlePhase k' p) ∧
      EqOn (gaugePotential (glueCorner r r' J T)
          (fun p => if (cornerCoordinate p).2 ≤ -T then G' (stripPointAtCorner T p)
            else G p * phaseField middlePhase k' p))
        (cornerGlueField (phasePotential middlePhase k' (gaugePotential r G))
          (gaugePotential r' G') T)
        triangleStrip := by
  have hR1 : 1 ≤ R := hst.1
  obtain ⟨Rs, hRs1, hRs⟩ := exists_forall_cornerCoordinate_small
  obtain ⟨Rp, hRp1, hRp⟩ := phases_cornerPoint
  set M := max (max R |R'|) (max Rs Rp)
  have hMR : R ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hMR' : R' ≤ M := ((le_abs_self R').trans (le_max_right _ _)).trans (le_max_left _ _)
  have hMs : Rs ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMp : Rp ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hH := hG.turn_middle hr hK k'
  set H := fun p => G p * phaseField (d := d) middlePhase k' p with hHdef
  -- the two gauges agree where they meet
  have hagree : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t₁ ≥ M, ∀ t₂ ≤ -M,
      G' (s, t₁) = H (cornerPoint (s, t₂)) := by
    intro s hs t₁ ht₁ t₂ ht₂
    obtain ⟨m₁, g₁⟩ := IsGauge.mul_eq_of_static hr'.2.2.2.2.2.2 hG'.right (R := M) hs
      (t := t₁) (by simpa using ht₁) fun t' ht' => by
        replace ht' : M ≤ t' := by simpa using ht'
        obtain ⟨e1, e2, -⟩ := hst' s t' t₁ (mul_nonneg (by linarith) (by linarith))
          (by linarith [le_abs_self t']) (by linarith [le_abs_self t₁])
        exact ⟨e1, e2, hG'st s hs t' t₁ (mul_nonneg (by linarith) (by linarith))
          (by linarith [le_abs_self t']) (by linarith [le_abs_self t₁])⟩
    obtain ⟨-, -, m₂, g₂⟩ := hG.static_values hr hst hGst hs (t := t₂)
      (by linarith [max_le hMR hMR'])
    have ef : r'.frame (s, t₁) = r.frame (cornerPoint (s, t₂)) := by
      rw [(hst' s t₁ R (mul_nonneg (by linarith) (by linarith)) (by linarith [le_abs_self t₁])
        (le_abs_self R)).2.1, hseam s hs,
        ← ((still_of_isTriangleStatic hr hst hs (t := t₂) (t' := -R)).2
          (by linarith) le_rfl).2.1]
      rfl
    have hu : IsUnit (r'.frameInChart y (s, t₁)) := frameInChart_inverse
      (hr'.2.1 _ ⟨hs, mem_univ _⟩) (m₁.symm ▸ mem_extChartAt_source y)
    have efc : r.frameInChart y (cornerPoint (s, t₂)) = r'.frameInChart y (s, t₁) := by
      rw [frameInChart_eq, frameInChart_eq, m₁, m₂, ef]
    rw [efc] at g₂
    refine hu.mul_left_cancel (g₁.trans ?_)
    simp only [hHdef, phaseField, (hRp (s, t₂) hs (show t₂ ≤ -Rp by linarith)).2,
      endRotation_shiftEnd_sub_one]
    rw [← mul_assoc, g₂]
    have h := mul_endRotation_shift ((F.bc.frameβ y).restrictScalars ℝ) (F.bc.angle y) 0 k' s
    rw [shiftEnd_zero, zero_add] at h
    exact h.symm
  refine ⟨M + 1, fun T hT => ?_⟩
  set Kg := fun p : ℝ × ℝ =>
    if (cornerCoordinate p).2 ≤ -T then G' (stripPointAtCorner T p) else H p with hKg
  have hKp : ∀ p : ℝ × ℝ, Kg p =
      if (cornerCoordinate p).2 ≤ -T then G' (stripPointAtCorner T p) else H p := fun p => rfl
  have hfr : ∀ p : ℝ × ℝ, (glueCorner r r' J T).frame p =
      if (cornerCoordinate p).2 ≤ -T then r'.frame (stripPointAtCorner T p) else r.frame p :=
    fun p => rfl
  have hmp : ∀ p : ℝ × ℝ, (glueCorner r r' J T).map p =
      if (cornerCoordinate p).2 ≤ -T then r'.map (stripPointAtCorner T p) else r.map p :=
    fun p => rfl
  have hin : ∀ {p : ℝ × ℝ}, p ∈ triangleStrip → (cornerCoordinate p).2 ≤ -T →
      cornerCoordinate p ∈ strip ∧ cornerPoint (cornerCoordinate p) = p ∧ |p.1| < 1 / 8 ∧
        |p.2| < 1 / 8 := fun hp h => hRs _ hp (by linarith)
  have hmem : ∀ {p : ℝ × ℝ}, p ∈ triangleStrip → (cornerCoordinate p).2 ≤ -T →
      stripPointAtCorner T p ∈ strip := fun hp h => ⟨(hin hp h).1.1, mem_univ _⟩
  have hout : ∀ {p : ℝ × ℝ}, p ∈ triangleStrip → 1 / 8 ≤ |p.1| ∨ 1 / 8 ≤ |p.2| →
      ¬(cornerCoordinate p).2 ≤ -T := fun hp h hc => by
    obtain ⟨-, -, h1, h2⟩ := hin hp hc
    rcases h with h | h <;> linarith
  have hdeep : ∀ {q : ℝ × ℝ}, q ∈ strip → q.2 < -T + 1 →
      cornerPoint q ∈ triangleStrip ∧ cornerCoordinate (cornerPoint q) = q ∧
        Kg (cornerPoint q) = G' (q.1, q.2 + 2 * T) := fun {q} hq h => by
    have hq0 : q.2 < 0 := by linarith
    have ec : cornerCoordinate (cornerPoint q) = q := cornerCoordinate_cornerPoint hq0 hq.1
    refine ⟨(cornerPoint_mem hq hq0).1, ec, ?_⟩
    rw [hKp, stripPointAtCorner, ec]
    split_ifs with h0
    · rfl
    · exact (hagree q.1 hq.1 _ (by linarith [not_le.1 h0]) q.2 (by linarith)).symm
  have hcont : ∀ {p : ℝ × ℝ}, p ∈ triangleStrip → p.1 < 1 / 2 →
      Tendsto (fun q => (cornerCoordinate q).2) (𝓝[triangleStrip] p)
        (𝓝 (cornerCoordinate p).2) := fun {p} hp hs =>
    (((continuous_snd.comp_continuousOn contDiffOn_cornerCoordinate.continuousOn) p
      ⟨hp, hs⟩).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ ((isOpen_Iio.preimage continuous_fst).mem_nhds hs)))
  have hcorner : ∀ {p : ℝ × ℝ}, p ∈ triangleStrip → p.1 < 1 / 2 →
      (cornerCoordinate p).2 < -T + 1 →
      Kg =ᶠ[𝓝[triangleStrip] p] fun q => G' (stripPointAtCorner T q) := fun {p} hp hs h => by
    filter_upwards [self_mem_nhdsWithin, hcont hp hs (Iio_mem_nhds h),
      nhdsWithin_le_nhds ((isOpen_Iio.preimage continuous_fst).mem_nhds hs)] with q hq hq1 hq2
    have hq' := cornerCoordinate_mem hq hq2
    obtain ⟨-, -, e⟩ := hdeep hq'.1 hq1
    rw [cornerPoint_cornerCoordinate hq hq2] at e
    exact e
  have hbody : ∀ {p : ℝ × ℝ}, p ∈ triangleStrip →
      (1 / 4 ≤ p.1 ∨ -T < (cornerCoordinate p).2) → Kg =ᶠ[𝓝[triangleStrip] p] H := by
    intro p hp h
    rcases le_or_gt (1 / 4) p.1 with hs | hs
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((isOpen_Ioi.preimage continuous_fst).mem_nhds
          (show p ∈ Prod.fst ⁻¹' Ioi (1 / 8 : ℝ) from show (1 / 8 : ℝ) < p.1 by linarith))]
        with q hq hq1
      exact if_neg (hout hq (Or.inl ((le_of_lt (show (1 / 8 : ℝ) < q.1 from hq1)).trans
        (le_abs_self _))))
    · have h' := h.resolve_left (not_le.2 hs)
      filter_upwards [hcont hp (by linarith) (Ioi_mem_nhds h')] with q hq
      exact if_neg (not_le.2 hq)
  refine ⟨⟨?_, fun p hp => ?_, fun p hp w => ?_, fun t w => ?_, fun t ht w => ?_,
    fun t ht w => ?_, ?_, ?_, ?_⟩, fun p hp => ?_⟩
  · refine contDiffOn_of_eventually_eq_or
      (A := triangleStrip ∩ {p : ℝ × ℝ | p.1 < 1 / 2}) (B := triangleStrip)
      (f := fun q => G' (stripPointAtCorner T q))
      (hG'.contDiffOn.comp ((contDiff_fst.comp_contDiffOn contDiffOn_cornerCoordinate).prodMk
        ((contDiff_snd.comp_contDiffOn contDiffOn_cornerCoordinate).add contDiffOn_const))
        fun q hq => ⟨(cornerCoordinate_mem hq.1 hq.2).1.1, mem_univ _⟩)
      hH.contDiffOn fun p hp => ?_
    rcases le_or_gt (1 / 4) p.1 with hs | hs
    · exact Or.inr ⟨self_mem_nhdsWithin, hbody hp (Or.inl hs)⟩
    rcases lt_or_ge (cornerCoordinate p).2 (-T + 1) with h | h
    · exact Or.inl ⟨inter_mem_nhdsWithin _ ((isOpen_Iio.preimage continuous_fst).mem_nhds
        (show p.1 < 1 / 2 by linarith)), hcorner hp (by linarith) h⟩
    · exact Or.inr ⟨self_mem_nhdsWithin, hbody hp (Or.inr (by linarith))⟩
  · rw [hKp]
    split_ifs with h
    exacts [hG'.bijective _ (hmem hp h), hH.bijective _ hp]
  · rw [hfr, hKp]
    split_ifs with h
    exacts [hG'.map_smul_I _ (hmem hp h) w, hH.map_smul_I _ hp w]
  · have hn := hout (p := (1, t)) ⟨⟨by simp, mem_univ _⟩, fun h => by
      simpa using congrArg Prod.fst (mem_singleton_iff.1 h)⟩ (Or.inl (by norm_num))
    rw [hfr, hKp, hmp, if_neg hn, if_neg hn, if_neg hn]
    exact hH.edge_one t w
  · rw [hfr, hKp, hmp]
    split_ifs with h
    · have e : stripPointAtCorner T (0, t) = (1, (cornerCoordinate (0, t)).2 + 2 * T) :=
        Prod.ext (cornerCoordinate_edge.2 ht) rfl
      rw [e, hG'.edge_one, F.frame_β _ (map_edge_mem hr' _).1]
    · exact hH.edge_lower t ht w
  · rw [hfr, hKp, hmp]
    split_ifs with h
    · have e : stripPointAtCorner T (0, t) = (0, (cornerCoordinate (0, t)).2 + 2 * T) :=
        Prod.ext (cornerCoordinate_edge.1 ht) rfl
      rw [e, hG'.edge_zero, F.frame_γ _ (map_edge_mem hr' _).2]
    · exact hH.edge_upper t ht w
  · refine convergesAtEnd_congr_tail (R₀ := 1) hH.left fun q hq hR => ?_
    replace hR : q.2 < -1 := by simp at hR; linarith
    have hn := hout (mem_triangleStrip_of_time_ne hq.1 (show q.2 ≠ 0 by linarith))
      (Or.inr (show (1 / 8 : ℝ) ≤ |q.2| by linarith [neg_le_abs q.2]))
    simp only [frameInChart_eq, hfr, hmp, hKp, if_neg hn]
  · refine convergesAtEnd_congr_tail (R₀ := T) (convergesAtEnd_translate hG'.left (-(2 * T)))
      fun q hq hR => ?_
    replace hR : q.2 < -T := by simp at hR; linarith
    obtain ⟨-, ec, -⟩ := hdeep hq (by linarith)
    have hc : q.2 ≤ -T := hR.le
    simp only [frameInChart_eq, hfr, hmp, hKp, stripPointAtCorner, ec, if_pos hc, sub_neg_eq_add]
  · refine convergesAtEnd_congr_tail (R₀ := 1) hH.right fun q hq hR => ?_
    replace hR : 1 < q.2 := by simpa using hR
    have hn := hout (mem_triangleStrip_of_time_ne hq.1 (show q.2 ≠ 0 by linarith))
      (Or.inr (show (1 / 8 : ℝ) ≤ |q.2| by linarith [le_abs_self q.2]))
    simp only [frameInChart_eq, hfr, hmp, hKp, if_neg hn]
  · by_cases h : (cornerCoordinate p).2 ≤ -T
    · obtain ⟨hq, ecp, h1, -⟩ := hin hp h
      set q := cornerCoordinate p with hqd
      have hq0 : q.2 < 0 := by linarith
      set u := stripPointAtCorner T p with hud
      have hu : u ∈ strip := hmem hp h
      set c := cornerDerivative q with hc
      have hcne : conj c ≠ 0 := by simpa using cornerDerivative_ne_zero hq0
      have hKd : DifferentiableWithinAt ℝ Kg strip p := by
        have hs : p.1 < 1 / 2 := by linarith [le_abs_self p.1]
        have hd : ContDiffOn ℝ ∞ (fun w => G' (stripPointAtCorner T w))
            (triangleStrip ∩ {p : ℝ × ℝ | p.1 < 1 / 2}) :=
          hG'.contDiffOn.comp ((contDiff_fst.comp_contDiffOn contDiffOn_cornerCoordinate).prodMk
            ((contDiff_snd.comp_contDiffOn contDiffOn_cornerCoordinate).add contDiffOn_const))
            fun w hw => ⟨(cornerCoordinate_mem hw.1 hw.2).1.1, mem_univ _⟩
        refine (((hd p ⟨hp, hs⟩).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
          ?_).congr_of_eventuallyEq ?_ (if_pos h)
        · rw [nhdsWithin_strip_eq hp]
          exact inter_mem_nhdsWithin _ ((isOpen_Iio.preimage continuous_fst).mem_nhds hs)
        · rw [nhdsWithin_strip_eq hp]
          exact hcorner hp hs (by linarith)
      have hD : ∀ w : ℝ × ℝ, fderivWithin ℝ G' strip u w =
          (c.re * w.1 - c.im * w.2) • fderivWithin ℝ Kg strip p (1, 0) +
            (c.re * w.2 + c.im * w.1) • fderivWithin ℝ Kg strip p (0, 1) := by
        intro w
        have e := fderivWithin_comp_cornerPoint (f := Kg) hq hq0 (by rw [ecp]; exact hKd) w
        rw [ecp] at e
        rw [← e]
        have hev : (Kg ∘ cornerPoint) =ᶠ[𝓝[strip] q] fun w => G' (w + ((0 : ℝ), 2 * T)) := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
            (continuous_snd.continuousAt.preimage_mem_nhds
              (Iio_mem_nhds (show q.2 < -T + 1 by linarith)))] with w hw hw1
          rw [Function.comp_apply, (hdeep hw hw1).2.2]
          simp [Prod.add_def]
        rw [hev.fderivWithin_eq (hev.eq_of_nhdsWithin hq), fderivWithin_comp_add_right,
          vadd_strip]
        simp [hud, hqd, stripPointAtCorner, Prod.add_def]
      set A := FloerAnalysis.Orientation.frameStructure r' u with hA
      have hAJ : (r'.coframe u).comp ((J u.1 (r'.map u) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp
          (r'.frame u)) = A := by
        ext w : 1
        rw [hA, frameStructure_apply]
        exact congrArg (r'.coframe u) (hJ _ _ _)
      have hcomm : ∀ w, Ring.inverse (G' u) (A w) = Complex.I • Ring.inverse (G' u) w := by
        have e : A * G' u = G' u * FloerAnalysis.Gauge.mulI d := by
          ext w : 1
          show r'.coframe u (Complex.I • r'.frame u (G' u w)) = G' u (Complex.I • w)
          rw [← hG'.map_smul_I u hu w]
          exact DFunLike.congr_fun (hr'.2.1 u hu).2 _
        have e' : Ring.inverse (G' u) * A =
            FloerAnalysis.Gauge.mulI d * Ring.inverse (G' u) := by
          calc Ring.inverse (G' u) * A
              = Ring.inverse (G' u) * (A * G' u) * Ring.inverse (G' u) := by
                rw [mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ (hG'.isUnit hu), mul_one]
            _ = _ := by
                rw [e, ← mul_assoc, Ring.inverse_mul_cancel _ (hG'.isUnit hu), one_mul]
        exact fun w => DFunLike.congr_fun e' w
      rw [cornerGlueField, if_pos h, ← hqd, ← hc, ← hud, gaugePotential_eq, hKp, if_pos h,
        ← hud,
        show FloerAnalysis.Orientation.frameStructure (glueCorner r r' J T) p = A by
          simp [hA, FloerAnalysis.Orientation.frameStructure, glueCorner, StripRep.frame,
            StripRep.coframe, ← hqd, hud, h],
        show (glueCorner r r' J T).potential p = (scaleBy (conj c)⁻¹ A).comp (r'.potential u) by
          rw [← hAJ]
          show (if _ then _ else _) = _
          rw [if_pos h]]
      ext w : 1
      rw [gaugePotential_eq, hD, hD, ContinuousLinearMap.comp_apply, scaleBy_mulI_apply]
      simp only [hA] at hcomm ⊢
      simp only [mul_apply_eq_comp, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        scaleBy, ContinuousLinearMap.id_apply, map_add, map_smul, hcomm, smul_add,
        mul_one, mul_zero, sub_zero, zero_sub, zero_add, add_zero]
      simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
      have hcc : conj c = (c.re : ℂ) - (c.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      have hinv : (conj c)⁻¹ * conj c = 1 := inv_mul_cancel₀ hcne
      have hd' : (((conj c)⁻¹).re : ℂ) + (((conj c)⁻¹).im : ℂ) * Complex.I = (conj c)⁻¹ :=
        Complex.re_add_im _
      generalize (conj c)⁻¹ = z at hinv hd' ⊢
      rw [hcc] at hinv
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.coe_algebraMap]
      push_cast
      linear_combination (Ring.inverse (G' u) (fderivWithin ℝ Kg strip p (1, 0) w) i +
          Complex.I * Ring.inverse (G' u) (fderivWithin ℝ Kg strip p (0, 1) w) i) * hinv.symm +
        Ring.inverse (G' u) (r'.potential u (G' u w)) i * hd' +
        (Ring.inverse (G' u) (fderivWithin ℝ Kg strip p (0, 1) w) i * (-(z * (c.im : ℂ)))) *
          Complex.I_mul_I
    · rw [cornerGlueField, if_neg h, 
        ← hG.gaugePotential_mul_phase hr isTurnPhase_middlePhase.contDiffOn k' hp]
      have e := gaugePotential_eq_translate (r := r) (q := glueCorner r r' J T) (G := H)
        (H := Kg) (c := 0) hp.1 ?_ ?_ ?_
      · simpa using e
      · simp [FloerAnalysis.Orientation.frameStructure, glueCorner, StripRep.frame,
          StripRep.coframe, h]
      · simp [glueCorner, StripRep.potential, h]
      · simp only [sub_zero]
        rw [nhdsWithin_strip_eq hp]
        exact hbody hp (Or.inr (not_le.1 h))

end FarFloer.Signs

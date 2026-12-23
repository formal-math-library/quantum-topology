/-
Gauges of triangles with a strip spliced at one of the two ends.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Static
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Turn
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSign

/-!
# Glued gauges at the two ends

A gauge of a strip and one of a triangle, both constant near the corners, glue to a gauge of the
glued representative: at the first corner the gauge of the triangle is turned by the shift of the
strip, at the last one the gauge of the strip by the shift of the triangle.  The shifts add and
the potential is glued from the potentials.

## Main results

* `FarFloer.Signs.exists_gauge_glueIncoming`: gauges at the first corner.
* `FarFloer.Signs.exists_gauge_glueOutgoing`: gauges at the last corner.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerRep IsOverTriangle
  IsTriangleStatic exists_forall_norm_cornerPoint_lt)
open FarFloer.ContactIndependence.TriangleOrientation (glueIncoming glueOutgoing)

noncomputable section

namespace FarFloer.Signs

/-- A field that is near each point of a set one of two smooth fields is smooth. -/
theorem contDiffOn_of_eventually_eq_or {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set (ℝ × ℝ)} {K f g : ℝ × ℝ → F} {A B : Set (ℝ × ℝ)}
    (hf : ContDiffOn ℝ ∞ f A) (hg : ContDiffOn ℝ ∞ g B)
    (h : ∀ p ∈ S, (A ∈ 𝓝[S] p ∧ K =ᶠ[𝓝[S] p] f) ∨ (B ∈ 𝓝[S] p ∧ K =ᶠ[𝓝[S] p] g)) :
    ContDiffOn ℝ ∞ K S := by
  intro p hp
  rcases h p hp with ⟨hA, e⟩ | ⟨hB, e⟩
  · exact ((hf p (mem_of_mem_nhdsWithin hp hA)).mono_of_mem_nhdsWithin hA).congr_of_eventuallyEq e
      (e.eq_of_nhdsWithin hp)
  · exact ((hg p (mem_of_mem_nhdsWithin hp hB)).mono_of_mem_nhdsWithin hB).congr_of_eventuallyEq e
      (e.eq_of_nhdsWithin hp)

/-- Near a point of the triangle the strip is the triangle. -/
theorem nhdsWithin_strip_eq {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    𝓝[strip] p = 𝓝[triangleStrip] p :=
  (nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hp.2))).symm

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x' x y v v' : X} {r r' : StripRep d X}
  {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {F : FramedTriple (d := d) Tα Tβ Tγ}
  {k k' : ℤ} {G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {R R' : ℝ}

/-- A point of the strip of nonzero time lies in the triangle. -/
theorem mem_triangleStrip_of_time_ne {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ≠ 0) :
    ((s, t) : ℝ × ℝ) ∈ triangleStrip :=
  ⟨⟨hs, mem_univ _⟩, fun h => ht (congrArg Prod.snd (mem_singleton_iff.1 h))⟩

/-- **Gauges at the first corner.**  For a strip and a triangle that stand still beyond `R` with
the same frame where they meet and gauges constant beyond `R'`, for all long gluing times the
glued gauge is one of the glued representative and its potential is glued from the potentials. -/
theorem exists_gauge_glueIncoming {φ : WhitneyClass Tα Tβ x' x} (hr' : r'.IsOver φ)
    (hr : IsOverTriangle r K ψ) (hK : IsComplexFamily K) (hG' : IsGauge F.ab r' x' x k' G')
    (hG : IsTriangleGauge F r x y v k G) (hst' : r'.IsStaticBeyond R)
    (hst : IsTriangleStatic r K Jab Jbc Jac R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r'.frame (s, R) = r.frame (s, -R))
    (hG'st : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → R' ≤ |t| → R' ≤ |t'| →
      G' (s, t) = G' (s, t'))
    (hGst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R', G (s, t) = G (s, -R') ∧ G (s, -t) = G (s, R') ∧
      G (cornerPoint (s, t)) = G (cornerPoint (s, -R'))) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      IsTriangleGauge F (glueIncoming r' r T) x' y v (k + k')
        (incomingField G' (fun p => G p * phaseField sidePhase k' p) T) ∧
      EqOn (gaugePotential (glueIncoming r' r T)
          (incomingField G' (fun p => G p * phaseField sidePhase k' p) T))
        (incomingField (gaugePotential r' G') (phasePotential sidePhase k' (gaugePotential r G)) T)
        triangleStrip := by
  have hR1 : 1 ≤ R := hst.1
  set M := max R |R'|
  have hMR : R ≤ M := le_max_left _ _
  have hMR' : R' ≤ M := (le_abs_self R').trans (le_max_right _ _)
  have hH := hG.turn_sides hr hK k'
  set H := fun p => G p * phaseField (d := d) sidePhase k' p with hHdef
  -- the two gauges agree where they meet
  have hagree : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t₁ ≥ M, ∀ t₂ ≤ -M,
      G' (s, t₁) = H (s, t₂) := by
    intro s hs t₁ ht₁ t₂ ht₂
    obtain ⟨m₁, g₁⟩ := IsGauge.mul_eq_of_static hr'.2.2.2.2.2.2 hG'.right (R := M) hs
      (t := t₁) (by simpa using ht₁) fun t' ht' => by
        replace ht' : M ≤ t' := by simpa using ht'
        obtain ⟨e1, e2, -⟩ := hst' s t' t₁ (mul_nonneg (by linarith) (by linarith))
          (by linarith [le_abs_self t']) (by linarith [le_abs_self t₁])
        exact ⟨e1, e2, hG'st s hs t' t₁ (mul_nonneg (by linarith) (by linarith))
          (by linarith [le_abs_self t']) (by linarith [le_abs_self t₁])⟩
    obtain ⟨⟨m₂, g₂⟩, -⟩ := hG.static_values hr hst hGst hs (t := t₂)
      (by linarith [max_le hMR hMR'])
    have ef : r'.frame (s, t₁) = r.frame (s, t₂) := by
      rw [(hst' s t₁ R (mul_nonneg (by linarith) (by linarith)) (by linarith [le_abs_self t₁])
        (le_abs_self R)).2.1, hseam s hs,
        ← ((still_of_isTriangleStatic hr hst hs (t := t₂) (t' := -R)).1 (-1)
          (by simp; linarith) (by simp)).2.1]
    have hu : IsUnit (r'.frameInChart x (s, t₁)) := frameInChart_inverse
      (hr'.2.1 _ ⟨hs, mem_univ _⟩) (m₁.symm ▸ mem_extChartAt_source x)
    have efc : r.frameInChart x (s, t₂) = r'.frameInChart x (s, t₁) := by
      rw [frameInChart_eq, frameInChart_eq, m₁, m₂, ef]
    rw [efc] at g₂
    refine hu.mul_left_cancel (g₁.trans ?_)
    simp only [hHdef, phaseField, sidePhase_tail s (show 1 ≤ |t₂| by linarith [neg_le_abs t₂])]
    rw [← mul_assoc, g₂]
    have h := mul_endRotation_shift ((F.ab.frameβ x).restrictScalars ℝ) (F.ab.angle x) 0 k' s
    rw [shiftEnd_zero, zero_add] at h
    exact h.symm
  obtain ⟨R₀, hR₀⟩ := exists_forall_norm_cornerPoint_lt (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨M + 1, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := by linarith
  set Kg := incomingField G' H T
  have hKp : ∀ p : ℝ × ℝ, Kg p = if p.2 ≤ -T then G' (p.1, p.2 + 2 * T) else H p := fun p => rfl
  have hfr : ∀ p : ℝ × ℝ, (glueIncoming r' r T).frame p =
      if p.2 ≤ -T then r'.frame (p.1, p.2 + 2 * T) else r.frame p := fun p => rfl
  have hmp : ∀ p : ℝ × ℝ, (glueIncoming r' r T).map p =
      if p.2 ≤ -T then r'.map (p.1, p.2 + 2 * T) else r.map p := fun p => rfl
  -- near each point one of the two pieces
  have hlate : ∀ {p : ℝ × ℝ}, -T < p.2 → Kg =ᶠ[𝓝[triangleStrip] p] H := fun {p} h => by
    filter_upwards [nhdsWithin_le_nhds (continuous_snd.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds h))] with q hq
    exact if_neg (not_le.2 hq)
  have hearly : ∀ {p : ℝ × ℝ}, p.2 < -T + 1 →
      Kg =ᶠ[𝓝[triangleStrip] p] fun q => G' (q.1, q.2 + 2 * T) := fun {p} h => by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds h))] with q hq hq1
    rw [hKp]
    split_ifs with h0
    · rfl
    · exact (hagree q.1 hq.1.1 _ (by linarith [not_le.1 h0]) q.2
        (by linarith [show q.2 < -T + 1 from hq1])).symm
  refine ⟨⟨?_, fun p hp => ?_, fun p hp w => ?_, fun t w => ?_, fun t ht w => ?_,
    fun t ht w => ?_, ?_, ?_, ?_⟩, fun p hp => ?_⟩
  · refine contDiffOn_of_eventually_eq_or (A := triangleStrip) (B := triangleStrip)
      (f := fun q => G' (q.1, q.2 + 2 * T))
      (hG'.contDiffOn.comp
        (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contDiffOn
        fun q hq => ⟨hq.1.1, mem_univ _⟩) hH.contDiffOn fun p _ => ?_
    rcases lt_or_ge p.2 (-T + 1) with h | h
    · exact Or.inl ⟨self_mem_nhdsWithin, hearly h⟩
    · exact Or.inr ⟨self_mem_nhdsWithin, hlate (by linarith)⟩
  · rw [hKp]
    split_ifs
    exacts [hG'.bijective _ ⟨hp.1.1, mem_univ _⟩, hH.bijective _ hp]
  · rw [hfr, hKp]
    split_ifs
    exacts [hG'.map_smul_I (p.1, p.2 + 2 * T) ⟨hp.1.1, mem_univ _⟩ w, hH.map_smul_I _ hp w]
  · rw [hfr, hKp, hmp]
    split_ifs
    exacts [hG'.edge_one _ w, hH.edge_one t w]
  · rw [hfr, hKp, hmp]
    split_ifs
    exacts [hG'.edge_zero _ w, hH.edge_lower t ht w]
  · rw [hfr, hKp, hmp, if_neg (show ¬((0 : ℝ), t).2 ≤ -T by simp; linarith),
      if_neg (show ¬((0 : ℝ), t).2 ≤ -T by simp; linarith),
      if_neg (show ¬((0 : ℝ), t).2 ≤ -T by simp; linarith)]
    exact hH.edge_upper t ht w
  · refine convergesAtEnd_congr_tail (R₀ := T) (convergesAtEnd_translate hG'.left (-(2 * T)))
      fun q _ hq => ?_
    replace hq : q.2 ≤ -T := by simp at hq; linarith
    simp only [frameInChart_eq, hfr, hmp, hKp, if_pos hq, sub_neg_eq_add]
  · refine convergesAtEnd_congr_tail (R₀ := max R₀ 0) hH.corner fun q hq hR => ?_
    replace hR : q.2 ≤ -R₀ := by simp at hR; linarith
    have hn : ¬(cornerPoint q).2 ≤ -T := by
      linarith [(abs_lt.1 ((norm_snd_le (cornerPoint q)).trans_lt (hR₀ q hR))).1]
    simp only [frameInChart_eq, hfr, hmp, hKp, if_neg hn]
  · refine convergesAtEnd_congr_tail (R₀ := 0) hH.right fun q _ hq => ?_
    replace hq : ¬q.2 ≤ -T := by simp at hq; linarith
    simp only [frameInChart_eq, hfr, hmp, hKp, if_neg hq]
  · by_cases h : p.2 ≤ -T
    · rw [incomingField, if_pos h]
      have e := gaugePotential_eq_translate (r := r') (q := glueIncoming r' r T) (G := G')
        (H := Kg) (c := -(2 * T)) hp.1 ?_ ?_ ?_
      · simpa using e
      · simp [FloerAnalysis.Orientation.frameStructure, glueIncoming, StripRep.frame,
          StripRep.coframe, h]
      · simp [glueIncoming, StripRep.potential, h]
      · simp only [sub_neg_eq_add]
        rw [nhdsWithin_strip_eq hp]
        exact hearly (by linarith)
    · rw [incomingField, if_neg h, 
        ← hG.gaugePotential_mul_phase hr isTurnPhase_sidePhase.contDiffOn k' hp]
      have e := gaugePotential_eq_translate (r := r) (q := glueIncoming r' r T) (G := H)
        (H := Kg) (c := 0) hp.1 ?_ ?_ ?_
      · simpa using e
      · simp [FloerAnalysis.Orientation.frameStructure, glueIncoming, StripRep.frame,
          StripRep.coframe, h]
      · simp [glueIncoming, StripRep.potential, h]
      · simp only [sub_zero]
        rw [nhdsWithin_strip_eq hp]
        exact hlate (not_le.1 h)

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **Gauges at the last corner.**  The gauge of the strip is turned by the shift of the gauge of
the triangle. -/
theorem exists_gauge_glueOutgoing {φ : WhitneyClass Tα Tγ v v'} (hr : IsOverTriangle r K ψ)
    (hr' : r'.IsOver φ) (hG : IsTriangleGauge F r x y v k G)
    (hG' : IsGauge F.ac r' v v' k' G') (hst : IsTriangleStatic r K Jab Jbc Jac R)
    (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, R) = r'.frame (s, -R))
    (hGst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R', G (s, t) = G (s, -R') ∧ G (s, -t) = G (s, R') ∧
      G (cornerPoint (s, t)) = G (cornerPoint (s, -R')))
    (hG'st : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → R' ≤ |t| → R' ≤ |t'| →
      G' (s, t) = G' (s, t')) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      IsTriangleGauge F (glueOutgoing r r' T) x y v' (k + k')
        (outgoingField G
          (fun q => G' q * FloerAnalysis.TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) q.1) T) ∧
      EqOn (gaugePotential (glueOutgoing r r' T) (outgoingField G
          (fun q => G' q * FloerAnalysis.TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) q.1) T))
        (outgoingField (gaugePotential r G) (turnPotential k (gaugePotential r' G')) T)
        triangleStrip := by
  have hR1 : 1 ≤ R := hst.1
  set M := max R |R'|
  have hMR : R ≤ M := le_max_left _ _
  have hMR' : R' ≤ M := (le_abs_self R').trans (le_max_right _ _)
  set H := fun q : ℝ × ℝ => G' q * FloerAnalysis.TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) q.1
    with hHdef
  have hagree : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t₁ ≥ M, ∀ t₂ ≤ -M, G (s, t₁) = H (s, t₂) := by
    intro s hs t₁ ht₁ t₂ ht₂
    obtain ⟨m₂, g₂⟩ := IsGauge.mul_eq_of_static hr'.2.2.2.2.2.1 hG'.left (R := M) hs
      (t := t₂) (by simp; linarith) fun t' ht' => by
        replace ht' : t' ≤ -M := by simp at ht'; linarith
        obtain ⟨e1, e2, -⟩ := hst' s t' t₂
          (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
          (by linarith [neg_le_abs t']) (by linarith [neg_le_abs t₂])
        exact ⟨e1, e2, hG'st s hs t' t₂
          (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
          (by linarith [neg_le_abs t']) (by linarith [neg_le_abs t₂])⟩
    obtain ⟨-, ⟨m₁, g₁⟩, -⟩ := hG.static_values hr hst hGst hs (t := -t₁)
      (by linarith [max_le hMR hMR'])
    rw [neg_neg] at m₁ g₁
    have ef : r.frame (s, t₁) = r'.frame (s, t₂) := by
      rw [((still_of_isTriangleStatic hr hst hs (t := t₁) (t' := R)).1 1
          (by simp; linarith) (by simp)).2.1, hseam s hs,
        (hst' s (-R) t₂ (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
          (by rw [abs_neg]; exact le_abs_self R) (by linarith [neg_le_abs t₂])).2.1]
    have hu : IsUnit (r.frameInChart v (s, t₁)) := frameInChart_inverse
      (hr.2.1 _ (mem_triangleStrip_of_time_ne hs (show t₁ ≠ 0 by linarith)))
      (m₁.symm ▸ mem_extChartAt_source v)
    have efc : r'.frameInChart v (s, t₂) = r.frameInChart v (s, t₁) := by
      rw [frameInChart_eq, frameInChart_eq, m₁, m₂, ef]
    rw [efc] at g₂
    refine hu.mul_left_cancel (g₁.trans ?_)
    simp only [hHdef]
    rw [← mul_assoc, g₂]
    have h := mul_endRotation_shift ((F.ac.frameβ v).restrictScalars ℝ) (F.ac.angle v) 0 k s
    rw [shiftEnd_zero, zero_add] at h
    exact h.symm
  have hHs : ContDiffOn ℝ ∞ H strip :=
    hG'.contDiffOn.clm_comp ((FloerAnalysis.TR.contDiff_endRotation _).comp contDiff_fst).contDiffOn
  have hedge : ∀ {s : ℝ}, s = 0 ∨ s = 1 → ∀ t w, H (s, t) w = G' (s, t) w := fun he t w => by
    simp only [hHdef, mul_apply_eq_comp, endRotation_shiftEnd_edge k he]
  obtain ⟨R₀, hR₀⟩ := exists_forall_norm_cornerPoint_lt (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨M + 1, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := by linarith
  set Kg := outgoingField G H T
  have hKp : ∀ p : ℝ × ℝ, Kg p = if T ≤ p.2 then H (p.1, p.2 - 2 * T) else G p := fun p => rfl
  have hfr : ∀ p : ℝ × ℝ, (glueOutgoing r r' T).frame p =
      if T ≤ p.2 then r'.frame (p.1, p.2 - 2 * T) else r.frame p := fun p => rfl
  have hmp : ∀ p : ℝ × ℝ, (glueOutgoing r r' T).map p =
      if T ≤ p.2 then r'.map (p.1, p.2 - 2 * T) else r.map p := fun p => rfl
  have hearly : ∀ {p : ℝ × ℝ}, p.2 < T → Kg =ᶠ[𝓝[triangleStrip] p] G := fun {p} h => by
    filter_upwards [nhdsWithin_le_nhds (continuous_snd.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds h))] with q hq
    exact if_neg (not_le.2 hq)
  have hlate : ∀ {p : ℝ × ℝ}, T - 1 < p.2 →
      Kg =ᶠ[𝓝[triangleStrip] p] fun q => H (q.1, q.2 - 2 * T) := fun {p} h => by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h))] with q hq hq1
    rw [hKp]
    split_ifs with h0
    · rfl
    · exact hagree q.1 hq.1.1 q.2 (by linarith [show T - 1 < q.2 from hq1]) _
        (by linarith [not_le.1 h0])
  have hends : ∀ (t : ℝ), ((1 : ℝ), t) ∈ strip := fun t => ⟨by simp, mem_univ _⟩
  refine ⟨⟨?_, fun p hp => ?_, fun p hp w => ?_, fun t w => ?_, fun t ht w => ?_,
    fun t ht w => ?_, ?_, ?_, ?_⟩, fun p hp => ?_⟩
  · refine contDiffOn_of_eventually_eq_or (A := triangleStrip) (B := triangleStrip)
      (f := fun q => H (q.1, q.2 - 2 * T))
      (hHs.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
        fun q hq => ⟨hq.1.1, mem_univ _⟩) hG.contDiffOn fun p _ => ?_
    rcases lt_or_ge (T - 1) p.2 with h | h
    · exact Or.inl ⟨self_mem_nhdsWithin, hlate h⟩
    · exact Or.inr ⟨self_mem_nhdsWithin, hearly (by linarith)⟩
  · rw [hKp]
    split_ifs
    exacts [ContinuousLinearMap.isUnit_iff_bijective.1
      ((hG'.isUnit (p := (p.1, p.2 - 2 * T)) ⟨hp.1.1, mem_univ _⟩).mul (isUnit_endRotation _ _)),
      hG.bijective _ hp]
  · rw [hfr, hKp]
    split_ifs
    · simp only [hHdef, mul_apply_eq_comp, FloerAnalysis.TR.endRotation_smul_I]
      exact hG'.map_smul_I (p.1, p.2 - 2 * T) ⟨hp.1.1, mem_univ _⟩ _
    · exact hG.map_smul_I _ hp w
  · rw [hfr, hKp, hmp]
    split_ifs
    · rw [hedge (Or.inr rfl), hG'.edge_one, F.frame_α _ (map_edge_mem hr' _).1]
    · exact hG.edge_one t w
  · rw [hfr, hKp, hmp, if_neg (show ¬T ≤ ((0 : ℝ), t).2 by simp; linarith),
      if_neg (show ¬T ≤ ((0 : ℝ), t).2 by simp; linarith),
      if_neg (show ¬T ≤ ((0 : ℝ), t).2 by simp; linarith)]
    exact hG.edge_lower t ht w
  · rw [hfr, hKp, hmp]
    split_ifs
    · rw [hedge (Or.inl rfl)]
      exact hG'.edge_zero _ w
    · exact hG.edge_upper t ht w
  · refine convergesAtEnd_congr_tail (R₀ := 0) hG.left fun q _ hq => ?_
    replace hq : ¬T ≤ q.2 := by simp at hq; linarith
    simp only [frameInChart_eq, hfr, hmp, hKp, if_neg hq]
  · refine convergesAtEnd_congr_tail (R₀ := max R₀ 0) hG.corner fun q hq hR => ?_
    replace hR : q.2 ≤ -R₀ := by simp at hR; linarith
    have hn : ¬T ≤ (cornerPoint q).2 := by
      linarith [(abs_lt.1 ((norm_snd_le (cornerPoint q)).trans_lt (hR₀ q hR))).2]
    simp only [frameInChart_eq, hfr, hmp, hKp, if_neg hn]
  · have hl := (hG'.endLimit_frameInChart_mul hr' hr'.2.2.2.2.2.2
      (H := fun s => (F.ac.frameβ v').restrictScalars ℝ *
        FloerAnalysis.TR.endRotation (shiftEnd k' (F.ac.angle v')) s)
      (contDiffOn_const.clm_comp (contDiffOn_rotation _)) hG'.right).mul
      (EndLimit.of_fst (FloerAnalysis.TR.contDiff_endRotation
        (shiftEnd k (0 : Fin d → ℝ))).contDiffOn 1)
    have hl' := (hl.congr_limit (m := fun s => (F.ac.frameβ v').restrictScalars ℝ *
      FloerAnalysis.TR.endRotation (shiftEnd (k + k') (F.ac.angle v')) s) fun s _ => by
        rw [add_comm k k', mul_endRotation_shift]).convergesAtEnd
    refine convergesAtEnd_congr_tail (R₀ := T) (convergesAtEnd_translate hl' (2 * T))
      fun q _ hq => ?_
    replace hq : T ≤ q.2 := by simp at hq; linarith
    simp only [frameInChart_eq, hfr, hmp, hKp, if_pos hq, hHdef]
    rw [mul_assoc]
    rfl
  · by_cases h : T ≤ p.2
    · rw [outgoingField, if_pos h,
        ← gaugePotential_mul_turn r' hG'.contDiffOn k (p := (p.1, p.2 - 2 * T))
          ⟨hp.1.1, mem_univ _⟩ (hG'.isUnit ⟨hp.1.1, mem_univ _⟩)]
      refine gaugePotential_eq_translate (r := r') (q := glueOutgoing r r' T) (c := 2 * T) hp.1
        ?_ ?_ ?_
      · simp [FloerAnalysis.Orientation.frameStructure, glueOutgoing, StripRep.frame,
          StripRep.coframe, h]
      · simp [glueOutgoing, StripRep.potential, h]
      · rw [nhdsWithin_strip_eq hp]
        exact hlate (by linarith)
    · rw [outgoingField, if_neg h]
      have e := gaugePotential_eq_translate (r := r) (q := glueOutgoing r r' T) (G := G)
        (H := Kg) (c := 0) hp.1 ?_ ?_ ?_
      · simpa using e
      · simp [FloerAnalysis.Orientation.frameStructure, glueOutgoing, StripRep.frame,
          StripRep.coframe, h]
      · simp [glueOutgoing, StripRep.potential, h]
      · simp only [sub_zero]
        rw [nhdsWithin_strip_eq hp]
        exact hearly (not_le.1 h)

end FarFloer.Signs

/-
A gauge of one member of a continuous family of strips deforms to gauges of its neighbours.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeNear
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.ComplexFields
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Representative

/-!
# Gauges along a continuous family of strips

Let a gauge of one member of a continuous family of strips be given.  Its limits at the ends are
corrected to those of a nearby member, and the result is carried to the complex structure in the
frame of that member by a field near one, which is real on the edges.  So nearby members have
gauges that vary continuously.

## Main results

* `FloerAnalysis.Orientation.exists_gauge_ends`: the limits of gauges along the family.
* `SeidelSmith.StripIndex.IsStripGauge.exists_family`: the gauges of nearby members.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis.Orientation.ComplexFields
open SeidelSmith.StripIndex (IsEndBasis IsStripGauge mem_realVectors_of_endLimit)

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y z : X}
  {φ : WhitneyClass Tα Tβ x y} {r : ℝ → StripRep d X} {σ : ℤˣ}
  {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θ : Fin d → ℝ}

/-! ### Fields with changed ends -/

section Ends

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F} {a l m : ℝ → F}

/-- The field `f` with `l` added at the left end and `m` at the right end. -/
def changeEnds (f : ℝ × ℝ → F) (l m : ℝ → F) (p : ℝ × ℝ) : F :=
  f p + (Real.smoothTransition (-p.2) • l p.1 + Real.smoothTransition p.2 • m p.1)

/-- It is smooth. -/
theorem contDiffOn_changeEnds (hf : ContDiffOn ℝ ∞ f strip) (hl : ContDiffOn ℝ ∞ l (Icc 0 1))
    (hm : ContDiffOn ℝ ∞ m (Icc 0 1)) : ContDiffOn ℝ ∞ (changeEnds f l m) strip :=
  hf.add (((Real.smoothTransition.contDiff.comp contDiff_snd.neg).contDiffOn.smul
    (hl.comp contDiff_fst.contDiffOn fun _ hp => hp.1)).add
      ((Real.smoothTransition.contDiff.comp contDiff_snd).contDiffOn.smul
        (hm.comp contDiff_fst.contDiffOn fun _ hp => hp.1)))

/-- The left end. -/
theorem endLimit_changeEnds_left [FiniteDimensional ℝ F] (hf : EndLimit f a (-1))
    (hl : ContDiffOn ℝ ∞ l (Icc 0 1)) :
    EndLimit (changeEnds f l m) (fun s => a s + l s) (-1) :=
  (hf.add (EndLimit.of_fst hl (-1))).congr (T₀ := 1) fun p _ hp => by
    have h : p.2 ≤ -1 := by simp at hp; linarith
    rw [changeEnds, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), one_smul, zero_smul, add_zero]

/-- The right end. -/
theorem endLimit_changeEnds_right [FiniteDimensional ℝ F] (hf : EndLimit f a 1)
    (hm : ContDiffOn ℝ ∞ m (Icc 0 1)) :
    EndLimit (changeEnds f l m) (fun s => a s + m s) 1 :=
  (hf.add (EndLimit.of_fst hm 1)).congr (T₀ := 1) fun p _ hp => by
    have h : 1 ≤ p.2 := by simpa using hp
    rw [changeEnds, Real.smoothTransition.one_of_one_le h,
      Real.smoothTransition.zero_of_nonpos (by linarith), one_smul, zero_smul, zero_add]

/-- It depends continuously on the changes, uniformly on the strip. -/
theorem isSupContinuous_changeEnds {l m : ℝ → ℝ → F}
    (hl : ContinuousOn (Function.uncurry l) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hm : ContinuousOn (Function.uncurry m) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    IsSupContinuous (fun τ => changeEnds f (l τ) (m τ)) (Icc 0 1) := fun τ₀ hτ₀ ε hε => by
  obtain ⟨u, hu, hu'⟩ := isCompact_Icc.mem_uniformity_of_prod hl hτ₀
    (Metric.dist_mem_uniformity (half_pos hε))
  obtain ⟨v, hv, hv'⟩ := isCompact_Icc.mem_uniformity_of_prod hm hτ₀
    (Metric.dist_mem_uniformity (half_pos hε))
  have key {t : ℝ} {x y : F} (h : dist x y < ε / 2) :
      ‖Real.smoothTransition t • (x - y)‖ ≤ ε / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg t), ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg (Real.smoothTransition.le_one t)).trans h.le
  filter_upwards [hu, hv] with τ hτ hτ' p hp
  rw [show changeEnds f (l τ) (m τ) p - changeEnds f (l τ₀) (m τ₀) p =
    Real.smoothTransition (-p.2) • (l τ p.1 - l τ₀ p.1) +
      Real.smoothTransition p.2 • (m τ p.1 - m τ₀ p.1) by
    simp only [changeEnds]
    module]
  exact (norm_add_le _ _).trans ((add_le_add (key (hu' τ hτ p.1 hp.1))
    (key (hv' τ hτ' p.1 hp.1))).trans_eq (add_halves ε))

end Ends

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A change of frame gives a complex linear frame exactly if it intertwines `i` with the structure
in the frame. -/
theorem commute_frame_mul_iff {r : StripRep d X} (hr : r.IsOver φ) {p : ℝ × ℝ} (hp : p ∈ strip)
    {G : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} : Commute (r.frame p * G) (Gauge.mulI d) ↔
      frameStructure r p * G = G * Gauge.mulI d := by
  have h : r.frame p * frameStructure r p = Gauge.mulI d * r.frame p :=
    ContinuousLinearMap.ext fun v => frame_frameStructure hr hp v
  rw [Commute, SemiconjBy, ← mul_assoc, ← h, mul_assoc, mul_assoc, eq_comm]
  exact (isUnit_frame hr hp).mul_right_inj

/-- **The limits of gauges at an end** along a continuous family. -/
theorem exists_gauge_ends (hα : GLUB.IsFlattened (d := d) Tα) (hβ : GLUB.IsFlattened (d := d) Tβ)
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ) (hc : StripRep.IsContinuousFamily r x y)
    (hz : z ∈ Tα ∩ Tβ) (hu : StripRep.HasUniformEnd r z σ)
    (he : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).HasEnd z σ) (hB : IsEndBasis Tα Tβ z B θ) :
    ∃ m : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      ContinuousOn (Function.uncurry m) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (m τ) (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (m τ s)) ∧
        (∀ s, s = 0 ∨ s = 1 → ∀ v ∈ realVectors d, m τ s v ∈ realVectors d) ∧
        EndLimit (frameStructure (r τ))
          (fun s => m τ s * Gauge.mulI d * Ring.inverse (m τ s)) σ ∧
        ∀ G, EndLimit G (m τ) σ ↔
          EndLimit (fun p => (r τ).frameInChart z p * G p) (fun s => B * TR.endRotation θ s) σ := by
  obtain ⟨l, hlc, hlu, hle⟩ := exists_family_endLimit hr hc hu he
  have hH (s : ℝ) : IsUnit (B * TR.endRotation θ s) := hB.isUnit.mul (isUnit_endRotation θ s)
  have hHs : ContDiffOn ℝ ∞ (fun s => B * TR.endRotation θ s) (Icc 0 1) :=
    contDiffOn_const.clm_comp (contDiffOn_rotation θ)
  refine ⟨fun τ s => Ring.inverse (l (τ, s)) * (B * TR.endRotation θ s),
    ContinuousOn.clm_comp (fun a ha => ?_)
      (hHs.continuousOn.comp continuous_snd.continuousOn fun a ha => ha.2), fun τ hτ => ?_⟩
  · obtain ⟨u, hu⟩ := hlu a ha
    exact u.continuousAt_ringInverse.comp_continuousWithinAt_of_eq (hlc a ha) hu.symm
  obtain ⟨hl, R, hR⟩ := hle τ hτ
  have hlu' (s) (hs : s ∈ Icc (0 : ℝ) 1) : IsUnit (l (τ, s)) := hlu (τ, s) ⟨hτ, hs⟩
  have hlm (s) (hs : s ∈ Icc (0 : ℝ) 1) (K : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
      l (τ, s) * (Ring.inverse (l (τ, s)) * K) = K := Ring.mul_inverse_cancel_left _ _ (hlu' s hs)
  obtain ⟨-, -, -, -, hmap, -⟩ := exists_rep_end (hr τ hτ) (he τ hτ)
  have hI (s : ℝ) : Gauge.mulI d * (B * TR.endRotation θ s) =
      B * TR.endRotation θ s * Gauge.mulI d :=
    (hB.commute.mul_left (commute_endRotation θ s)).eq.symm
  have hm (s) (hs : s ∈ Icc (0 : ℝ) 1) :
      IsUnit (Ring.inverse (l (τ, s)) * (B * TR.endRotation θ s)) :=
    (hlu' s hs).ringInverse.mul (hH s)
  refine ⟨(contDiffOn_inverse hl.contDiffOn_limit hlu').clm_comp hHs, hm, ?_, ?_, fun G =>
    ⟨fun h => (hl.mul h).congr_limit fun s hs => (hlm s hs _).symm, fun h =>
      ((hl.inverse hlu').mul h).congr (T₀ := R) fun p hp hpR => ?_⟩⟩
  · have key {T : Set X} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hT : GLUB.IsFlattened (d := d) T)
        (hzT : z ∈ T) (h : ∀ t, (r τ).frame (s, t) '' realVectors d =
          tangentVectors T ((r τ).map (s, t))) {v : Fin d → ℂ}
        (hv : (B * TR.endRotation θ s) v ∈ tangentVectors T z) :
        (Ring.inverse (l (τ, s)) * (B * TR.endRotation θ s)) v ∈ realVectors d :=
      mem_realVectors_of_endLimit hT hs h hzT hmap ⟨R, hR⟩ hl (hlu' s hs)
        ((DFunLike.congr_fun (hlm s hs _) v).symm ▸ hv)
    rintro s (rfl | rfl) v hv
    · refine key (left_mem_Icc.2 zero_le_one) hβ hz.2 (fun t => ((hr τ hτ).2.2.2.2.1 t).2) ?_
      rw [TR.endRotation_zero, mul_one]
      exact hB.snd v hv
    · exact key (right_mem_Icc.2 zero_le_one) hα hz.1 (fun t => ((hr τ hτ).2.2.2.2.1 t).1)
        (hB.fst v hv)
  · refine ((((hl.inverse hlu').mul (EndLimit.const (Gauge.mulI d) σ)).mul hl).congr (T₀ := R)
      fun p hp hpR => frameStructure_eq (hr τ hτ) hp (hR p hp hpR)).congr_limit fun s hs => ?_
    have e : Ring.inverse (l (τ, s)) * Gauge.mulI d * l (τ, s) *
        (Ring.inverse (l (τ, s)) * (B * TR.endRotation θ s)) =
          Ring.inverse (l (τ, s)) * (B * TR.endRotation θ s) * Gauge.mulI d := by
      rw [mul_assoc, hlm s hs, mul_assoc, hI, ← mul_assoc]
    exact (congrArg (· * Ring.inverse _) e.symm).trans (Ring.mul_inverse_cancel_right _ _ (hm s hs))
  · rw [← mul_assoc, Ring.inverse_mul_cancel _ (frameInChart_inverse ((hr τ hτ).2.1 p hp)
      (hR p hp hpR)), one_mul]

/-- **Gauges of nearby members** that vary continuously. -/
theorem _root_.SeidelSmith.StripIndex.IsStripGauge.exists_family
    (hα : GLUB.IsFlattened (d := d) Tα) (hβ : GLUB.IsFlattened (d := d) Tβ)
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ) (hc : StripRep.IsContinuousFamily r x y) {τ₀ : ℝ}
    (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) {Bm Bp : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θm θp : Fin d → ℝ}
    (hx : IsEndBasis Tα Tβ x Bm θm) (hy : IsEndBasis Tα Tβ y Bp θp)
    {G₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : IsStripGauge (r τ₀) x y Bm Bp θm θp G₀) :
    ∃ (G : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (K : Set ℝ), K ∈ 𝓝[Icc 0 1] τ₀ ∧
      K ⊆ Icc 0 1 ∧ IsSupContinuous G K ∧ EqOn (G τ₀) G₀ strip ∧
        ∀ τ ∈ K, IsStripGauge (r τ) x y Bm Bp θm θp (G τ) := by
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver (hr τ₀ hτ₀)
  obtain ⟨l, hlc, hl⟩ := exists_gauge_ends hα hβ hr hc hxI hc.2.2.1
    (fun τ hτ => (hr τ hτ).2.2.2.2.2.1) hx
  obtain ⟨m, hmc, hm⟩ := exists_gauge_ends hα hβ hr hc hyI hc.2.2.2
    (fun τ hτ => (hr τ hτ).2.2.2.2.2.2) hy
  -- the ends corrected
  set Q : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ =>
    changeEnds G₀ (fun s => l τ s - l τ₀ s) fun s => m τ s - m τ₀ s
  have hls (τ) (hτ : τ ∈ Icc (0 : ℝ) 1) : ContDiffOn ℝ ∞ (fun s => l τ s - l τ₀ s) (Icc 0 1) :=
    (hl τ hτ).1.sub (hl τ₀ hτ₀).1
  have hms (τ) (hτ : τ ∈ Icc (0 : ℝ) 1) : ContDiffOn ℝ ∞ (fun s => m τ s - m τ₀ s) (Icc 0 1) :=
    (hm τ hτ).1.sub (hm τ₀ hτ₀).1
  have hQs (τ) (hτ : τ ∈ Icc (0 : ℝ) 1) : ContDiffOn ℝ ∞ (Q τ) strip :=
    contDiffOn_changeEnds hG.contDiffOn (hls τ hτ) (hms τ hτ)
  have hQl (τ) (hτ : τ ∈ Icc (0 : ℝ) 1) : EndLimit (Q τ) (l τ) (-1) :=
    (endLimit_changeEnds_left (((hl τ₀ hτ₀).2.2.2.2 G₀).2 hG.left) (hls τ hτ)).congr_limit
      fun s _ => (add_sub_cancel _ _).symm
  have hQm (τ) (hτ : τ ∈ Icc (0 : ℝ) 1) : EndLimit (Q τ) (m τ) 1 :=
    (endLimit_changeEnds_right (((hm τ₀ hτ₀).2.2.2.2 G₀).2 hG.right) (hms τ hτ)).congr_limit
      fun s _ => (add_sub_cancel _ _).symm
  have hQ0 : Q τ₀ = G₀ := funext fun p => by simp [Q, changeEnds]
  have hQc : IsSupContinuous Q (Icc 0 1) := by
    have h {l : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
        (hl : ContinuousOn (Function.uncurry l) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
        ContinuousOn (Function.uncurry fun τ s => l τ s - l τ₀ s)
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      hl.sub (hl.comp (f := fun a : ℝ × ℝ => (τ₀, a.2)) (by fun_prop) fun a ha => ⟨hτ₀, ha.2⟩)
    exact isSupContinuous_changeEnds (h hlc) (h hmc)
  have hQr (τ) (hτ : τ ∈ Icc (0 : ℝ) 1) (p) (hp : p ∈ strip) (he : p.1 = 0 ∨ p.1 = 1) (v)
      (hv : v ∈ realVectors d) : Q τ p v ∈ realVectors d := fun k => by
    simp [Q, changeEnds, (hG.edge p hp he v).2 hv k, (hl τ hτ).2.2.1 _ he v hv k,
      (hl τ₀ hτ₀).2.2.1 _ he v hv k, (hm τ hτ).2.2.1 _ he v hv k, (hm τ₀ hτ₀).2.2.1 _ he v hv k]
  have hb {N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a b : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
      (hN : ContDiffOn ℝ ∞ N strip) (ha : EndLimit N a (-1)) (hb : EndLimit N b 1) :
      ∃ C, ∀ p ∈ strip, ‖N p‖ ≤ C := by
    obtain ⟨C, hC⟩ := (hasBoundedDeriv_of_endLimits hN hb ha).2 0
    exact ⟨C, fun p hp => by simpa using hC p hp⟩
  set K₀ : Set ℝ := {τ ∈ Icc 0 1 | ∀ p ∈ strip, IsUnit (Q τ p)}
  have hQi (τ) (hτ : τ ∈ K₀) : ContDiffOn ℝ ∞ (fun p => Ring.inverse (Q τ p)) strip ∧
      EndLimit (fun p => Ring.inverse (Q τ p)) (fun s => Ring.inverse (l τ s)) (-1) ∧
      EndLimit (fun p => Ring.inverse (Q τ p)) (fun s => Ring.inverse (m τ s)) 1 :=
    ⟨contDiffOn_inverse (hQs τ hτ.1) hτ.2, (hQl τ hτ.1).inverse (hl τ hτ.1).2.1,
      (hQm τ hτ.1).inverse (hm τ hτ.1).2.1⟩
  have hK₀ : K₀ ∈ 𝓝[Icc 0 1] τ₀ := by
    obtain ⟨h1, h2, h3⟩ := hQi τ₀ ⟨hτ₀, fun p hp => hQ0 ▸ hG.isUnit p hp⟩
    obtain ⟨C, hC⟩ := hb h1 h2 h3
    filter_upwards [self_mem_nhdsWithin, hQc τ₀ hτ₀ (1 / (2 * (|C| + 1))) (by positivity)]
      with τ hτ h
    refine ⟨hτ, fun p hp => (isUnit_and_norm_inverse_le (hQ0 ▸ hG.isUnit p hp : IsUnit (Q τ₀ p))
      ((hC p hp).trans (le_abs_self C)) ?_).1⟩
    calc |C| * ‖Q τ p - Q τ₀ p‖ ≤ (|C| + 1) * (1 / (2 * (|C| + 1))) := by
          gcongr
          · linarith
          · exact h p hp
      _ = 1 / 2 := by field_simp
  -- the structures
  set A : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ p =>
    Ring.inverse (Q τ p) * frameStructure (r τ) p * Q τ p
  have hQA {τ} (hτ : τ ∈ K₀) {p} (hp : p ∈ strip) :
      Q τ p * A τ p = frameStructure (r τ) p * Q τ p := by
    simp only [A, mul_assoc]
    exact Ring.mul_inverse_cancel_left _ _ (hτ.2 p hp)
  have hAs (τ) (hτ : τ ∈ K₀) : ContDiffOn ℝ ∞ (A τ) strip :=
    ((hQi τ hτ).1.clm_comp (contDiffOn_frameStructure (hr τ hτ.1))).clm_comp (hQs τ hτ.1)
  have hAl (τ) (hτ : τ ∈ K₀) (σ : ℤˣ) : EndLimit (A τ) (fun _ => Gauge.mulI d) σ := by
    have h {m : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℤˣ} (hm : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (m s))
        (hf : EndLimit (frameStructure (r τ))
          (fun s => m s * Gauge.mulI d * Ring.inverse (m s)) σ)
        (hi : EndLimit (fun p => Ring.inverse (Q τ p)) (fun s => Ring.inverse (m s)) σ)
        (hQ : EndLimit (Q τ) m σ) : EndLimit (A τ) (fun _ => Gauge.mulI d) σ :=
      ((hi.mul hf).mul hQ).congr_limit fun s hs => by
        simp only [mul_assoc, Ring.inverse_mul_cancel_left _ _ (hm s hs),
          Ring.inverse_mul_cancel _ (hm s hs), mul_one]
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact h (hm τ hτ.1).2.1 (hm τ hτ.1).2.2.2.1 (hQi τ hτ).2.2 (hQm τ hτ.1)
    · exact h (hl τ hτ.1).2.1 (hl τ hτ.1).2.2.2.1 (hQi τ hτ).2.1 (hQl τ hτ.1)
  have hQb : IsBoundedFamily Q K₀ := ⟨hQc.comp continuousOn_id fun τ hτ => hτ.1, fun τ hτ =>
    hb (hQs τ hτ.1) (hQl τ hτ.1) (hQm τ hτ.1)⟩
  have hAb : IsBoundedFamily A K₀ := by
    have h1 (τ) (hτ : τ ∈ K₀) := hb (hQi τ hτ).1 (hQi τ hτ).2.1 (hQi τ hτ).2.2
    have h2 : IsBoundedFamily (fun τ => frameStructure (r τ)) K₀ :=
      ⟨(isSupContinuous_frameStructure hr hc).comp continuousOn_id fun τ hτ => hτ.1, fun τ hτ =>
        hb (contDiffOn_frameStructure (hr τ hτ.1)) (hl τ hτ.1).2.2.2.1 (hm τ hτ.1).2.2.2.1⟩
    exact (IsBoundedFamily.mul ⟨hQb.1.inverse (fun τ hτ => hτ.2) h1, h1⟩ h2).mul hQb
  have hτK : τ₀ ∈ K₀ := mem_of_mem_nhdsWithin hτ₀ hK₀
  have hA0 (p) (hp : p ∈ strip) : A τ₀ p = Gauge.mulI d := by
    refine (hτK.2 p hp).mul_left_cancel ((hQA hτK hp).trans ?_)
    rw [hQ0]
    exact (commute_frame_mul_iff (hr τ₀ hτ₀) hp).1 (hG.commute p hp)
  set K₁ : Set ℝ := {τ ∈ K₀ | ∀ p ∈ strip, IsUnit (Gauge.edgeMap (A τ p))}
  have hK₁ : K₁ ∈ 𝓝[Icc 0 1] τ₀ := by
    filter_upwards [hK₀, (hAb.1 τ₀ hτK (1 / (2 * (‖Gauge.imagPart d‖ + 1)))
      (by positivity)).filter_mono (nhdsWithin_le_iff.2 hK₀)] with τ hτ h
    refine ⟨hτ, fun p hp => ?_⟩
    have e : Gauge.edgeMap (A τ p) - 1 = (A τ p - A τ₀ p) * Gauge.imagPart d := by
      rw [← Gauge.edgeMap_mulI, hA0 p hp, sub_mul]
      exact add_sub_add_left_eq_sub _ _ _
    have h1 : ‖1 - Gauge.edgeMap (A τ p)‖ < 1 := by
      rw [norm_sub_rev, e]
      calc _ ≤ 1 / (2 * (‖Gauge.imagPart d‖ + 1)) * (‖Gauge.imagPart d‖ + 1) :=
            (norm_mul_le _ _).trans (mul_le_mul (h p hp) (by linarith) (norm_nonneg _)
              (by positivity))
        _ = 1 / 2 := by field_simp
        _ < 1 := by norm_num
    simpa using (Units.oneSub _ h1).isUnit
  have hτ₁ : τ₀ ∈ K₁ := mem_of_mem_nhdsWithin hτ₀ hK₁
  have hA (τ) (hτ : τ ∈ K₁) : IsComplexField (A τ) :=
    ⟨hAs τ hτ.1, fun p hp => (hτ.1.2 p hp).mul_left_cancel (by
      rw [← mul_assoc, hQA hτ.1 hp, mul_assoc, hQA hτ.1 hp, ← mul_assoc,
        frameStructure_mul_self (hr τ hτ.1.1) hp]
      exact ContinuousLinearMap.ext fun v => (map_neg (Q τ p) v).symm), fun p hp _ => hτ.2 p hp,
      hAl τ hτ.1⟩
  have key := eventually_carries hA (hAb.1.comp continuousOn_id fun τ hτ => hτ.1) hτ₁
  refine ⟨fun τ p => Q τ p * carrier (A τ₀) (A τ) p,
    {τ ∈ K₁ | Carries (carrier (A τ₀) (A τ)) (A τ₀) (A τ)}, ?_, fun τ hτ => hτ.1.1.1, ?_,
    fun p hp => ?_, fun τ hτ => ⟨?_, fun p hp => ?_, fun p hp => ?_, fun p hp he v => ?_, ?_, ?_⟩⟩
  · filter_upwards [hK₁, key.filter_mono (nhdsWithin_le_iff.2 hK₁)] with τ h h' using ⟨h, h'⟩
  · refine IsSupContinuous.comp (hQb.mul (isBoundedFamily_carrier hAb (hA τ₀ hτ₁))).1
      continuousOn_id fun τ hτ => hτ.1.1
  · show Q τ₀ p * carrier (A τ₀) (A τ₀) p = G₀ p
    rw [carrier_self (hA τ₀ hτ₁) hp, mul_one, hQ0]
  · exact (hQs τ hτ.1.1.1).clm_comp hτ.2.contDiffOn
  · exact (hτ.1.1.2 p hp).mul (hτ.2.isUnit p hp)
  · refine (commute_frame_mul_iff (hr τ hτ.1.1.1) hp).2 ?_
    rw [← mul_assoc, ← hQA hτ.1.1 hp, mul_assoc, hτ.2.mul_eq p hp, hA0 p hp, mul_assoc]
  · have hu := (hτ.1.1.2 p hp).mul (hτ.2.isUnit p hp)
    have h (v) (hv : v ∈ realVectors d) : (Q τ p * carrier (A τ₀) (A τ) p) v ∈ realVectors d :=
      hQr τ hτ.1.1.1 p hp he _ (hτ.2.mem_realVectors p hp he v hv)
    refine ⟨fun hv => ?_, h v⟩
    have := inverse_mem_realVectors hu h hv
    rwa [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hu, one_apply_eq_self] at this
  · exact ((hl τ hτ.1.1.1).2.2.2.2 _).1 (((hQl τ hτ.1.1.1).mul (hτ.2.endLimit (-1))).congr_limit
      fun s _ => (mul_one _).symm)
  · exact ((hm τ hτ.1.1.1).2.2.2.2 _).1 (((hQm τ hτ.1.1.1).mul (hτ.2.endLimit 1)).congr_limit
      fun s _ => (mul_one _).symm)

end FloerAnalysis.Orientation

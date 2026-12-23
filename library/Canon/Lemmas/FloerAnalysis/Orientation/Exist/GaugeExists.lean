/-
Gauges along representatives exist and put the operators in normal form.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeTrivialisation
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Ends
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SectionMaps
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FieldOperator
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Gauges along representatives

A complex linear frame along a representative, corrected by a filling of the strip between the
given frames of the edges, is a gauge.  A gauge changes the operator of the complex structure `i`
into a normal form whose potential has the angles of the crossings at the ends.

## Main definitions

* `FloerAnalysis.Orientation.IsGauge.change`: the change of sections by a gauge.

## Main results

* `FloerAnalysis.Orientation.exists_gauge`: gauges exist, static for static representatives.
* `FloerAnalysis.Orientation.IsGauge.isPotential`: the potential in a gauge.
* `FloerAnalysis.Orientation.IsGauge.modelOperator_eq`: the operator in a gauge.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y z : X} {r : StripRep d X}
  {φ : WhitneyClass Tα Tβ x y}

/-- The ends of a disk lie on both subsets. -/
theorem mem_inter_of_isOver (hr : r.IsOver φ) : x ∈ Tα ∩ Tβ ∧ y ∈ Tα ∩ Tβ := by
  obtain ⟨u, ⟨hx, hy, hα, hβ⟩, -, -⟩ := hr.1
  have hm : ‖-Complex.I‖ = 1 := by simp
  have hp : ‖Complex.I‖ = 1 := by simp
  let zm : Metric.closedBall (0 : ℂ) 1 := ⟨-Complex.I, by simp⟩
  let zp : Metric.closedBall (0 : ℂ) 1 := ⟨Complex.I, by simp⟩
  have ex : u zm = x := hx zm rfl
  have ey : u zp = y := hy zp rfl
  exact ⟨⟨ex ▸ hα zm hm (by simp [zm]), ex ▸ hβ zm hm (by simp [zm])⟩,
    ey ▸ hα zp hp (by simp [zp]), ey ▸ hβ zp hp (by simp [zp])⟩

/-- The derivative of a chart at its point is one. -/
theorem chartDeriv_self (z : X) : chartDeriv (d := d) z z = 1 :=
  mfderiv_extChartAt_self

/-- A static function equals its limit. -/
theorem EndLimit.eq_of_static {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {l : ℝ → F} {σ : ℤˣ} (h : EndLimit f l σ) {R s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hf : ∀ t t', R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' → f (s, t) = f (s, t')) {t : ℝ}
    (ht : R ≤ ((σ : ℤ) : ℝ) * t) : f (s, t) = l s := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨T, hT⟩ := h.exists_norm_sub_le hε
  have e : ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * max R T) = max R T := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  rw [hf t (((σ : ℤ) : ℝ) * max R T) ht ((le_max_left R T).trans_eq e.symm), dist_eq_norm]
  exact hT (s, ((σ : ℤ) : ℝ) * max R T) ⟨hs, mem_univ _⟩ ((le_max_right R T).trans_eq e.symm)

/-! ### The frames of the edges -/

/-- A frame along the edge `s = c`, read in the frame of the representative. -/
def edgeFrame (r : StripRep d X) (frame : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (c : ℝ)
    (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (r.coframe (c, p.2)).comp ((frame (r.map (c, p.2))).restrictScalars ℝ)

variable {T : Set X} {frame : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {c : ℝ}

/-- In a chart it is the frame along the edge. -/
theorem frameInChart_mul_edgeFrame (hr : r.IsOver φ) (hc : c ∈ Icc (0 : ℝ) 1) (z : X)
    (p : ℝ × ℝ) : r.frameInChart z (c, p.2) * edgeFrame r frame c p =
      (chartDeriv z (r.map (c, p.2))).comp ((frame (r.map (c, p.2))).restrictScalars ℝ) := by
  ext v : 1
  show chartDeriv z (r.map (c, p.2))
      (r.frame (c, p.2) (r.coframe (c, p.2) (frame (r.map (c, p.2)) v))) =
    chartDeriv z (r.map (c, p.2)) (frame (r.map (c, p.2)) v)
  exact congrArg _ (DFunLike.congr_fun (hr.2.1 (c, p.2) ⟨hc, mem_univ _⟩).1 _)

/-- It is smooth. -/
theorem contDiff_edgeFrame (hF : ExtendsLocallyAlong T frame) (hr : r.IsOver φ)
    (hc : c ∈ Icc (0 : ℝ) 1) (hT : ∀ t, r.map (c, t) ∈ T) :
    ContDiff ℝ ∞ (edgeFrame r frame c) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  set z := r.map (c, p.2)
  have hcs : ∀ q : ℝ × ℝ, (c, q.2) ∈ HeegaardFloer.strip := fun q => ⟨hc, mem_univ _⟩
  have hz : r.map (c, p.2) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := mem_extChartAt_source _
  have hm : ContinuousAt (fun q : ℝ × ℝ => r.map (c, q.2)) p :=
    ((continuousOn_map hr).comp_continuous (continuous_const.prodMk continuous_snd)
      hcs).continuousAt
  obtain ⟨u, hu⟩ := frameInChart_inverse (hr.2.1 _ (hcs p)) hz
  have hi : ContDiffAt ℝ ∞ Ring.inverse (r.frameInChart z (c, p.2)) :=
    hu ▸ u.contDiffAt_ringInverse
  have hf : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Ring.inverse (r.frameInChart z (c, q.2))) p :=
    hi.comp p (f := fun q : ℝ × ℝ => r.frameInChart z (c, q.2))
      (contDiffWithinAt_univ.1 ((contDiffWithinAt_frameInChart hr (hcs p) hz).1.comp
        (f := fun q : ℝ × ℝ => (c, q.2)) p
        (contDiff_const.prodMk contDiff_snd).contDiffAt.contDiffWithinAt fun q _ => hcs q))
  refine (hf.mul (contDiffWithinAt_chart_frame hF hr hc hT hz)).congr_of_eventuallyEq ?_
  filter_upwards [hm.eventually_mem ((isOpen_extChartAt_source z).mem_nhds hz)] with q hq
  rw [← frameInChart_mul_edgeFrame hr hc z q, ← mul_assoc,
    Ring.inverse_mul_cancel _ (frameInChart_inverse (hr.2.1 _ (hcs q)) hq), one_mul]

/-- It is invertible and intertwines `i` with the structure in the frame. -/
theorem edgeFrame_spec (hr : r.IsOver φ) (hb : ∀ q ∈ T, Function.Bijective (frame q))
    (hc : c ∈ Icc (0 : ℝ) 1) (hT : ∀ t, r.map (c, t) ∈ T) (p : ℝ × ℝ) :
    IsUnit (edgeFrame r frame c p) ∧ frameStructure r (c, p.2) * edgeFrame r frame c p =
      edgeFrame r frame c p * Gauge.mulI d := by
  have hp : (c, p.2) ∈ HeegaardFloer.strip := ⟨hc, mem_univ _⟩
  obtain ⟨h1, h2⟩ := hr.2.1 _ hp
  refine ⟨?_, ?_⟩
  · have hu : IsUnit (r.coframe (c, p.2)) := ⟨⟨_, r.frame (c, p.2), h2, h1⟩, rfl⟩
    have hf : IsUnit ((frame (r.map (c, p.2))).restrictScalars ℝ) :=
      ContinuousLinearMap.isUnit_iff_bijective.2 (hb _ (hT p.2))
    exact hu.mul hf
  · ext v : 1
    show r.coframe (c, p.2) (Complex.I •
        r.frame (c, p.2) (r.coframe (c, p.2) (frame (r.map (c, p.2)) v))) =
      r.coframe (c, p.2) (frame (r.map (c, p.2)) (Complex.I • v))
    refine congrArg _ ?_
    rw [map_smul]
    exact congrArg _ (DFunLike.congr_fun h1 _)

/-- A gauge intertwines `i` with the structure in the frame. -/
theorem IsGauge.frameStructure_mul {F : FramedTori (d := d) Tα Tβ} {k : ℤ}
    {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hG : IsGauge F r x y k G) (hr : r.IsOver φ)
    {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    frameStructure r p * G p = G p * Gauge.mulI d := by
  ext v : 1
  show r.coframe p (Complex.I • r.frame p (G p v)) = G p (Complex.I • v)
  rw [← hG.map_smul_I p hp v]
  exact DFunLike.congr_fun (hr.2.1 p hp).2 _

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTori (d := d) Tα Tβ}

/-- **Gauges exist.** The gauge is constant in time near the ends if the representative is. -/
theorem exists_gauge (hF : F.ExtendsLocally) (hr : r.IsOver φ) :
    ∃ (k : ℤ) (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), IsGauge F r x y k G ∧
      ∀ R, r.IsStaticBeyond R → ∃ R', ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → R' ≤ |t| →
        R' ≤ |t'| → G (s, t) = G (s, t') := by
  obtain ⟨Θ, c₀, T₀, hΘs, hΘ, hcu, hcI, hΘx, hΘy⟩ := exists_trivialisation hr
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver hr
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 : ∀ t, r.map (0, t) ∈ Tβ := fun t => (map_edge_mem hr t).2
  have h1 : ∀ t, r.map (1, t) ∈ Tα := fun t => (map_edge_mem hr t).1
  -- a frame of an edge in the trivialisation
  set path : (X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) → ℝ → ℝ × ℝ →
      (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun f c p =>
    Ring.inverse (Θ (c, p.2)) * edgeFrame r f c p with hpath
  have key : ∀ {T : Set X} {f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {c : ℝ},
      ExtendsLocallyAlong T f → (∀ q ∈ T, Function.Bijective (f q)) → c ∈ Icc (0 : ℝ) 1 →
      (∀ t, r.map (c, t) ∈ T) → x ∈ T → y ∈ T →
      ContDiff ℝ ∞ (path f c) ∧
      (∀ p, IsUnit (path f c p) ∧ Commute (path f c p) (Gauge.mulI d)) ∧
      EndLimit (path f c) (fun _ => (f x).restrictScalars ℝ) (-1) ∧
      EndLimit (path f c) (fun _ => Ring.inverse c₀ * (f y).restrictScalars ℝ) 1 := by
    intro T f c hf hb hc hT hx hy
    have hcs : ∀ q : ℝ × ℝ, (c, q.2) ∈ HeegaardFloer.strip := fun q => ⟨hc, mem_univ _⟩
    refine ⟨?_, fun p => ⟨((hΘ _ (hcs p)).1.ringInverse).mul (edgeFrame_spec hr hb hc hT p).1, ?_⟩,
      ?_, ?_⟩
    · refine (contDiffOn_univ.1 (contDiffOn_inverse (hΘs.comp
        (contDiff_const.prodMk contDiff_snd).contDiffOn fun q _ => hcs q)
          fun q _ => (hΘ _ (hcs q)).1)).clm_comp (contDiff_edgeFrame hf hr hc hT)
    · obtain ⟨hu, hi⟩ := hΘ _ (hcs p)
      have e : Ring.inverse (Θ (c, p.2)) * frameStructure r (c, p.2) =
          Gauge.mulI d * Ring.inverse (Θ (c, p.2)) := by
        calc Ring.inverse (Θ (c, p.2)) * frameStructure r (c, p.2)
            = Ring.inverse (Θ (c, p.2)) * (frameStructure r (c, p.2) * Θ (c, p.2)) *
                Ring.inverse (Θ (c, p.2)) := by
              rw [mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
          _ = Gauge.mulI d * Ring.inverse (Θ (c, p.2)) := by
              rw [hi, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
      show _ * _ = _ * _
      simp only [hpath]
      rw [mul_assoc, ← (edgeFrame_spec hr hb hc hT p).2, ← mul_assoc, e, mul_assoc]
    · have h := endLimit_chart_frame hf hr hc hT hx hr.2.2.2.2.2.1
      rw [chartDeriv_self] at h
      refine (h.congr (T₀ := T₀) fun p _ hp => ?_).congr_limit fun _ _ => rfl
      obtain ⟨hs, hΘp⟩ := hΘx (c, p.2) (hcs p) (by simp at hp ⊢; linarith)
      simp only [hpath]
      rw [hΘp, Ring.inverse_inverse (frameInChart_inverse (hr.2.1 _ (hcs p)) hs),
        frameInChart_mul_edgeFrame hr hc]
    · have h := endLimit_chart_frame hf hr hc hT hy hr.2.2.2.2.2.2
      rw [chartDeriv_self] at h
      refine (((EndLimit.const (Ring.inverse c₀) 1).mul h).congr (T₀ := T₀)
        fun p _ hp => ?_).congr_limit fun _ _ => rfl
      obtain ⟨hs, hΘp⟩ := hΘy (c, p.2) (hcs p) (by simpa using hp)
      have hu := frameInChart_inverse (hr.2.1 _ (hcs p)) hs
      have e : Ring.inverse (Ring.inverse (r.frameInChart y (c, p.2)) * c₀) =
          Ring.inverse c₀ * r.frameInChart y (c, p.2) := by
        have hU := hu.ringInverse.mul hcu
        calc _ = Ring.inverse (Ring.inverse (r.frameInChart y (c, p.2)) * c₀) *
              (Ring.inverse (r.frameInChart y (c, p.2)) * c₀ *
                (Ring.inverse c₀ * r.frameInChart y (c, p.2))) := by
              rw [mul_assoc _ c₀, ← mul_assoc c₀, Ring.mul_inverse_cancel _ hcu, one_mul,
                Ring.inverse_mul_cancel _ hu, mul_one]
          _ = _ := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hU, one_mul]
      simp only [hpath]
      rw [hΘp, e, mul_assoc, frameInChart_mul_edgeFrame hr hc]
  obtain ⟨has, hau, ham, hap⟩ := key hF.2 F.bijective_β h0m h0 hxI.2 hyI.2
  obtain ⟨hbs, hbu, hbm, hbp⟩ := key hF.1 F.bijective_α h1m h1 hxI.1 hyI.1
  have hrot : ∀ z ∈ Tα ∩ Tβ, (F.frameα z).restrictScalars ℝ =
      (F.frameβ z).restrictScalars ℝ * TR.endRotation (F.angle z) 1 := fun z hz =>
    ContinuousLinearMap.ext (F.rotation z hz)
  have hβu : ∀ z ∈ Tβ, IsUnit ((F.frameβ z).restrictScalars ℝ) := fun z hz =>
    ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β z hz)
  obtain ⟨k, W, hWs, hWu, hWe, hWl, hWr, hWst⟩ := exists_fill has hbs
    (fun p => by simp [hpath, edgeFrame]) (fun p => by simp [hpath, edgeFrame]) hau hbu ham hbm hap
    hbp (hβu x hxI.2) (hcu.ringInverse.mul (hβu y hyI.2)) (hrot x hxI)
    (by rw [hrot y hyI, mul_assoc])
  have hedge : ∀ (f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) {c : ℝ}, c ∈ Icc (0 : ℝ) 1 → ∀ t v,
      r.frame (c, t) ((Θ (c, t) * path f c (0, t)) v) = f (r.map (c, t)) v := by
    intro f c hc t v
    simp only [hpath]
    rw [← mul_assoc, Ring.mul_inverse_cancel _ (hΘ (c, t) ⟨hc, mem_univ _⟩).1, one_mul]
    exact DFunLike.congr_fun (hr.2.1 (c, t) ⟨hc, mem_univ _⟩).1 _
  refine ⟨k, fun p => Θ p * W p, ⟨hΘs.clm_comp hWs, fun p hp =>
    ContinuousLinearMap.isUnit_iff_bijective.1 ((hΘ p hp).1.mul (hWu p hp).1), fun p hp v => ?_,
    fun t v => ?_, fun t v => ?_, EndLimit.convergesAtEnd ?_, EndLimit.convergesAtEnd ?_⟩,
    fun R hR => ?_⟩
  · have e : frameStructure r p * (Θ p * W p) = Θ p * W p * Gauge.mulI d := by
      rw [← mul_assoc, (hΘ p hp).2, mul_assoc, ← (hWu p hp).2.eq, mul_assoc]
    have e' : (Θ p * W p) (Complex.I • v) = frameStructure r p ((Θ p * W p) v) :=
      (DFunLike.congr_fun e v).symm
    rw [e', frame_frameStructure hr hp]
  · rw [(hWe t).1]
    exact hedge _ h0m t v
  · rw [(hWe t).2]
    exact hedge _ h1m t v
  · refine hWl.congr (T₀ := T₀) fun p hp hT => ?_
    obtain ⟨hs, hΘp⟩ := hΘx p hp (by simp at hT; linarith)
    show r.frameInChart x p * (Θ p * W p) = W p
    rw [hΘp, ← mul_assoc, Ring.mul_inverse_cancel _ (frameInChart_inverse (hr.2.1 p hp) hs),
      one_mul]
  · refine (((EndLimit.const c₀ 1).mul hWr).congr_limit fun s _ => ?_).congr (T₀ := T₀)
      fun p hp hT => ?_
    · show _ = c₀ * (Ring.inverse c₀ * _ * _)
      rw [← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ hcu, one_mul]
      rfl
    · obtain ⟨hs, hΘp⟩ := hΘy p hp (by simpa using hT)
      show r.frameInChart y p * (Θ p * W p) = c₀ * W p
      rw [hΘp, ← mul_assoc, ← mul_assoc,
        Ring.mul_inverse_cancel _ (frameInChart_inverse (hr.2.1 p hp) hs), one_mul]
  · -- constant in time
    have hst : ∀ {c : ℝ}, ∀ (f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)), c ∈ Icc (0 : ℝ) 1 → ∀ t t',
        0 ≤ t * t' → max R |T₀| ≤ |t| → max R |T₀| ≤ |t'| →
        Θ (c, t) = Θ (c, t') ∧ path f c (0, t) = path f c (0, t') := by
      intro c f hc t t' htt ht ht'
      obtain ⟨e1, e2, -⟩ := hR c t t' htt ((le_max_left _ _).trans ht) ((le_max_left _ _).trans ht')
      have hco : r.coframe (c, t) = r.coframe (c, t') := by
        obtain ⟨-, a⟩ := hr.2.1 (c, t) ⟨hc, mem_univ _⟩
        obtain ⟨b, -⟩ := hr.2.1 (c, t') ⟨hc, mem_univ _⟩
        rw [e2] at a
        exact left_inv_eq_right_inv (a := r.frame (c, t')) (b := r.coframe (c, t))
          (c := r.coframe (c, t')) a b
      have hfc : ∀ z, r.frameInChart z (c, t) = r.frameInChart z (c, t') := fun z => by
        rw [frameInChart_eq, frameInChart_eq, e1, e2]
      have hT := (le_max_right R |T₀|).trans ht
      have hT' := (le_max_right R |T₀|).trans ht'
      have hΘe : Θ (c, t) = Θ (c, t') := by
        rcases eq_or_ne t t' with rfl | hne
        · rfl
        rcases le_total 0 t with h | h <;> rcases le_total 0 t' with h' | h'
        · rw [(hΘy (c, t) ⟨hc, mem_univ _⟩ (by linarith [abs_of_nonneg h, le_abs_self T₀])).2,
            (hΘy (c, t') ⟨hc, mem_univ _⟩ (by linarith [abs_of_nonneg h', le_abs_self T₀])).2, hfc]
        · rcases eq_or_lt_of_le h with rfl | h0
          · rw [(hΘx (c, 0) ⟨hc, mem_univ _⟩ (by linarith [abs_zero (α := ℝ), le_abs_self T₀])).2,
              (hΘx (c, t') ⟨hc, mem_univ _⟩
                (by linarith [abs_of_nonpos h', le_abs_self T₀])).2, hfc]
          · rcases eq_or_lt_of_le h' with rfl | h0'
            · rw [(hΘy (c, t) ⟨hc, mem_univ _⟩ (by linarith [abs_of_nonneg h, le_abs_self T₀])).2,
                (hΘy (c, 0) ⟨hc, mem_univ _⟩ (by linarith [abs_zero (α := ℝ), le_abs_self T₀])).2,
                hfc]
            · nlinarith
        · rcases eq_or_lt_of_le h' with rfl | h0
          · rw [(hΘx (c, t) ⟨hc, mem_univ _⟩ (by linarith [abs_of_nonpos h, le_abs_self T₀])).2,
              (hΘx (c, 0) ⟨hc, mem_univ _⟩
                (by linarith [abs_zero (α := ℝ), le_abs_self T₀])).2, hfc]
          · rcases eq_or_lt_of_le h with rfl | h0'
            · rw [(hΘy (c, 0) ⟨hc, mem_univ _⟩ (by linarith [abs_zero (α := ℝ), le_abs_self T₀])).2,
                (hΘy (c, t') ⟨hc, mem_univ _⟩
                  (by linarith [abs_of_nonneg h0.le, le_abs_self T₀])).2,
                hfc]
            · nlinarith
        · rw [(hΘx (c, t) ⟨hc, mem_univ _⟩ (by linarith [abs_of_nonpos h, le_abs_self T₀])).2,
            (hΘx (c, t') ⟨hc, mem_univ _⟩ (by linarith [abs_of_nonpos h', le_abs_self T₀])).2, hfc]
      exact ⟨hΘe, by simp only [hpath, edgeFrame, hΘe, hco, e1]⟩
    set R₁ := max R |T₀| with hR₁
    have hR0 : 0 ≤ R₁ := (abs_nonneg T₀).trans (le_max_right _ _)
    have hlim : ∀ t, (t ≤ -R₁ → path F.frameβ 0 (0, t) = (F.frameβ x).restrictScalars ℝ ∧
          path F.frameα 1 (0, t) = (F.frameα x).restrictScalars ℝ) ∧
        (R₁ ≤ t → path F.frameβ 0 (0, t) = Ring.inverse c₀ * (F.frameβ y).restrictScalars ℝ ∧
          path F.frameα 1 (0, t) = Ring.inverse c₀ * (F.frameα y).restrictScalars ℝ) := by
      have e : ∀ {c : ℝ} (f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) {σ : ℤˣ} {l : _},
          c ∈ Icc (0 : ℝ) 1 → EndLimit (path f c) (fun _ => l) σ →
          ∀ t, R₁ ≤ ((σ : ℤ) : ℝ) * t → path f c (0, t) = l := by
        intro c f σ l hc hl t ht
        refine hl.eq_of_static h0m (fun a b ha hb => ?_) ht
        refine (hst f hc a b ?_ ?_ ?_).2 <;>
          rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at ha hb <;>
          first
            | nlinarith [mul_nonneg (hR0.trans ha) (hR0.trans hb)]
            | exact ha.trans (le_abs_self _)
            | exact ha.trans (neg_le_abs _)
            | exact hb.trans (le_abs_self _)
            | exact hb.trans (neg_le_abs _)
      exact fun t =>
        ⟨fun h => ⟨e _ h0m ham t (by simp; linarith), e _ h1m hbm t (by simp; linarith)⟩,
        fun h => ⟨e _ h0m hap t (by simpa using h), e _ h1m hbp t (by simpa using h)⟩⟩
    obtain ⟨R', hR'⟩ := hWst R₁ hlim
    refine ⟨max (max R₁ R') 1, fun s hs t t' htt ht ht' => ?_⟩
    have hW : W (s, t) = W (s, t') := by
      have h1 : max R₁ R' ≤ |t| := (le_max_left _ _).trans ht
      have h1' : max R₁ R' ≤ |t'| := (le_max_left _ _).trans ht'
      have h2 : 1 ≤ |t| := (le_max_right _ _).trans ht
      have h2' : 1 ≤ |t'| := (le_max_right _ _).trans ht'
      rcases le_total 0 t with h | h
      · have h' : 0 ≤ t' := by
          rw [abs_of_nonneg h] at h2
          nlinarith
        rw [(hR' s t).2 (by linarith [abs_of_nonneg h, le_max_right R₁ R']),
          (hR' s t').2 (by linarith [abs_of_nonneg h', le_max_right R₁ R'])]
      · have h' : t' ≤ 0 := by
          rw [abs_of_nonpos h] at h2
          nlinarith
        rw [(hR' s t).1 (by linarith [abs_of_nonpos h, le_max_right R₁ R']),
          (hR' s t').1 (by linarith [abs_of_nonpos h', le_max_right R₁ R'])]
    show Θ (s, t) * W (s, t) = _
    rw [hW, (hst F.frameβ hs t t' htt
      (((le_max_left _ _).trans (le_max_left _ _)).trans ht)
      (((le_max_left _ _).trans (le_max_left _ _)).trans ht')).1]

namespace IsGauge

variable {k : ℤ} {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℤˣ}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A gauge is invertible. -/
theorem isUnit (hG : IsGauge F r x y k G) {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    IsUnit (G p) :=
  ContinuousLinearMap.isUnit_iff_bijective.2 (hG.bijective p hp)

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The limit of a gauge in the chart at an end, with its derivatives. -/
theorem endLimit_frameInChart_mul (hr : r.IsOver φ) (hG : IsGauge F r x y k G)
    (he : r.HasEnd z σ) {H : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hH : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hlim : ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G p)) H σ) :
    EndLimit (fun p => r.frameInChart z p * G p) H σ := by
  obtain ⟨R, l, hR, -⟩ := exists_rep_end hr he
  exact endLimit_of_convergesAtEnd (R := R) (fun p hp => ((contDiffWithinAt_frameInChart hr hp.1
    (hR p hp.1 hp.2.le)).1.clm_comp (hG.contDiffOn p hp.1)).mono inter_subset_left) hH hlim

/-- The limits at an end of the structure, the potential and a gauge, in the frame. -/
theorem exists_endLimit (hr : r.IsOver φ) (hG : IsGauge F r x y k G) (he : r.HasEnd z σ)
    {H : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hH : ContDiffOn ℝ ∞ H (Icc 0 1))
    (hlim : ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G p)) H σ) :
    ∃ l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)) ∧
      EndLimit (frameStructure r) (fun s => Ring.inverse (l s) * Gauge.mulI d * l s) σ ∧
      EndLimit r.potential (fun s => Ring.inverse (l s) * derivWithin l (Icc 0 1) s) σ ∧
      EndLimit G (fun s => Ring.inverse (l s) * H s) σ ∧ ContDiffOn ℝ ∞ l (Icc 0 1) := by
  obtain ⟨R, l, hR, hlu, -, hfc, hpot⟩ := exists_rep_end hr he
  refine ⟨l, hlu, ?_, hpot, ?_, hfc.contDiffOn_limit⟩
  · exact (((hfc.inverse hlu).mul (EndLimit.const (Gauge.mulI d) σ)).mul hfc).congr (T₀ := R)
      fun p hp hT => frameStructure_eq hr hp (hR p hp hT)
  · refine ((hfc.inverse hlu).mul (endLimit_frameInChart_mul hr hG he hH hlim)).congr (T₀ := R)
      fun p hp hT => ?_
    show G p = Ring.inverse (r.frameInChart z p) * (r.frameInChart z p * G p)
    rw [← mul_assoc, Ring.inverse_mul_cancel _ (frameInChart_inverse (hr.2.1 p hp) (hR p hp hT)),
      one_mul]

/-- The limit of the potential in a gauge at an end where the gauge tends to a rotated frame. -/
theorem endLimit_gaugePotential (hr : r.IsOver φ) (hG : IsGauge F r x y k G) (he : r.HasEnd z σ)
    {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hB : IsUnit B) {θ : Fin d → ℝ}
    (hlim : ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G p))
      (fun s => B.comp (TR.endRotation θ s)) σ) :
    EndLimit (gaugePotential r G) (fun _ => diagI θ) σ := by
  set H : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun s => B * TR.endRotation θ s with hH
  have hHs : ContDiffOn ℝ ∞ H (Icc 0 1) := contDiffOn_const.clm_comp (contDiffOn_rotation θ)
  obtain ⟨l, hlu, hj, hpot, hG', hls⟩ := exists_endLimit hr hG he hHs hlim
  have hGu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (Ring.inverse (l s) * H s) := fun s hs =>
    (hlu s hs).ringInverse.mul (hB.mul (isUnit_endRotation θ s))
  have hS := (hG'.inverse hGu).mul (((hG'.fderivWithin_apply (1, 0)).add
    (hj.mul (hG'.fderivWithin_apply (0, 1)))).add (hpot.mul hG'))
  refine (hS.congr (T₀ := 0) fun p _ _ => rfl).congr_limit fun s hs => ?_
  set G' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun u => Ring.inverse (l u) * H u
  have hu := uniqueDiffOn_Icc (zero_lt_one (α := ℝ)) s hs
  have hGd : DifferentiableWithinAt ℝ G' (Icc 0 1) s :=
    (hG'.contDiffOn_limit s hs).differentiableWithinAt (by simp)
  have hprod : derivWithin (fun u => l u * G' u) (Icc 0 1) s =
      derivWithin l (Icc 0 1) s * G' s + l s * derivWithin G' (Icc 0 1) s :=
    derivWithin_fun_mul ((hls s hs).differentiableWithinAt (by simp)) hGd
  have heq : derivWithin (fun u => l u * G' u) (Icc 0 1) s =
      B * (diagI θ * TR.endRotation θ s) := by
    have he : EqOn (fun u => l u * G' u) (fun u => B * TR.endRotation θ u) (Icc 0 1) :=
      fun u hu' => by
      simp only [G', hH, ← mul_assoc, Ring.mul_inverse_cancel _ (hlu u hu'), one_mul]
    rw [derivWithin_congr he (he hs), derivWithin_const_mul _
      (((TR.contDiff_endRotation θ (n := 1)).differentiable (by simp) s).differentiableWithinAt),
      derivWithin_endRotation θ hs]
  beta_reduce
  rw [show ((1 : ℝ), (0 : ℝ)).1 • derivWithin G' (Icc 0 1) s = derivWithin G' (Icc 0 1) s from
      one_smul ℝ _, show ((0 : ℝ), (1 : ℝ)).1 • derivWithin G' (Icc 0 1) s = 0 by simp only; module,
    mul_zero, add_zero]
  have hG'u := hGu s hs
  have hlG : l s * G' s = H s := by
    simp only [G', ← mul_assoc, Ring.mul_inverse_cancel _ (hlu s hs), one_mul]
  have hsum : derivWithin G' (Icc 0 1) s + Ring.inverse (l s) * derivWithin l (Icc 0 1) s * G' s =
      Ring.inverse (l s) * (B * (diagI θ * TR.endRotation θ s)) := by
    rw [← heq, hprod, mul_add, ← mul_assoc (Ring.inverse (l s)) (l s),
      Ring.inverse_mul_cancel _ (hlu s hs), one_mul, mul_assoc, add_comm]
  rw [hsum]
  have hcomm : diagI θ * TR.endRotation θ s = TR.endRotation θ s * diagI θ := by
    refine ContinuousLinearMap.ext fun v => funext fun j => ?_
    simp [diagI, CR.diagTerm_apply]
    ring
  rw [hcomm, ← mul_assoc B, show B * TR.endRotation θ s = l s * G' s from hlG.symm, mul_assoc (l s),
    ← mul_assoc (Ring.inverse (l s)) (l s), Ring.inverse_mul_cancel _ (hlu s hs), one_mul]
  exact (Ring.inverse_mul_cancel_left _ _ hG'u).symm

/-- **The potential in a gauge** has the angles of the crossings at the ends. -/
theorem isPotential (hr : r.IsOver φ) (hG : IsGauge F r x y k G) :
    IsPotential (F.angle x) (shiftEnd k (F.angle y)) (gaugePotential r G) := by
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver hr
  refine isPotential_of_endLimits ?_
    (endLimit_gaugePotential hr hG hr.2.2.2.2.2.1
      (ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β x hxI.2)) hG.left)
    (endLimit_gaugePotential hr hG hr.2.2.2.2.2.2
      (ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β y hyI.2)) hG.right)
  have hd := hG.contDiffOn.fderivWithin uniqueDiffOn_strip (m := ∞) le_rfl
  exact (contDiffOn_inverse hG.contDiffOn fun p hp => hG.isUnit hp).clm_comp
    (((hd.clm_apply contDiffOn_const).add ((contDiffOn_frameStructure hr).clm_comp
      (hd.clm_apply contDiffOn_const))).add (hr.2.2.2.1.clm_comp hG.contDiffOn))

/-- A gauge and its inverse have bounded derivatives. -/
theorem hasBoundedDeriv (hr : r.IsOver φ) (hG : IsGauge F r x y k G) :
    HasBoundedDeriv G HeegaardFloer.strip ∧
      HasBoundedDeriv (fun p => Ring.inverse (G p)) HeegaardFloer.strip := by
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver hr
  obtain ⟨l, hlu, -, -, hl, -⟩ := exists_endLimit hr hG hr.2.2.2.2.2.1
    (H := fun s => ((F.frameβ x).restrictScalars ℝ) * TR.endRotation (F.angle x) s)
    (contDiffOn_const.clm_comp (contDiffOn_rotation _)) hG.left
  obtain ⟨m, hmu, -, -, hm, -⟩ := exists_endLimit hr hG hr.2.2.2.2.2.2
    (H := fun s => ((F.frameβ y).restrictScalars ℝ) * TR.endRotation (shiftEnd k (F.angle y)) s)
    (contDiffOn_const.clm_comp (contDiffOn_rotation _)) hG.right
  refine ⟨hasBoundedDeriv_of_endLimits hG.contDiffOn hm hl, hasBoundedDeriv_of_endLimits
    (contDiffOn_inverse hG.contDiffOn fun p hp => hG.isUnit hp) (hm.inverse fun s hs => ?_)
      (hl.inverse fun s hs => ?_)⟩
  · exact (hmu s hs).ringInverse.mul ((ContinuousLinearMap.isUnit_iff_bijective
      (f := (F.frameβ y).restrictScalars ℝ)).2 (F.bijective_β y hyI.2) |>.mul
        (isUnit_endRotation _ s))
  · exact (hlu s hs).ringInverse.mul ((ContinuousLinearMap.isUnit_iff_bijective
      (f := (F.frameβ x).restrictScalars ℝ)).2 (F.bijective_β x hxI.2) |>.mul
        (isUnit_endRotation _ s))

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A gauge is real on the edges. -/
theorem mem_realVectors (hr : r.IsOver φ) (hG : IsGauge F r x y k G) {p : ℝ × ℝ}
    (hp : p ∈ HeegaardFloer.strip) (he : p.1 = 0 ∨ p.1 = 1) {v : Fin d → ℂ}
    (hv : v ∈ realVectors d) :
    G p v ∈ realVectors d ∧ Ring.inverse (G p) v ∈ realVectors d := by
  have key : ∀ {T : Set X} {f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)},
      r.frame p '' realVectors d = tangentVectors T (r.map p) →
      f (r.map p) '' realVectors d = tangentVectors T (r.map p) →
      (∀ w, r.frame p (G p w) = f (r.map p) w) →
      G p v ∈ realVectors d ∧ Ring.inverse (G p) v ∈ realVectors d := by
    intro T f hfr hf hGp
    have hinj : Function.Injective (r.frame p) := fun a b hab => by
      have := congrArg (r.coframe p) hab
      rwa [← ContinuousLinearMap.comp_apply, (hr.2.1 p hp).2, ← ContinuousLinearMap.comp_apply,
        (hr.2.1 p hp).2] at this
    refine ⟨?_, ?_⟩
    · obtain ⟨u, hu, hue⟩ : r.frame p (G p v) ∈ r.frame p '' realVectors d := by
        rw [hfr, ← hf, hGp]
        exact mem_image_of_mem _ hv
      rwa [← hinj hue]
    · obtain ⟨u, hu, hue⟩ : r.frame p v ∈ f (r.map p) '' realVectors d := by
        rw [hf, ← hfr]
        exact mem_image_of_mem _ hv
      rw [← hGp] at hue
      rw [← hinj hue, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ (hG.isUnit hp)]
      exact hu
  obtain ⟨s, t⟩ := p
  rcases he with rfl | rfl
  · exact key (hr.2.2.2.2.1 t).2 (F.image_β _ (map_edge_mem hr t).2) (hG.edge_zero t)
  · exact key (hr.2.2.2.2.1 t).1 (F.image_α _ (map_edge_mem hr t).1) (hG.edge_one t)

/-- The change of sections by a gauge. -/
def change (hr : r.IsOver φ) (hG : IsGauge F r x y k G) :
    SectionChange (sectionSubmodule d) (targetSubmodule d) (stripForms d) (sectionSubmodule d)
      (targetSubmodule d) (stripForms d) :=
  fieldChange (hasBoundedDeriv hr hG).1 (hasBoundedDeriv hr hG).2
    (fun _p hp v => ⟨DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hG.isUnit hp)) v,
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hG.isUnit hp)) v⟩)
    fun _ hp he _ hv => mem_realVectors hr hG hp he hv

/-- **The operator in a gauge** is the normal form. -/
theorem modelOperator_eq (hr : r.IsOver φ) (hG : IsGauge F r x y k G)
    {J : ℝ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (q : X) (v : Fin d → ℂ), J s q v = (Complex.I • v : Fin d → ℂ))
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ContDiffOn ℝ ∞ ξ HeegaardFloer.strip) :
    modelOperator (gaugePotential r G) ξ =
      (hG.change hr).out (r.operator J ((hG.change hr).back ξ)) := by
  have e : fieldOperator (frameStructure r) r.potential (fieldMul G ξ) =
      fieldMul G (modelOperator (gaugePotential r G) ξ) := by
    refine fieldOperator_fieldMul hG.contDiffOn hξ
      (fun p hp v => DFunLike.congr_fun (hG.frameStructure_mul hr hp) v) fun p hp v => ?_
    exact (DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hG.isUnit hp)) _).symm
  funext p
  show _ = Ring.inverse (G p) (r.operator J (fieldMul G ξ) p)
  by_cases hp : p ∈ HeegaardFloer.strip
  · have h : r.operator J (fieldMul G ξ) p =
        fieldOperator (frameStructure r) r.potential (fieldMul G ξ) p := by
      simp only [StripRep.operator, fieldOperator, if_pos hp, hJ p.1 hp.1, frameStructure_apply]
    rw [h, e, fieldMul_apply, ← mul_apply_eq_comp,
      Ring.inverse_mul_cancel _ (hG.isUnit hp)]
    rfl
  · simp [fieldOperator, StripRep.operator, hp]

end IsGauge

end FloerAnalysis.Orientation

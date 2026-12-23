/-
Curves with the tautological maps of translates.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.Translate
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Transfers
import Canon.Lemmas.BorderedFloer.Strips.Source.Matching
import Canon.Lemmas.FloerAnalysis.GLUB.OrbitChart

/-!
# Curves with the tautological maps of translates

Inside, where the projection of an embedded curve is a chart, curves near it with the tautological
maps of its translates have the values of the translates.  So small families of zeros with these
maps move as in `BorderedFloer.Strips.CurveModel.exists_speed`.  A section of a cover all of whose
patched values vanish is zero, so then no section moves either.

## Main results

* `BorderedFloer.Strips.eventually_eq_invFun_of_tautological`: the values of translates.
* `BorderedFloer.Strips.SourceCover.section_eq_zero_of_patch`: sections without values.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {v : X → ℂ} {u : X → H.Surface} {Pm Pp E : Set X}
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- **The values of translates.**  Curves tending at a point inside to an embedded curve, with
projections tending to it, whose tautological maps are those of translates by distances tending
to zero, have there late the values of the translates. -/
theorem eventually_eq_invFun_of_tautological (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    {c : StripChart v} (hc : Disjoint c.source (Pm ∪ Pp)) (hcv : EqOn c.toFun v c.source) {r : X}
    (hr : r ∈ c.source) (hrb : r ∉ (𝓡∂ 2).boundary X) {α : Type*} {l : Filter α}
    {U : α → X → H.Surface} {d : α → X → ℂ} {τ : α → ℝ}
    (hd : Tendsto (fun a => d a r) l (𝓝 (v r))) (hU : Tendsto (fun a => U a r) l (𝓝 (u r)))
    (hτ : Tendsto τ l (𝓝 0))
    (hT : ∀ᶠ a in l, ∃ (C : ChartedSpace (EuclideanHalfSpace 2) X) (J' : H.StructureFamily)
      (x' y' : H.Generator) (ρs' : List (Finset (Fin (4 * k) × Fin (4 * k))))
      (w : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)),
      @IsSimpleCurve k Z H X _ C J' x' y' ρs' Pm Pp E (U a) (d a) ∧
        IsTautological H Pm Pp (U a) (d a) w ∧
        IsTautological H Pm Pp u (fun q => v q + (-τ a : ℝ) * Complex.I) w) :
    ∀ᶠ a in l, U a r = u (c.invFun (d a r + τ a * Complex.I)) := by
  classical
  have hs := isSimpleCurve_of_isCurve h
  have hv := hs.isStripMap
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hrP : r ∉ Pm ∪ Pp := disjoint_left.1 hc hr
  have hrE : r ∉ E := fun hE => hrb (h.punctures.2.1 (.inr hE))
  set z := fun a => d a r + τ a * Complex.I
  have hz : Tendsto z l (𝓝 (v r)) := by
    simpa using hd.add ((Complex.continuous_ofReal.tendsto 0).comp hτ |>.mul_const Complex.I)
  -- what is not over the chart keeps away
  set F := fun q => (completion v Pm Pp q, u q)
  have hF : IsClosed (F '' c.sourceᶜ) :=
    (c.open_source.isClosed_compl.isCompact.image
      (hv.continuous_completion.prodMk hs.continuous.1)).isClosed
  have hnot : (toDisc (v r), u r) ∉ F '' c.sourceᶜ := by
    rintro ⟨q, hq, he⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    exact hq (eq_of_completion_eq h h2.symm
      (show completion v Pm Pp r = completion v Pm Pp q by
        rw [IsStripMap.completion_of_notMem hrP]; exact h1.symm)
      hrE ▸ hr)
  have hre : ∀ᶠ a in l, (z a).re ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hT] with a ⟨C, J', x', y', ρs', w, hsim, _, _⟩
    simpa [z] using hsim.strip r hrP
  have hpair : Tendsto (fun a => (toDisc (z a), U a r)) l (𝓝 (toDisc (v r), u r)) := by
    refine Tendsto.prodMk_nhds ?_ hU
    refine ContinuousAt.tendsto ?_ |>.comp hz
    refine ContinuousAt.div ?_ ?_ (exp_add_I_ne_zero (hs.strip r hrP)) <;> fun_prop
  have hsmem := fun (a : α)
      (w : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
      (hw : IsTautological H Pm Pp u (fun q => v q + (-τ a : ℝ) * Complex.I) w) (ζ : ℂ)
      (hζ : ‖ζ‖ ≤ 1) (b : H.Surface) => ((hs.translate (-τ a)).mem_fibreValues_iff hw hζ b).1
  have hfibre := fun a (z : ℂ) (hz : z.re ∈ Icc (0 : ℝ) 1) (q : X) =>
    (Set.ext_iff.1 ((hs.translate (-τ a)).isStripMap.completion_fibre hz) q).1
  filter_upwards [hT, hre, hpair.eventually (hF.isOpen_compl.mem_nhds hnot)]
    with a ⟨C, J', x', y', ρs', w, hsim, hw, hw'⟩ hza hfar
  have hre' := hsim.strip r hrP
  have hle : ‖completion (d a) Pm Pp r‖ ≤ 1 := by
    rw [IsStripMap.completion_of_notMem hrP]
    exact norm_toDisc_le hre'
  obtain ⟨q, hq, hqu⟩ := hsmem a w hw' _ hle (U a r)
    ((@IsSimpleCurve.mem_fibreValues_iff k Z H X _ C J' x' y' ρs' Pm Pp E (U a) (d a) w hsim hw _
      hle (U a r)).2 ⟨r, rfl, rfl⟩)
  rw [IsStripMap.completion_of_notMem hrP] at hq
  obtain ⟨hqP, hqv⟩ := hfibre a _ hre' q hq
  have hqz : v q = z a := by
    simp only [z, ← hqv]
    push_cast
    ring
  have hqc : q ∈ c.source := by
    by_contra hqc
    exact hfar ⟨q, hqc, by simp only [F, IsStripMap.completion_of_notMem hqP, hqz, hqu]⟩
  rw [← hqu, show d a r + τ a * Complex.I = c.toFun q by rw [hcv hqc, hqz], c.left_inv' hqc]

namespace SourceCover

variable {r : ℝ} (C : SourceCover H u v Pm Pp E r) {d : ℕ}
  {L : Fin C.size → Fin C.size → X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hv : IsStripMap v Pm Pp)
  (hL : C.IsFrame L) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **A section without values is zero.** -/
theorem section_eq_zero_of_patch (hp2 : 2 < p) (hp : p ≠ ⊤) {η : (C.system hv hL).sections p}
    (h0 : ∀ i, ∀ q ∈ (C.chart i).source, C.patch L η.1 i q = 0) : η = 0 := by
  refine Subtype.ext (funext fun i => GLUB.eq_of_rep_eqOn hp2 hp fun x hx => ?_)
  rw [← ((C.system hv hL).mem_sections_iff hp2 hp).1 η.2, Linear.rep_combine hp _ _ _ hx]
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply, map_zero]
  by_cases hxt : Complex.equivRealProdCLM.symm x ∈ (C.chart i).target
  · have hq := (C.chart i).map_target' hxt
    have := C.rep_combine_transfer hv hL hp η.1 i hq C.isWeight_psi
    rw [(C.chart i).right_inv' hxt, ContinuousLinearEquiv.apply_symm_apply, h0 i _ hq, smul_zero,
      Linear.rep_combine hp _ _ _ hx] at this
    exact this
  · refine Finset.sum_eq_zero fun j _ => ?_
    show (C.transfer hv hL C.isWeight_psi C.isWeight_plateau i j).mult x _ = 0
    rw [C.transfer_mult hv hL C.isWeight_psi C.isWeight_plateau i j hx, chartField, if_neg hxt,
      zero_apply]

end SourceCover

end BorderedFloer.Strips

/-
The derivative in the time of the equation for a path of structures over the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleSpaces
import Canon.Lemmas.FloerApplications.Signs.Triangle.TriangleRep
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedConjugation

/-!
# The column of the time

For a path of structures over the triangle that does not move near the vertices the derivative of
the equation in the time, at a good section of a chart family, is a good right-hand side.  It does
not depend on the chart family.

## Main definitions

* `FarFloer.Signs.timeColumn`: the derivative in the time.

## Main results

* `FarFloer.Signs.timeColumn_mem_triangleTargets`: it is a good right-hand side.
* `FarFloer.Signs.fderiv_time_eq`: its class is the derivative of the equation.
* `FarFloer.Signs.reframe_timeColumn`: the change of the chart family.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FarFloer.ContactIndependence (triangleOperator triangleSections triangleTargets triangleForms
  triangleWeight cornerPoint IsOverTriangle)

noncomputable section

namespace FarFloer.Signs

/-- The derivative in a parameter of a smooth map is smooth in the point. -/
theorem contDiffOn_deriv_parameter {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S) {g : (ℝ × ℝ) × ℝ → G}
    (hg : ContDiffOn ℝ ∞ g (S ×ˢ univ)) (t : ℝ) :
    ContDiffOn ℝ ∞ (fun q => deriv (fun s => g (q, s)) t) S := by
  refine (((hg.fderivWithin (hS.prod isOpen_univ.uniqueDiffOn) le_rfl).clm_apply
    (contDiffOn_const (c := ((0 : ℝ × ℝ), (1 : ℝ))))).comp
      (contDiff_id.prodMk (contDiff_const (c := t))).contDiffOn fun q hq =>
        ⟨hq, mem_univ t⟩).congr fun q hq => ?_
  have h := (hg.differentiableOn (by simp) (q, t) ⟨hq, mem_univ t⟩).hasFDerivWithinAt.comp t
    (hasFDerivAt_prodMk_right q t).hasFDerivWithinAt
    (fun s _ => ⟨hq, mem_univ s⟩ : MapsTo (fun s => (q, s)) univ (S ×ˢ (univ : Set ℝ)))
  exact (h.hasFDerivAt univ_mem).hasDerivAt.deriv

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The derivative in the time, at the section `f` of the chart family `Φ`, of the equation for the
path `H` of structures over the triangle. -/
def timeColumn (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (f : ℝ × ℝ → Fin d → ℂ) (t : ℝ) : ℝ × ℝ → Fin d → ℂ :=
  ContactIndependence.triangleStrip.indicator fun q => triangleWeight q •
    deriv (fun s => triangleLead Φ H q (s, f q)
      (fderivWithin ℝ f HeegaardFloer.strip q (0, 1)) + triangleZero Φ H q (s, f q)) t

/-- The structures of the path `H` agree near the three vertices. -/
def IsStillAtVertices (H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) : Prop :=
  ∃ T₀ : ℝ, ∀ s t : ℝ, ∀ q ∈ HeegaardFloer.strip,
    (T₀ ≤ |q.2| → H s (stripPoint q) = H t (stripPoint q)) ∧
      (q.2 ≤ -T₀ → H s (stripPoint (cornerPoint q)) = H t (stripPoint (cornerPoint q)))

variable {H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {ρ R' : ℝ}
  {f : ℝ × ℝ → Fin d → ℂ}

/-- The equation along a section is smooth in the point and the time. -/
theorem contDiffOn_equation_along
    (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R' (triangleLead Φ H) (triangleZero Φ H))
    (hf : ContDiffOn ℝ ∞ f FloerAnalysis.triangleStrip)
    (hsmall : ∀ q ∈ FloerAnalysis.triangleStrip, ‖f q‖ < ρ) :
    ContDiffOn ℝ ∞ (fun a : (ℝ × ℝ) × ℝ => triangleLead Φ H a.1 (a.2, f a.1)
        (fderivWithin ℝ f HeegaardFloer.strip a.1 (0, 1)) + triangleZero Φ H a.1 (a.2, f a.1))
      (FloerAnalysis.triangleStrip ×ˢ univ) := by
  have hin : ContDiffOn ℝ ∞ (fun a : (ℝ × ℝ) × ℝ => (a.1, (a.2, f a.1)))
      (FloerAnalysis.triangleStrip ×ˢ univ) :=
    contDiffOn_fst.prodMk (contDiffOn_snd.prodMk (hf.comp contDiffOn_fst fun a ha => ha.1))
  have hmaps : MapsTo (fun a : (ℝ × ℝ) × ℝ => (a.1, (a.2, f a.1)))
      (FloerAnalysis.triangleStrip ×ˢ univ)
      (Punctured.puncturedStrip {(0 : ℝ)} ×ˢ univ ×ˢ ball 0 ρ) := fun a ha =>
    ⟨puncturedStrip_zero ▸ ha.1, mem_univ _, mem_ball_zero_iff.2 (hsmall _ ha.1)⟩
  have hd : ContDiffOn ℝ ∞
      (fun q => fderivWithin ℝ f HeegaardFloer.strip q ((0 : ℝ), (1 : ℝ)))
      FloerAnalysis.triangleStrip :=
    ((hf.fderivWithin uniqueDiffOn_triangleStrip le_rfl).clm_apply contDiffOn_const).congr
      fun q hq => by
        rw [fderivWithin_congr_set]
        exact (nhdsWithin_eq_iff_eventuallyEq).1
          (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
            (isOpen_compl_singleton.mem_nhds hq.2))).symm
  exact ((hab.contDiffOn_lead.comp hin hmaps).clm_apply
    (hd.comp contDiffOn_fst fun a ha => ha.1)).add (hab.contDiffOn_zero.comp hin hmaps)

/-- **The column of the time is a good right-hand side.** -/
theorem timeColumn_mem_triangleTargets
    (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R' (triangleLead Φ H) (triangleZero Φ H))
    (hH : IsStillAtVertices H) (hf : ContDiffOn ℝ ∞ f FloerAnalysis.triangleStrip)
    (hsmall : ∀ q ∈ FloerAnalysis.triangleStrip, ‖f q‖ < ρ) (t : ℝ) :
    timeColumn Φ H f t ∈ triangleTargets d := by
  obtain ⟨T₀, hT₀⟩ := hH
  have hstill : ∀ q : ℝ × ℝ, (∀ s, H s (stripPoint q) = H t (stripPoint q)) →
      timeColumn Φ H f t q = 0 := fun q hq => by
    by_cases h : q ∈ ContactIndependence.triangleStrip
    · have he : ∀ s, H s (trianglePoint q) = H t (trianglePoint q) := fun s => by
        have := hq s
        rwa [Orientation.stripPoint_eq_stripMap] at this
      rw [timeColumn, indicator_of_mem h]
      simp only [triangleLead, triangleZero, he, deriv_const, smul_zero]
    · exact indicator_of_notMem h _
  refine mem_triangleTargets_iff.2 ⟨fun q hq => indicator_of_notMem hq _,
    ((show ContDiffOn ℝ ∞ triangleWeight ContactIndependence.triangleStrip from fun x hx =>
      (contDiffAt_triangleWeight hx.2).contDiffWithinAt).smul (contDiffOn_deriv_parameter
        uniqueDiffOn_triangleStrip (contDiffOn_equation_along hab hf hsmall) t)).congr
          fun q hq => indicator_of_mem hq _, fun σ => ?_, ?_⟩
  · refine (Orientation.EndLimit.const 0 σ).congr (T₀ := T₀) fun q hq ht => hstill q fun s =>
      (hT₀ s t q hq).1 (ht.trans ?_)
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
  · refine (Orientation.EndLimit.const 0 (-1)).congr (T₀ := T₀) fun q hq ht =>
      hstill (cornerPoint q) fun s => (hT₀ s t q hq).2 ?_
    simp at ht
    linarith

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [MetricSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- The derivative in the time of the equation at a point. -/
theorem fderiv_jetExpr_time {a : TR.LeadCoeff d ℝ} {b : TR.ZeroCoeff d ℝ}
    (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R' a b) {q : ℝ × ℝ}
    (hq : q ∈ FloerAnalysis.triangleStrip) {v : Fin d → ℂ} (hv : ‖v‖ < ρ) (c w : Fin d → ℂ)
    (t : ℝ) :
    fderiv ℝ (TR.jetExpr a (Punctured.scaledZero {(0 : ℝ)} b) q)
        (t, (v, c, Punctured.scale {(0 : ℝ)} q • w)) (1, 0) =
      Punctured.scale {(0 : ℝ)} q • deriv (fun s => a q (s, v) w + b q (s, v)) t := by
  have hpq : q ∈ Punctured.puncturedStrip ({0} : Finset ℝ) := puncturedStrip_zero.symm ▸ hq
  have hm : MapsTo (fun s : ℝ => (q, s, v)) univ
      (Punctured.puncturedStrip ({0} : Finset ℝ) ×ˢ (univ : Set ℝ) ×ˢ ball 0 ρ) :=
    fun s _ => ⟨hpq, mem_univ s, mem_ball_zero_iff.2 hv⟩
  have hι : ContDiff ℝ ∞ fun s : ℝ => (q, s, v) :=
    contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  have hA : DifferentiableAt ℝ (fun s => a q (s, v)) t :=
    (contDiffOn_univ.1 (hab.contDiffOn_lead.comp hι.contDiffOn hm)).differentiable (by simp) t
  have hB : DifferentiableAt ℝ (fun s => b q (s, v)) t :=
    (contDiffOn_univ.1 (hab.contDiffOn_zero.comp hι.contDiffOn hm)).differentiable (by simp) t
  have hE : HasDerivAt (fun s => a q (s, v) w + b q (s, v))
      (deriv (fun s => a q (s, v) w + b q (s, v)) t) t :=
    ((hA.clm_apply (differentiableAt_const w)).add hB).hasDerivAt
  have hd := (Punctured.differentiableAt_jetExpr hab (mem_univ t) hpq
    (z := (v, c, Punctured.scale {(0 : ℝ)} q • w)) (mem_ball_zero_iff.2 hv)).2
  refine (hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t
    ((v, c, Punctured.scale {(0 : ℝ)} q • w) : TR.Jet d)))).unique ?_
  refine ((hE.const_smul (Punctured.scale {(0 : ℝ)} q)).const_add c).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply, TR.jetExpr, Punctured.scaledZero, map_smul, id, add_assoc]
  exact congrArg (c + ·) (smul_add _ _ _).symm

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The class of the column of the time** is the derivative of the equation in the time. -/
theorem fderiv_time_eq (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R' (triangleLead Φ H) (triangleZero Φ H))
    (hH : IsStillAtVertices H) {ξ : Punctured.PuncturedSections d isSpaced_zero p}
    (hf : Punctured.rep ξ ∈ triangleSections d) (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r)
    (t : ℝ) : ∃ h, fderiv ℝ (Punctured.puncturedMap (hC := isSpaced_zero) (p := p)
      (triangleLead Φ H) (triangleZero Φ H)) (t, ξ) (1, 0) =
        triangleTargetEmb hp' ⟨timeColumn Φ H (Punctured.rep ξ) t, h⟩ := by
  obtain ⟨r, hr, hle⟩ := id hξ
  have hmem := timeColumn_mem_triangleTargets hab hH hf.1.2.1 (fun q _ => (hle q).trans_lt hr) t
  refine ⟨hmem, Lp.ext ?_⟩
  filter_upwards [Punctured.fderiv_puncturedMap_ae hp hp' hab (z := (t, ξ)) ⟨mem_univ _, hξ⟩
      ((1 : ℝ), 0), Lp.coeFn_zero (TR.Jet d) p (puncturedMeasure {0}),
    Punctured.jet_ae_eq_fderiv ξ ((hf.1.2.1.mono openStrip_subset_triangleStrip).of_le
      (by simp)), ae_mem_openStrip, triangleTargetEmb_ae_eq hp' ⟨_, hmem⟩] with q e₁ e₂ e₃ hq e₅
  have hqs := openStrip_subset_triangleStrip hq
  have hw : fderivWithin ℝ (Punctured.rep ξ) HeegaardFloer.strip q =
      fderiv ℝ (Punctured.rep ξ) q :=
    fderivWithin_of_mem_nhds (mem_of_superset (isOpen_openStrip.mem_nhds hq)
      (openStrip_subset_triangleStrip.trans sdiff_subset))
  rw [e₁, e₅, show ((0 : Punctured.PuncturedSections d isSpaced_zero p) :
    Lp (TR.Jet d) p (puncturedMeasure {0})) q = 0 from e₂, e₃]
  refine (fderiv_jetExpr_time hab hqs ((hle q).trans_lt hr) _ _ t).trans ?_
  rw [timeColumn, indicator_of_mem hqs, smul_smul, scaleRatio,
    div_mul_cancel₀ _ (triangleWeight_pos hqs.2).ne', hw]

variable {Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {f' : ℝ × ℝ → Fin d → ℂ}

omit [Fact (1 ≤ p)] in
/-- Two chart families with one map carry the one equation to the other, up to a constant. -/
theorem equation_eq_of_map_eq {q : ℝ × ℝ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (q, f q))
    (hΦ' : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ' (q, f' q))
    (hf : DifferentiableAt ℝ f q) (hf' : DifferentiableAt ℝ f' q)
    (hi : (GLUB.fibreDeriv Φ (q, f q)).IsInvertible)
    (hm : (fun p => Φ (p, f p)) =ᶠ[𝓝 q] fun p => Φ' (p, f' p)) :
    ∃ c, ∀ s, triangleLead Φ' H q (s, f' q) (fderiv ℝ f' q (0, 1)) + triangleZero Φ' H q (s, f' q) =
      (GLUB.fibreDeriv Φ' (q, f' q)).inverse (GLUB.fibreDeriv Φ (q, f q)
        (triangleLead Φ H q (s, f q) (fderiv ℝ f q (0, 1)) + triangleZero Φ H q (s, f q))) + c := by
  refine ⟨(GLUB.fibreDeriv Φ' (q, f' q)).inverse (GLUB.baseDeriv Φ' (q, f' q) (1, 0) -
    GLUB.baseDeriv Φ (q, f q) (1, 0)), fun s => ?_⟩
  have hd : GLUB.flatDeriv (E := Fin d → ℂ) (fun p => Φ (p, f p)) q =
      GLUB.flatDeriv (fun p => Φ' (p, f' p)) q := hm.mfderiv_eq
  have h1 := GLUB.mfderiv_chart_section hΦ hf (0, 1)
  have h2 := GLUB.mfderiv_chart_section hΦ' hf' (0, 1)
  rw [← hd, h1] at h2
  have h0 : Φ (q, f q) = Φ' (q, f' q) := hm.self_of_nhds
  simp only [triangleLead, triangleZero, GLUB.chartA, GLUB.chartB, ContinuousLinearMap.comp_apply,
    map_add, hi.self_apply_inverse, ← h0]
  have h3 := congrArg (GLUB.flatPath (fun _ => H s (trianglePoint q)) q.1 (Φ (q, f q))) h2
  rw [map_add, map_add] at h3
  rw [← map_add, ← map_add, ← map_add, ← map_add, ← map_add]
  congr 1
  linear_combination (norm := module) -h3

/-- **The column of the time does not depend on the chart family.** -/
theorem reframe_timeColumn [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
    {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ} {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W W' : Set ((ℝ × ℝ) × X)} {ρ' R R₁ R₁' : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {ψ ψ' : TriangleClass Tα Tβ Tγ x y v} (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hc' : IsTriangleChart Tα Tβ Tγ x y v Φ' Ψ' V' W' ρ' R₁)
    (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R' (triangleLead Φ H) (triangleZero Φ H))
    (hab' : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ' R₁' (triangleLead Φ' H)
      (triangleZero Φ' H)) (hH : IsStillAtVertices H)
    (hf : f ∈ triangleSections d) (hf' : f' ∈ triangleSections d)
    (hsmall : ∀ q ∈ FloerAnalysis.triangleStrip, ‖f q‖ < ρ)
    (hsmall' : ∀ q ∈ FloerAnalysis.triangleStrip, ‖f' q‖ < ρ')
    (hr : IsOverTriangle (triangleRep Φ K f) K ψ) (hr' : IsOverTriangle (triangleRep Φ' K f') K ψ')
    (hm : ∀ q ∈ ContactIndependence.triangleStrip,
      (triangleRep Φ' K f').map q = (triangleRep Φ K f).map q) (t : ℝ) :
    (triangleRep Φ K f).reframe (triangleRep Φ' K f') 0 (timeColumn Φ H f t) =
      timeColumn Φ' H f' t := by
  have h := timeColumn_mem_triangleTargets hab hH hf.1.2.1 hsmall t
  have h' := timeColumn_mem_triangleTargets hab' hH hf'.1.2.1 hsmall' t
  have hre := reframe_mem_triangleTargets hr hr' hm h
  funext q
  by_cases hq : q ∈ ContactIndependence.triangleStrip
  swap
  · rw [hre.1 q hq, h'.1 q hq]
  refine eqOn_triangleStrip hre.2.1.continuousOn h'.2.1.continuousOn ?_ hq
  filter_upwards [ae_mem_openStrip] with q hq
  have hqs := openStrip_subset_triangleStrip hq
  have hn := isOpen_openStrip.mem_nhds hq
  have hw : ∀ g : ℝ × ℝ → Fin d → ℂ,
      fderivWithin ℝ g HeegaardFloer.strip q = fderiv ℝ g q := fun g =>
    fderivWithin_of_mem_nhds (mem_of_superset hn
      (openStrip_subset_triangleStrip.trans sdiff_subset))
  have hdiff : ∀ {g : ℝ × ℝ → Fin d → ℂ}, g ∈ triangleSections d → DifferentiableAt ℝ g q :=
    fun hg => (hg.1.2.1.contDiffAt (mem_of_superset hn
      openStrip_subset_triangleStrip)).differentiableAt (by simp)
  have hV := mem_source_triangleRep hc hsmall hqs
  have hV' := mem_source_triangleRep hc' hsmall' hqs
  obtain ⟨c, hE⟩ := equation_eq_of_map_eq (H := H)
    ((hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds hV)).mdifferentiableAt (by simp))
    ((hc'.contMDiffOn.contMDiffAt (hc'.isOpen_source.mem_nhds hV')).mdifferentiableAt (by simp))
    (hdiff hf) (hdiff hf') (hc.isInvertible _ hV)
    (mem_of_superset hn fun z hz => (hm z (openStrip_subset_triangleStrip hz)).symm)
  have hd := (((contDiffOn_equation_along hab hf.1.2.1 hsmall).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun s _ => ⟨hqs, mem_univ s⟩ : MapsTo (fun s : ℝ => (q, s)) univ
        (FloerAnalysis.triangleStrip ×ˢ univ))).contDiffAt univ_mem).differentiableAt (x := t)
          (by simp)
  have hL := ((GLUB.fibreDeriv Φ' (q, f' q)).inverse.comp
    (GLUB.fibreDeriv Φ (q, f q))).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  show (GLUB.fibreDeriv Φ' (q, f' q)).inverse (GLUB.fibreDeriv Φ ((q.1, q.2 - 0), f (q.1, q.2 - 0))
    (timeColumn Φ H f t (q.1, q.2 - 0))) = _
  simp only [sub_zero, Prod.mk.eta, timeColumn, indicator_of_mem hqs, map_smul, hw, hE]
  congr 1
  have hL' := (hL.add_const c).deriv
  simp only [hw, Function.comp_def, ContinuousLinearMap.comp_apply, id] at hL'
  exact hL'.symm

end FarFloer.Signs

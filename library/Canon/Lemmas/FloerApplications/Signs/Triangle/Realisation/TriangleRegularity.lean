/-
Fredholm operators of coefficient fields on the triangle realise their formula.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.EdgeSmooth
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.WeightedOperator
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedClassical
import Canon.Lemmas.FloerAnalysis.TRI.ZeroTriangle

/-!
# Operators on the triangle realised

A Fredholm operator from sections of class `W^{1,p}` of the strip without the origin to `L^p`
given almost everywhere by `∂/∂s + A ∂/∂t + σ B` on scaled jets, `σ` the scale, realises the
operator of `A` and `B` on the triangle.  Bordered to a bijection by good vectors and evaluations
it stays bijective with a small weight; a weighted solution with the weight taken off is smooth up
to the edges, decays at the three ends with all derivatives, and so is the solution.

## Main results

* `FarFloer.Signs.exists_section_of_weighted`: weighted solutions give good unknowns.
* `FarFloer.Signs.realises_triangleFieldOperator`: the realisation.
-/

open Set Filter MeasureTheory Complex FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Transverse (endMap endMap_apply endMap_endMap endMap_mem_strip)
open FarFloer.ContactIndependence
open scoped ContDiff Real Topology ENNReal

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The middle corner carries the open strip into itself. -/
theorem cornerPoint_mem_openStrip {q : ℝ × ℝ} (hq : q ∈ openStrip) (hτ : q.2 < 0) :
    cornerPoint q ∈ openStrip := by
  have hs : q ∈ strip := ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩
  have hw : 0 < (halfPlanePoint q).im := by
    rw [halfPlanePoint_re_im, im_ofReal_mul, exp_ofReal_mul_I_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos hq.1.1) (mul_lt_of_lt_one_right Real.pi_pos hq.1.2))
  refine ⟨⟨?_, (cornerPoint_mem hs hτ).2.trans (by norm_num)⟩, mem_univ _⟩
  rw [show (cornerPoint q).1 = arg ((halfPlanePoint q - 1) / (halfPlanePoint q + 1)) / π from
    fst_equivRealProd_log _]
  have him : 0 < ((halfPlanePoint q - 1) / (halfPlanePoint q + 1)).im := by
    rw [div_im, ← sub_div]
    refine div_pos ?_ (normSq_pos.2 (ContactIndependence.add_one_ne_zero hτ))
    simp only [sub_re, add_re, one_re, sub_im, add_im, one_im, sub_zero, add_zero]
    nlinarith
  exact div_pos (lt_of_le_of_ne (arg_nonneg_iff.2 him.le) fun h =>
    him.ne' (arg_eq_zero_iff.1 h.symm).2) Real.pi_pos

/-- The strip is a neighbourhood of the points inside. -/
theorem strip_mem_nhds {x : ℝ × ℝ} (hx : x ∈ openStrip) : strip ∈ 𝓝 x :=
  mem_of_superset (isOpen_openStrip.mem_nhds hx) (prod_mono Ioo_subset_Icc_self Subset.rfl)

/-- The operator at a good unknown is the class of the formula. -/
theorem apply_triangleSectionEmb (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsTriangleField A B)
    {L : Punctured.PuncturedSections d isSpaced_zero p →L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))}
    (hLval : ∀ η : Punctured.PuncturedSections d isSpaced_zero p,
      ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), L η x =
        ((η : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) x).2.1 +
          A x ((η : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) x).2.2 +
          Punctured.scale ({0} : Finset ℝ) x •
            B x ((η : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) x).1)
    (u : triangleSectionSubmodule d) :
    L (triangleSectionEmb hp hp' u) = triangleTargetEmb hp'
      ⟨triangleFieldOperator A B u, triangleFieldOperator_mem_targets h u⟩ := by
  set η := triangleSectionEmb (p := p) hp hp' u
  have hrep : Punctured.rep η = (u : ℝ × ℝ → Fin d → ℂ) := rep_triangleSectionEmb hp hp' u
  have hsm : ContDiffOn ℝ 1 (Punctured.rep η) openStrip := by
    rw [hrep]
    exact (u.2.1.2.1.mono openStrip_subset_triangleStrip).of_le (by exact_mod_cast le_top)
  refine Lp.ext ?_
  filter_upwards [hLval η, Punctured.jet_ae_eq_fderiv η hsm, triangleTargetEmb_ae_eq (p := p) hp'
    ⟨triangleFieldOperator A B u, triangleFieldOperator_mem_targets h u⟩, ae_mem_openStrip]
    with x h₁ h₂ h₃ hx
  rw [h₁, h₂, h₃]
  have hx' := openStrip_subset_triangleStrip hx
  show _ = scaleRatio x • triangleFieldOperator A B u x
  rw [triangleFieldOperator_apply A B _ hx', fderivWithin_of_mem_nhds (strip_mem_nhds hx),
    smul_smul,
    scaleRatio, div_mul_cancel₀ _ (triangleWeight_pos hx'.2).ne', hrep]
  simp only [map_smul, smul_add]

/-- **Weighted solutions.**  A solution of the weighted equation with the weight taken off is a
good unknown that solves the equation. -/
theorem exists_section_of_weighted (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsTriangleField A B)
    (g : triangleTargetSubmodule d) {δ : ℝ} (hδ : 0 < δ)
    {η : Punctured.PuncturedSections d isSpaced_zero p}
    (hη : ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ),
      ((η : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) x).2.1 +
          A x ((η : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) x).2.2 +
          Punctured.scale ({0} : Finset ℝ) x •
            B x ((η : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) x).1 +
          δ • slopeTerm A x ((η : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) x).1 =
        (Real.exp (δ * endWeight x) * scaleRatio x) • (g : ℝ × ℝ → Fin d → ℂ) x) :
    ∃ u : triangleSectionSubmodule d,
      (∀ x, (u : ℝ × ℝ → Fin d → ℂ) x = Real.exp (-δ * endWeight x) • Punctured.rep η x) ∧
      triangleFieldOperator A B u = g := by
  obtain ⟨hg0, hgs, hge, hgc⟩ := mem_triangleTargets_iff.1 g.2
  set gv := (g : ℝ × ℝ → Fin d → ℂ)
  set v := Punctured.rep η with hv
  set g₀ : ℝ × ℝ → Fin d → ℂ := fun x => (triangleWeight x)⁻¹ • gv x with hg₀
  have hg₀s : ContDiffOn ℝ ∞ g₀ triangleStrip :=
    (show ContDiffOn ℝ ∞ (fun x => (triangleWeight x)⁻¹) triangleStrip from fun x hx =>
      ((contDiffAt_triangleWeight hx.2).inv
        (triangleWeight_pos hx.2).ne').contDiffWithinAt).smul hgs
  obtain ⟨Cv, hCv0, hCv⟩ := Punctured.exists_norm_rep_le (d := d)
    (hC := isSpaced_zero) hp hp'
  -- the term of the weight without the scale
  set S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun x =>
    -(fderiv ℝ endWeight x (1, 0) • ContinuousLinearMap.id ℝ (Fin d → ℂ) +
      fderiv ℝ endWeight x (0, 1) • A x)
  have hslope : ∀ x w, slopeTerm A x w = Punctured.scale ({0} : Finset ℝ) x • S x w := fun x w => by
    simp [slopeTerm, S, smul_neg]
  have hWd : ∀ w : ℝ × ℝ, ContDiffOn ℝ ∞ (fun x => fderiv ℝ endWeight x w) openStrip := fun w =>
    ((ContDiffOn.fderiv_of_isOpen (fun x hx => (contDiffAt_endWeight
      (openStrip_subset_triangleStrip hx)).contDiffWithinAt) isOpen_openStrip le_rfl).clm_apply
        contDiffOn_const)
  have hSs : ContDiffOn ℝ ∞ S openStrip :=
    (((hWd (1, 0)).smul contDiffOn_const).add
      ((hWd (0, 1)).smul (h.contDiffOn_lead.mono openStrip_subset_triangleStrip))).neg
  have hWs : ContDiffOn ℝ ∞ endWeight openStrip := fun x hx =>
    (contDiffAt_endWeight (openStrip_subset_triangleStrip hx)).contDiffWithinAt
  -- smoothness inside
  have hfst : MapsTo (fun q : (ℝ × ℝ) × (Fin d → ℂ) => q.1)
      (openStrip ×ˢ Metric.ball (0 : Fin d → ℂ) (Cv * ‖η‖ + 1)) openStrip := fun q hq => hq.1
  obtain ⟨hvsm, hveq⟩ := Punctured.contDiffOn_rep_of_ae_zero (P := ℝ) (c := (0 : ℝ))
    (ρ := Cv * ‖η‖ + 1) (a := fun x _ => A x)
    (b := fun x z => B x z.2 + δ • S x z.2 - Real.exp (δ * endWeight x) • g₀ x) hp hp'
    ((h.contDiffOn_lead.mono openStrip_subset_triangleStrip).comp contDiffOn_fst hfst)
    ((((h.contDiffOn_zero.mono openStrip_subset_triangleStrip).comp contDiffOn_fst hfst).clm_apply
      contDiffOn_snd).add (((hSs.comp contDiffOn_fst hfst).clm_apply contDiffOn_snd).const_smul δ)
      |>.sub ((Real.contDiff_exp.comp_contDiffOn
        (contDiffOn_const.mul (hWs.comp contDiffOn_fst hfst))).smul
          ((hg₀s.mono openStrip_subset_triangleStrip).comp contDiffOn_fst hfst)))
    (fun q hq w => h.sq _ (openStrip_subset_triangleStrip hq.1) w)
    (ξ := η) ⟨Cv * ‖η‖, lt_add_one _, hCv η⟩ (by
      filter_upwards [hη, ae_mem_openStrip] with x hx hxo
      simp only [TR.jetExpr, Punctured.scaledZero, smul_sub, smul_add]
      rw [smul_comm (Punctured.scale ({0} : Finset ℝ) x) δ, ← hslope, ← add_sub_assoc,
        ← add_assoc, hx, sub_eq_zero, smul_smul, hg₀, smul_smul, scaleRatio]
      congr 1
      ring)
  -- the unweighted solution
  set e : ℝ × ℝ → ℝ := fun x => Real.exp (-δ * endWeight x) with he
  set u : ℝ × ℝ → Fin d → ℂ := fun x => e x • v x with hu
  have hes : ∀ x ∈ triangleStrip, ContDiffAt ℝ ∞ e x := fun x hx =>
    ((contDiffAt_const.mul (contDiffAt_endWeight hx))).exp
  have husm : ContDiffOn ℝ ∞ u openStrip :=
    (show ContDiffOn ℝ ∞ e openStrip from fun x hx =>
      (hes x (openStrip_subset_triangleStrip hx)).contDiffWithinAt).smul hvsm
  have hueq : ∀ z ∈ openStrip,
      fderiv ℝ u z (1, 0) + A z (fderiv ℝ u z (0, 1)) + B z (u z) = g₀ z := by
    intro z hz
    have hdv : HasFDerivAt v (fderiv ℝ v z) z :=
      ((hvsm.differentiableOn (by simp)).differentiableAt
        (isOpen_openStrip.mem_nhds hz)).hasFDerivAt
    have hde : HasFDerivAt e (e z • ((-δ) • fderiv ℝ endWeight z)) z :=
      ((((contDiffAt_endWeight (openStrip_subset_triangleStrip hz)).differentiableAt
        (by simp)).hasFDerivAt).const_mul (-δ)).exp
    rw [show fderiv ℝ u z = _ from (hde.smul hdv).fderiv]
    have h0 := congrArg (fun w => e z • w) (hveq z hz)
    have hee : e z * Real.exp (δ * endWeight z) = 1 := by
      rw [he, ← Real.exp_add]
      simp
    simp only [S, smul_add, smul_sub, smul_smul, hee, one_smul, smul_zero, neg_apply, add_apply,
      smul_apply, ContinuousLinearMap.id_apply] at h0
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
      smul_eq_mul, hu]
    rw [← sub_eq_zero]
    refine Eq.trans ?_ h0
    module
  have hrest : ∀ x ∈ triangleStrip, x.1 = 0 ∨ x.1 = 1 → TorusChart.coordIm d (u x) = 0 :=
    fun x _ hx => by
      rw [hu, map_smul, TorusChart.coordIm_eq_zero_iff.2 (Punctured.rep_mem_edge η hx), smul_zero]
  have hucont : ContinuousOn u triangleStrip :=
    (show ContinuousOn e triangleStrip from fun x hx => (hes x hx).continuousAt.continuousWithinAt
      ).smul ((Punctured.continuousOn_rep η).mono (by rw [puncturedStrip_zero]; exact Subset.rfl))
  obtain ⟨k, hk⟩ := h.injective
  have hus : ContDiffOn ℝ ∞ u triangleStrip := contDiffOn_triangleStrip_of_equation
    h.contDiffOn_lead h.contDiffOn_zero hg₀s h.sq hk hucont husm hueq hrest
  -- decay
  set C := Cv * ‖η‖ * Real.exp δ
  have hdec : ∀ x, ∀ t : ℝ, |t| ≤ endWeight x + 1 → ‖u x‖ ≤ C * Real.exp (-δ * |t|) := by
    intro x t ht
    rw [hu, norm_smul, Real.norm_eq_abs, he, Real.abs_exp, mul_comm (Real.exp _)]
    show _ ≤ Cv * ‖η‖ * Real.exp δ * _
    rw [mul_assoc (Cv * ‖η‖), ← Real.exp_add]
    exact mul_le_mul (hCv η x) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_nonneg _)
      (by positivity)
  have hC0 : 0 ≤ C := by positivity
  have hle1 : ∀ t : ℝ, C * Real.exp (-δ * |t|) ≤ C := fun t =>
    mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t]))
  have hstripEnd : ∀ σ : ℤˣ, EndLimit u (fun _ => 0) σ := by
    intro σ
    have hgi := (endLimit_triangleWeight σ).2.smul (hge σ)
    obtain ⟨T₁, hA, hB⟩ := h.stripBounds σ
    obtain ⟨T₂, -, -, hT, -, -, -, hgb, -⟩ := hgi.exists_bounds_ge T₁
    refine ⟨contDiffOn_const, max T₂ 5, δ, C, hδ, hasBoundedDerivs_of_equation
      (h.contDiffOn_lead.mono (endRegion_subset_triangleStrip σ))
      (h.contDiffOn_zero.mono (endRegion_subset_triangleStrip σ))
      (hg₀s.mono (endRegion_subset_triangleStrip σ))
      (Transverse.hasBoundedDerivs_mono hT hA) (Transverse.hasBoundedDerivs_mono hT hB) hgb
      (fun x hx => h.sq x (endRegion_subset_triangleStrip σ hx))
      (fun x hx => hk x (endRegion_subset_triangleStrip σ hx))
      (hus.mono (endRegion_subset_triangleStrip σ))
      (M := C) (fun x _ => (hdec x x.2 (by linarith [(le_endWeight x).1])).trans (hle1 _))
      (fun z hz => hueq z hz.1) (fun x hx => hrest x (endRegion_subset_triangleStrip σ hx)),
      fun x hx => ?_⟩
    rw [sub_zero]
    have h2 : |(endMap σ x).2| = x.2 := by
      have : 0 ≤ x.2 := le_trans (by norm_num) ((le_max_right T₂ 5).trans hx.2)
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [endMap_apply, abs_of_nonneg this]
    calc ‖u (endMap σ x)‖ ≤ C * Real.exp (-δ * |(endMap σ x).2|) :=
          hdec _ _ (by linarith [(le_endWeight (endMap σ x)).1])
      _ = C * Real.exp (-δ * x.2) := by rw [h2]
  have hcornerEnd : EndLimit (u ∘ cornerPoint) (fun _ => 0) (-1) := by
    obtain ⟨T₁, hA, hB⟩ := h.cornerBounds
    obtain ⟨-, l', -, hm⟩ := exists_endLimit_cornerFactor
    set G : ℝ × ℝ → Fin d → ℂ := fun q =>
      Punctured.cornerFactor (A (cornerPoint q)) (cornerDerivative q) (g₀ (cornerPoint q)) with hG
    have hGlim : EndLimit G (fun _ => 0) (-1) := by
      have hre := hm.comp_contDiff (Φ := fun z : ℂ => z.re) reCLM.contDiff
      have him := hm.comp_contDiff (Φ := fun z : ℂ => -z.im) imCLM.contDiff.neg
      refine (((hre.smul hgc).add (him.smul (hgc.clm_apply hA))).congr_limit
        fun _ _ => (add_zero 0).symm).congr (T₀ := 1) fun q _ _ => ?_
      simp only [hG, hg₀, Function.comp_apply, Punctured.cornerFactor_apply, map_smul,
        div_ofReal_re, div_ofReal_im, neg_smul, ← sub_eq_add_neg]
      rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, smul_sub, smul_comm _ _ (gv _),
        smul_comm _ _ (A _ _)]
    obtain ⟨T₂, -, -, hT, hT0, -, -, hGb, -⟩ := hGlim.exists_bounds_ge (max T₁ 1)
    have hD : ∀ {q : ℝ × ℝ}, q ∈ Orientation.endRegion (-1) 0 → q.2 < 0 := fun hq => by
      simpa using hq.2
    have hcp := contDiffOn_cornerPoint.mono (fun q (hq : q ∈ Orientation.endRegion (-1) 0) => hD hq)
    have hA' : ContDiffOn ℝ ∞ (A ∘ cornerPoint) (Orientation.endRegion (-1) 0) :=
      h.contDiffOn_lead.comp hcp mapsTo_cornerPoint
    have hk' : ContDiffOn ℝ ∞ cornerDerivative (Orientation.endRegion (-1) 0) := by
      refine fun q hq => ContDiffAt.contDiffWithinAt ?_
      have hw := contDiff_halfPlanePoint.contDiffAt (x := q)
      unfold cornerDerivative
      simp only [div_eq_mul_inv]
      refine (contDiffAt_const.mul hw).mul (((hw.pow 2).sub contDiffAt_const).inv ?_)
      rw [show halfPlanePoint q ^ 2 - 1 = (halfPlanePoint q - 1) * (halfPlanePoint q + 1) by ring]
      exact mul_ne_zero (ContactIndependence.sub_one_ne_zero (hD hq))
        (ContactIndependence.add_one_ne_zero (hD hq))
    have hfac : ∀ {K : ℝ × ℝ → (Fin d → ℂ)}, ContDiffOn ℝ ∞ K (Orientation.endRegion (-1) 0) →
        ContDiffOn ℝ ∞ (fun q => Punctured.cornerFactor (A (cornerPoint q)) (cornerDerivative q)
          (K q)) (Orientation.endRegion (-1) 0) := fun hK => by
      simp only [Punctured.cornerFactor_apply]
      exact ((reCLM.contDiff.comp_contDiffOn hk').smul hK).sub
        ((imCLM.contDiff.comp_contDiffOn hk').smul (hA'.clm_apply hK))
    have hB' : ContDiffOn ℝ ∞ (cornerField A B) (Orientation.endRegion (-1) 0) := by
      refine contDiffOn_clm_apply.2 fun w => ?_
      simp only [cornerField, scaleBy_conj, ContinuousLinearMap.comp_apply]
      exact hfac ((h.contDiffOn_zero.comp hcp mapsTo_cornerPoint).clm_apply contDiffOn_const)
    refine ⟨contDiffOn_const, max T₂ 5, δ, C, hδ, hasBoundedDerivs_of_equation hA' hB'
      (hfac (hg₀s.comp hcp mapsTo_cornerPoint))
      (Transverse.hasBoundedDerivs_mono ((le_max_left _ _).trans hT) hA)
      (Transverse.hasBoundedDerivs_mono ((le_max_left _ _).trans hT) hB) hGb
      (fun q hq => h.sq _ (mapsTo_cornerPoint hq))
      (fun q hq he' => hk _ (mapsTo_cornerPoint hq) (Or.inl ?_))
      (hus.comp hcp mapsTo_cornerPoint) (M := C)
      (fun q _ => (hdec _ 0 (by
          simp; linarith [(abs_nonneg _).trans (le_endWeight (cornerPoint q)).1])
        ).trans (hle1 _))
      (fun z hz => ?_)
      (fun q hq he' => hrest _ (mapsTo_cornerPoint hq) (Or.inl ?_)), fun x hx => ?_⟩
    · rcases he' with h0 | h0
      · rw [show q = (0, q.2) from Prod.ext h0 rfl]
        exact (cornerPoint_edge (hD hq)).1.1
      · rw [show q = (1, q.2) from Prod.ext h0 rfl]
        exact (cornerPoint_edge (hD hq)).2.1
    · have hz0 : z ∈ openStrip := hz.1
      have hx0 := cornerPoint_mem_openStrip hz0 (hD hz.2)
      have key := cornerEquation (A := A) (B := B) (f := u) hz.2.1 (hD hz.2)
        (differentiableWithinAt_strip hus (mapsTo_cornerPoint hz.2))
        (h.sq _ (mapsTo_cornerPoint hz.2))
      rw [fderivWithin_of_mem_nhds (strip_mem_nhds hx0),
        fderivWithin_of_mem_nhds (strip_mem_nhds hz0),
        hueq _ hx0] at key
      exact key.symm
    · rcases he' with h0 | h0
      · rw [show q = (0, q.2) from Prod.ext h0 rfl]
        exact (cornerPoint_edge (hD hq)).1.1
      · rw [show q = (1, q.2) from Prod.ext h0 rfl]
        exact (cornerPoint_edge (hD hq)).2.1
    · rw [sub_zero]
      have hx2 : 5 ≤ x.2 := (le_max_right T₂ 5).trans hx.2
      have hτ : (endMap (-1) x).2 = -x.2 := by simp [endMap_apply]
      have hh := (abs_cornerHeight_cornerPoint (q := endMap (-1) x) (by linarith)).1
      have h2 : |(endMap (-1) x).2| = x.2 := by rw [hτ, abs_neg, abs_of_nonneg (by linarith)]
      calc ‖(u ∘ cornerPoint) (endMap (-1) x)‖ ≤ C * Real.exp (-δ * |(endMap (-1) x).2|) :=
            hdec _ _ (by rw [h2]; linarith [(le_endWeight (cornerPoint (endMap (-1) x))).2])
        _ = C * Real.exp (-δ * x.2) := by rw [h2]
  have humem : u ∈ triangleSections d :=
    ⟨mem_triangleTargets_iff.2 ⟨fun x hx => by
      rw [hu]
      simp [hv, Punctured.rep_of_notMem η (by rwa [puncturedStrip_zero] : x ∉ _)],
      hus, hstripEnd, hcornerEnd⟩,
      fun t => ⟨TorusChart.coordIm_eq_zero_iff.1 (by
          rw [hu, map_smul, TorusChart.coordIm_eq_zero_iff.2
            (Punctured.rep_mem_edge η (x := ((0 : ℝ), t)) (Or.inl rfl)), smul_zero]),
        TorusChart.coordIm_eq_zero_iff.1 (by
          rw [hu, map_smul, TorusChart.coordIm_eq_zero_iff.2
            (Punctured.rep_mem_edge η (x := ((1 : ℝ), t)) (Or.inr rfl)), smul_zero])⟩⟩
  refine ⟨⟨u, humem⟩, fun x => rfl, funext fun x => ?_⟩
  by_cases hx : x ∈ triangleStrip
  · refine eqOn_triangleStrip
      (triangleFieldOperator_mem_targets h ⟨u, humem⟩).2.1.continuousOn hgs.continuousOn ?_ hx
    filter_upwards [ae_mem_openStrip] with y hy
    have hy' := openStrip_subset_triangleStrip hy
    rw [triangleFieldOperator_apply A B _ hy', fderivWithin_of_mem_nhds (strip_mem_nhds hy)]
    show triangleWeight y • (fderiv ℝ u y (1, 0) + A y (fderiv ℝ u y (0, 1)) + B y (u y)) = gv y
    rw [hueq y hy, hg₀, smul_inv_smul₀ (triangleWeight_pos hy'.2).ne']
  · rw [triangleFieldOperator_of_notMem A B _ hx, hg0 x hx]

set_option maxHeartbeats 800000 in
-- the classes of sections of class `W^{1,p}` are slow to unfold
/-- **Realisation.**  A Fredholm operator given by the formula on scaled jets realises the
operator of its coefficient fields. -/
theorem realises_triangleFieldOperator (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsTriangleField A B)
    {L : Punctured.PuncturedSections d isSpaced_zero p →L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))}
    (hL : L.IsFredholm)
    (hLval : ∀ η : Punctured.PuncturedSections d isSpaced_zero p,
      ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), L η x =
        ((η : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) x).2.1 +
          A x ((η : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) x).2.2 +
          Punctured.scale ({0} : Finset ℝ) x •
            B x ((η : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) x).1) :
    (triangleRealisation hp hp').Realises (triangleFieldOperator A B) L where
  isLinearMap := isLinearMap_triangleFieldOperator A B
  mapsTo := triangleFieldOperator_mem_targets h
  comm u := apply_triangleSectionEmb hp hp' h hLval u
  regular w f hw := by
    have : CompleteSpace (Punctured.PuncturedSections d isSpaced_zero p) :=
      Punctured.completeSpace_puncturedSections hp hp'
    set μ := puncturedMeasure ({0} : Finset ℝ)
    set Q : Set (Punctured.PuncturedSections d isSpaced_zero p →L[ℝ] ℝ) :=
      {q | ∃ x ∈ triangleStrip, ∃ ℓ : (Fin d → ℂ) →L[ℝ] ℝ,
        q = ℓ.comp (triangleEval hp hp' x)} with hQ
    obtain ⟨m, n, ψ, ℓ, M, hℓ, hbij⟩ := exists_bordered_forms (triangleTargetEmb hp')
      (triangleTargetEmb_injective hp') (denseRange_triangleTargetEmb hp hp') hL Q
      fun v hv => eq_of_rep_eq hp hp' (by
        rw [map_zero]
        exact eq_zero_of_triangleForms
          (fun x hx => Punctured.rep_of_notMem v (by rwa [puncturedStrip_zero]))
          fun x hx ℓ' => hv _ ⟨x, hx, ℓ', rfl⟩)
    choose x hx ℓ₀ hℓ₀ using hℓ
    obtain ⟨CA, -, hCA⟩ := exists_bound_of_ends h.contDiffOn_lead.continuousOn
      (fun σ => (h.stripBounds σ).imp fun _ hT => hT.1) (h.cornerBounds.imp fun _ hT => hT.1)
    have hS := isPuncturedTerm_slopeTerm h.contDiffOn_lead.continuousOn hCA
    set Kc : Punctured.PuncturedSections d isSpaced_zero p →L[ℝ] Lp (Fin d → ℂ) p μ :=
      (Punctured.zeroPart hS ∘L valueLp μ) ∘L Submodule.subtypeL _
    set c : ℝ → Fin n → ℝ := fun δ i => Real.exp (-δ * endWeight (x i))
    have hlim : Tendsto (fun δ : ℝ => (L + δ • Kc,
        (fun j => weightedTriangleTarget p δ (ψ j : ℝ × ℝ → Fin d → ℂ)),
          fun i => c δ i • ℓ i))
        (𝓝[>] 0) (𝓝 (L, (fun j => triangleTargetEmb hp' (ψ j)), ℓ)) := by
      have h1 : Continuous fun δ : ℝ => L + δ • Kc :=
        continuous_const.add (continuous_id.smul continuous_const)
      refine ((h1.tendsto' 0 L (by simp)).mono_left nhdsWithin_le_nhds).prodMk_nhds
        ((tendsto_pi_nhds.2 fun j => (eventually_weightedTriangleTarget hp' (ψ j)).2).prodMk_nhds
          (tendsto_pi_nhds.2 fun i => Tendsto.mono_left ?_ nhdsWithin_le_nhds))
      have h2 : Continuous fun δ : ℝ => c δ i • ℓ i :=
        (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).smul continuous_const
      exact h2.tendsto' 0 (ℓ i) (by simp [c])
    obtain ⟨δ, hδbij, hδe, hδf, hδ⟩ := ((hlim.eventually (eventually_bijective_bordered hbij)).and
      ((eventually_all.2 fun j => (eventually_weightedTriangleTarget (p := p) hp' (ψ j)).1).and
        ((eventually_weightedTriangleTarget (p := p) hp' f).1.and self_mem_nhdsWithin))).exists
    obtain ⟨⟨η, q⟩, hηq⟩ := hδbij.2
      (weightedTriangleTarget p δ (f : ℝ × ℝ → Fin d → ℂ), fun i => ℓ i w)
    rw [bordered_apply] at hηq
    obtain ⟨hη, hQv⟩ := Prod.mk.inj hηq
    set g : triangleTargetSubmodule d := f - ∑ j, q j • ψ j
    have heqη : ∀ᵐ z ∂μ, ((η : Lp (TR.Jet d) p μ) z).2.1 + A z ((η : Lp (TR.Jet d) p μ) z).2.2 +
        Punctured.scale ({0} : Finset ℝ) z • B z ((η : Lp (TR.Jet d) p μ) z).1 +
          δ • slopeTerm A z ((η : Lp (TR.Jet d) p μ) z).1 =
        (Real.exp (δ * endWeight z) * scaleRatio z) • (g : ℝ × ℝ → Fin d → ℂ) z := by
      have hη' : (L + δ • Kc) η = weightedTriangleTarget p δ (f : ℝ × ℝ → Fin d → ℂ) -
          ∑ j, q j • weightedTriangleTarget p δ (ψ j : ℝ × ℝ → Fin d → ℂ) :=
        eq_sub_of_add_eq hη
      have hL' : ⇑((L + δ • Kc) η) =ᵐ[μ] fun z => L η z + δ • Kc η z := by
        show ⇑(L η + δ • Kc η) =ᵐ[μ] _
        filter_upwards [Lp.coeFn_add (L η) (δ • Kc η), Lp.coeFn_smul δ (Kc η)] with z h₁ h₂
        rw [h₁, Pi.add_apply, h₂, Pi.smul_apply]
      rw [hη'] at hL'
      filter_upwards [hL', hLval η,
        Punctured.coeFn_zeroPart hS (valueLp μ (η : Lp (TR.Jet d) p μ)),
        (jetValue d).coeFn_compLpL (η : Lp (TR.Jet d) p μ),
        Lp.coeFn_sub (weightedTriangleTarget p δ (f : ℝ × ℝ → Fin d → ℂ))
          (∑ j, q j • weightedTriangleTarget p δ (ψ j : ℝ × ℝ → Fin d → ℂ)),
        Lp.coeFn_finsetSum Finset.univ
          (fun j => q j • weightedTriangleTarget p δ (ψ j : ℝ × ℝ → Fin d → ℂ)),
        eventually_all.2 fun j => Lp.coeFn_smul (q j)
          (weightedTriangleTarget p δ (ψ j : ℝ × ℝ → Fin d → ℂ)),
        eventually_all.2 hδe, hδf] with z hz h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
      have hK : Kc η z = slopeTerm A z ((η : Lp (TR.Jet d) p μ) z).1 :=
        h₂.trans (congrArg _ h₃)
      rw [← hK, ← h₁, ← hz, h₄, Pi.sub_apply, h₅, h₈]
      simp only [Finset.sum_apply, h₆, Pi.smul_apply, h₇, g, Submodule.coe_sub,
        Submodule.coe_sum, Submodule.coe_smul, Pi.sub_apply, smul_sub, Finset.smul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => smul_comm _ _ _)
    obtain ⟨u, hue, hDu⟩ := exists_section_of_weighted hp hp' h g hδ heqη
    have hLu : L (triangleSectionEmb hp hp' u) = triangleTargetEmb hp' g :=
      (apply_triangleSectionEmb hp hp' h hLval u).trans (congrArg _ (Subtype.ext hDu))
    have heq : bordered L (fun j => triangleTargetEmb hp' (ψ j)) ℓ M
          (triangleSectionEmb hp hp' u, q) =
        bordered L (fun j => triangleTargetEmb hp' (ψ j)) ℓ M (w, 0) := by
      rw [bordered_apply, bordered_apply, hLu, hw]
      refine Prod.ext ?_ (funext fun i => ?_)
      · simp [g, map_sub, map_sum, triangleRealisation]
      · have := congrFun hQv i
        simp only [Pi.add_apply, smul_apply, smul_eq_mul] at this
        simp only [Pi.add_apply, Matrix.mulVec_zero, Pi.zero_apply, add_zero, ← this]
        simp [c, hℓ₀ i, rep_triangleSectionEmb, hue]
    exact ⟨u, congrArg Prod.fst (hbij.1 heq)⟩

end FarFloer.Signs

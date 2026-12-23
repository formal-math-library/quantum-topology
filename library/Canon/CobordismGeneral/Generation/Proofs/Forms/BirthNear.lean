import Canon.CobordismGeneral.Generation.Proofs.Forms.BirthData
import Canon.CobordismGeneral.Sites.Proofs.Patches.Coordinates

/-!
# The data on the axis near a birth

On a patch in which the last time has a fold along an axis let the data at a critical point at
which the restriction to the axis has no curvature lie in an open condition. Then near the point
the data on the axis lie in it, also with the second derivative along the axis shrunk towards
zero, as the form of a birth asks.

## Main results

* `CobordismGeneral.Generation.eventually_axisData`: the data near the point.
* `CobordismGeneral.Generation.exists_axisData_nhds`: a smaller patch with these data.
-/

open CategoryTheory Set Filter Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (value)
open CobordismGeneral.Sites (IsPatchOf coordinateFrame coordinateTag coordinateValue)
open scoped ContDiff Topology Matrix

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {n m N : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory} {p : Fin (n + 1)}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k a}
  {W : Set (Point (n + 1) a.len)}
  {dom : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len)}
  {φ : Coord (n + 1) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord (n + 1)}
  {F : Coord (n + 1) × Canon.TopologicalSimplex a.len → ℝ}

/-- The third derivative of the restriction to the axis is that of the function. -/
theorem iteratedDeriv_three_axisRestriction {f : Coord (n + 1) → ℝ} (hf : ContDiff ℝ 3 f) (X : ℝ) :
    iteratedDeriv 3 (axisRestriction f p) X =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (Pi.single p X) (Pi.single p 1) (Pi.single p 1)
        (Pi.single p 1) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, show (2 : ℕ) = 1 + 1 from rfl,
    iteratedDeriv_succ, iteratedDeriv_one,
    funext (deriv_deriv_axisRestriction (p := p) (hf.of_le (by norm_num)))]
  have h₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 2) le_rfl).fderiv_right (m := 1) le_rfl
  have h₁ := ((h₂.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt X
    (hasDerivAt_single p X)
  have h := (h₁.clm_apply (hasDerivAt_const X (Pi.single p 1 : Coord (n + 1)))).clm_apply
    (hasDerivAt_const X (Pi.single p 1 : Coord (n + 1)))
  rw [show deriv (fun X ↦ fderiv ℝ (fderiv ℝ f) (Pi.single p X) (Pi.single p 1) (Pi.single p 1))
    X = _ from h.deriv]
  simp

/-- The second derivative of the restriction to the axis varies continuously with the point. -/
theorem continuous_deriv_deriv_axisRestriction (hF : IsSmoothAlongFibres F univ) :
    Continuous fun q : Coord (n + 1) × Canon.TopologicalSimplex a.len ↦
      deriv (deriv (axisRestriction (fun y ↦ F (y, q.2)) p)) (q.1 p) := by
  have hf : ∀ s, ContDiff ℝ 2 fun y ↦ F (y, s) := fun s ↦
    (contDiff_iff_contDiffAt.2 fun y ↦ hF.1 (y, s) trivial).of_le (WithTop.coe_le_coe.2 le_top)
  simp only [deriv_deriv_axisRestriction (hf _)]
  exact (((continuousOn_univ.1
    ((hF.fibreDeriv isOpen_univ).fibreDeriv isOpen_univ).continuousOn).comp
      (((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).comp
        ((continuous_apply p).comp continuous_fst)).prodMk continuous_snd)).clm_apply
    continuous_const).clm_apply continuous_const

/-- The jet on the axis varies continuously with the point, the differential of the times, the
frame, the label and the second derivative along the axis. -/
theorem continuousOn_axisJet_comp {Lab Z : Type} [TopologicalSpace Lab] [TopologicalSpace Z]
    (hF : IsSmoothAlongFibres F univ) {S : Set Z}
    {q : Z → Coord (n + 1) × Canon.TopologicalSimplex a.len}
    {A : Z → Coord (n + 1) →L[ℝ] Coord (n + 1)} {M : Z → Fin (n + 1) → Coord (n + 1)}
    {L : Z → Lab} {c : Z → ℝ} (hq : ContinuousOn q S) (hA : ContinuousOn A S)
    (hM₀ : ContinuousOn M S) (hL : ContinuousOn L S) (hc : ContinuousOn c S) :
    ContinuousOn (fun z ↦ axisJet (fun y ↦ F (y, (q z).2)) p ((q z).1 p) (A z) (M z) (L z) (c z))
      S := by
  have hM : ContinuousOn (fun z ↦ frameMap (M z)) S :=
    (continuous_finsetSum _ fun i _ ↦
      ((ContinuousLinearMap.smulRightL ℝ (Coord (n + 1)) (Coord (n + 1))
        (ContinuousLinearMap.proj i : Coord (n + 1) →L[ℝ] ℝ)).continuous.comp
          (continuous_apply i))).comp_continuousOn hM₀
  -- the derivatives of the function on the axis
  have h₂ := (hF.fibreDeriv isOpen_univ).fibreDeriv isOpen_univ
  have h₃ := h₂.fibreDeriv isOpen_univ
  have hax : Continuous fun z : Coord (n + 1) × Canon.TopologicalSimplex a.len ↦
      ((Pi.single p (z.1 p) : Coord (n + 1)), z.2) :=
    ((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).comp
      ((continuous_apply p).comp continuous_fst)).prodMk continuous_snd
  have hD₂ := ((continuousOn_univ.1 h₂.continuousOn).comp hax).comp_continuousOn hq
  have hD₃ := ((continuousOn_univ.1 h₃.continuousOn).comp hax).comp_continuousOn hq
  have hf : ∀ s, ContDiff ℝ 3 fun y ↦ F (y, s) := fun s ↦
    (contDiff_iff_contDiffAt.2 fun y ↦ hF.1 (y, s) trivial).of_le (WithTop.coe_le_coe.2 le_top)
  have hg₂ : ContinuousOn (fun z ↦
      deriv (deriv (axisRestriction (fun y ↦ F (y, (q z).2)) p)) ((q z).1 p)) S :=
    (continuous_deriv_deriv_axisRestriction hF).comp_continuousOn hq
  have hg₃ : ContinuousOn (fun z ↦
      iteratedDeriv 3 (axisRestriction (fun y ↦ F (y, (q z).2)) p) ((q z).1 p)) S := by
    simp only [iteratedDeriv_three_axisRestriction (hf _)]
    exact ((hD₃.clm_apply continuousOn_const).clm_apply continuousOn_const).clm_apply
      continuousOn_const
  have hπ : ContinuousOn (fun z ↦ (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (n + 1) ↦ ℝ) p).comp (frameMap (M z))) S :=
    continuousOn_const.clm_comp hM
  have hsq : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Z → E},
      ContinuousOn g S → ContinuousOn (fun z ↦ ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (n + 1) ↦ ℝ) p).comp (frameMap (M z))).smulRight (g z)) S :=
    fun hg ↦ ((ContinuousLinearMap.smulRightL ℝ (Coord (n + 1)) _).continuous.comp_continuousOn
      hπ).clm_apply hg
  refine ContinuousOn.prodMk (ContinuousOn.add ?_ ((hc.sub hg₂).smul
    (hsq hπ))) ((hg₃.smul (hsq (hsq hπ))).prodMk ((hA.clm_comp hM).prodMk hL))
  exact ((((ContinuousLinearMap.compL ℝ (Coord (n + 1)) (Coord (n + 1) →L[ℝ] ℝ)
    (Coord (n + 1) →L[ℝ] ℝ)).continuous.comp_continuousOn
      (((ContinuousLinearMap.compL ℝ (Coord (n + 1)) (Coord (n + 1)) ℝ).flip.continuous
        |>.comp_continuousOn hM))).clm_apply (hD₂.clm_comp hM)).congr
    fun z _ ↦ ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ by
      simp [fibreDeriv])

/-- The jet on the axis with a given second derivative varies continuously along a patch. -/
theorem continuousOn_axisJet (hφ : IsPatchOf σ.family.total W dom φ)
    (hF : IsSmoothAlongFibres F univ) :
    ContinuousOn (fun z : (Coord (n + 1) × Canon.TopologicalSimplex a.len) × ℝ ↦
      axisJet (fun y ↦ F (y, z.1.2)) p (z.1.1 p)
        ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Coord (n + 1))).comp (fibreDeriv φ z.1))
        (coordinateFrame σ φ z.1) (coordinateTag σ φ 0 z.1) z.2) (dom ×ˢ univ) :=
  have hfst : MapsTo (Prod.fst : (Coord (n + 1) × Canon.TopologicalSimplex a.len) × ℝ → _)
      (dom ×ˢ univ) dom := fun _ hz ↦ hz.1
  continuousOn_axisJet_comp hF continuous_fst.continuousOn
    (continuousOn_const.clm_comp
      ((hφ.smooth.fibreDeriv hφ.isOpen).continuousOn.comp continuous_fst.continuousOn hfst))
    (hφ.continuousOn_frame.comp continuous_fst.continuousOn hfst)
    ((hφ.continuousOn_coordinateTag 0).comp continuous_fst.continuousOn hfst)
    continuous_snd.continuousOn

/-- The frames read in a patch are the only vectors sent to the frames. -/
theorem eq_coordinateFrame (hφ : IsPatchOf σ.family.total W dom φ)
    {q : Coord (n + 1) × Canon.TopologicalSimplex a.len} (hq : q ∈ dom) {x : σ.family.total}
    (hx : inclPoint N (φ q, q.2) = x.1) {M : Fin (n + 1) → Coord (n + 1)}
    (hM : ∀ i, inclLinear (n + 1) N (fibreDeriv φ q (M i)) = (value σ x).1 i) :
    M = coordinateFrame σ φ q ∧ (value σ x).2 = coordinateTag σ φ 0 q := by
  obtain rfl : x = ⟨_, (hφ.mem_inter hq).2⟩ := Subtype.ext hx.symm
  refine ⟨funext fun i ↦ hφ.injective_fibreDeriv q hq ?_, ?_⟩
  · exact Function.LeftInverse.injective projLinear_inclLinear
      ((hM i).trans (hφ.fibreDeriv_frame hq i).symm)
  · exact (congrArg Prod.snd (hφ.coordinateValue_eq hq)).symm

/-- **The data on the axis near a birth.** Where the data at a critical point without curvature
along the axis lie in an open condition, so do those on the axis near it with the second derivative
along it shrunk. -/
theorem eventually_axisData (hφ : IsPatchOf σ.family.total W dom φ)
    (hF : IsSmoothAlongFibres F univ) (hfold : ∀ s, IsAxisFunction (fun x ↦ F (x, s)) p)
    (ht : ∀ q ∈ dom, (φ q).2 (Fin.last n) = F q) {Q : CriticalData (n + 1) → Prop}
    (hQ : IsOpenCondition Q) {q₀ : Coord (n + 1) × Canon.TopologicalSimplex a.len}
    (hq₀ : q₀ ∈ dom) {x₀ : σ.family.total} (hx₀ : inclPoint N (φ q₀, q₀.2) = x₀.1)
    {c₀ : Coord (n + 1) → Ambient (n + 1)}
    (hc₀ : IsFrameChart (fibre σ.family.total x₀.1.2) x₀.1.1 (value σ x₀).1 c₀)
    (hcrit₀ : fderiv ℝ (fun ξ ↦ (c₀ ξ).2 (Fin.last n)) 0 = 0)
    (hQ₀ : Q (criticalData c₀ (value σ x₀).2))
    (hflat : deriv (deriv (axisRestriction (fun y ↦ F (y, q₀.2)) p)) (q₀.1 p) = 0) :
    ∀ᶠ q in 𝓝 q₀, q ∈ dom → q.1 = Pi.single p (q.1 p) → ∀ x : σ.family.total,
      inclPoint N (φ q, q.2) = x.1 → ∀ M : Fin (n + 1) → Coord (n + 1),
        (∀ i, inclLinear (n + 1) N (fibreDeriv φ q (M i)) = (value σ x).1 i) →
          ∀ c ∈ uIcc 0 (deriv (deriv (axisRestriction (fun y ↦ F (y, q.2)) p)) (q.1 p)),
            Q (ofJet (axisJet (fun y ↦ F (y, q.2)) p (q.1 p)
              ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Coord (n + 1))).comp (fibreDeriv φ q)) M
              (value σ x).2 c)) := by
  have hf : ∀ s, ContDiff ℝ 3 fun y ↦ F (y, s) := fun s ↦
    (contDiff_iff_contDiffAt.2 fun y ↦ hF.1 (y, s) trivial).of_le (WithTop.coe_le_coe.2 le_top)
  set Z := fun z : (Coord (n + 1) × Canon.TopologicalSimplex a.len) × ℝ ↦
      axisJet (fun y ↦ F (y, z.1.2)) p (z.1.1 p)
        ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Coord (n + 1))).comp (fibreDeriv φ z.1))
        (coordinateFrame σ φ z.1) (coordinateTag σ φ 0 z.1) z.2
  have hsymm : ∀ z u w, (Z z).1 u w = (Z z).1 w u := fun z u w ↦ by
    rw [axisJet_hessian, axisJet_hessian,
      (((hf _).of_le (m := 2) (by norm_num)).contDiffAt.isSymmSndFDerivAt (by simp)).eq]
    ring
  obtain ⟨U, hU, hUQ⟩ := isOpen_induced_iff.1 hQ.isOpen
  have hmem : ∀ z, Q (ofJet (Z z)) ↔ Z z ∈ U := fun z ↦
    (Set.ext_iff.1 hUQ ⟨Z z, hsymm z⟩).symm
  have hZ₀ : Z (q₀, 0) ∈ U := by
    obtain rfl : x₀ = ⟨_, (hφ.mem_inter hq₀).2⟩ := Subtype.ext hx₀.symm
    have hM₀ := hφ.fibreDeriv_frame hq₀
    have hL₀ : coordinateTag σ φ 0 q₀ = (value σ ⟨_, (hφ.mem_inter hq₀).2⟩).2 :=
      congrArg Prod.snd (hφ.coordinateValue_eq hq₀)
    obtain ⟨-, -, h⟩ := IsPatchOf.axis_criticalData hφ hF hfold ht hq₀ hx₀ hM₀ hc₀ hcrit₀
    have h₀ := (h hQ.isKernelDetermined).1 hQ₀
    rw [hflat, ← hL₀] at h₀
    exact (hmem _).1 h₀
  have hnhds : ∀ᶠ z in 𝓝 (q₀, (0 : ℝ)), Z z ∈ U :=
    ((continuousOn_axisJet hφ hF).continuousAt
      ((hφ.isOpen.prod isOpen_univ).mem_nhds ⟨hq₀, trivial⟩)).eventually (hU.mem_nhds hZ₀)
  rw [nhds_prod_eq] at hnhds
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.eventually_prod_iff.1 hnhds
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hB
  have hg : ∀ᶠ q : Coord (n + 1) × Canon.TopologicalSimplex a.len in 𝓝 q₀,
      |deriv (deriv (axisRestriction (fun y ↦ F (y, q.2)) p)) (q.1 p)| < ε :=
    (continuous_deriv_deriv_axisRestriction hF).abs.continuousAt.eventually_lt continuousAt_const
      (by rwa [hflat, abs_zero])
  filter_upwards [hA, hg] with q hqA hqg hq _ x hx M hM c hc
  obtain ⟨rfl, hL'⟩ := eq_coordinateFrame hφ hq hx hM
  rw [hL']
  refine (hmem (q, c)).2 (hAB hqA (hball c ?_))
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt ?_ hqg
  simpa using abs_sub_left_of_mem_uIcc hc

/-- A critical point without curvature along the axis at which the data lie in an open condition
has a smaller patch of the same coordinates on whose axis the data lie in it. -/
theorem exists_axisData_nhds (hφ : IsPatchOf σ.family.total W dom φ)
    (hF : IsSmoothAlongFibres F univ) (hfold : ∀ s, IsAxisFunction (fun x ↦ F (x, s)) p)
    (ht : ∀ q ∈ dom, (φ q).2 (Fin.last n) = F q) {Q : CriticalData (n + 1) → Prop}
    (hQ : IsOpenCondition Q) {q₀ : Coord (n + 1) × Canon.TopologicalSimplex a.len}
    (hq₀ : q₀ ∈ dom) {x₀ : σ.family.total} (hx₀ : inclPoint N (φ q₀, q₀.2) = x₀.1)
    {c₀ : Coord (n + 1) → Ambient (n + 1)}
    (hc₀ : IsFrameChart (fibre σ.family.total x₀.1.2) x₀.1.1 (value σ x₀).1 c₀)
    (hcrit₀ : fderiv ℝ (fun ξ ↦ (c₀ ξ).2 (Fin.last n)) 0 = 0)
    (hQ₀ : Q (criticalData c₀ (value σ x₀).2))
    (hflat : deriv (deriv (axisRestriction (fun y ↦ F (y, q₀.2)) p)) (q₀.1 p) = 0) :
    ∃ (W' : Set (Point (n + 1) a.len))
      (D : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len)),
      IsOpen W' ∧ x₀.1 ∈ W' ∧ D ⊆ dom ∧ IsPatchOf σ.family.total W' D φ ∧
      ∀ q ∈ D, q.1 = Pi.single p (q.1 p) → ∀ x : σ.family.total,
        inclPoint N (φ q, q.2) = x.1 → ∀ M : Fin (n + 1) → Coord (n + 1),
          (∀ i, inclLinear (n + 1) N (fibreDeriv φ q (M i)) = (value σ x).1 i) →
            ∀ c ∈ uIcc 0 (deriv (deriv (axisRestriction (fun y ↦ F (y, q.2)) p)) (q.1 p)),
              Q (ofJet (axisJet (fun y ↦ F (y, q.2)) p (q.1 p)
                ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Coord (n + 1))).comp (fibreDeriv φ q)) M
                (value σ x).2 c)) := by
  obtain ⟨O, hOQ, hO, hqO⟩ := _root_.eventually_nhds_iff.1
    (eventually_axisData hφ hF hfold ht hQ hq₀ hx₀ hc₀ hcrit₀ hQ₀ hflat)
  obtain ⟨W', hW', hpatch⟩ :=
    hφ.exists_isPatchOf_subset (D := dom ∩ O) inter_subset_left (hφ.isOpen.inter hO)
  exact ⟨W', _, hW', hx₀ ▸ (hpatch.mem_inter ⟨hq₀, hqO⟩).1, inter_subset_left, hpatch,
    fun q hq ↦ hOQ q hq.2 hq.1⟩

end CobordismGeneral.Generation

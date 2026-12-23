/-
Smooth forms on a manifold with corners that compactifies the pairs of distinct points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Lift
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.TwoPointRegion
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp
import Canon.Lemmas.Manifold.DifferentialForm.DenseExtension

/-!
# Smooth forms on compactified pairs of points

Let `β : C → M × M` be a smooth map from a manifold with corners that is a diffeomorphism over the
pairs of distinct points, and let the coordinates of nearby pairs map to `C` and have smooth local
sections, over `M × M`.  Then a form on the pairs of points is smooth on the blown-up two-point
space, in the sense of `BVBFV.IsSmoothOnTwoPoints`, if and only if its pull-back to the points of
`C` over pairs of distinct points extends to a smooth form on `C`.

## Main definitions

* `BVBFV.IsPairBlowDown J β`: the hypotheses on `β`.

## Main results

* `BVBFV.IsPairBlowDown.isSmoothOnTwoPoints_iff`: the equivalence.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n q : ℕ} {P : PolarisedManifold n}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) {C : Type*} [TopologicalSpace C] [ChartedSpace H C]

/-- The map `β` from a manifold with corners to the pairs of points is smooth, has smooth local
inverses over the pairs of distinct points, whose preimage is dense, and over the diagonal the
coordinates of nearby pairs are related to those of the manifold by smooth maps in both
directions. -/
structure IsPairBlowDown (β : C → P.M × P.M) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ β
  /-- The points over pairs of distinct points are dense. -/
  dense : Dense (β ⁻¹' {z | z.1 ≠ z.2})
  /-- The map has smooth local inverses over the pairs of distinct points. -/
  exists_inverse : ∀ z : P.M × P.M, z.1 ≠ z.2 → ∃ (U : Set (P.M × P.M)) (ℓ : P.M × P.M → C),
    IsOpen U ∧ z ∈ U ∧ (∀ y ∈ U, ContMDiffAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) J ∞ ℓ y) ∧
      ∀ y ∈ U, β (ℓ y) = y
  /-- Near a point over the diagonal the map has coordinates of nearby pairs. -/
  exists_section : ∀ c : C, (β c).1 = (β c).2 → ∃ (x₀ : P.M) (U : Set E) (σ : E → NearbyPair n),
    IsOpen U ∧ extChartAt J c c ∈ U ∧ ContDiffOn ℝ ∞ σ U ∧
      ∀ z ∈ U ∩ (extChartAt J c).target, σ z ∈ nearbyPairDomain P x₀ ∧
        nearbyPoints P x₀ (σ z) = β ((extChartAt J c).symm z)
  /-- Near a vanishing scale the coordinates of nearby pairs lift to the manifold. -/
  exists_lift : ∀ x₀ : P.M, ∀ a ∈ nearbyPairDomain P x₀, a.2.1 * a.2.2.2.1 = 0 →
    ∃ (c : C) (U : Set (NearbyPair n)) (ν : NearbyPair n → E),
      IsOpen U ∧ a ∈ U ∧ ContDiffOn ℝ ∞ ν U ∧
        ∀ b ∈ U ∩ nearbyPairDomain P x₀, ν b ∈ (extChartAt J c).target ∧
          β ((extChartAt J c).symm (ν b)) = nearbyPoints P x₀ b

variable {J} [IsManifold J ∞ C] {β : C → P.M × P.M} {η : P.PairForm q}

/-- A map that is smooth on a part of the image of a chart is there the expression of a smooth
form. -/
theorem exists_isSmoothFormOn_of_chart (c : C) {V : Set E} (hV : IsOpen V)
    {f : E → E [⋀^Fin q]→L[ℝ] ℝ} (hf : ContDiffOn ℝ ∞ f (V ∩ (extChartAt J c).target)) :
    ∃ θ : (x : C) → TangentSpace J x [⋀^Fin q]→L[ℝ] ℝ,
      Manifold.IsSmoothFormOn J ((extChartAt J c).source ∩ extChartAt J c ⁻¹' V) θ ∧
        ∀ z ∈ (extChartAt J c).target, Manifold.formInChartB J c θ z = f z := by
  let f' : (x : H) → TangentSpace J x [⋀^Fin q]→L[ℝ] ℝ := fun x => f (J x)
  have hW : IsOpen ((extChartAt J c).source ∩ extChartAt J c ⁻¹' V) :=
    (continuousOn_extChartAt c).isOpen_inter_preimage (isOpen_extChartAt_source c) hV
  have hchart : ∀ x ∈ (extChartAt J c).source, ContMDiffAt J J ∞ (chartAt H c) x := fun x hx => by
    rw [extChartAt_source] at hx
    exact contMDiffOn_chart.contMDiffAt ((chartAt H c).open_source.mem_nhds hx)
  refine ⟨Manifold.pullback J J (chartAt H c) f', ?_, fun z hz => ?_⟩
  · refine Manifold.IsSmoothFormOn.pullback (W := (chartAt H c).target ∩ J ⁻¹' V) (fun x hx => ?_)
      hW (fun x hx => hchart x hx.1) fun x hx => ?_
    · have hxt : J x ∈ (extChartAt J c).target := by
        rw [extChartAt_target]
        exact ⟨by rw [mem_preimage, J.left_inv]; exact hx.1, mem_range_self x⟩
      rw [Manifold.formInChart_modelSpace, show extChartAt J x x = J x by simp [chartAt_self_eq]]
      refine ((hf _ ⟨hx.2, hxt⟩).mono_of_mem_nhdsWithin (inter_mem (mem_nhdsWithin_of_mem_nhds
        (hV.mem_nhds hx.2)) (extChartAt_target_mem_nhdsWithin_of_mem hxt))).congr
        (fun y hy => ?_) ?_
      · exact congrArg f (J.right_inv hy)
      · exact congrArg f (J.right_inv (mem_range_self x))
    · rw [extChartAt_source] at hx
      exact ⟨(chartAt H c).map_source hx.1, hx.2⟩
  · have hx : (extChartAt J c).symm z ∈ (extChartAt J c).source := (extChartAt J c).map_target hz
    rw [formInChartB_pullback_apply_eq (y₀ := chartAt H c ((extChartAt J c).symm z)) hz
      (mem_extChartAt_source _) ((hchart _ hx).mdifferentiableAt (by simp))]
    have hid : EqOn (extChartAt J (chartAt H c ((extChartAt J c).symm z)) ∘ chartAt H c ∘
        (extChartAt J c).symm) id (extChartAt J c).target := fun y hy => by
      simp only [Function.comp_apply, id_eq, extChartAt_coe, chartAt_self_eq]
      exact (extChartAt J c).right_inv hy
    have hzr : z ∈ range J := extChartAt_target_subset_range c hz
    rw [(hid.eventuallyEq_of_mem (extChartAt_target_mem_nhdsWithin_of_mem hz)).fderivWithin_eq
      (hid hz), fderivWithin_id (J.uniqueDiffOn z hzr), hid hz, Manifold.formInChart_modelSpace]
    show (f (J (J.symm z))).compContinuousLinearMap (ContinuousLinearMap.id ℝ E) = f z
    rw [J.right_inv hzr]
    rfl

/-- Forms with the same expression in a chart are equal. -/
theorem eq_of_formInChartB_eq {c x : C} (hx : x ∈ (extChartAt J c).source)
    {θ θ' : (x : C) → TangentSpace J x [⋀^Fin q]→L[ℝ] ℝ}
    (h : Manifold.formInChartB J c θ (extChartAt J c x) =
      Manifold.formInChartB J c θ' (extChartAt J c x)) : θ x = θ' x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have key : ∀ ζ : (x : C) → TangentSpace J x [⋀^Fin q]→L[ℝ] ℝ,
      Manifold.formInChartB J c ζ (extChartAt J c x) (fun i => tangentCoordChange J x c x (v i)) =
        ζ x v := fun ζ => by
    have hv : ∀ y, y = x → (ζ y fun i => tangentCoordChange J c y y
        (tangentCoordChange J x c x (v i))) = ζ x v := by
      rintro y rfl
      congr 1
      funext i
      exact (tangentCoordChange_comp (I := J) (v := show E from v i) ⟨⟨mem_extChartAt_source y, hx⟩,
        mem_extChartAt_source y⟩).trans (tangentCoordChange_self (mem_extChartAt_source y))
    exact hv _ ((extChartAt J c).left_inv hx)
  rw [← key θ, ← key θ', h]

/-- The points of nearby coordinates with a vanishing scale coincide. -/
theorem pos_of_nearbyPoints_ne {x₀ : P.M} {a : NearbyPair n} (ha : a ∈ nearbyPairDomain P x₀)
    (hne : (nearbyPoints P x₀ a).1 ≠ (nearbyPoints P x₀ a).2) : 0 < a.2.1 ∧ 0 < a.2.2.2.1 := by
  have h0 : a.2.1 * a.2.2.2.1 ≠ 0 := fun h0 => hne <| by
    show (extChartAt (𝓡∂ (n + 1)) x₀).symm (nearbyPairMap a).1 =
      (extChartAt (𝓡∂ (n + 1)) x₀).symm (nearbyPairMap a).2
    rw [nearbyPairMap_sub, h0, zero_smul, add_zero]
  exact ⟨lt_of_le_of_ne ha.1 (left_ne_zero_of_mul h0).symm,
    lt_of_le_of_ne ha.2.1 (right_ne_zero_of_mul h0).symm⟩

namespace IsPairBlowDown

omit [IsManifold J ∞ C] in
/-- The map `β` read in a chart of the manifold and in the product chart at `(x₀, x₀)`. -/
theorem chart_comp_eq {x₀ : P.M} {c : C} {z : E} {a : NearbyPair n}
    (ha : a ∈ nearbyPairDomain P x₀) (hz : β ((extChartAt J c).symm z) = nearbyPoints P x₀ a) :
    extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) (β ((extChartAt J c).symm z)) =
      nearbyPairMap a := by
  rw [hz, ← extChartAt_prod_symm_nearbyPairMap]
  exact (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)).right_inv
    (nearbyPairMap_mem_target ha)

/-- The pull-back of a form by `β`, read in a chart of the manifold. -/
theorem formInChartB_pullback (h : IsPairBlowDown J β) {x₀ : P.M} {c : C} {z : E}
    (hz : z ∈ (extChartAt J c).target) {a : NearbyPair n} (ha : a ∈ nearbyPairDomain P x₀)
    (hza : β ((extChartAt J c).symm z) = nearbyPoints P x₀ a) (η : P.PairForm q) :
    Manifold.formInChartB J c
        (Manifold.pullback J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) β η) z =
      (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) η
        (nearbyPairMap a)).compContinuousLinearMap (fderivWithin ℝ
          (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) ∘ β ∘ (extChartAt J c).symm)
          (range J) z) := by
  have hs : β ((extChartAt J c).symm z) ∈
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)).source := by
    rw [hza, ← extChartAt_prod_symm_nearbyPairMap]
    exact (extChartAt _ (x₀, x₀)).map_target (nearbyPairMap_mem_target ha)
  rw [formInChartB_pullback_apply_eq hz hs ((h.contMDiff _).mdifferentiableAt (by simp)) η]
  simp only [Function.comp_apply, chart_comp_eq ha hza]

/-- A form smooth on the blown-up pairs of points gives a smooth form on the manifold. -/
theorem exists_isSmoothForm (h : IsPairBlowDown J β) (hη : IsSmoothOnTwoPoints P η) :
    ∃ θ : (c : C) → TangentSpace J c [⋀^Fin q]→L[ℝ] ℝ,
      Manifold.IsSmoothForm J θ ∧ ∀ c, (β c).1 ≠ (β c).2 →
        θ c = Manifold.pullback J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) β η c := by
  have hD : IsOpen (β ⁻¹' {z | z.1 ≠ z.2}) :=
    isClosed_diagonal.isOpen_compl.preimage h.contMDiff.continuous
  refine Manifold.exists_isSmoothForm_of_local h.dense fun c => ?_
  by_cases hc : (β c).1 = (β c).2
  · obtain ⟨x₀, U, σ, hU, hcU, hσ, hσD⟩ := h.exists_section c hc
    obtain ⟨F, hF⟩ := hη.2 x₀
    have hF' : IsNearbyExtension P x₀ η F := hF
    obtain ⟨θ, hθ, hθe⟩ := exists_isSmoothFormOn_of_chart (J := J) c hU (f := nearbyPull F σ)
      (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
        ((hF.1.comp (hσ.mono inter_subset_left) fun z hz => (hσD z hz).1).prodMk
          ((hσ.fderiv_of_isOpen hU (by simp)).mono inter_subset_left)))
    refine ⟨_, θ, (continuousOn_extChartAt c).isOpen_inter_preimage (isOpen_extChartAt_source c) hU,
      ⟨mem_extChartAt_source c, hcU⟩, hθ, fun y hy => ?_⟩
    obtain ⟨⟨hys, hyU⟩, hyD⟩ := hy
    have hz : extChartAt J c y ∈ (extChartAt J c).target := (extChartAt J c).map_source hys
    obtain ⟨hσy, hβy⟩ := hσD _ ⟨hyU, hz⟩
    have hpos := pos_of_nearbyPoints_ne hσy (by
      rw [hβy, (extChartAt J c).left_inv hys]
      exact hyD)
    have hσd : DifferentiableAt ℝ σ (extChartAt J c y) :=
      (hσ.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)
    refine eq_of_formInChartB_eq hys ?_
    rw [hθe _ hz, nearbyPull_eq_of_pos hF' hσd hσy hpos.1 hpos.2,
      h.formInChartB_pullback hz hσy hβy.symm]
    congr 1
    have hzr : extChartAt J c y ∈ range J := extChartAt_target_subset_range c hz
    have heq : EqOn (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) ∘ β ∘
        (extChartAt J c).symm) (nearbyPairMap ∘ σ) (U ∩ (extChartAt J c).target) := fun w hw =>
      chart_comp_eq (hσD w hw).1 (hσD w hw).2.symm
    rw [(heq.eventuallyEq_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hyU))
      (extChartAt_target_mem_nhdsWithin_of_mem hz))).fderivWithin_eq (heq ⟨hyU, hz⟩)]
    exact ((((contDiff_nearbyPairMap (n := n)).differentiable (by simp) _).comp _
      hσd).fderivWithin (J.uniqueDiffOn _ hzr)).symm
  · refine ⟨_, Manifold.pullback J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) β η, hD, hc,
      (isSmoothOnTwoPointsIn_univ_iff.2 hη).1.pullback hD (fun x _ => h.contMDiff x)
        fun x hx => ⟨mem_univ _, hx⟩, fun y _ => rfl⟩

/-- A smooth form on the manifold gives a form smooth on the blown-up pairs of points. -/
theorem isSmoothOnTwoPoints (h : IsPairBlowDown J β)
    {θ : (c : C) → TangentSpace J c [⋀^Fin q]→L[ℝ] ℝ} (hθ : Manifold.IsSmoothForm J θ)
    (he : ∀ c, (β c).1 ≠ (β c).2 →
      θ c = Manifold.pullback J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) β η c) :
    IsSmoothOnTwoPoints P η := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)) with hII
  -- the pairs of distinct points
  have hoff : Manifold.IsSmoothFormOn II {z | z.1 ≠ z.2} η := fun z hz => by
    obtain ⟨U, ℓ, hU, hzU, hℓ, hβℓ⟩ := h.exists_inverse z hz
    have hV : IsOpen (U ∩ {z | z.1 ≠ z.2}) := isOpen_inter_offDiagonal hU
    refine (((hθ.isSmoothFormOn univ).pullback hV (fun y hy => hℓ y hy.1)
      (mapsTo_univ _ _)).congr hV fun y hy => ?_) z ⟨hzU, hz⟩
    have h1 : θ (ℓ y) = Manifold.pullback J II β η (ℓ y) := he _ (by rw [hβℓ y hy.1]; exact hy.2)
    have h2 : Manifold.pullback II J ℓ θ y =
        Manifold.pullback II J ℓ (Manifold.pullback J II β η) y := by
      ext v
      rw [Manifold.pullback_apply, Manifold.pullback_apply, h1]
    rw [h2, Manifold.pullback_pullback_apply ((hℓ y hy.1).mdifferentiableAt (by simp))
      ((h.contMDiff _).mdifferentiableAt (by simp)),
      Manifold.pullback_congr (f := β ∘ ℓ) (g := id) (eventually_of_mem (hU.mem_nhds hy.1) hβℓ)]
    ext v
    rw [Manifold.pullback_apply, mfderiv_id]
    rfl
  refine isSmoothOnTwoPointsIn_univ_iff.1 ⟨hoff.mono inter_subset_right, fun x₀ =>
    exists_extension_of_local x₀ (fun a ha => ?_) isOpen_univ⟩
  by_cases h0 : a.2.1 * a.2.2.2.1 = 0
  · obtain ⟨c, U, ν, hU, haU, hν, hνD⟩ := h.exists_lift x₀ a ha.1 h0
    refine ⟨U, hU, haU, fun b => (Manifold.formInChartB J c θ (ν b)).compContinuousLinearMap
      (fderiv ℝ ν b), Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
        (((hθ c).comp (hν.mono inter_subset_left) fun b hb => (hνD b ⟨hb.1, hb.2.1⟩).1).prodMk
          ((hν.fderiv_of_isOpen hU (by simp)).mono inter_subset_left)), fun d hd ht hr => ?_⟩
    obtain ⟨hνd, hβd⟩ := hνD d ⟨hd.1, hd.2.1⟩
    have hne : (β ((extChartAt J c).symm (ν d))).1 ≠ (β ((extChartAt J c).symm (ν d))).2 := by
      rw [hβd]
      exact nearbyPoints_fst_ne_snd hd.2.1 ht hr
    have h1 : Manifold.formInChartB J c θ (ν d) =
        Manifold.formInChartB J c (Manifold.pullback J II β η) (ν d) := by
      rw [Manifold.formInChartB, Manifold.formInChartB, he _ hne]
    have hs : β ((extChartAt J c).symm (ν d)) ∈ (extChartAt II (x₀, x₀)).source := by
      rw [hβd, ← extChartAt_prod_symm_nearbyPairMap]
      exact (extChartAt II (x₀, x₀)).map_target (nearbyPairMap_mem_target hd.2.1)
    have hνs := (extChartAt J c).map_target hνd
    have hg := ((contMDiffAt_iff_of_mem_source (I := J) (I' := II) (n := ∞) (x := c) (y := (x₀, x₀))
      (by rwa [extChartAt_source] at hνs) (by rwa [extChartAt_source] at hs)).1
        (h.contMDiff ((extChartAt J c).symm (ν d)))).2
    rw [(extChartAt J c).right_inv hνd] at hg
    have hνdiff : DifferentiableAt ℝ ν d :=
      (hν.contDiffAt (hU.mem_nhds hd.1)).differentiableAt (by simp)
    have hcomp := (hg.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp d
      (hνdiff.hasFDerivAt.hasFDerivWithinAt (s := regionDomain P univ x₀ ∩ U)) fun b hb =>
        extChartAt_target_subset_range c (hνD b ⟨hb.2, hb.1.1⟩).1
    have hu : UniqueDiffWithinAt ℝ (regionDomain P univ x₀ ∩ U) d :=
      (uniqueDiffOn_regionDomain isOpen_univ x₀).inter hU d ⟨hd.2, hd.1⟩
    have key := hu.eq (hcomp.congr (f₁ := nearbyPairMap) (fun b hb =>
      (chart_comp_eq hb.1.1 (hνD b ⟨hb.2, hb.1.1⟩).2).symm) (chart_comp_eq hd.2.1 hβd).symm)
        ((contDiff_nearbyPairMap (n := n)).differentiable (by simp) d).hasFDerivAt.hasFDerivWithinAt
    show (Manifold.formInChartB J c θ (ν d)).compContinuousLinearMap (fderiv ℝ ν d) = _
    rw [h1, h.formInChartB_pullback hνd hd.2.1 hβd, nearbyReading, ← key]
    rfl
  · obtain ⟨F, hF, hFe⟩ := (isSmoothOnTwoPointsIn_of_isSmoothFormOn hoff).2 x₀
    have hsub : {d : NearbyPair n | d.2.1 * d.2.2.2.1 ≠ 0} ∩ regionDomain P univ x₀ ⊆
        regionDomain P {z | z.1 ≠ z.2} x₀ := fun d hd =>
      ⟨hd.2.1, nearbyPoints_fst_ne_snd hd.2.1
        (lt_of_le_of_ne hd.2.1.1 (left_ne_zero_of_mul hd.1).symm)
        (lt_of_le_of_ne hd.2.1.2.1 (right_ne_zero_of_mul hd.1).symm)⟩
    exact ⟨{d : NearbyPair n | d.2.1 * d.2.2.2.1 ≠ 0}, isOpen_ne_fun (by fun_prop) continuous_const,
      h0, F, hF.mono hsub, fun d hd ht hr => hFe d (hsub hd) ht hr⟩

/-- **Smoothness on the blown-up pairs of points** is the existence of a smooth extension to the
manifold. -/
theorem isSmoothOnTwoPoints_iff (h : IsPairBlowDown J β) :
    IsSmoothOnTwoPoints P η ↔ ∃ θ : (c : C) → TangentSpace J c [⋀^Fin q]→L[ℝ] ℝ,
      Manifold.IsSmoothForm J θ ∧ ∀ c, (β c).1 ≠ (β c).2 →
        θ c = Manifold.pullback J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) β η c :=
  ⟨h.exists_isSmoothForm, fun ⟨_, hθ, he⟩ => h.isSmoothOnTwoPoints hθ he⟩

end IsPairBlowDown

end BVBFV

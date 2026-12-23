/-
A tubular retraction of a neighbourhood of the group in the operators of its representation.
-/
import Canon.Lemmas.ChernSimons.Universal.Space
import Canon.Lemmas.Manifold.LieGroupModel
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# A tube around the group in the operators

For a framing representation `ρ` of a compact group the operators `(1 + Z) ρ g`, with `Z` small
in the kernel of the projection to the Lie algebra, form an open set on which `g` is a smooth
function.  The kernel is the normal slice at the identity and the group moves it by right
multiplication.

## Main definitions and results

* `FrameRep.normalPart`: the projection of the operators to the kernel of `R.proj`.
* `FrameRep.tube`: the operators `(1 + Z) ρ g`.
* `FrameRep.exists_tubeRetraction`: the smooth retraction of a small tube to the group.
-/

open ContinuousLinearMap Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

namespace FrameRep

variable (R : FrameRep I G)

/-- The differential of the representation, on the model space. -/
def derivModel :
    E →L[ℝ] (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) :=
  R.deriv

/-- The projection is left inverse to the differential. -/
@[simp]
theorem proj_derivModel (ξ : E) : R.proj (R.derivModel ξ) = ξ :=
  R.proj_deriv ξ

/-- The projection kills the identity. -/
@[simp]
theorem proj_one : R.proj 1 = 0 :=
  R.proj_selfAdjoint 1 (IsSelfAdjoint.one _)

/-- The projection of the operators to the kernel of `R.proj` along the Lie algebra. -/
def normalPart : (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) →L[ℝ]
    (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) :=
  ContinuousLinearMap.id ℝ _ - R.derivModel ∘L R.proj

/-- The normal part lies in the kernel of the projection. -/
theorem proj_normalPart (Z : EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) :
    R.proj (R.normalPart Z) = 0 := by
  simp [normalPart]

/-- A normal operator is its own normal part. -/
theorem normalPart_of_proj_eq_zero
    {Z : EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)} (h : R.proj Z = 0) :
    R.normalPart Z = Z := by
  simp [normalPart, h]

/-- The representation read in the chart at the identity. -/
def chartRep (a : E) : EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n) :=
  R.rep ((extChartAt I (1 : G)).symm a)

/-- In the chart the representation has the differential `R.deriv` at the identity. -/
theorem hasFDerivAt_chartRep :
    HasFDerivAt R.chartRep R.derivModel (extChartAt I (1 : G) 1) := by
  have : BoundarylessManifold I G := LieGroup.boundarylessManifold I G
  have h := R.hasMFDerivAt_rep.2.hasFDerivAt
    (range_mem_nhds_isInteriorPoint (BoundarylessManifold.isInteriorPoint' 1))
  exact h

/-- In the chart the representation is smooth. -/
theorem contDiffOn_chartRep :
    ContDiffOn ℝ ∞ R.chartRep (extChartAt I (1 : G)).target :=
  contMDiffOn_iff_contDiffOn.1
    (R.contMDiff_rep.comp_contMDiffOn (contMDiffOn_extChartAt_symm (1 : G)))

/-- The target of the chart at the identity is a neighbourhood of the image of the identity. -/
theorem target_mem_nhds :
    (extChartAt I (1 : G)).target ∈ 𝓝 (extChartAt I (1 : G) 1) := by
  have : BoundarylessManifold I G := LieGroup.boundarylessManifold I G
  have h := extChartAt_target_mem_nhdsWithin (I := I) (1 : G)
  rwa [nhdsWithin_eq_nhds.2
    (range_mem_nhds_isInteriorPoint (BoundarylessManifold.isInteriorPoint' 1))] at h

/-- The coordinates of the tube: a normal operator translated by the group element that has the
projection as its chart coordinates. -/
def tubeMap (Z : EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) :
    EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n) :=
  (1 + R.normalPart Z) * R.chartRep (extChartAt I (1 : G) 1 + R.proj Z)

/-- On the normal slice the tube map is the translation by the identity. -/
theorem tubeMap_of_proj_eq_zero
    {Z : EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)} (h : R.proj Z = 0) :
    R.tubeMap Z = 1 + Z := by
  simp [tubeMap, chartRep, h, R.normalPart_of_proj_eq_zero h]

/-- The tube map has the identity as differential at the origin. -/
theorem hasFDerivAt_tubeMap :
    HasFDerivAt R.tubeMap (ContinuousLinearMap.id ℝ
      (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n))) 0 := by
  have h₁ := (R.normalPart.hasFDerivAt (x := 0)).const_add
    (1 : EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n))
  have h₂ := (show HasFDerivAt R.chartRep R.derivModel
    (extChartAt I (1 : G) 1 + R.proj 0) by simpa using R.hasFDerivAt_chartRep).comp
      (f := fun Z => extChartAt I (1 : G) 1 + R.proj Z) 0
      ((R.proj.hasFDerivAt (x := 0)).const_add (extChartAt I (1 : G) 1))
  refine ((ContinuousLinearMap.mul ℝ _).hasFDerivAt_of_bilinear h₁ h₂).congr_fderiv ?_
  ext1 Z
  simp [chartRep, normalPart]

/-- The tube map restricts to a diffeomorphism of open sets around the origin. -/
theorem exists_tubeMap_inverse :
    ∃ P : OpenPartialHomeomorph (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n))
        (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)),
      0 ∈ P.source ∧ (∀ Z, P Z = R.tubeMap Z) ∧
        (∀ Z ∈ P.source, extChartAt I (1 : G) 1 + R.proj Z ∈ (extChartAt I (1 : G)).target) ∧
        ContDiffOn ℝ ∞ P.symm P.target := by
  let T := interior (extChartAt I (1 : G)).target
  let S := (fun Z => extChartAt I (1 : G) 1 + R.proj Z) ⁻¹' T
  have hS : IsOpen S := isOpen_interior.preimage (continuous_const.add R.proj.continuous)
  have h0 : (0 : EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) ∈ S := by
    simpa [S, T] using mem_interior_iff_mem_nhds.2 (target_mem_nhds (I := I) (G := G))
  have hsm : ContDiffOn ℝ ∞ R.tubeMap S :=
    (contDiff_const.add R.normalPart.contDiff).contDiffOn.mul
      (R.contDiffOn_chartRep.comp (contDiff_const.add R.proj.contDiff).contDiffOn
        fun Z hZ => interior_subset hZ)
  have hcd : ContDiffAt ℝ ∞ R.tubeMap 0 := hsm.contDiffAt (hS.mem_nhds h0)
  let e := ContinuousLinearEquiv.refl ℝ
    (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n))
  have he : HasFDerivAt R.tubeMap (e : (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n))
      →L[ℝ] _) 0 := R.hasFDerivAt_tubeMap
  let D := S ∩ fderiv ℝ R.tubeMap ⁻¹' {L | IsUnit L}
  have hD : IsOpen D :=
    (hsm.continuousOn_fderiv_of_isOpen hS (by simp)).isOpen_inter_preimage hS Units.isOpen
  have h0D : (0 : EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) ∈ D :=
    ⟨h0, by simp [R.hasFDerivAt_tubeMap.fderiv, ← ContinuousLinearMap.one_def]⟩
  let P₀ := hcd.toOpenPartialHomeomorph R.tubeMap he (by simp)
  refine ⟨P₀.restrOpen D hD, ⟨hcd.mem_toOpenPartialHomeomorph_source he (by simp), h0D⟩,
    fun _ => rfl, fun Z hZ => interior_subset hZ.2.1, fun X hX => ?_⟩
  have hm := (P₀.restrOpen D hD).map_target hX
  obtain ⟨u, hu⟩ := hm.2.2
  refine ((P₀.restrOpen D hD).contDiffAt_symm
    (f₀' := ContinuousLinearEquiv.unitsEquiv ℝ _ u) hX ?_ ?_).contDiffWithinAt
  · have := ((hsm.contDiffAt (hS.mem_nhds hm.2.1)).differentiableAt (by simp)).hasFDerivAt
    rw [← hu] at this
    exact this
  · exact hsm.contDiffAt (hS.mem_nhds hm.2.1)

/-- The tube of radius `ε`: the operators `(1 + Z) ρ g` with `Z` normal and shorter than `ε`. -/
def tube (ε : ℝ) : Set (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) :=
  {X | ∃ (g : G) (Z : EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)),
    R.proj Z = 0 ∧ ‖Z‖ < ε ∧ X = (1 + Z) * R.rep g}

/-- The translated normal operators lie in the tube. -/
theorem mem_tube {ε : ℝ} {Z : EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)}
    (h₀ : R.proj Z = 0) (h₁ : ‖Z‖ < ε) (g : G) : (1 + Z) * R.rep g ∈ R.tube ε :=
  ⟨g, Z, h₀, h₁, rfl⟩

/-- The tube is invariant under the group. -/
theorem mul_rep_mem_tube {ε : ℝ} {X : EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)}
    (h : X ∈ R.tube ε) (g : G) : X * R.rep g ∈ R.tube ε := by
  obtain ⟨g', Z, h₀, h₁, rfl⟩ := h
  exact ⟨g' * g, Z, h₀, h₁, by rw [map_mul, mul_assoc]⟩

open scoped Classical in
/-- A small tube around a compact group is open and retracts smoothly to the group, the fibres
being the translated normal operators. -/
theorem exists_tubeRetraction [CompactSpace G] :
    ∃ (ε : ℝ) (r : (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) → G),
      0 < ε ∧ IsOpen (R.tube ε) ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) I ∞ r
          (R.tube ε) ∧
        ∀ (g : G) (Z : EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)),
          R.proj Z = 0 → ‖Z‖ < ε → r ((1 + Z) * R.rep g) = g := by
  obtain ⟨P, hP0, hP, hPT, hPs⟩ := R.exists_tubeMap_inverse
  let o := extChartAt I (1 : G) 1
  let c := fun z : G × (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) =>
    z.2 + R.derivModel (extChartAt I (1 : G) z.1 - o)
  have hc : ContinuousAt c (1, 0) :=
    continuousAt_snd.add (R.derivModel.continuous.continuousAt.comp
      ((((continuousAt_extChartAt (I := I) (1 : G)) : ContinuousAt (extChartAt I (1 : G)) 1).comp
        (f := Prod.fst) (x := ((1 : G), (0 : EuclideanSpace ℂ (Fin R.n) →L[ℂ]
          EuclideanSpace ℂ (Fin R.n)))) continuousAt_fst).sub continuousAt_const))
  have hev : ∀ᶠ z in 𝓝 ((1 : G), (0 : EuclideanSpace ℂ (Fin R.n) →L[ℂ]
      EuclideanSpace ℂ (Fin R.n))), c z ∈ P.source ∧ z.1 ∈ (extChartAt I (1 : G)).source :=
    (hc.eventually_mem (P.open_source.mem_nhds (by simpa [c, o] using hP0))).and
      (continuousAt_fst.eventually_mem ((isOpen_extChartAt_source 1).mem_nhds
        (mem_extChartAt_source 1)))
  rw [nhds_prod_eq, eventually_prod_iff] at hev
  obtain ⟨p₁, hp₁, p₂, hp₂, hp⟩ := hev
  have hind : IsInducing R.rep := (R.continuous_rep.isClosedEmbedding R.injective).isInducing
  rw [hind.nhds_eq_comap, eventually_comap] at hp₁
  have hq : Tendsto (fun z : (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) ×
      (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) =>
      Ring.inverse (1 + z.1) * (1 + z.2)) (𝓝 (0, 0)) (𝓝 (R.rep 1)) := by
    have h : ContinuousAt (Ring.inverse : (EuclideanSpace ℂ (Fin R.n) →L[ℂ]
        EuclideanSpace ℂ (Fin R.n)) → _) (1 + 0) := by
      simpa using NormedRing.inverse_continuousAt
        (1 : (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n))ˣ)
    have h' := (h.comp (f := fun z : (EuclideanSpace ℂ (Fin R.n) →L[ℂ]
      EuclideanSpace ℂ (Fin R.n)) × (EuclideanSpace ℂ (Fin R.n) →L[ℂ]
      EuclideanSpace ℂ (Fin R.n)) => 1 + z.1) (x := (0, 0))
        (continuousAt_const.add continuousAt_fst)).mul
      ((continuousAt_const (y := (1 : EuclideanSpace ℂ (Fin R.n) →L[ℂ]
        EuclideanSpace ℂ (Fin R.n)))).add continuousAt_snd)
    simpa [ContinuousAt, Function.comp_def, Pi.mul_def, Pi.add_def] using h'
  have hunit : ∀ᶠ Z in 𝓝 (0 : EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)),
      IsUnit (1 + Z) :=
    (continuousAt_const.add continuousAt_id).eventually_mem
      (Units.isOpen.mem_nhds (by simp))
  have hq' := hq.eventually hp₁
  rw [nhds_prod_eq, eventually_prod_self_iff'] at hq'
  obtain ⟨t, ht, htt⟩ := hq'
  have hsrc0 : ∀ᶠ Z in 𝓝 (0 : EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)),
      Z ∈ P.source := P.open_source.mem_nhds hP0
  have ht0 : ∀ᶠ Z in 𝓝 (0 : EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)),
      Z ∈ t := ht
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hp₂.and hunit).and (hsrc0.and ht0))
  have huniq : ∀ (g g' : G) (Z Z' : EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)),
      R.proj Z = 0 → ‖Z‖ < ε → R.proj Z' = 0 → ‖Z'‖ < ε →
        (1 + Z) * R.rep g = (1 + Z') * R.rep g' → g = g' := by
    intro g g' Z Z' hZ hZε hZ' hZ'ε h
    obtain ⟨⟨hpZ, huZ⟩, -, htZ⟩ := hball (y := Z) (by simpa using hZε)
    obtain ⟨-, hsZ', htZ'⟩ := hball (y := Z') (by simpa using hZ'ε)
    have h' : (1 + Z) * R.rep (g * g'⁻¹) = 1 + Z' := by
      rw [map_mul, ← mul_assoc, h, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    have hrep : R.rep (g * g'⁻¹) = Ring.inverse (1 + Z) * (1 + Z') := by
      rw [← h', Ring.inverse_mul_cancel_left _ _ huZ]
    obtain ⟨hsrc, hchart⟩ := hp (htt Z htZ Z' htZ' (g * g'⁻¹) hrep) hpZ
    have hY : R.tubeMap (c (g * g'⁻¹, Z)) = R.tubeMap Z' := by
      rw [R.tubeMap_of_proj_eq_zero hZ', ← h']
      simp only [tubeMap, chartRep, c, map_add, hZ, R.proj_derivModel, zero_add, o,
        add_sub_cancel, (extChartAt I (1 : G)).left_inv hchart]
      simp [normalPart, hZ]
    have hYZ : c (g * g'⁻¹, Z) = Z' :=
      P.injOn hsrc hsZ' (by rw [hP, hP, hY])
    have hξ := congrArg R.proj hYZ
    simp only [c, map_add, hZ, hZ', R.proj_derivModel, zero_add, sub_eq_zero, o] at hξ
    exact mul_inv_eq_one.1 ((extChartAt I (1 : G)).injOn hchart (mem_extChartAt_source 1) hξ)
  let r : (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) → G :=
    fun X => if h : X ∈ R.tube ε then h.choose else 1
  have hr : ∀ (g : G) (Z : EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)),
      R.proj Z = 0 → ‖Z‖ < ε → r ((1 + Z) * R.rep g) = g := by
    intro g Z hZ hZε
    have hm := R.mem_tube hZ hZε g
    obtain ⟨Z', hZ', hZ'ε, h'⟩ := hm.choose_spec
    simp only [r, dif_pos hm]
    exact (huniq g hm.choose Z Z' hZ hZε hZ' hZ'ε h').symm
  have hloc : ∀ X ∈ R.tube ε, ∃ (N : Set (EuclideanSpace ℂ (Fin R.n) →L[ℂ]
      EuclideanSpace ℂ (Fin R.n))), N ∈ 𝓝 X ∧ N ⊆ R.tube ε ∧
        ContMDiffAt 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) I ∞ r X := by
    rintro _ ⟨g₀, Z₀, hZ₀, hZ₀ε, rfl⟩
    let back := fun X : EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n) =>
      X * R.rep g₀⁻¹
    have hback : back ((1 + Z₀) * R.rep g₀) = R.tubeMap Z₀ := by
      simp [back, R.tubeMap_of_proj_eq_zero hZ₀, mul_assoc, ← map_mul]
    have hsZ₀ : Z₀ ∈ P.source := (hball (y := Z₀) (by simpa using hZ₀ε)).2.1
    have hbc : ContDiff ℝ ∞ back := contDiff_id.mul contDiff_const
    have htgt : back ((1 + Z₀) * R.rep g₀) ∈ P.target :=
      hback ▸ hP Z₀ ▸ P.map_source hsZ₀
    have hsymm : P.symm (back ((1 + Z₀) * R.rep g₀)) = Z₀ := by
      rw [hback, ← hP, P.left_inv hsZ₀]
    let y := fun X => P.symm (back X)
    have hy : ContDiffAt ℝ ∞ y ((1 + Z₀) * R.rep g₀) :=
      (hPs.contDiffAt (P.open_target.mem_nhds htgt)).comp _ hbc.contDiffAt
    let N := back ⁻¹' P.target ∩ {X | ‖R.normalPart (y X)‖ < ε}
    have hN : N ∈ 𝓝 ((1 + Z₀) * R.rep g₀) := by
      refine inter_mem (hbc.continuous.continuousAt (P.open_target.mem_nhds htgt)) ?_
      exact ((R.normalPart.continuous.continuousAt.comp hy.continuousAt).norm).eventually_lt
        continuousAt_const (by simpa [y, hsymm, R.normalPart_of_proj_eq_zero hZ₀] using hZ₀ε)
    have hX : ∀ X ∈ N, X = (1 + R.normalPart (y X)) *
        R.rep ((extChartAt I (1 : G)).symm (o + R.proj (y X)) * g₀) := by
      intro X hX
      have h := P.right_inv hX.1
      rw [hP] at h
      calc X = back X * R.rep g₀ := by simp [back, mul_assoc, ← map_mul]
        _ = R.tubeMap (y X) * R.rep g₀ := by rw [h]
        _ = _ := by simp [tubeMap, chartRep, o, map_mul, mul_assoc]
    refine ⟨N, hN, fun X hXN => ?_, ?_⟩
    · rw [hX X hXN]
      exact R.mem_tube (R.proj_normalPart _) hXN.2 _
    · have hf : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) I ∞
          (fun X => (extChartAt I (1 : G)).symm (o + R.proj (y X)) * g₀)
          ((1 + Z₀) * R.rep g₀) := by
        refine (contMDiff_mul_right (a := g₀)).contMDiffAt.comp _ ?_
        refine ((contMDiffOn_extChartAt_symm (1 : G)).contMDiffAt ?_).comp _
          (contDiffAt_const.add (R.proj.contDiff.contDiffAt.comp _ hy)).contMDiffAt
        simpa [y, hsymm, hZ₀, o] using target_mem_nhds (I := I) (G := G)
      refine hf.congr_of_eventuallyEq ?_
      filter_upwards [hN] with X hXN
      conv_lhs => rw [hX X hXN]
      exact hr _ _ (R.proj_normalPart _) hXN.2
  refine ⟨ε, r, hε, isOpen_iff_mem_nhds.2 fun X hX => ?_, fun X hX => ?_, hr⟩
  · obtain ⟨N, hN, hsub, -⟩ := hloc X hX
    exact mem_of_superset hN hsub
  · obtain ⟨N, -, -, hs⟩ := hloc X hX
    exact hs.contMDiffWithinAt

end FrameRep

end ChernSimons.Universal

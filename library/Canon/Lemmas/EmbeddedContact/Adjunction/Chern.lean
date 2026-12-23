/-
The relative Chern number of a holomorphic curve and its tangencies to the Reeb field.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.FlowBox
import Canon.Lemmas.EmbeddedContact.Adjunction.SurfaceField
import Canon.Lemmas.EmbeddedContact.Adjunction.TubeFrame
import Canon.Lemmas.EmbeddedContact.Adjunction.VerticalCurves
import Canon.Lemmas.EmbeddedContact.Index.ChernNumber
import Canon.Lemmas.FloerApplications.Taubes.Frames.ContactPlanes
import Canon.Lemmas.FloerApplications.Taubes.Frames.Punctures
import Canon.Lemmas.FloerApplications.Taubes.Frames.TangentFields
import Canon.Lemmas.FloerApplications.Taubes.Surface.FieldTurns
import Canon.Lemmas.FloerApplications.Taubes.Surface.SmoothField

/-!
# The relative Chern number by tangencies

The contact part of the derivative of a holomorphic curve along a vector field on the surface is a
section of the contact planes.  It vanishes where the curve is tangent to the cylinder over a
trajectory of the Reeb field, and its turns round the punctures are those of the field and of the
ends of the curve.  So it gives the relative Chern number.

## Main results

* `EmbeddedContact.HasRelativeChernNumber.exists_eq_sum_sub`: by tangencies and a vector field.
* `EmbeddedContact.HasRelativeChernNumber.exists_hasCurveIndex`: by tangencies and the index.
-/

open Complex Filter Manifold3 Set Topology
open BorderedFloer.Strips.Adjunction (HasOrder hasOrder_zero_of_ne)
open FarFloer.Taubes (curveDeriv fieldInChart contactPart)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- A vector on which the form vanishes has no component in the plane. -/
theorem planeCoord_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : E [⋀^Fin 2]→L[ℝ] ℝ} {v : E} (h : ∀ w, η ![v, w] = 0) (L : E →L[ℝ] E) (w : E) :
    planeCoord η L w v = 0 := by
  rw [planeCoord_apply, form_swap η v w, h, h, neg_zero, zero_div]
  rfl

/-- The form vanishes on a vector that has no component in the plane. -/
theorem IsComplexPlane.form_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] ℝ} {η : E [⋀^Fin 2]→L[ℝ] ℝ} {L : E →L[ℝ] E} {R w v : E}
    (h : IsComplexPlane A η L R) (hw : A w = 0) (hw0 : w ≠ 0) (hv : planeCoord η L w v = 0)
    (x : E) : η ![v, x] = 0 := by
  have h1 : v + (-A v) • R = 0 := by
    by_contra h1
    exact h.planeCoord_ne_zero hw hw0 (by simp [h.apply_reeb]) h1
      (by rw [map_add, map_smul, h.planeCoord_reeb, hv, smul_zero, add_zero])
  rw [← h.form_add_smul, h1]
  exact η.map_coord_zero (0 : Fin 2) rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x}
  {u : Parametrisation M} {z : u.Domain}

/-- The contact part of the derivative is complex linear. -/
theorem frameCoord_projDeriv (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hz : u.IsHolomorphicAt α J z)
    (hψ : α (u.map z).2 (fun _ => ψ (u.map z).2) = 0 ∧ ψ (u.map z).2 ≠ 0) (h : ℂ) :
    frameCoord α J ψ (u.map z).2 (u.projDeriv z h) =
      h * frameCoord α J ψ (u.map z).2 (u.projDeriv z 1) := by
  let F : ℂ →L[ℝ] ℂ := (planeCoord (E := EuclideanSpace ℝ (Fin 3))
    (Manifold.extDeriv (𝓡 3) α (u.map z).2) (J (u.map z).2) (ψ (u.map z).2)).comp (u.projDeriv z)
  have hF (h : ℂ) : frameCoord α J ψ (u.map z).2 (u.projDeriv z h) = F h := frameCoord_eq ..
  have h1 : F I = I * F 1 := by
    have h2 := complexStructure_curveDeriv (isStableStructure_of_isContactForm hα hJ) hz 1
    rw [mul_one] at h2
    rw [← hF, ← hF, ← frameCoord_smul_reebVector_add hα hJ hψ (u.heightDeriv z 1)]
    exact congrArg (frameCoord α J ψ (u.map z).2) (congrArg Prod.snd h2).symm
  have h2 : F (h.re • 1 + h.im • I) = (h.re • 1 + h.im • I) * F 1 := by
    rw [map_add, map_smul, map_smul, h1]
    simp only [real_smul]
    ring
  rw [hF, hF]
  simpa using h2

/-- The contact part of the derivative in a chart. -/
theorem exists_contactDeriv_mul_eq (hu : u.IsCurve α J) (hz : z ∈ u.interior) {z₀ : u.Domain}
    (hz₀ : z ∈ (chartAt ℂ z₀).source) :
    ∃ d : ℂ, d ≠ 0 ∧ (∀ X, fieldInChart u X z₀ (chartAt ℂ z₀ z) = d * X z) ∧
      ∀ ψ h, contactDeriv α J ψ u z₀ (chartAt ℂ z₀ z) (d * h) =
        frameCoord α J ψ (u.map z).2 (u.projDeriv z h) := by
  obtain ⟨-, hT, -, hD, hm, -⟩ := hu
  obtain ⟨d, hd, h1⟩ := FarFloer.Taubes.exists_hasMFDerivAt_chart hz₀
  have hI : IsOpen u.interior := u.punctures.finite_toSet.isClosed.isOpen_compl
  let c := chartAt ℂ z₀
  let V (ζ : ℂ) : M := (u.map (c.symm ζ)).2
  have hV : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) V (c z) := by
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun y => (u.map y).2) (c.symm (c z)) := by
      rw [c.left_inv hz₀]
      exact contMDiffAt_snd.comp z (hm.contMDiffAt (hI.mem_nhds hz))
    exact (h2.comp (c z) ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := z₀)).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hz₀)))).mdifferentiableAt (by simp)
  have h2 : (fun y => (u.map y).2) =ᶠ[𝓝 z] V ∘ c := by
    filter_upwards [c.open_source.mem_nhds hz₀] with y hy
    simp only [V, Function.comp_apply, c.left_inv hy]
  have h3 := (hV.hasMFDerivAt.comp z h1).congr_of_eventuallyEq h2
  refine ⟨d, hd, fun X => ?_, fun ψ h => ?_⟩
  · rw [fieldInChart, c.left_inv hz₀]
    exact DFunLike.congr_fun h1.mfderiv (X z)
  · have h4 : u.projDeriv z h = (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) V (c z)) (d * h) := DFunLike.congr_fun h3.mfderiv h
    rw [h4, contactDeriv, c.left_inv hz₀]

/-- In a chart the contact part of the derivative is complex linear. -/
theorem contactDeriv_eq_mul (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hu : u.IsCurve α J) (hz : z ∈ u.interior) {z₀ : u.Domain} (hz₀ : z ∈ (chartAt ℂ z₀).source)
    (hψ : α (u.map z).2 (fun _ => ψ (u.map z).2) = 0 ∧ ψ (u.map z).2 ≠ 0) (k : ℂ) :
    contactDeriv α J ψ u z₀ (chartAt ℂ z₀ z) k =
      k * contactDeriv α J ψ u z₀ (chartAt ℂ z₀ z) 1 := by
  obtain ⟨d, hd, -, h2⟩ := exists_contactDeriv_mul_eq hu hz hz₀
  have h3 := frameCoord_projDeriv hα hJ (hu.2.2.2.2.2.1 z hz) hψ
  rw [← mul_inv_cancel₀ hd, h2, ← mul_inv_cancel_left₀ hd k, h2, h3, h3 d⁻¹]
  field_simp

/-- The contact part of the derivative along a vector field, in a chart. -/
theorem frameCoord_projDeriv_field (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hu : u.IsCurve α J) (hz : z ∈ u.interior) {z₀ : u.Domain} (hz₀ : z ∈ (chartAt ℂ z₀).source)
    (hψ : α (u.map z).2 (fun _ => ψ (u.map z).2) = 0 ∧ ψ (u.map z).2 ≠ 0) (X : u.Domain → ℂ) :
    frameCoord α J ψ (u.map z).2 (u.projDeriv z (X z)) =
      fieldInChart u X z₀ (chartAt ℂ z₀ z) * contactDeriv α J ψ u z₀ (chartAt ℂ z₀ z) 1 := by
  obtain ⟨d, -, h1, h2⟩ := exists_contactDeriv_mul_eq hu hz hz₀
  rw [← h2, ← h1, contactDeriv_eq_mul hα hJ hu hz hz₀ hψ]

/-- Where the contact part of the derivative vanishes, the curve is tangent to the cylinder over a
trajectory of the Reeb field. -/
theorem isVerticalAt_of_frameCoord_eq_zero (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hz : u.IsHolomorphicAt α J z)
    (hψ : α (u.map z).2 (fun _ => ψ (u.map z).2) = 0 ∧ ψ (u.map z).2 ≠ 0)
    (h : frameCoord α J ψ (u.map z).2 (u.projDeriv z 1) = 0) : IsVerticalAt α u z := by
  obtain ⟨A, hA, hP⟩ := exists_isComplexPlane_reebVector hα hJ (u.map z).2
  refine fun k => hP.form_eq_zero ((hA _).symm.trans hψ.1) hψ.2 ((frameCoord_eq ..).symm.trans ?_)
  rw [frameCoord_projDeriv hα hJ hz hψ, h, mul_zero]

/-- Where the curve is tangent to the cylinder over a trajectory of the Reeb field, the contact
part of the derivative vanishes. -/
theorem IsVerticalAt.contactDeriv_eq_zero (h : IsVerticalAt α u z) (hu : u.IsCurve α J)
    (hz : z ∈ u.interior) {z₀ : u.Domain} (hz₀ : z ∈ (chartAt ℂ z₀).source) (k : ℂ) :
    contactDeriv α J ψ u z₀ (chartAt ℂ z₀ z) k = 0 := by
  obtain ⟨d, hd, -, h2⟩ := exists_contactDeriv_mul_eq hu hz hz₀
  rw [← mul_inv_cancel_left₀ hd k, h2, frameCoord_eq]
  exact planeCoord_eq_zero (E := EuclideanSpace ℝ (Fin 3)) (h (d⁻¹ * k)) _ _

/-- **Tangencies have orders** and are isolated, unless the curve is the cylinder over a closed
orbit. -/
theorem Parametrisation.IsCurve.exists_hasContactOrder [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J)
    (h : ¬ IsOrbitCylinder α u) (hz : z ∈ u.interior) :
    (∃ m : ℕ, HasContactOrder α J u z m) ∧ ∀ᶠ y in 𝓝[≠] z, ¬ IsVerticalAt α u y := by
  obtain ⟨j, l, W, Q, hb, -, hv, -, ho⟩ := hu.exists_isFlowBoxCurve hα hJ hz
  have hs := (chartAt ℂ z).open_source.mem_nhds (mem_chart_source ℂ z)
  rcases hb.exists_hasOrder with h1 | ⟨m, hm⟩
  · refine absurd (hu.isOrbitCylinder hα hJ hz ?_) h
    filter_upwards [((chartAt ℂ z).continuousAt (mem_chart_source ℂ z)).eventually (h1.and hv), hs]
      with y h2 h3
    exact (chartAt ℂ z).left_inv h3 ▸ h2.2.2 h2.1
  · refine ⟨⟨m, (ho m).2 hm⟩, ?_⟩
    filter_upwards [(tendsto_chartAt z).eventually
      (hm.eventually_ne_zero.and (nhdsWithin_le_nhds hv)), nhdsWithin_le_nhds hs] with y h2 h3 h4
    rw [← (chartAt ℂ z).left_inv h3] at h4
    exact h2.1 (by rw [h2.2.1 h4, zero_apply])

/-- The Reeb component does not change the coordinates of a vector. -/
theorem frameCoord_contactPart (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    frameCoord α J ψ (u.map z).2 (contactPart α u z w).2 = frameCoord α J ψ (u.map z).2 w.2 := by
  obtain ⟨A, -, hP⟩ := exists_isComplexPlane_reebVector hα hJ (u.map z).2
  rw [frameCoord_eq, frameCoord_eq]
  refine (map_sub _ _ _).trans ((congrArg _ ((map_smul _ _ _).trans ?_)).trans (sub_zero _))
  exact (congrArg _ (hP.planeCoord_reeb _)).trans (smul_zero _)

/-- Near a puncture the section of the planes is a frame along the surface. -/
theorem HasRelativeChernNumber.eventually_frame {c : ℤ} (hc : HasRelativeChernNumber α ψ u c)
    {p : u.Domain} (hp : p ∈ u.punctures) : ∀ᶠ z in 𝓝[≠] p, z ∈ u.interior ∧
      α (u.map z).2 (fun _ => ψ (u.map z).2) = 0 ∧ ψ (u.map z).2 ≠ 0 := by
  obtain ⟨⟨-, -, hT, -⟩, s, K, hK, hKi, -, hk, hψ, Z, hZ, -⟩ := hc
  filter_upwards [nhdsNE_le_cofinite p u.punctures.finite_toSet.compl_mem_cofinite,
    nhdsNE_le_cofinite p Z.finite_toSet.compl_mem_cofinite,
    nhdsWithin_le_nhds (hK.isClosed.isOpen_compl.mem_nhds fun h => hKi h hp)] with z hz hzZ hzK
  rw [← hψ z ⟨hz, hzK⟩]
  exact ⟨hz, hk z hz, fun h => hzZ (hZ ▸ ⟨hz, h⟩)⟩

/-- **The relative Chern number** of a curve by its tangencies to the cylinders over trajectories of
the Reeb field. -/
theorem HasRelativeChernNumber.exists_eq_sum_sub [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J)
    (h : ¬ IsOrbitCylinder α u) {σ : u.Domain → ℤˣ} {l : u.Domain → ℤ} {X : u.Domain → ℂ}
    (hX : FarFloer.Taubes.IsSurfaceField u σ l X) {c : ℤ} (hc : HasRelativeChernNumber α ψ u c)
    {w : u.Domain → ℤ} (hw : ∀ p ∈ u.punctures, HasEndWinding α J ψ u p (w p)) :
    ∃ (Z : Finset u.Domain) (m : u.Domain → ℕ), ↑Z = {z ∈ u.interior | IsVerticalAt α u z} ∧
      (∀ z ∈ Z, HasContactOrder α J u z (m z)) ∧
      c = ∑ z ∈ Z, (m z : ℤ) - ∑ p ∈ u.punctures, ((σ p : ℤ) * l p + w p) := by
  have hu' := hu
  obtain ⟨hC, hT, -, hD, hm, hh, -⟩ := hu
  have : IsManifold 𝓘(ℝ, ℂ) ∞ u.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real u.Domain
  have hI : IsOpen u.interior := u.punctures.finite_toSet.isClosed.isOpen_compl
  have ho := fun z (hz : z ∈ u.interior) => hu'.exists_hasContactOrder hα hJ h hz
  choose! m hmo using fun z hz => (ho z hz).1
  have hf : {z ∈ u.interior | IsVerticalAt α u z}.Finite := by
    by_contra hf
    obtain ⟨z, -, hz⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hf isCompact_univ
      (subset_univ _)
    rw [accPt_iff_frequently_nhdsNE] at hz
    refine hz ?_
    by_cases hzI : z ∈ u.interior
    · exact (ho z hzI).2.mono fun y h1 h2 => h1 h2.2
    · filter_upwards [(tendsto_chartAt z).eventually (hw z (not_not.1 hzI)).eventually_ne_zero,
        nhdsWithin_le_nhds ((chartAt ℂ z).open_source.mem_nhds (mem_chart_source ℂ z))]
        with y h1 h2 h3
      exact h1 (h3.2.contactDeriv_eq_zero hu' h3.1 h2 _)
  let η (z : u.Domain) : ℝ × EuclideanSpace ℝ (Fin 3) := curveDeriv u z (X z)
  let s (z : u.Domain) : EuclideanSpace ℝ (Fin 3) := (contactPart α u z (η z)).2
  have hs : FarFloer.Taubes.IsSmoothAlong u (fun z => contactPart α u z (η z)) u.interior :=
    (FarFloer.Taubes.isLineField_contactPart hα hJ).isSmoothAlong hI subset_rfl
      (FarFloer.Taubes.isSmoothAlong_curveDeriv hI hm hX.contMDiffOn)
  have hsψ (ψ : (x : M) → TangentSpace (𝓡 3) x) (z : u.Domain) :
      frameCoord α J ψ (u.map z).2 (s z) = frameCoord α J ψ (u.map z).2 (u.projDeriv z (X z)) :=
    frameCoord_contactPart hα hJ _
  have hsk (z : u.Domain) : α (u.map z).2 (fun _ => s z) = 0 := by
    refine (Ends.contactCovector_apply _ _).symm.trans ?_
    simp only [s, FarFloer.Taubes.contactPart_apply, map_sub, map_smul,
      (FarFloer.Taubes.isComplexPlane hα hJ (u.map z).2).apply_reeb, smul_eq_mul, mul_one, sub_self]
  have hX0 {z z₀ : u.Domain} (hz : z ∈ u.interior) (hz₀ : z ∈ (chartAt ℂ z₀).source) :
      fieldInChart u X z₀ (chartAt ℂ z₀ z) ≠ 0 := by
    obtain ⟨d, hd, h1, -⟩ := exists_contactDeriv_mul_eq hu' hz hz₀
    rw [h1]
    exact mul_ne_zero hd (hX.ne_zero z hz)
  have hsc {φ : (x : M) → TangentSpace (𝓡 3) x} {z : u.Domain} {ζ : ℂ}
      (hζ : ζ ∈ (chartAt ℂ z).target) (hζI : (chartAt ℂ z).symm ζ ∈ u.interior)
      (hφ : α (u.map ((chartAt ℂ z).symm ζ)).2 (fun _ => φ (u.map ((chartAt ℂ z).symm ζ)).2) = 0 ∧
        φ (u.map ((chartAt ℂ z).symm ζ)).2 ≠ 0) :
      frameCoord α J φ (u.map ((chartAt ℂ z).symm ζ)).2 (s ((chartAt ℂ z).symm ζ)) =
        fieldInChart u X z ζ * contactDeriv α J φ u z ζ 1 := by
    rw [hsψ, frameCoord_projDeriv_field hα hJ hu' hζI ((chartAt ℂ z).map_target hζ) hφ,
      (chartAt ℂ z).right_inv hζ]
  classical
  refine ⟨hf.toFinset, m, hf.coe_toFinset, fun z hz => hmo z (hf.mem_toFinset.1 hz).1, ?_⟩
  have h1 := hc.eq_sum hα hJ (s := s) (Z := hf.toFinset) (n := fun z => if z ∈ u.punctures then
    -(σ z * l z + w z) else m z) ?_ (hs.2.continuousOn.mono sdiff_subset) (fun z _ => hsk z)
      (fun z hz h0 => ?_) (fun z hz => ?_) fun p hp => ?_
  · rw [h1, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun z hz => if_neg (hf.mem_toFinset.1 hz).1
    · exact Finset.sum_congr rfl fun z hz => if_pos hz
  · rw [hf.coe_toFinset]
    exact fun z hz => hz.1
  · obtain ⟨φ, hφ, hφ0, -⟩ := exists_localFrame hα hJ (u.map z).2
    have h2 := (hsψ φ z).symm.trans (congrArg (frameCoord α J φ (u.map z).2) h0)
    rw [frameCoord_projDeriv hα hJ (hh z hz.1) ⟨hφ _, hφ0⟩, frameCoord_eq φ _ 0, map_zero] at h2
    exact hz.2 (by
      rw [hf.coe_toFinset]
      exact ⟨hz.1, isVerticalAt_of_frameCoord_eq_zero hα hJ (hh z hz.1) ⟨hφ _, hφ0⟩
        ((mul_eq_zero.1 h2).resolve_left (hX.ne_zero z hz.1))⟩)
  · have hzI := (hf.mem_toFinset.1 hz).1
    obtain ⟨φ, hφ, hφk, hφs, hφo⟩ := hmo z hzI
    refine ⟨φ, hφ, hφk, hφs, ?_⟩
    rw [if_neg (c := z ∈ u.punctures) hzI]
    have h2 : HasOrder (fieldInChart u X z) (chartAt ℂ z z) 0 := by
      refine hasOrder_zero_of_ne ?_ (hX0 hzI (mem_chart_source ℂ z))
      have h3 := (chartAt ℂ z).symm.isOpen_inter_preimage hI
      filter_upwards [h3.mem_nhds ⟨mem_chart_target ℂ z, by
        rwa [mem_preimage, (chartAt ℂ z).left_inv (mem_chart_source ℂ z)]⟩] with ζ hζ
      exact (hX.contDiffOn z).continuousOn.continuousAt (h3.mem_nhds hζ)
    have h3 : ContinuousAt (fun z => (u.map z).2) z :=
      continuousAt_snd.comp (hm.continuousOn.continuousAt (hI.mem_nhds hzI))
    have h4 : ∀ᶠ y in 𝓝 (u.map z).2, φ y ≠ 0 :=
      eventually_ne_zero (f := id) hφs.continuousAt (hφ _ rfl).2
    refine ((zero_add (m z : ℤ)) ▸ h2.mul hφo).congr (nhdsWithin_le_nhds ?_)
    filter_upwards [(chartAt ℂ z).open_target.mem_nhds (mem_chart_target ℂ z),
      ((chartAt ℂ z).tendsto_symm (mem_chart_source ℂ z)).eventually
        ((h3.eventually (hφk.and h4)).and (hI.mem_nhds hzI))] with ζ hζ h5
    exact hsc hζ h5.2 h5.1
  · rw [if_pos hp]
    have h2 := ((FarFloer.Taubes.hasOrder_endTurn (v := u) (p := p) (σ p) (l p)).mul
      (hw p hp)).const_mul (c := -(2 * Real.pi * (σ p : ℤ))) (by
        simp [Real.pi_ne_zero])
    rw [neg_add]
    refine h2.congr ?_
    filter_upwards [nhdsWithin_le_nhds ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)),
      (tendsto_chartAt_symm p).eventually
        ((hc.eventually_frame hp).and (hX.eventually_eq p hp)), self_mem_nhdsWithin] with ζ hζ h3 h4
    have h5 := contactDeriv_eq_mul hα hJ hu' h3.1.1 ((chartAt ℂ p).map_target hζ) h3.1.2
      (ζ - chartAt ℂ p p)
    rw [(chartAt ℂ p).right_inv hζ] at h5
    have h6 : FarFloer.Taubes.endCoordinateDeriv u p (σ p) ((chartAt ℂ p).symm ζ)
        (X ((chartAt ℂ p).symm ζ)) = -(((σ p : ℤ) : ℂ) / (2 * Real.pi)) *
          (ζ - chartAt ℂ p p)⁻¹ * fieldInChart u X p ζ := by
      rw [FarFloer.Taubes.endCoordinateDeriv, (chartAt ℂ p).right_inv hζ]
      rfl
    have h7 : ((σ p : ℤ) : ℂ) * (σ p : ℤ) = 1 := by
      rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
    have h8 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have h9 : ζ - chartAt ℂ p p ≠ 0 := sub_ne_zero.2 h4
    rw [hsc hζ h3.1.1 h3.1.2, h5, ← h3.2, h6]
    field_simp
    linear_combination -(fieldInChart u X p ζ * contactDeriv α J ψ u p ζ 1) * h7

/-- **The relative Chern number** of a curve by its index, its tangencies and its ends. -/
theorem HasRelativeChernNumber.exists_hasCurveIndex [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (hu : u.IsCurve α J) (h : ¬ IsOrbitCylinder α u)
    {σ : u.Domain → ℤˣ} {C : u.Domain → Set M} {a : u.Domain → ℕ} {i : u.Domain → ℤ}
    (hi : ∀ p ∈ u.punctures, u.IsEnd α p (σ p) (C p) (a p) ∧
      HasOrbitIndex α J ψ (C p) (a p) (i p)) {c : ℤ} (hc : HasRelativeChernNumber α ψ u c)
    {w : u.Domain → ℤ} (hw : ∀ p ∈ u.punctures, HasEndWinding α J ψ u p (w p)) :
    ∃ (ind : ℤ) (Z : Finset u.Domain) (m : u.Domain → ℕ), HasCurveIndex α J u ind ∧
      ↑Z = {z ∈ u.interior | IsVerticalAt α u z} ∧ (∀ z ∈ Z, HasContactOrder α J u z (m z)) ∧
      c = ind - ∑ z ∈ Z, (m z : ℤ) + ∑ p ∈ u.punctures, (w p - σ p * i p) := by
  obtain ⟨hu1, hu2, hu3, hu4, -⟩ := id hu
  obtain ⟨l, X, hX⟩ := exists_isSurfaceField (FarFloer.Taubes.punctures_nonempty hα hJ hu) σ
  obtain ⟨Z, m, hZ, hm, hcZ⟩ := hc.exists_eq_sum_sub hα hJ hu h hX hw
  refine ⟨_, Z, m, ⟨ψ, σ, C, a, l, i, X, c, hψ, hψα, hi, hX, hc, rfl⟩, hZ, hm, ?_⟩
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hcZ ⊢
  linarith

/-- The critical points of a curve are tangencies. -/
theorem isVerticalAt_of_curveDeriv_eq_zero (h : curveDeriv u z = 0) : IsVerticalAt α u z := by
  intro k w
  have h1 : u.projDeriv z k = 0 := congrArg (fun L => (L k).2) h
  rw [h1]
  exact (Manifold.extDeriv (𝓡 3) α (u.map z).2).map_coord_zero 0 rfl

end EmbeddedContact

/-
Cylinders over closed orbits are regular.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Basic
import Canon.Lemmas.EmbeddedContact.Regular.CylinderOperator
import Canon.Lemmas.FloerApplications.Taubes.Frames.AdaptedTube
import Canon.Lemmas.FloerApplications.Taubes.Frames.SmoothSections
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.WholeCylinder
import Canon.Lemmas.FloerApplications.Taubes.Orientation.OrbitFrame
import Canon.Lemmas.FloerApplications.Taubes.Signs.Reparametrisation

/-!
# The cylinder over a closed orbit is regular

In the frame of the normal planes given by a section of the contact planes, admitted normal sections
and admitted forms of type `(0,1)` along the cylinder over a closed orbit are functions on the
cylinder, and the normal operator is a Cauchy-Riemann operator with a potential that does not depend
on the height.  So it has exactly one admitted solution for each admitted right-hand side.

## Main results

* `EmbeddedContact.IsOrbitCylinder.existsUnique_normalOperator_eq`
-/

open Canon.Models.RiemannSphereOnePoint Complex FarFloer.Taubes Manifold3 Set Topology
open EmbeddedContact.StandardTube (contMDiffAt_of_coe)
open FarFloer.Taubes.TwistCylinder (contDiffAt_toCoordinate contDiff_comp_expPoint
  contMDiffAt_coe_comp expPoint expPoint_log expPoint_ne_zero norm_expPoint norm_toCoordinate_le
  periodic_comp_expPoint toCoordinate toCoordinate_expPoint toCoordinate_zero)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {γ : ℝ → M} {T : ℝ}

attribute [local instance] sphereChartedSpace

/-- The length of a complex multiple. -/
theorem metricLength_complexLine (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (x : M)
    (e : ℝ × Space) (c : ℂ) :
    metricLength α J x (complexLine α J x e c) = ‖c‖ * metricLength α J x e := by
  have h1 : metricForm α J x (complexLine α J x e c) (complexLine α J x e c) =
      normSq c * metricForm α J x e e := by
    have h2 (w : ℝ × Space) : metricForm α J x (complexLine α J x e c) w =
        c.re * metricForm α J x e w + c.im * metricForm α J x (complexStructure α J x e) w := by
      rw [metricForm_comm hα hJ, complexLine_apply, map_add, map_smul, map_smul,
        metricForm_comm hα hJ x w, metricForm_comm hα hJ x w, smul_eq_mul, smul_eq_mul]
    rw [h2, complexLine_apply, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      metricForm_complexStructure_self hα hJ, metricForm_complexStructure hα hJ,
      metricForm_comm hα hJ x (complexStructure α J x e), metricForm_complexStructure_self hα hJ,
      normSq_apply]
    simp only [smul_eq_mul]
    ring
  rw [metricLength, h1, Real.sqrt_mul (normSq_nonneg c), ← Complex.norm_def]
  rfl

section Sections

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
  (hψα : ∀ x, α x (fun _ => ψ x) = 0) (hγ : IsReebOrbit α γ T)
  (hψ1 : ∀ y ∈ range γ, Manifold.extDeriv (𝓡 3) α y ![ψ y, J y (ψ y)] = 1)

include hα hJ hψα hψ1 in
/-- The length of a multiple of the section. -/
theorem metricLength_frame (w c : ℂ) :
    metricLength α J ((orbitCylinder γ T).map (w : OnePoint ℂ)).2
      (complexLine α J ((orbitCylinder γ T).map (w : OnePoint ℂ)).2
        (0, ψ ((orbitCylinder γ T).map (w : OnePoint ℂ)).2) c) = ‖c‖ := by
  have hx : ((orbitCylinder γ T).map (w : OnePoint ℂ)).2 ∈ range γ := mem_range_self _
  refine (metricLength_complexLine hα hJ _ _ c).trans ?_
  set x := ((orbitCylinder γ T).map (w : OnePoint ℂ)).2
  have h1 : contactCovector α x (ψ x) = 0 := (contactCovector_apply x _).trans (hψα x)
  have h2 : metricForm α J x (0, ψ x) (0, ψ x) = 1 := by
    refine (metricForm_apply x _ _).trans ?_
    rw [h1, mul_zero, zero_add, zero_add]
    exact hψ1 x hx
  rw [metricLength, h2, Real.sqrt_one, mul_one]

/-- A function on the cylinder as a function on the sphere, zero at the punctures. -/
def sphereFunction (F : CylinderField) (x : OnePoint ℂ) : ℂ := x.elim 0 (toCoordinate F)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Functions on the punctured plane with the bounds of sections are admitted on the cylinder. -/
theorem comp_expPoint_mem_cylinderFields (hT : 0 < T) {f : ℂ → ℂ}
    (hf : ∀ w : ℂ, w ≠ 0 → ContDiffAt ℝ ∞ f w)
    (h1 : ∃ δ > 0, ∃ C : ℝ, ∀ w : ℂ, w ≠ 0 → 0 ≤ ((orbitCylinder γ T).map (w : OnePoint ℂ)).1 →
      ‖f w‖ ≤ C * Real.exp (-δ * ((orbitCylinder γ T).map (w : OnePoint ℂ)).1))
    (h2 : ∀ ε > 0, ∃ C : ℝ, ∀ w : ℂ, w ≠ 0 → ((orbitCylinder γ T).map (w : OnePoint ℂ)).1 ≤ 0 →
      ‖f w‖ ≤ C * Real.exp (-ε * ((orbitCylinder γ T).map (w : OnePoint ℂ)).1)) :
    (fun s t => f (expPoint s t)) ∈ cylinderFields := by
  have hh (s t : ℝ) : ((orbitCylinder γ T).map (expPoint s t : OnePoint ℂ)).1 = T * s := by
    change T / (2 * Real.pi) * Real.log ‖expPoint s t‖ = _
    rw [norm_expPoint, Real.log_exp]
    field_simp
  obtain ⟨δ, hδ, C, hC⟩ := h1
  refine ⟨contDiff_comp_expPoint hf, periodic_comp_expPoint f,
    ⟨δ * T, mul_pos hδ hT, C, fun s hs t => ?_⟩, fun ε hε => ?_⟩
  · have h := hC _ (expPoint_ne_zero s t) ((hh s t).symm ▸ mul_nonneg hT.le hs)
    rwa [hh, ← mul_assoc, neg_mul] at h
  · obtain ⟨C, hC⟩ := h2 (ε / T) (div_pos hε hT)
    refine ⟨C, fun s hs t => ?_⟩
    have h := hC _ (expPoint_ne_zero s t) ((hh s t).symm ▸ mul_nonpos_of_nonneg_of_nonpos hT.le hs)
    rwa [hh, ← mul_assoc, neg_mul, div_mul_cancel₀ _ hT.ne'] at h

variable (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))

include hα hJ hγ hψ in
/-- The section is smooth along the cylinder. -/
theorem isSmoothAlong_frame : IsSmoothAlong (orbitCylinder γ T)
    (fun z => (0, ψ ((orbitCylinder γ T).map z).2)) (orbitCylinder γ T).interior :=
  ⟨contMDiffOn_const, hψ.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn
    (isCurve_orbitCylinder hα hJ hγ).1.2.2.2.2.1)⟩

include hα hJ hψα hγ hψ1 hψ

/-- Functions on the cylinder give normal sections. -/
theorem frameSection_mem_normalSections {F : CylinderField} (hF : F ∈ cylinderFields) :
    frameSection α J (orbitCylinder γ T) (fun z => (0, ψ ((orbitCylinder γ T).map z).2))
      (sphereFunction F) ∈ normalSections α J fun _ : Unit => orbitCylinder γ T := by
  intro k
  obtain ⟨hF1, hF2, ⟨δ, hδ, C, hC⟩, hF3⟩ := hF
  have := (isCurve_orbitCylinder hα hJ hγ).1.2.1
  have hU := (orbitCylinder γ T).isOpen_interior
  have hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (sphereFunction F) (orbitCylinder γ T).interior := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hz
    exact (contMDiffAt_of_coe
      (contDiffAt_toCoordinate ⟨hF1, hF2⟩ hw).contMDiffAt).contMDiffWithinAt
  have hs := IsSmoothAlong.complexLine hα hJ hU hc (isSmoothAlong_frame hα hJ hγ hψ)
  have hh (w : ℂ) : Real.log ‖w‖ / (2 * Real.pi) =
      ((orbitCylinder γ T).map (w : OnePoint ℂ)).1 / T := by
    have h1 : ((orbitCylinder γ T).map (w : OnePoint ℂ)).1 = T / (2 * Real.pi) * Real.log ‖w‖ := rfl
    have := hγ.1.ne'
    rw [h1]
    field_simp
  refine ⟨fun z hz => ?_, hs.1, hs.2, fun z hz => ?_, ⟨δ / T, div_pos hδ hγ.1, C, fun z hz h => ?_⟩,
    fun ε hε => ?_⟩
  · have h1 : sphereFunction F z = 0 := by
      rcases mem_punctures_orbitCylinder.1 hz with rfl | rfl
      · rfl
      · exact toCoordinate_zero F
    exact (congrArg _ h1).trans (map_zero _)
  · obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hz
    exact normalPart_complexLine_frame hα hγ hw hJ hψα _
  · obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hz
    refine (metricLength_frame hα hJ hψα hψ1 w _).trans_le ?_
    have h1 := norm_toCoordinate_le (P := fun S => 0 ≤ S) hC hw (hh w ▸ div_nonneg h hγ.1.le)
    refine h1.trans_eq (congrArg (C * Real.exp ·) ?_)
    rw [hh]
    ring
  · obtain ⟨C, hC⟩ := hF3 (ε * T) (mul_pos hε hγ.1)
    refine ⟨C, fun z hz h => ?_⟩
    obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hz
    refine (metricLength_frame hα hJ hψα hψ1 w _).trans_le ?_
    have h1 := norm_toCoordinate_le (P := fun S => S ≤ 0) hC hw
      (hh w ▸ div_nonpos_of_nonpos_of_nonneg h hγ.1.le)
    refine h1.trans_eq (congrArg (C * Real.exp ·) ?_)
    rw [hh, neg_mul, neg_mul, mul_assoc, mul_div_cancel₀ _ hγ.1.ne']

/-- Normal sections with the bounds of the admitted ones are functions on the cylinder. -/
theorem exists_mem_cylinderFields {ζ : (orbitCylinder γ T).Domain → ℝ × Space}
    (hζ : IsSmoothAlong (orbitCylinder γ T) ζ (orbitCylinder γ T).interior)
    (hn : ∀ z ∈ (orbitCylinder γ T).interior, normalPart α J (orbitCylinder γ T) z (ζ z) = ζ z)
    (h1 : ∃ δ > 0, ∃ C : ℝ, ∀ z ∈ (orbitCylinder γ T).interior, 0 ≤ ((orbitCylinder γ T).map z).1 →
      metricLength α J ((orbitCylinder γ T).map z).2 (ζ z) ≤
        C * Real.exp (-δ * ((orbitCylinder γ T).map z).1))
    (h2 : ∀ ε > 0, ∃ C : ℝ, ∀ z ∈ (orbitCylinder γ T).interior, ((orbitCylinder γ T).map z).1 ≤ 0 →
      metricLength α J ((orbitCylinder γ T).map z).2 (ζ z) ≤
        C * Real.exp (-ε * ((orbitCylinder γ T).map z).1)) :
    ∃ F ∈ cylinderFields, ∀ w : ℂ, w ≠ 0 → ζ (w : OnePoint ℂ) =
      complexLine α J ((orbitCylinder γ T).map (w : OnePoint ℂ)).2
        (0, ψ ((orbitCylinder γ T).map (w : OnePoint ℂ)).2) (toCoordinate F w) := by
  have := (isCurve_orbitCylinder hα hJ hγ).1.2.1
  have hU := (orbitCylinder γ T).isOpen_interior
  have hmem {w : ℂ} (hw : w ≠ 0) : (w : OnePoint ℂ) ∈ (orbitCylinder γ T).interior :=
    mem_interior_orbitCylinder.2 ⟨w, hw, rfl⟩
  have hone (x : M) (e : ℝ × Space) : complexLine α J x e 1 = e := by simp [complexLine_apply]
  have hψ0 (w : ℂ) : ((0, ψ ((orbitCylinder γ T).map (w : OnePoint ℂ)).2) : ℝ × Space) ≠ 0 :=
      fun h => by
    have h1 := metricLength_frame (J := J) (T := T) hα hJ hψα hψ1 w 1
    rw [hone, h, metricLength, map_zero, Real.sqrt_zero, norm_one] at h1
    exact zero_ne_one h1
  let f (w : ℂ) : ℂ := quotientMap α J ((orbitCylinder γ T).map (w : OnePoint ℂ)).2
    (0, ψ ((orbitCylinder γ T).map (w : OnePoint ℂ)).2) (ζ (w : OnePoint ℂ))
  have hf {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ f w :=
    (contMDiffAt_coe_comp ((IsSmoothAlong.contMDiffOn_quotientMap hα hJ hU
      (isSmoothAlong_frame hα hJ hγ hψ) (fun z hz => by
        obtain ⟨w, -, rfl⟩ := mem_interior_orbitCylinder.1 hz
        exact hψ0 w) hζ).contMDiffAt (hU.mem_nhds (hmem hw)))).contDiffAt
  have hζf {w : ℂ} (hw : w ≠ 0) : complexLine α J ((orbitCylinder γ T).map (w : OnePoint ℂ)).2
      (0, ψ ((orbitCylinder γ T).map (w : OnePoint ℂ)).2) (f w) = ζ (w : OnePoint ℂ) := by
    have h3 := normalPart_complexLine_frame hα hγ hw hJ hψα 1
    rw [hone] at h3
    refine (congrArg _ (quotientMap_apply _ _ _)).trans (complexLine_complexQuotient hα hJ
      (isHolomorphicAt_orbitCylinder hJ hγ hw) (fun h => one_ne_zero
        (eq_zero_of_deriv_orbitCylinder hγ hw (congrArg Prod.fst h) (congrArg Prod.snd h)))
      (hψ0 _) h3 (hn _ (hmem hw)))
  have hlen {w : ℂ} (hw : w ≠ 0) : ‖f w‖ = metricLength α J
      ((orbitCylinder γ T).map (w : OnePoint ℂ)).2 (ζ (w : OnePoint ℂ)) := by
    rw [← hζf hw]
    exact (metricLength_frame hα hJ hψα hψ1 w _).symm
  refine ⟨_, comp_expPoint_mem_cylinderFields (γ := γ) hγ.1 (fun w hw => hf hw) ?_ fun ε hε => ?_,
    fun w hw => ?_⟩
  · obtain ⟨δ, hδ, C, hC⟩ := h1
    exact ⟨δ, hδ, C, fun w hw h => (hlen hw).trans_le (hC _ (hmem hw) h)⟩
  · obtain ⟨C, hC⟩ := h2 ε hε
    exact ⟨C, fun w hw h => (hlen hw).trans_le (hC _ (hmem hw) h)⟩
  · rw [toCoordinate, if_neg hw, expPoint_log hw]
    exact (hζf hw).symm

/-- Normal sections are functions on the cylinder. -/
theorem exists_eq_frameSection {η : SectionAlong fun _ : Unit => orbitCylinder γ T}
    (hη : η ∈ normalSections α J fun _ : Unit => orbitCylinder γ T) : ∃ F ∈ cylinderFields,
      η = frameSection α J (orbitCylinder γ T) (fun z => (0, ψ ((orbitCylinder γ T).map z).2))
        (sphereFunction F) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hη ()
  obtain ⟨F, hF, hFη⟩ := exists_mem_cylinderFields hα hJ hψα hγ hψ1 hψ ⟨h1, h2⟩ h3 h4 h5
  refine ⟨F, hF, funext fun _ => funext fun z => ?_⟩
  by_cases hz : z ∈ (orbitCylinder γ T).interior
  · obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hz
    exact hFη w hw
  · have h6 := (frameSection_mem_normalSections hα hJ hψα hγ hψ1 hψ hF ()).1 z (not_not.1 hz)
    exact (h0 z (not_not.1 hz)).trans h6.symm

/-- Forms of type `(0,1)` are functions on the cylinder. -/
theorem exists_apply_eq_complexLine {q : FormAlong fun _ : Unit => orbitCylinder γ T}
    (hq : q ∈ normalTargets α J fun _ : Unit => orbitCylinder γ T) : ∃ G ∈ cylinderFields,
      ∀ w : ℂ, w ≠ 0 → q () (w : OnePoint ℂ) (2 * Real.pi * w) =
        complexLine α J ((orbitCylinder γ T).map (w : OnePoint ℂ)).2
          (0, ψ ((orbitCylinder γ T).map (w : OnePoint ℂ)).2) (toCoordinate G w) := by
  obtain ⟨h0, h1, h2, ⟨δ, hδ, C, hC⟩, h4⟩ := hq ()
  have := (isCurve_orbitCylinder hα hJ hγ).1.2.1
  have hU := (orbitCylinder γ T).isOpen_interior
  have hmem {w : ℂ} (hw : w ≠ 0) : (w : OnePoint ℂ) ∈ (orbitCylinder γ T).interior :=
    mem_interior_orbitCylinder.2 ⟨w, hw, rfl⟩
  -- the value on `1` is smooth
  have hchart (w x : ℂ) : chartValue (fun _ : Unit => orbitCylinder γ T) (k := ()) (q ())
      (w : OnePoint ℂ) x = q () (x : OnePoint ℂ) 1 :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => q () (x : OnePoint ℂ) (L 1))
      (TwistCylinder.mfderiv_chartZero_symm x)
  have hS {w : ℂ} (hw : w ≠ 0) : (chartAt ℂ (w : OnePoint ℂ)).target ∩
      (chartAt ℂ (w : OnePoint ℂ)).symm ⁻¹' (orbitCylinder γ T).interior ∈ 𝓝 w := by
    filter_upwards [isOpen_ne.mem_nhds hw] with x hx
    exact ⟨mem_univ x, hmem hx⟩
  have hq1 : IsSmoothAlong (orbitCylinder γ T) (fun z => q () z 1)
      (orbitCylinder γ T).interior := by
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hz
      exact (contMDiffAt_of_coe (((h1 _ hz).1.contMDiffAt (hS hw)).congr_of_eventuallyEq
        (.of_forall fun x => congrArg Prod.fst (hchart w x).symm))).contMDiffWithinAt
    · obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hz
      exact (contMDiffAt_of_coe (((h1 _ hz).2.contMDiffAt (hS hw)).congr_of_eventuallyEq
        (.of_forall fun x => congrArg (fun e : ℝ × Space => (⟨_, e.2⟩ : TangentBundle (𝓡 3) M))
          (hchart w x).symm))).contMDiffWithinAt
  have hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun x : OnePoint ℂ => (starRingEnd ℂ)
      (2 * Real.pi * chartZero x)) (orbitCylinder γ T).interior := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hz
    have h5 : ContDiffAt ℝ ∞ (fun x : ℂ => conjCLE (2 * Real.pi * x)) w :=
      conjCLE.contDiff.contDiffAt.comp w (contDiffAt_const.mul contDiffAt_id)
    exact (contMDiffAt_of_coe (h5.contMDiffAt.congr_of_eventuallyEq (.of_forall fun x => by
      simp only [chartZero_coe]
      rfl))).contMDiffWithinAt
  have hlen (w : ℂ) (hw : w ≠ 0) : metricLength α J ((orbitCylinder γ T).map (w : OnePoint ℂ)).2
      (curveDeriv (orbitCylinder γ T) (w : OnePoint ℂ) (2 * Real.pi * w)) = T := by
    have h5 := curveDeriv_orbitCylinder hα hγ hw 1
    rw [mul_one, one_re, one_im, mul_one, mul_zero, zero_smul] at h5
    have h6 : metricForm α J ((orbitCylinder γ T).map (w : OnePoint ℂ)).2 (T, 0) (T, 0) =
        T * T := by
      refine (metricForm_apply _ _ _).trans ?_
      rw [map_zero, mul_zero, zero_add]
      exact (congrArg (T * T + ·) (ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2)
        rfl)).trans (add_zero _)
    rw [h5, metricLength, h6, Real.sqrt_mul_self hγ.1.le]
  refine (exists_mem_cylinderFields hα hJ hψα hγ hψ1 hψ
    (ζ := fun x => q () x (2 * Real.pi * chartZero x)) ((hq1.complexLine hα hJ hU hc).congr
      fun z hz => (congrArg (q () z) (mul_one _).symm).trans
        (apply_mul_eq (fun d => (h2 z hz d).2) _ 1)) (fun z hz => (h2 z hz _).1)
    ⟨δ, hδ, C * T, fun z hz h => ?_⟩ fun ε hε => ?_).imp fun G hG => ⟨hG.1, fun w hw => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hz
    have h5 := hC _ hz (2 * Real.pi * w) h
    rw [hlen w hw] at h5
    simp only [chartZero_coe]
    exact h5.trans_eq (mul_right_comm _ _ _)
  · obtain ⟨C, hC⟩ := h4 ε hε
    refine ⟨C * T, fun z hz h => ?_⟩
    obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hz
    have h5 := hC _ hz (2 * Real.pi * w) h
    rw [hlen w hw] at h5
    simp only [chartZero_coe]
    exact h5.trans_eq (mul_right_comm _ _ _)
  · rw [← hG.2 w hw]
    simp only [chartZero_coe]

end Sections

section Equation

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (hγ : IsReebOrbit α γ T)
include hα hJ hγ

/-- The values of the normal operator of the cylinder are forms of type `(0,1)`. -/
theorem normalOperator_orbitCylinder_mul_I {w : ℂ} (hw : w ≠ 0)
    (η : SectionAlong fun _ : Unit => orbitCylinder γ T) (h : ℂ) :
    normalOperator α J (fun _ : Unit => orbitCylinder γ T) 0 η () (w : OnePoint ℂ) (I * h) =
      -complexStructure α J ((orbitCylinder γ T).map (w : OnePoint ℂ)).2
        (normalOperator α J (fun _ : Unit => orbitCylinder γ T) 0 η () (w : OnePoint ℂ) h) :=
  GaugeAnalysis.normalOperator_mul_I (u := fun _ : Unit => orbitCylinder γ T) (k := ()) hα hJ
    (isHolomorphicAt_orbitCylinder hJ hγ hw) (((contDiffOn_structureInChart hα hJ _).contDiffAt
      (extChartAt_target_mem_nhds _)).differentiableAt (by simp)) 0 η h

/-- A form of type `(0,1)` is a value of the normal operator if this holds on one vector field. -/
theorem normalOperator_orbitCylinder_eq {q : FormAlong fun _ : Unit => orbitCylinder γ T}
    (hq : q ∈ normalTargets α J fun _ : Unit => orbitCylinder γ T)
    {η : SectionAlong fun _ : Unit => orbitCylinder γ T}
    (h : ∀ w : ℂ, w ≠ 0 → normalOperator α J (fun _ : Unit => orbitCylinder γ T) 0 η ()
      (w : OnePoint ℂ) (2 * Real.pi * w) = q () (w : OnePoint ℂ) (2 * Real.pi * w)) :
    normalOperator α J (fun _ : Unit => orbitCylinder γ T) 0 η = q := by
  funext k z
  by_cases hz : z ∈ (orbitCylinder γ T).interior
  · obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hz
    ext1 d
    have h1 : d = d / (2 * Real.pi * w) * (2 * Real.pi * w) :=
      (div_mul_cancel₀ d (by simp [hw])).symm
    rw [h1]
    refine (apply_mul_eq (normalOperator_orbitCylinder_mul_I hα hJ hγ hw η) _ _).trans ?_
    rw [h w hw]
    exact (apply_mul_eq (fun d => ((hq ()).2.2.1 _ hz d).2) _ _).symm
  · refine Eq.trans ?_ ((hq ()).1 z (not_not.1 hz)).symm
    have h1 (η : SectionAlong fun _ : Unit => orbitCylinder γ T) :
        normalEquation α J (fun _ : Unit => orbitCylinder γ T) η k z = 0 := if_pos (not_not.1 hz)
    rw [normalOperator, rotateForm, h1, h1, ContinuousLinearMap.comp_zero, add_zero, zero_sub]
    ext1 d
    simp

end Equation

/-- **The cylinder over a closed orbit is regular.** -/
theorem existsUnique_normalOperator_orbitCylinder [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hγ : IsReebOrbit α γ T) {q : FormAlong fun _ : Unit => orbitCylinder γ T}
    (hq : q ∈ normalTargets α J fun _ : Unit => orbitCylinder γ T) :
    ∃! η, η ∈ normalSections α J (fun _ : Unit => orbitCylinder γ T) ∧
      normalOperator α J (fun _ : Unit => orbitCylinder γ T) 0 η = q := by
  obtain ⟨ψ, hψ, hψα, hψ1⟩ := exists_frame_of_mem_reebOrbits hα hn hJ ⟨γ, T, hγ, rfl⟩
  obtain ⟨Ψ, K, hK, hd⟩ := exists_isTube_frame hα hJ hψ hψα hγ.1 hγ.2.1 hγ.2.2.1
    fun t => hψ1 _ (mem_range_self t)
  obtain ⟨G, hG, hqG⟩ := exists_apply_eq_complexLine hα hJ hψα hγ hψ1 hψ hq
  have hS := hK.isTubeStructure.isSymmetricLoop
  obtain ⟨F, ⟨hF, hFG⟩, huniq⟩ := existsUnique_cylinderOperator hS hG
  let v := orbitCylinder γ T
  let e (z : v.Domain) : ℝ × Space := (0, ψ (v.map z).2)
  -- the operator on functions
  have hop (F : CylinderField) (hF : F ∈ cylinderFields) : normalOperator α J (fun _ : Unit => v) 0
      (frameSection α J v e (sphereFunction F)) = q ↔
        cylinderOperator (fun _ => Ends.normalTerm K) F = G := by
    have hF' : IsPeriodicField F := ⟨hF.1, hF.2.1⟩
    have h1 (w : ℂ) (hw : w ≠ 0) : normalOperator α J (fun _ : Unit => v) 0
        (frameSection α J v e (sphereFunction F)) () (w : OnePoint ℂ) (2 * Real.pi * w) =
          complexLine α J (v.map (w : OnePoint ℂ)).2 (e (w : OnePoint ℂ))
            (toCoordinate (cylinderOperator (fun _ => Ends.normalTerm K) F) w) := by
      refine (normalOperator_orbitCylinder hα hγ hw hJ hψα hK hd
        ((contDiffAt_toCoordinate hF' hw).differentiableAt (by simp))).trans ?_
      rw [toCoordinate, if_neg hw]
      refine congrArg (fun f : CylinderField => complexLine α J (v.map (w : OnePoint ℂ)).2
        (e (w : OnePoint ℂ)) (cylinderOperator (fun _ => Ends.normalTerm K) f _ _)) ?_
      exact funext fun s => funext fun t => toCoordinate_expPoint hF.2.1 s t
    constructor
    · intro h
      funext s t
      have hw := expPoint_ne_zero s t
      have h2 := (h1 _ hw).symm.trans ((congrArg (fun f : FormAlong fun _ : Unit => v =>
        f () (expPoint s t : OnePoint ℂ) (2 * Real.pi * expPoint s t)) h).trans (hqG _ hw))
      have h3 := metricLength_frame (T := T) hα hJ hψα hψ1 (expPoint s t)
        (toCoordinate (cylinderOperator (fun _ => Ends.normalTerm K) F) (expPoint s t) -
          toCoordinate G (expPoint s t))
      rw [map_sub, sub_eq_zero.2 h2, metricLength, map_zero, Real.sqrt_zero, eq_comm, norm_eq_zero,
        toCoordinate_expPoint (hF'.cylinderOperator hS).periodic,
        toCoordinate_expPoint hG.2.1] at h3
      exact sub_eq_zero.1 h3
    · intro h
      exact normalOperator_orbitCylinder_eq hα hJ hγ hq fun w hw =>
        (h1 w hw).trans (h ▸ (hqG w hw).symm)
  refine ⟨frameSection α J v e (sphereFunction F),
    ⟨frameSection_mem_normalSections hα hJ hψα hγ hψ1 hψ hF, (hop F hF).2 hFG⟩, ?_⟩
  rintro η ⟨hη, hηq⟩
  obtain ⟨F', hF', rfl⟩ := exists_eq_frameSection hα hJ hψα hγ hψ1 hψ hη
  rw [huniq F' ⟨hF', (hop F' hF').1 hηq⟩]

/-- **Cylinders over closed orbits are regular.** -/
theorem IsOrbitCylinder.existsUnique_normalOperator_eq [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    {v : Parametrisation M} (hv : v.IsCurve α J) (h : IsOrbitCylinder α v)
    {q : FormAlong fun _ : Unit => v} (hq : q ∈ normalTargets α J fun _ : Unit => v) :
    ∃! ξ, ξ ∈ normalSections α J (fun _ : Unit => v) ∧
      normalOperator α J (fun _ : Unit => v) 0 ξ = q := by
  obtain ⟨C, ⟨γ, T, hγ, rfl⟩, hC⟩ := h
  obtain ⟨hu, hi, -⟩ := isCurve_orbitCylinder hα hJ hγ
  obtain ⟨φ, hφ⟩ := exists_isReparametrisation hα hJ hv hu (hC.trans hi.symm)
  obtain ⟨E, -, -, hE, -⟩ := exists_borderEquiv_reparametrisation hα hJ (u := fun _ : Unit => v)
    (u' := fun _ => orbitCylinder γ T) (fun _ => hv) (fun _ => hu) fun _ => hφ
  obtain ⟨ξ, ⟨hξ, hξq⟩, hun⟩ :=
    existsUnique_normalOperator_orbitCylinder hα hn hJ hγ ((E.mem_rhs q).2 hq)
  have hξE := E.unknown.apply_symm_apply ξ
  refine ⟨E.unknown.symm ξ, ⟨(E.mem_unknown _).1 (hξE.symm ▸ hξ), E.rhs.injective ?_⟩,
    fun η hη => (E.unknown.eq_symm_apply).2 (hun _ ⟨(E.mem_unknown η).2 hη.1, ?_⟩)⟩
  · exact (hE 0 _).symm.trans (hξE.symm ▸ hξq)
  · exact (hE 0 η).trans (congrArg E.rhs hη.2)

end EmbeddedContact

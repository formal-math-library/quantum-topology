/-
Intersections with the cylinder over a curve beside a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Cylinder
import Canon.Lemmas.EmbeddedContact.SurfaceClass.Tube

/-!
# Intersections with the cylinder over a curve beside a closed orbit

A surface meets the cylinder over the curve `w = w₀`, in coordinates near a closed orbit, where the
coordinate `w` of its projection takes the value `w₀`.  The signs of these points are those of the
Jacobian determinant of the coordinate.

## Main results

* `EmbeddedContact.IsTubeChart.intersectionSign_eq`: the sign of one common point.
* `EmbeddedContact.IsTubeChart.hasIntersectionNumber_cylinder`: the number of common points.
-/

open Filter Manifold3 Set SignedZeros Topology
open Canon.Models.RiemannSphereOnePoint
open scoped ContDiff Manifold Real

noncomputable section

namespace EmbeddedContact

attribute [local instance] sphereChartedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {γ γ' : ℝ → M}
  {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {N : Set M} {κ η : M → ℂ} {w₀ : ℂ}
  {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ω D]
  {u : D → ℝ × M} {z : D}

/-- The sign of a common point of a surface with the cylinder over a curve beside the orbit. -/
theorem IsTubeChart.intersectionSign_eq (h : IsTubeChart γ Ψ ρ N κ η)
    (h' : IsOrbitTube α γ' T fun q => Ψ (q.1, w₀ + q.2))
    (hu : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u z) (hz : (u z).2 ∈ N)
    (hη : η (u z).2 = w₀) :
    intersectionSign α u (fun x : OnePoint ℂ => cylinderPoint Ψ (chartZero x, w₀)) z
      ((Real.exp (u z).1 * κ (u z).2 : ℂ) : OnePoint ℂ) =
        jacobianSign (fun z : D => chartAt ℂ z) (fun z => η (u z).2 - w₀) z := by
  let x : OnePoint ℂ := ((Real.exp (u z).1 * κ (u z).2 : ℂ) : OnePoint ℂ)
  let f (x : OnePoint ℂ) : ℂ × ℂ := (chartZero x, 0)
  let f' (z : D) : ℂ × ℂ := (Real.exp (u z).1 * κ (u z).2, η (u z).2 - w₀)
  have hf : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) f x
      (((1 : ℂ) • ContinuousLinearMap.id ℝ ℂ).prod 0) := by
    have h1 : HasFDerivAt (fun w : ℂ => ((w, 0) : ℂ × ℂ))
        ((ContinuousLinearMap.id ℝ ℂ).prod 0) (chartZero x) :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    refine (h1.hasMFDerivAt.comp x (StandardTube.hasMFDerivAt_of_coe
      ((hasFDerivAt_id _).congr_of_eventuallyEq (.of_forall chartZero_coe)).hasMFDerivAt)
      ).congr_mfderiv ?_
    rw [one_smul]
    rfl
  have hf' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ f' z :=
    ContMDiffAt.comp z (h.contMDiffAt_coordinates h' hz hη) hu
  have hu' : u =ᶠ[𝓝 z] fun z => cylinderPoint (fun q => Ψ (q.1, w₀ + q.2)) (f' z) := by
    filter_upwards [(hu.continuousAt.snd).preimage_mem_nhds (h.isOpen.mem_nhds hz)] with y hy
    refine ((h.cylinderPoint_eq hy (u y).1).symm.trans ?_)
    simp [f', cylinderPoint, logPoint]
  have hcyl : (fun x : OnePoint ℂ => cylinderPoint Ψ (chartZero x, w₀)) =
      fun x => cylinderPoint (fun q => Ψ (q.1, w₀ + q.2)) (f x) :=
    funext fun x => by simp [f, cylinderPoint, logPoint]
  have he : f x = f' z := Prod.ext (chartZero_coe _) (sub_eq_zero.2 hη).symm
  let L : ℂ →L[ℝ] ℂ × ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) f' z
  have hL : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) f' z L :=
    (hf'.mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 := h'.intersectionSign_eq one_ne_zero hf hL he (by
    rw [he]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (h.ne_zero hz)) rfl
  have h2 := hu.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h3 : pairDeriv u z =
      pairDeriv (fun z => cylinderPoint (fun q => Ψ (q.1, w₀ + q.2)) (f' z)) z := funext fun v => by
    rw [pairDeriv_eq_mfderiv h2, pairDeriv_eq_mfderiv (h2.congr_of_eventuallyEq hu'.symm),
      hu'.mfderiv_eq]
  rw [hcyl, intersectionSign_comm (hu'.self_of_nhds.trans (by rw [he]))]
  refine Eq.trans (by unfold intersectionSign; rw [h3]) (h1.trans ?_)
  have hF : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => η (u z).2 - w₀) z :=
    (contDiff_snd (𝕜 := ℝ) (E := ℂ) (F := ℂ)).contMDiff.contMDiffAt.comp z hf'
  have hF' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((fun z => η (u z).2 - w₀) ∘ (chartAt ℂ z).symm)
      (chartAt ℂ z z) := by
    have hz : (chartAt ℂ z).symm (chartAt ℂ z z) = z :=
      (chartAt ℂ z).left_inv (mem_chart_source ℂ z)
    have : IsManifold 𝓘(ℝ, ℂ) ∞ D := inferInstance
    refine ContMDiffAt.comp (chartAt ℂ z z) (by rwa [hz]) ?_
    exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z)).contMDiffAt
      ((chartAt ℂ z).open_target.mem_nhds (mem_chart_target ℂ z))
  have h4 : fderiv ℝ ((fun z => η (u z).2 - w₀) ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) =
      (ContinuousLinearMap.snd ℝ ℂ ℂ).comp L := by
    have h5 := mfderiv_comp_chartAt_symm (hF.mdifferentiableAt (by simp))
      (hF'.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h5
    exact h5.trans ((hasFDerivAt_snd (𝕜 := ℝ) (p := f' z)).hasMFDerivAt.comp z hL).mfderiv
  exact congrArg (fun x : ℝ => (SignType.sign x : ℤ))
    ((congrArg ContinuousLinearMap.det h4).trans (Manifold.det_eq_complexCross _)).symm

/-- The cylinder over a curve beside the orbit is smooth. -/
theorem contMDiffAt_cylinder (hΨ : IsOrbitTube α γ T Ψ) {x : OnePoint ℂ}
    (hx : x ∈ (orbitCylinder γ T).interior) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun x : OnePoint ℂ => cylinderPoint Ψ (chartZero x, w₀)) x := by
  obtain ⟨ξ, hξ, rfl⟩ := mem_interior_orbitCylinder.1 hx
  have : IsManifold 𝓘(ℂ) ω (OnePoint ℂ) := sphere_isManifold
  have : IsManifold 𝓘(ℝ, ℂ) ∞ (OnePoint ℂ) := inferInstance
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ chartZero (ξ : OnePoint ℂ) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (ξ : OnePoint ℂ))
      (mem_chart_source ℂ (ξ : OnePoint ℂ))
  have h2 : ContDiff ℝ ∞ fun ξ : ℂ => ((ξ, w₀) : ℂ × ℂ) := by fun_prop
  refine ContMDiffAt.comp (g := cylinderPoint Ψ) (f := fun x : OnePoint ℂ => (chartZero x, w₀))
    (ξ : OnePoint ℂ) (contMDiffAt_cylinderPoint hΨ.contMDiff hΨ.map_add_one ?_)
    (h2.contMDiff.contMDiffAt.comp _ h1)
  rwa [chartZero_coe]

/-- **The intersection number with the cylinder** over a curve beside the orbit. -/
theorem IsTubeChart.hasIntersectionNumber_cylinder [T2Space D] (h : IsTubeChart γ Ψ ρ N κ η)
    (hΨ : IsOrbitTube α γ T Ψ) (h' : IsOrbitTube α γ' T fun q => Ψ (q.1, w₀ + q.2))
    (hρ : ‖w₀‖ < ρ) (hN : ∀ θ, Ψ (θ, w₀) ∈ N) {U : Set D} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u U)
    (hc : IsCompact {z ∈ U | (u z).2 ∈ N ∧ η (u z).2 = w₀})
    (hreg : ∀ z ∈ U, (u z).2 ∈ N → η (u z).2 = w₀ →
      jacobianSign (fun z : D => chartAt ℂ z) (fun z => η (u z).2 - w₀) z ≠ 0) :
    HasIntersectionNumber α (U ×ˢ (orbitCylinder γ T).interior) u
      (fun x => cylinderPoint Ψ (chartZero x, w₀))
      (count (fun z : D => chartAt ℂ z) (fun z => η (u z).2 - w₀) {z ∈ U | (u z).2 ∈ N}) := by
  have : T2Space (orbitCylinder γ T).Domain := inferInstanceAs (T2Space (OnePoint ℂ))
  have : IsManifold 𝓘(ℂ) ω (orbitCylinder γ T).Domain := sphere_isManifold
  let g (x : OnePoint ℂ) : ℝ × M := cylinderPoint Ψ (chartZero x, w₀)
  let s (z : D) : OnePoint ℂ := ((Real.exp (u z).1 * κ (u z).2 : ℂ) : OnePoint ℂ)
  let S : Set D := {z ∈ U | (u z).2 ∈ N ∧ η (u z).2 = w₀}
  have hs {z : D} (hz : (u z).2 ∈ N) : s z ∈ (orbitCylinder γ T).interior :=
    mem_interior_orbitCylinder.2
      ⟨_, mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (h.ne_zero hz), rfl⟩
  have hgs {z : D} (hz : (u z).2 ∈ N) (hη : η (u z).2 = w₀) : g (s z) = u z := by
    have h1 := h.cylinderPoint_eq hz (u z).1
    rw [hη] at h1
    exact (congrArg (fun ξ => cylinderPoint Ψ (ξ, w₀)) (chartZero_coe _)).trans h1
  -- the common points
  have hcom {z : D} {x : OnePoint ℂ} (hx : x ∈ (orbitCylinder γ T).interior) (he : u z = g x) :
      ((u z).2 ∈ N ∧ η (u z).2 = w₀) ∧ x = s z := by
    obtain ⟨ξ, hξ, rfl⟩ := mem_interior_orbitCylinder.1 hx
    have h1 : u z = ((Complex.log ξ).re, Ψ ((Complex.log ξ).im / (2 * π), w₀)) :=
      he.trans (congrArg (fun ξ => cylinderPoint Ψ (ξ, w₀)) (chartZero_coe ξ))
    obtain ⟨h2, h3⟩ := h.map_eq ((Complex.log ξ).im / (2 * π)) hρ
    refine ⟨by rw [h1]; exact ⟨hN _, h3⟩, congrArg _ ?_⟩
    have := Real.pi_ne_zero
    rw [h1, h2, Complex.ofReal_exp, ← Complex.exp_add]
    conv_lhs => rw [← Complex.exp_log hξ, ← Complex.re_add_im (Complex.log ξ)]
    congr 2
    push_cast
    field_simp
  have hbij : BijOn (fun z => (z, s z)) S
      ((U ×ˢ (orbitCylinder γ T).interior) ∩ {r | u r.1 = g r.2}) := by
    refine ⟨fun z hz => ⟨⟨hz.1, hs hz.2.1⟩, (hgs hz.2.1 hz.2.2).symm⟩,
      fun z _ z' _ he => congrArg Prod.fst he, ?_⟩
    rintro ⟨z, x⟩ ⟨⟨hz, hx⟩, he⟩
    obtain ⟨h1, h2⟩ := hcom hx he
    exact ⟨z, ⟨hz, h1⟩, Prod.ext rfl h2.symm⟩
  have hsign {z : D} (hz : z ∈ S) : intersectionSign α u g z (s z) =
      jacobianSign (fun z : D => chartAt ℂ z) (fun z => η (u z).2 - w₀) z :=
    h.intersectionSign_eq h' (hu.contMDiffAt (hU.mem_nhds hz.1)) hz.2.1 hz.2.2
  have hcount : count (fun z : D => chartAt ℂ z) (fun z => η (u z).2 - w₀) {z ∈ U | (u z).2 ∈ N} =
      intersectionCount α u g (U ×ˢ (orbitCylinder γ T).interior) := by
    refine Eq.trans (finsum_mem_congr ?_ fun _ _ => rfl)
      (finsum_mem_eq_of_bijOn _ hbij fun z hz => (hsign hz).symm)
    exact ext fun z => ⟨fun hz => ⟨hz.1.1, hz.1.2, sub_eq_zero.1 hz.2⟩,
      fun hz => ⟨⟨hz.1, hz.2.1⟩, sub_eq_zero.2 hz.2.2⟩⟩
  have hg {x : OnePoint ℂ} (hx : x ∈ (orbitCylinder γ T).interior) :
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g x := contMDiffAt_cylinder hΨ hx
  have hsc : ContinuousOn s S := by
    have h1 : ContinuousOn u S := hu.continuousOn.mono fun z hz => hz.1
    exact OnePoint.continuous_coe.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn h1.fst)).mul
        (h.continuousOn_angle.comp h1.snd fun z hz => hz.2.1))
  rw [hcount]
  refine hasIntersectionNumber_of_transverse (hU.prod (orbitCylinder γ T).isOpen_interior)
    ((hu.continuousOn.comp continuousOn_fst fun r hr => hr.1).prodMk
      (ContinuousOn.comp (g := g) (t := (orbitCylinder γ T).interior)
        (fun x hx => (hg hx).continuousAt.continuousWithinAt) continuousOn_snd fun r hr => hr.2)) ?_
    (fun r hr _ => ⟨?_, ?_⟩) fun r hr he => ?_
  · have h1 := hc.image_of_continuousOn (continuousOn_id.prodMk hsc)
    exact (congrArg IsCompact hbij.image_eq).mp h1
  · filter_upwards [hU.mem_nhds hr.1] with z hz using hu.contMDiffAt (hU.mem_nhds hz)
  · filter_upwards [(orbitCylinder γ T).isOpen_interior.mem_nhds hr.2] with x hx using hg hx
  · obtain ⟨h1, h2⟩ := hcom hr.2 he
    have h3 := (congrArg (intersectionSign α u g r.1) h2).trans (hsign ⟨hr.1, h1⟩)
    exact fun h0 => hreg _ hr.1 h1.1 h1.2 (h3.symm.trans h0)

end EmbeddedContact

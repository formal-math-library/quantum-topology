import Canon.Bridge.Proofs.SpinModular.FrameClasses.Presentation
import Canon.Bridge.Proofs.SpinModular.FrameClasses.SphereClass
import Canon.Kirby.SurgeryMeridian
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# The positive meridian read in space

A diffeomorphism of the sphere that preserves orientation and carries the discs of a tube of a
link of the sphere onto those of a tube of a link in space, up to reflections, carries the
positive meridians to loops of space on which a class of the complement with given linking
coefficients takes these coefficients.

## Main results

* `SpinModular.exists_positiveMeridianLoop`
-/

noncomputable section

open Set Function Metric Filter
open scoped Manifold ContDiff Real Topology

namespace SpinModular

open Canon
open Canon.SolidTorus (coverBasis coverOrientation coverManifoldOrientation)
open Canon.Skein.FrameParity (E3)

/-- The standard orientations of the solid cover in the two parts of the library agree. -/
theorem coverOrientation_eq_std : coverOrientation = Manifold3.stdOrientationRealComplex := by
  rw [Manifold3.stdOrientationRealComplex_eq, coverOrientation]
  congr 2
  apply Module.Basis.eq_of_apply_eq
  intro i
  fin_cases i
  · simp [coverBasis, Manifold3.realComplexBasis_zero, Complex.ext_iff]
  · simp [coverBasis, Manifold3.realComplexBasis_one, Complex.ext_iff]
  · simp [coverBasis, Manifold3.realComplexBasis_two, Complex.ext_iff]

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A tube made positive on a component has the positive meridian of the tube as the circle of
radius two in its first disc. -/
theorem exists_positiveMeridian_eq (T : Knot.Tube L) (i : Fin n) :
    ∃ b : Bool, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).Preserves (Manifold.sphereOrientation 3)
        (fun p => T i (Knot.Tube.discConjIf b p)) ∧
      ∀ z : Circle, T.positiveMeridian i z = T i (Knot.Tube.discConjIf b (0, 2 * (z : ℂ))) := by
  classical
  by_cases h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves (Manifold.sphereOrientation 3) (T i)
  · exact ⟨false, h, fun z => if_pos h⟩
  · refine ⟨true, T.preserves_comp_discConj i ((T.preserves_or_preserves_neg i
      (Manifold.sphereOrientation 3) Manifold3.stdOrientationRealComplex).resolve_left h),
      fun z => (if_neg h).trans ?_⟩
    simp [Knot.Tube.discConjIf, Knot.Tube.discConj, map_ofNat]

/-- The image of a positive meridian is a loop of space on which a class of the complement takes
the coefficient of the component. -/
theorem exists_positiveMeridianLoop (T : Knot.Tube L) {k : Knot.Link (𝓡 3) E3 n} (S : Knot.Tube k)
    (Θ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hΘo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Θ) (i : Fin n)
    (hΘ : ∃ d, ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 3 →
      Θ (T i (t, w)) = S.toSphere i (Knot.Tube.discConjIf d (t, w))) :
    ∃ d : C(Circle, ↥k.toPeriodOne.complement),
      (∀ z, Θ (T.positiveMeridian i z) = toSphereThree (d z).1) ∧
      ∀ {G : Type*} [AddCommGroup G] {α : singularHomology 1 ↥k.toPeriodOne.complement →+ G}
        {v : Fin n → G}, HasLinkingValues k.toPeriodOne α v → α (closedCurveClass d) = v i := by
  obtain ⟨b, hb, hmer⟩ := exists_positiveMeridian_eq T i
  obtain ⟨d₀, hd₀⟩ := hΘ
  set e : Bool := xor d₀ b
  let S' : Knot.Tube k := S.conjOn fun _ => e
  -- near the first disc the adjusted tube is the image of the positive one
  have hS' : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 3 →
      Knot.stereoInv (S' i p) = Θ (T i (Knot.Tube.discConjIf b p)) := fun ⟨t, w⟩ hw => by
    cases hbv : b <;> cases hdv : d₀ <;>
      simp [S', e, hbv, hdv, Knot.Tube.conjOn_apply, Knot.Tube.discConjIf,
        Knot.Tube.discConj] <;>
      rw [hd₀ _ _ (by simpa using hw)] <;>
      simp [hdv, Knot.Tube.discConjIf, Knot.Tube.discConj] <;> rfl
  have hτ : k.toPeriodOne.IsOpenTubeFamily S'.toPeriodOne := S'.isOpenTubeFamily_toPeriodOne
  have hpos : PreservesOrientationAt coverManifoldOrientation (standardOrientation 3)
      (S'.toPeriodOne i) 0 := by
    have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt (Manifold.sphereOrientation 3)
          (fun p => Θ (T i (Knot.Tube.discConjIf b p))) 0 :=
      (hΘo _).comp (hb 0) (Θ.mdifferentiable (by simp) _)
        (((T.contMDiff_self i).mdifferentiable (by simp) _).comp _
          (Knot.Tube.discConjIf b).differentiableAt.mdifferentiableAt)
    have h2 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt (Manifold.sphereOrientation 3)
          (Knot.stereoInv ∘ S' i) 0 := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd)
        continuous_const).mem_nhds (show ‖(0 : ℝ × ℂ).2‖ < 3 by simp)] with p hp
      exact (hS' p (le_of_lt hp)).symm
    have h3 := Manifold.Orientation.PreservesAt.of_comp_left (g := Knot.stereoInv)
      (Knot.preserves_stereoInv (S' i 0)) h2 (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
      ((S'.contMDiff_self i).mdifferentiableAt (by simp))
    let A : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
      ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)
    have hA : HasFDerivAt (fun q : ℝ × ℂ => (2 * π * q.1, q.2)) A 0 :=
      Knot.Tube.hasFDerivAt_mulFst (2 * π) 0
    have h4 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt (Manifold.Orientation.euclidean 3)
          (S' i ∘ fun q : ℝ × ℂ => (2 * π * q.1, q.2)) 0 := by
      refine Manifold.Orientation.PreservesAt.comp (by convert h3 using 1; simp)
        (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
        (((S'.contMDiff_self i).mdifferentiableAt (by simp)))
        hA.differentiableAt.mdifferentiableAt
      rw [hA.fderiv]
      have : (A : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
          ((2 * π) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).prodMap (LinearMap.id : ℂ →ₗ[ℝ] ℂ) := by
        ext <;> simp [A]
      show 0 < LinearMap.det (A : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ)
      rw [this, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id]
      simp [Real.pi_pos]
    rw [← Manifold.Orientation.toOther_euclidean, coverManifoldOrientation, coverOrientation_eq_std]
    exact (Manifold.Orientation.preservesAt_iff_other _ _ _ _).1 h4
  -- the circle of radius two and its homotopy to the disc circle
  have hne : ∀ (u : unitInterval) (z : Circle), ((1 + (u : ℝ) : ℝ) : ℂ) * z ≠ 0 := fun u z =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (by have := u.2.1; linarith)) (Circle.coe_ne_zero z)
  let H : C(unitInterval × Circle, ↥k.toPeriodOne.complement) :=
    ⟨fun p => ⟨S'.toPeriodOne i (0, ((1 + (p.1 : ℝ) : ℝ) : ℂ) * p.2),
      hτ.apply_notMem_image 0 (hne p.1 p.2)⟩,
      ((hτ.smooth i).continuous.comp (by fun_prop)).subtype_mk _⟩
  refine ⟨⟨fun z => H (1, z), by fun_prop⟩, fun z => ?_, fun {G} _ {α} {v} hα => ?_⟩
  · rw [hmer, Knot.toSphereThree_eq_stereoInv]
    show _ = Knot.stereoInv (S' i (2 * π * 0, ((1 + (1 : ℝ) : ℝ) : ℂ) * (z : ℂ)))
    rw [mul_zero, hS' _ (by simp [Circle.norm_coe]; norm_num), show ((1 + 1 : ℝ) : ℂ) = 2 by norm_num]
  · refine Eq.trans (congrArg α (closedCurveClass_eq_of_homotopic ?_).symm)
      ((hα.apply_discCircle hτ (ε := 1) fun j => ?_).trans (one_zsmul _))
    · refine ⟨⟨⟨fun p => H p, H.continuous⟩, fun z => Subtype.ext ?_, fun z => rfl⟩⟩
      show S'.toPeriodOne i (0, ((1 + (0 : ℝ) : ℝ) : ℂ) * (z : ℂ)) = S'.toPeriodOne i (0, (z : ℂ))
      simp
    · exact hτ.linkingNumber_tubeMeridian_of_positive hpos _

end SpinModular

end

/-
Canonical framings of elliptic ends are the complex orientations of capping planes.
-/
import Canon.Lemmas.FloerApplications.Taubes.CanonicalFraming
import Canon.Lemmas.FloerApplications.Taubes.Capping.CappingPlane
import Canon.Lemmas.FloerApplications.Taubes.Capping.Transport
import Canon.Lemmas.Supplements.DeterminantLine.CarriedToComplex

/-!
# Canonical orientations of capping planes

Let the potential of an end be deformed through nondegenerate ones to a complex linear potential.
Then the Cauchy-Riemann operators of the capping planes are deformed to a complex linear one, whose
determinant line is oriented by the complex structure.  The framings that give this orientation of
the first determinant line are the canonical framings of the end.

## Main definitions

* `FarFloer.Taubes.planeForms`: the forms on the functions on the plane.
* `FarFloer.Taubes.rotateSections`, `FarFloer.Taubes.rotateTargets`: the complex structures.

## Main result

* `FarFloer.Taubes.isCanonicalFraming_iff_exists_planeRay`: **canonical framings are the complex
  orientations of capping planes.**
-/

open Complex Set
open EmbeddedContact.Ends (IsSymmetricLoop)
open FarTopology.InstantonClosed (IsContinuousFraming)
open Supplements.DeterminantLine
open Module (Ray)
open SingularInstanton (Border)
open scoped ContDiff Topology

noncomputable section

namespace FarFloer.Taubes

open HyperboloidPlane PlaneRegularity

variable {S : ℝ → ℂ →L[ℝ] ℂ} {u : CylinderField} {b c : Border CylinderField CylinderField}

/-- The evaluations at a point of the plane other than the origin, followed by a linear form. -/
def planeForms : Set ((ℂ → ℂ) → ℝ) :=
  {l | ∃ p ≠ 0, ∃ w : ℂ →L[ℝ] ℝ, l = fun h => w (h p)}

/-- Multiplication of functions on the plane by `i`. -/
def rotatePlane : (ℂ → ℂ) →ₗ[ℝ] ℂ → ℂ :=
  LinearMap.mulLeft ℝ fun _ => I

theorem rotatePlane_rotatePlane (h : ℂ → ℂ) : rotatePlane (rotatePlane h) = -h :=
  funext fun w => by simp [rotatePlane, ← mul_assoc]

theorem rotatePlane_mem_planeSections {h : ℂ → ℂ} (hh : h ∈ planeSections) :
    rotatePlane h ∈ planeSections :=
  ⟨contDiff_const.mul hh.1, rotateField_mem hh.2⟩

theorem rotatePlane_mem_planeTargets {h : ℂ → ℂ} (hh : h ∈ planeTargets) :
    rotatePlane h ∈ planeTargets := by
  refine ⟨contDiff_const.mul hh.1, ?_⟩
  have h1 : pullbackTarget (rotatePlane h) = rotateField (pullbackTarget h) :=
    funext₂ fun s t => mul_left_comm _ _ _
  exact h1 ▸ rotateField_mem hh.2

/-- The forms on the plane are those on the cylinder. -/
theorem image_cylinderForms (h0 : ∀ s t, u s t ≠ 0) :
    (fun q h => q (sectionReading u h)) '' cylinderForms = planeForms := by
  ext l
  constructor
  · rintro ⟨_, ⟨s, t, w, rfl⟩, rfl⟩
    exact ⟨phase (-s) (-t), cylinderPoint_ne_zero _ _,
      w.comp (ContinuousLinearMap.mul ℝ ℂ (u s t)), rfl⟩
  · rintro ⟨p, hp, w, rfl⟩
    obtain ⟨s, t, rfl⟩ := exists_cylinderPoint hp
    refine ⟨_, ⟨s, t, w.comp (ContinuousLinearMap.mul ℝ ℂ (u s t)⁻¹), rfl⟩, funext fun h => ?_⟩
    exact congrArg w (inv_mul_cancel_left₀ (h0 s t) _)

/-- The operator on the plane is complex linear if its term of order zero is. -/
theorem planeOperator_rotatePlane {B : ℂ → ℂ →L[ℝ] ℂ} (hB : ∀ w v, B w (I * v) = I * B w v)
    {h : ℂ → ℂ} (hh : ContDiff ℝ ∞ h) :
    planeOperator B (rotatePlane h) = rotatePlane (planeOperator B h) := by
  funext w
  have h1 : fderiv ℝ (rotatePlane h) w = I • fderiv ℝ h w :=
    ((hh.differentiable (by simp) w).hasFDerivAt.const_mul I).fderiv
  have h2 : B w (rotatePlane h w) = I * B w (h w) := hB w (h w)
  rw [planeOperator, h1, h2, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  change _ = I * (_ + _ + _)
  ring

/-- Complex framings on the plane. -/
theorem isComplexFraming_planeBorder {D' : (ℂ → ℂ) → ℂ → ℂ} {D : CylinderField → CylinderField}
    (hc : c.IsComplexFraming D rotateField rotateField cylinderFields cylinderFields cylinderForms)
    (hu : MapsTo (sectionReading u) planeSections cylinderFields)
    (h : (planeBorder u c).IsFraming D' planeSections planeTargets planeForms) :
    (planeBorder u c).IsComplexFraming D' rotatePlane rotatePlane planeSections planeTargets
      planeForms := by
  obtain ⟨a, l, ψ, Q, M, rfl, hQ, -⟩ := hc
  refine ⟨a, l, fun j => planeTarget fun s t => (u s t)⁻¹ * ψ j s t,
    fun h => Q (sectionReading u h), M, ?_, fun h hh => ?_, h⟩
  · refine congrArg (Sigma.mk _) (congrArg (Sigma.mk _) (congrArg (·, _) (funext fun j => ?_)))
    change (planeTarget fun s t => (u s t)⁻¹ * (if (j.modNat : ℕ) = 0 then ψ j.divNat else
      rotateField (ψ j.divNat) : CylinderField) s t) = if (j.modNat : ℕ) = 0 then _ else _
    split_ifs
    · rfl
    funext w
    simp only [planeTarget, planeFunction, rotatePlane, LinearMap.mulLeft_apply, Pi.mul_apply]
    split_ifs
    · rw [mul_zero]
    · change _ * (I * _) * _ = _
      ring
  · have h1 : sectionReading u (rotatePlane h) = rotateField (sectionReading u h) :=
      funext₂ fun s t => mul_left_comm _ _ _
    simp only [h1]
    exact hQ _ (hu hh)

/-- Multiplication by `i` on the functions on the plane that decay on the end. -/
def rotateSections : planeSections →ₗ[ℝ] planeSections :=
  rotatePlane.restrict fun _ => rotatePlane_mem_planeSections

/-- Multiplication by `i` on the right-hand sides on the plane that decay on the end. -/
def rotateTargets : planeTargets →ₗ[ℝ] planeTargets :=
  rotatePlane.restrict fun _ => rotatePlane_mem_planeTargets

/-- **Framings carried to complex ones** along a deformation induce the orientations of the capping
plane that are carried to the complex orientation. -/
theorem IsEllipticDeformation.isCarriedToComplex_iff {P : ℝ → ℝ → ℂ →L[ℝ] ℂ}
    (hP : IsEllipticDeformation P S) {B : ℝ → ℂ → ℂ →L[ℝ] ℂ} (hu : IsPeriodicField u)
    (h0 : ∀ s t, u s t ≠ 0)
    (hR : ∀ r ∈ Icc (0 : ℝ) 1, IsRestriction (sectionReading u) (targetReading u)
      (planeOperator (B r)) (cylinderOperator (switchedPotential (P r) fun t => complexPart (S t)))
        planeSections planeTargets cylinderSubmodule cylinderSubmodule)
    (hI : ∀ w v, B 1 w (I * v) = I * B 1 w v)
    (hb : b.IsFraming (cylinderOperator (switchedPotential S fun t => complexPart (S t)))
      cylinderFields cylinderFields cylinderForms)
    (hbR : ∀ j, ∃ R : ℝ, ∀ s t : ℝ, R < |s| → b.ψ j s t = 0) :
    IsCarriedToComplex
        (fun r => cylinderOperator (switchedPotential (P r) fun t => complexPart (S t))) rotateField
        rotateField cylinderFields cylinderFields cylinderForms b ↔
      ∃ o : ∀ r (_ : r ∈ Icc (0 : ℝ) 1),
          Ray ℝ (Line (isLinearMap_planeOperator (B r)) planeTargets),
        IsContinuousOrientation planeForms o ∧ IsInducedBy (planeBorder u b) (o 0 (by simp)) ∧
          IsComplexOrientation rotateSections rotateTargets (o 1 (by simp)) := by
  obtain ⟨rfl, hc, hr, hI1⟩ := id hP
  have e0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have e1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hr' (r : ℝ) (h : r ∈ Icc (0 : ℝ) 1) :
      IsSymmetricLoop (P r) ∧ IsNondegeneratePotential (P r) := by
    obtain ⟨h1, h2, h3, h4⟩ := hr r h
    exact ⟨⟨h1, h2, h3⟩, h4⟩
  have hA := isSymmetricLoop_complexPart (hr' 0 e0).1
  obtain ⟨c, hcc, hcR⟩ := exists_isComplexFraming_switched (hr' 1 e1).1 (hr' 1 e1).2 hA hI1
    fun t => complexPart_commutes (P 0 t)
  obtain ⟨-, -, -, -, -, -, -, hcf⟩ := id hcc
  have hK {b : Border CylinderField CylinderField} (hb : ∀ j, b.ψ j ∈ cylinderFields)
      (hbR : ∀ j, ∃ R : ℝ, ∀ s t : ℝ, R < |s| → b.ψ j s t = 0) (j) :=
    planeTarget_mem hu h0 (isPeriodicField_of_mem (hb j)) (hbR j)
  obtain ⟨V, W, L, hs⟩ := exists_realisesScale_switched hc.continuousOn hr' isCompact_Icc hA
  have hloc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∃ g : Border CylinderField CylinderField,
      (∀ j, (planeTarget fun s x => (u s x)⁻¹ * g.ψ j s x) ∈ planeTargets ∧
        targetReading u (planeTarget fun s x => (u s x)⁻¹ * g.ψ j s x) = g.ψ j) ∧
      ∃ J ∈ 𝓝[Icc (0 : ℝ) 1] t, IsContinuousFraming
        (fun r => cylinderOperator (switchedPotential (P r) fun t => complexPart (P 0 t)))
        cylinderSubmodule cylinderSubmodule cylinderForms J g := by
    obtain ⟨g, hg, hgR⟩ := exists_isFraming_switched (hr' t ht).1 (hr' t ht).2 hA
    obtain ⟨J, hJ, -, hc⟩ := hs.exists_isContinuousFraming ht hg
    exact ⟨g, hK hg.1 hgR, J, hJ, hc⟩
  obtain ⟨s, hsu, h1, h2⟩ := exists_transportSign_carryBorder (F := sectionReading u)
    (G := targetReading u) (e := fun f => planeTarget fun s t => (u s t)⁻¹ * f s t)
    (fun t ht => hs.isLinearMap ht) (fun t _ => isLinearMap_planeOperator (B t)) hR hloc hb
      (hK hb.1 hbR) hcf (hK hcf.1 hcR)
  have hcp := (hR 1 e1).isFraming_transport (b := c) (Q0 := cylinderForms)
    (e := fun f => planeTarget fun s t => (u s t)⁻¹ * f s t) hcf (hK hcf.1 hcR)
  have hbp := (hR 0 e0).isFraming_transport (b := b) (Q0 := cylinderForms)
    (e := fun f => planeTarget fun s t => (u s t)⁻¹ * f s t) hb (hK hb.1 hbR)
  rw [image_cylinderForms h0] at h2 hcp hbp
  replace hcp := isComplexFraming_planeBorder hcc (hR 1 e1).mapsTo hcp
  have h3 : IsCarriedToComplex
      (fun r => cylinderOperator (switchedPotential (P r) fun t => complexPart (P 0 t))) rotateField
        rotateField cylinderFields cylinderFields cylinderForms b ↔ s = 1 :=
    ⟨fun h => h1.eq_sign (hP.transportSign h hcc (h1.index_eq hsu.ne_zero)),
      fun h => ⟨c, hcc, h ▸ h1⟩⟩
  have hcomm (h) (hh : h ∈ planeSections) :
      planeOperator (B 1) (rotatePlane h) = rotatePlane (planeOperator (B 1) h) :=
    planeOperator_rotatePlane hI hh.1
  have h4 : IsCarriedToComplex (fun r => planeOperator (B r)) rotatePlane rotatePlane planeSections
      planeTargets planeForms (planeBorder u b) ↔ s = 1 := by
    refine ⟨fun h => h2.eq_sign (h.transportSign (isLinearMap_planeOperator _)
      (fun _ => rotatePlane_mem_planeSections) hcomm (fun _ => rotatePlane_mem_planeTargets)
        rotatePlane_rotatePlane hcp (h2.index_eq hsu.ne_zero)), ?_⟩
    rintro rfl
    exact ⟨_, hcp, h2⟩
  refine h3.trans (h4.symm.trans ((isCarriedToComplex_iff_exists_ray (I := rotateSections)
    (K := rotateTargets) (fun _ => rfl) (fun _ => rfl)
      (fun h => Subtype.ext (rotatePlane_rotatePlane h))
        (fun h => Subtype.ext (rotatePlane_rotatePlane h)) hcomm hcp _).trans ?_))
  exact ⟨fun ⟨_, _, o, ho⟩ => ⟨o, ho⟩,
    fun ⟨o, ho⟩ => ⟨hbp, fun r _ => isLinearMap_planeOperator (B r), o, ho⟩⟩

/-- **Canonical framings are the complex orientations of capping planes.**  Let `S` be the potential
of an end.  The ends with the potentials `P` have capping planes with the terms of order zero `B P`,
in one frame `u`, such that a framing `b` of the operator of the end `S` is canonical exactly if the
orientation which it gives to the determinant line of the capping plane of `S` is carried to the
complex orientation, along the capping planes of a deformation of `S` through nondegenerate
potentials to a complex linear one. -/
theorem isCanonicalFraming_iff_exists_planeRay (hS : IsSymmetricLoop S) :
    ∃ (k : ℤ) (u : CylinderField) (B : (ℝ → ℂ →L[ℝ] ℂ) → ℂ → ℂ →L[ℝ] ℂ),
      (∀ P, IsSymmetricLoop P → IsCappingPlane P k (B P) u) ∧
      ∀ b : Border CylinderField CylinderField,
        b.IsFraming (cylinderOperator (switchedPotential S fun t => complexPart (S t)))
          cylinderFields cylinderFields cylinderForms →
        (∀ j, ∃ R : ℝ, ∀ s t : ℝ, R < |s| → b.ψ j s t = 0) →
        (IsCanonicalFraming S b ↔ ∃ P, IsEllipticDeformation P S ∧
          ∃ o : ∀ r (_ : r ∈ Icc (0 : ℝ) 1),
              Ray ℝ (Line (isLinearMap_planeOperator (B (P r))) planeTargets),
            IsContinuousOrientation planeForms o ∧ IsInducedBy (planeBorder u b) (o 0 (by simp)) ∧
              IsComplexOrientation rotateSections rotateTargets (o 1 (by simp))) := by
  obtain ⟨k, u, h1⟩ := exists_isCappingPlane hS
  choose! B hB hR hI using h1
  refine ⟨k, u, B, hB, fun b hb hbR => exists_congr fun P => and_congr_right fun hP => ?_⟩
  have hP' (r) (hr : r ∈ Icc (0 : ℝ) 1) : IsSymmetricLoop (P r) := by
    obtain ⟨h1, h2, h3, -⟩ := hP.2.2.1 r hr
    exact ⟨h1, h2, h3⟩
  exact hP.isCarriedToComplex_iff (hB S hS).isPeriodicField (hB S hS).ne_zero
    (fun r hr => hR _ (hP' r hr)) (hI _ (hP' 1 (by simp)) hP.2.2.2) hb hbR

end FarFloer.Taubes

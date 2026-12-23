/-
The spin variants of two balls and of the neck.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Tube.Spheres
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Tube.Structures
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Values
import Mathlib.Analysis.Convex.Contractible

/-!
# The spin variants of two balls and of the neck

The balls and the neck are simply connected on each component and the neck lies in space.  So
two balls have one spin variant, and the neck has two for every structure of the two spheres:
they differ by the signs that are `-1` on the second sphere.

## Main definitions

* `Canon.SpinTQFT.secondSphere`: the signs `1` on the first sphere and `-1` on the second.

## Main results

* `Canon.SpinTQFT.subsingleton_spinVariant_balls`, `exists_isSpinVariant_neck`,
  `spinVariant_neck_eq_or_eq`, `flippedVariant_neck_ne`.
* `Canon.SpinTQFT.componentsOffEnd_balls`, `componentsOffEnd_neck`.
-/

open scoped Manifold ContDiff Topology
open Set Function Module TopologicalSpace Topology

noncomputable section

namespace Canon.SpinTQFT

open SphereCurves (sphere₂)

/-- The ball is contractible. -/
theorem simplyConnectedSpace_ball : SimplyConnectedSpace BallArc.bordism.carrier := by
  have : ContractibleSpace BallArc.bordism.carrier :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace
      (Metric.nonempty_closedBall.2 zero_le_one)
  exact SimplyConnectedSpace.ofContractible _

/-- The neck has the homotopy type of the sphere. -/
theorem simplyConnectedSpace_shell : SimplyConnectedSpace Neck.shell.carrier := by
  let S := Neck.shellDomain.Space
  have h1 : ∀ z : S, 1 ≤ ‖Neck.shellDomain.val z‖ := fun z => (Neck.shellDomain.val_mem z).1
  have hpos : ∀ z : S, ‖Neck.shellDomain.val z‖ ≠ 0 := fun z =>
    (one_pos.trans_le (h1 z)).ne'
  have hv := Neck.shellDomain.continuous_val
  let r : C(S, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun z => ⟨‖Neck.shellDomain.val z‖⁻¹ • Neck.shellDomain.val z, by
      simp [norm_smul, hpos z]⟩, by
      refine Continuous.subtype_mk ?_ _
      exact (hv.norm.inv₀ hpos).smul hv⟩
  let i : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, S) :=
    ⟨fun y => ⟨y.1, by
      show ‖y.1‖ ∈ Icc 1 Neck.outerRadius
      rw [mem_sphere_zero_iff_norm.1 y.2]
      exact ⟨le_rfl, (Neck.one_lt_middleRadius.trans Neck.middleRadius_lt_outerRadius).le⟩⟩, by
      refine Continuous.subtype_mk ?_ _
      exact continuous_subtype_val⟩
  let H : unitInterval × S → S := fun p =>
    ⟨((1 - (p.1 : ℝ)) * ‖Neck.shellDomain.val p.2‖⁻¹ + p.1) • Neck.shellDomain.val p.2, by
      show ‖_‖ ∈ Icc 1 Neck.outerRadius
      have h := Neck.shellDomain.val_mem p.2
      have hn : 1 ≤ ‖Neck.shellDomain.val p.2‖ := h.1
      have hR : ‖Neck.shellDomain.val p.2‖ ≤ Neck.outerRadius := h.2
      rw [norm_smul, Real.norm_of_nonneg (by have := p.1.2.1; have := p.1.2.2; positivity),
        add_mul, mul_assoc, inv_mul_cancel₀ (hpos _), mul_one]
      have := p.1.2.1
      have := p.1.2.2
      constructor <;> nlinarith⟩
  have hH : Continuous H := by
    have h2 : Continuous fun p : unitInterval × S => Neck.shellDomain.val p.2 :=
      hv.comp continuous_snd
    have ht : Continuous fun p : unitInterval × S => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    refine Continuous.subtype_mk ?_ _
    exact (((continuous_const.sub ht).mul (h2.norm.inv₀ fun p => hpos _)).add ht).smul h2
  let e : ContinuousMap.HomotopyEquiv S (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    { toFun := r
      invFun := i
      left_inv := ⟨{
        toFun := H
        continuous_toFun := hH
        map_zero_left := fun z => Subtype.ext (by simp [H, r, i]; rfl)
        map_one_left := fun z => Subtype.ext (by simp [H]; rfl) }⟩
      right_inv := by
        have hri : r.comp i = ContinuousMap.id (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
          ContinuousMap.ext fun y => Subtype.ext (by
            show ‖(y : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (y : EuclideanSpace ℝ (Fin 3)) = y
            rw [mem_sphere_zero_iff_norm.1 y.2, inv_one, one_smul])
        rw [hri] }
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  exact e.simplyConnectedSpace

/-- The loops of the two spheres are null-homotopic. -/
theorem homotopic_refl_sphereEnds (z : sphereEnds.surface.carrier) (ℓ : Path z z) :
    ℓ.Homotopic (Path.refl z) := by
  have : SimplyConnectedSpace sphere₂.carrier :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  exact Path.homotopic_refl_sum (A := sphere₂.carrier) (B := sphere₂.carrier)
    (fun _ ℓ => SimplyConnectedSpace.paths_homotopic ℓ _)
    (fun _ ℓ => SimplyConnectedSpace.paths_homotopic ℓ _) z ℓ

/-- Two points of one of the spheres are joined. -/
theorem joined_sphereEnds {z w : sphereEnds.surface.carrier}
    (h : Sum.isLeft z = Sum.isLeft w) : Joined z w := by
  have : SimplyConnectedSpace sphere₂.carrier :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have j : ∀ a b : sphere₂.carrier, Joined a b := PathConnectedSpace.joined
  rcases z with a | a <;> rcases w with b | b
  exacts [(j a b).map continuous_inl, by simp at h, by simp at h, (j a b).map continuous_inr]

/-- The signs `1` on the first sphere and `-1` on the second. -/
def secondSphere : sphereEnds.surface.carrier → ℤˣ :=
  Sum.elim (fun _ => 1) fun _ => -1

theorem isLocallyConstant_secondSphere : IsLocallyConstant secondSphere :=
  (IsLocallyConstant.iff_continuous _).2 (continuous_const.sumElim continuous_const)

variable {σ : _root_.Manifold.RigidSpinStructure sphereEnds.surface.orientation}

/-- The balls as a filling of a spin surface on the two spheres. -/
abbrev ballsOver (σ : _root_.Manifold.RigidSpinStructure sphereEnds.surface.orientation) :
    LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
      (BordismB.ExtendedSpinSurface.mk sphereEnds σ).toExtendedSurface.toOther :=
  balls

/-- The neck as a filling of a spin surface on the two spheres. -/
abbrev neckOver (σ : _root_.Manifold.RigidSpinStructure sphereEnds.surface.orientation) :
    LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
      (BordismB.ExtendedSpinSurface.mk sphereEnds σ).toExtendedSurface.toOther :=
  neck

theorem image_link_neck : neck.link.image = ∅ :=
  image_eq_empty.2 Neck.support_link_shellFilling

theorem image_link_balls : balls.link.image = ∅ :=
  by simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]

/-- The components of the bordisms of the spheres and of the balls correspond. -/
theorem isLeft_eq_of_component {z w : sphereEnds.surface.carrier}
    (h : ConnectedComponents.mk (balls.bordism.outCollar (z, 0)) =
      ConnectedComponents.mk (balls.bordism.outCollar (w, 0))) : Sum.isLeft z = Sum.isLeft w := by
  have hc : Continuous (Sum.elim (fun _ => true) (fun _ => false) :
      BallArc.bordism.carrier ⊕ BallArc.bordism.carrier → Bool) :=
    continuous_const.sumElim continuous_const
  have e := congrArg hc.connectedComponentsLift h
  cases z <;> cases w <;> exact e

/-- The spin variants of two balls are one. -/
theorem subsingleton_spinVariant_balls : Subsingleton (ballsOver σ).SpinVariant :=
  (ballsOver σ).subsingleton_spinVariant (fun _ _ h => joined_sphereEnds (isLeft_eq_of_component h))
    ((ballsOver σ).exists_eq_gauge_of_homotopic_refl image_link_balls fun z ℓ =>
      have : SimplyConnectedSpace BallArc.bordism.carrier := simplyConnectedSpace_ball
      Path.homotopic_refl_sum (A := BallArc.bordism.carrier) (B := BallArc.bordism.carrier)
        (fun _ ℓ => SimplyConnectedSpace.paths_homotopic ℓ _)
        (fun _ ℓ => SimplyConnectedSpace.paths_homotopic ℓ _) z ℓ)

theorem exists_eq_gauge_neck
    (q q' : _root_.Manifold.RigidSpinStructure (neckOver σ).freeOrientation) :
    ∃ k, q' = q.gauge k :=
  (neckOver σ).exists_eq_gauge_of_homotopic_refl image_link_neck (fun _ ℓ =>
    have : SimplyConnectedSpace Neck.shell.carrier := simplyConnectedSpace_shell
    SimplyConnectedSpace.paths_homotopic ℓ _) q q'

/-- The neck has a spin variant for every structure of the two spheres. -/
theorem exists_isSpinVariant_neck
    (σ : _root_.Manifold.RigidSpinStructure sphereEnds.surface.orientation) :
    ∃ q, (neckOver σ).IsSpinVariant q :=
  let ⟨q⟩ := (neckOver σ).nonempty_spin_of_space (g := Neck.shellDomain.val)
    (Neck.shellDomain.contMDiff_val.of_le (by simp)) Neck.shellDomain.bijective_differential_val
  (neckOver σ).exists_isSpinVariant image_link_neck
    (fun ρ => _root_.Manifold.RigidSpinStructure.exists_eq_gauge_of_homotopic_refl
      (by rw [finrank_euclideanSpace_fin]; norm_num) homotopic_refl_sphereEnds ρ σ) q

variable {q : _root_.Manifold.RigidSpinStructure (neckOver σ).freeOrientation}
  (hq : (neckOver σ).IsSpinVariant q)

/-- The spin variants of the neck are a given one and the one with the signs changed. -/
theorem spinVariant_neck_eq_or_eq (v : (neckOver σ).SpinVariant) :
    v = Quotient.mk _ ⟨q, hq⟩ ∨
      v = (neckOver σ).flippedVariant isLocallyConstant_secondSphere hq :=
  have : Nonempty sphere₂.carrier := SpherePlane.connectedSpace.toNonempty
  let y : sphere₂.carrier := Classical.arbitrary _
  (neckOver σ).spinVariant_eq_or_eq isLocallyConstant_secondSphere hq
    (a := Sum.inl y) (b := Sum.inr y) ⟨rfl, rfl⟩
    (fun z => by
      rcases z with a | b
      exacts [Or.inl (joined_sphereEnds rfl), Or.inr (joined_sphereEnds rfl)])
    exists_eq_gauge_neck v

/-- The two variants of the neck are different. -/
theorem flippedVariant_neck_ne :
    (neckOver σ).flippedVariant isLocallyConstant_secondSphere hq ≠ Quotient.mk _ ⟨q, hq⟩ :=
  have : ConnectedSpace (neckOver σ).bordism.carrier := Neck.connectedSpace_shell
  have : Nonempty sphere₂.carrier := SpherePlane.connectedSpace.toNonempty
  let y : sphere₂.carrier := Classical.arbitrary _
  (neckOver σ).flippedVariant_ne isLocallyConstant_secondSphere hq
    (a := Sum.inl y) (b := Sum.inr y) (show (1 : ℤˣ) ≠ -1 by decide)

theorem componentsOffEnd_neck : (neckOver σ).componentsOffEnd = ∅ :=
  have : ConnectedSpace Neck.shell.carrier := Neck.connectedSpace_shell
  (neckOver σ).componentsOffEnd_eq_empty fun z =>
    ⟨Sum.inl (SpherePlane.connectedSpace.toNonempty.some), ConnectedComponents.coe_eq_coe'.2 (by
      rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)⟩

theorem componentsOffEnd_balls : (ballsOver σ).componentsOffEnd = ∅ :=
  have : ConnectedSpace BallArc.bordism.carrier := Neck.connectedSpace_ball
  have key : ∀ a b : BallArc.bordism.carrier,
      ConnectedComponents.mk a = ConnectedComponents.mk b := fun a b =>
    ConnectedComponents.coe_eq_coe'.2 (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
  have : Nonempty sphere₂.carrier := SpherePlane.connectedSpace.toNonempty
  let y : sphere₂.carrier := Classical.arbitrary _
  (ballsOver σ).componentsOffEnd_eq_empty fun z => by
    rcases z with a | a
    · exact ⟨Sum.inl y, congrArg (continuous_inl : Continuous (Sum.inl : BallArc.bordism.carrier →
        BallArc.bordism.carrier ⊕ BallArc.bordism.carrier)).connectedComponentsMap
        (key a (BallArc.bordism.outCollar (y, 0)))⟩
    · exact ⟨Sum.inr y, congrArg (continuous_inr : Continuous (Sum.inr : BallArc.bordism.carrier →
        BallArc.bordism.carrier ⊕ BallArc.bordism.carrier)).connectedComponentsMap
        (key a (BallArc.bordism.outCollar (y, 0)))⟩

end Canon.SpinTQFT

end

/-
The spin flip has no gluing in common with the identity.
-/
import Canon.Lemmas.Checks.BordismB.FlippedSpinCylinder
import Canon.Lemmas.SpinTQFT.Rigid.Transport

/-!
# Spin structures in gluings

The spin flip, the product cylinder with the sheets over one end exchanged, has the same extended
bordism as the product cylinder, and its spin structure is the product one up to isomorphism.  But a
gluing fixes the frames of the ends, so nothing is a gluing of both with a third spin bordism by the
same maps.

## Main result

* `Checks.SpinFlip.exists_not_isGluing`
-/

open Checks.SpinBordism Manifold.OrientedFrameBundle

noncomputable section

namespace Checks.SpinFlip

open BordismB BordismB.ExtendedSpinBordism

/-- **The spin structures count in a gluing.**  Over every extended spin surface with a point there
are a product cylinder and a spin bordism with the same extended bordism, such that no spin bordism
is a gluing of both with a third one by the same maps. -/
theorem exists_not_isGluing (S : ExtendedSpinSurface)
    [Nonempty S.toExtendedSurface.surface.carrier] :
    ∃ (q₀ q : Manifold.RigidSpinStructure
        (BordismB.cylinder S.toExtendedSurface.surface).orientation) (h₀ : _) (h₀' : _) (h : _)
      (h' : _),
    let B := ExtendedBordismB.cylinder S.toExtendedSurface.surface
      S.toExtendedSurface.isLagrangian S.toExtendedSurface.isLagrangian
    (⟨B, q₀, h₀, h₀'⟩ : ExtendedSpinBordism S S).IsCylinder ∧
      ∀ (T : ExtendedSpinSurface) (W X : ExtendedSpinBordism S T) (j₁ : _) (j₂ : _),
        (⟨B, q₀, h₀, h₀'⟩ : ExtendedSpinBordism S S).IsGluing W X j₁ j₂ →
          ¬ (⟨B, q, h, h'⟩ : ExtendedSpinBordism S S).IsGluing W X j₁ j₂ := by
  obtain ⟨q₀, h₀⟩ := exists_isProductSpin S.spin
  have hside : ∀ (t : Set.Icc (0 : ℝ) 1) {p₁ p₂} (δ : Path p₁ p₂),
      (q₀.gauge startSign).toFun (((Path.refl t).prod δ).map (cylinderFrame _).continuous) =
        S.spin.toFun δ := fun t p₁ p₂ δ => by
    show (startSign _)⁻¹ * q₀.toFun _ * startSign _ = _
    rw [h₀.toFun_cylinderFrame, startSign_cylinderFrame, startSign_cylinderFrame, mul_comm,
      ← mul_assoc, mul_inv_cancel, one_mul]
  have hi : (BordismB.cylinder S.toExtendedSurface.surface).IsSpinRestriction
      (BordismB.cylinder S.toExtendedSurface.surface).inCollar 1 (q₀.gauge startSign) S.spin :=
    fun p₁ p₂ δ => ⟨_, _, _, fun t => isEndFrame_cylinderFrame_zero (δ t), hside _ δ⟩
  have ho : (BordismB.cylinder S.toExtendedSurface.surface).IsSpinRestriction
      (BordismB.cylinder S.toExtendedSurface.surface).outCollar (-1) (q₀.gauge startSign) S.spin :=
    fun p₁ p₂ δ => ⟨_, _, _, fun t => isEndFrame_cylinderFrame_one (δ t), hside _ δ⟩
  refine ⟨q₀, q₀.gauge startSign, h₀.isSpinRestriction_inCollar, h₀.isSpinRestriction_outCollar,
    hi, ho, isCylinder_iff.2 ⟨q₀, _, _, h₀, rfl⟩, fun T W X j₁ j₂ h h' => ?_⟩
  obtain ⟨-, ⟨k, hk, e⟩, -⟩ := h
  obtain ⟨-, ⟨k', hk', e'⟩, -⟩ := h'
  -- the frames over a segment, from one end to the other
  obtain ⟨x⟩ := ‹Nonempty S.toExtendedSurface.surface.carrier›
  obtain ⟨p, -⟩ := exists_proj_eq S.toExtendedSurface.surface.orientation (by simp) x
  let θ : Path (⟨0, by simp⟩ : Set.Icc (0 : ℝ) 1) ⟨1, by simp⟩ := ⟨.id _, rfl, rfl⟩
  let γ := (θ.prod (Path.refl p)).map (cylinderFrame _).continuous
  have hin : cylinderFrame S.toExtendedSurface.surface (⟨0, by simp⟩, p) ∈
      (BordismB.cylinder S.toExtendedSurface.surface).endFrames :=
    Or.inl ⟨p, isEndFrame_cylinderFrame_zero p⟩
  have hout : cylinderFrame S.toExtendedSurface.surface (⟨1, by simp⟩, p) ∈
      (BordismB.cylinder S.toExtendedSurface.surface).endFrames :=
    Or.inr ⟨p, isEndFrame_cylinderFrame_one p⟩
  obtain ⟨a, b, δ, hδ, h1⟩ := e _ _ γ
  obtain ⟨a', b', δ', hδ', h2⟩ := e' _ _ γ
  rw [hk _ hin, hk _ hout, one_mul, mul_one] at h1
  rw [hk' _ hin, hk' _ hout, one_mul, mul_one] at h2
  have h3 : X.spin.toFun δ = X.spin.toFun δ' :=
    X.spin.transport.toFun_congr δ δ' fun t => (hδ t).eq (hδ' t)
  have h4 : (startSign _)⁻¹ * q₀.toFun γ * startSign _ = q₀.toFun γ :=
    (h2.trans h3.symm).trans h1.symm
  rw [startSign_cylinderFrame, startSign_cylinderFrame] at h4
  rcases Int.units_eq_one_or (q₀.toFun γ) with h' | h' <;> simp [h'] at h4

end Checks.SpinFlip

end

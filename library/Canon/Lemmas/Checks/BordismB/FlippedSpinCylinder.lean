/-
A spin cylinder that is not the identity.
-/
import Canon.Lemmas.Manifold.FrameBundlePoint
import Canon.Lemmas.SpinTQFT.Rigid.CylinderEnds

/-!
# The spin flip

The two sheets over the frames of one end of a product cylinder may be exchanged. The result is a
spin bordism between the same spin surfaces, with the cylinder as its underlying bordism, but no
product cylinder: it is the nontrivial automorphism of the spin surface over the identity.

## Main results

* `Checks.SpinBordism.exists_not_isCylinder`: every spin surface with a point has such a bordism.
* `Checks.SpinBordism.exists_extended_not_isCylinder`: the same with weights.
-/

open BordismB Manifold Set

noncomputable section

namespace Checks.SpinBordism

/-- The sign that is `-1` on the frames at the time zero of a cylinder. -/
def startSign {M : ClosedOrientedManifold 2} (a : OrientedFrameBundle (cylinder M).orientation) :
    ℤˣ :=
  open Classical in if ((cylinderDiffeomorph M a.1.1).1 : ℝ) = 0 then -1 else 1

/-- The sign of a frame of the cylinder at the time `t`. -/
theorem startSign_cylinderFrame {M : ClosedOrientedManifold 2} (t : Icc (0 : ℝ) 1)
    (p : OrientedFrameBundle M.orientation) :
    startSign (cylinderFrame M (t, p)) = open Classical in if (t : ℝ) = 0 then -1 else 1 := by
  have h : (cylinderDiffeomorph M (cylinderFrame M (t, p)).1.1).1 = t :=
    congrArg Prod.fst (proj_cylinderFrame (t, p))
  rw [startSign, h]

/-- Over a spin surface with a point there is a spin structure on the cylinder that restricts to
the one of the surface at both ends, and yet no product cylinder. -/
theorem exists_not_isCylinder (S : SpinSurface) [Nonempty S.surface.carrier] :
    ∃ W : SpinBordism S S, W.toBordismB = cylinder S.surface ∧ ¬ W.IsCylinder := by
  obtain ⟨q, hq⟩ := exists_isProductSpin S.spin
  have key : ∀ {t₁ t₂ : Icc (0 : ℝ) 1} (θ : Path t₁ t₂) {p₁ p₂} (γ : Path p₁ p₂),
      (q.gauge startSign).toFun ((θ.prod γ).map (cylinderFrame S.surface).continuous) =
        (startSign (cylinderFrame S.surface (t₁, p₁)))⁻¹ * S.spin.toFun γ *
          startSign (cylinderFrame S.surface (t₂, p₂)) := fun θ p₁ p₂ γ => by
    rw [← hq.toFun_cylinderFrame γ θ]
    rfl
  refine ⟨⟨cylinder S.surface, q.gauge startSign, fun p₁ p₂ γ => ⟨_, _, _, fun t =>
    isEndFrame_cylinderFrame_zero (γ t), (key (Path.refl _) γ).trans ?_⟩, fun p₁ p₂ γ => ⟨_, _, _,
      fun t => isEndFrame_cylinderFrame_one (γ t), (key (Path.refl _) γ).trans ?_⟩⟩, rfl, ?_⟩
  · simp [startSign_cylinderFrame]
  · simp [startSign_cylinderFrame]
  · rintro ⟨q', h₀, h₁, hq', e⟩
    cases e
    obtain ⟨p, -⟩ := OrientedFrameBundle.exists_proj_eq S.surface.orientation (by simp)
      (Classical.arbitrary S.surface.carrier)
    let θ : Path (⟨0, by simp⟩ : Icc (0 : ℝ) 1) ⟨1, by simp⟩ :=
      { toFun := id
        continuous_toFun := continuous_id
        source' := rfl
        target' := rfl }
    have h := (hq'.toFun_cylinderFrame (Path.refl p) θ).symm.trans (key θ (Path.refl p))
    rw [startSign_cylinderFrame, startSign_cylinderFrame, if_pos rfl, if_neg one_ne_zero] at h
    rcases Int.units_eq_one_or (S.spin.toFun (Path.refl p)) with h' | h' <;> simp [h'] at h

/-- The same with Lagrangian subspaces and weights: a bordism of weight zero over the cylinder. -/
theorem exists_extended_not_isCylinder (S : ExtendedSpinSurface)
    [Nonempty S.toSpinSurface.surface.carrier] :
    ∃ W : ExtendedSpinBordism S S, W.toExtendedBordismB.weight = 0 ∧ ¬ W.IsCylinder := by
  obtain ⟨W, -, hW⟩ := exists_not_isCylinder S.toSpinSurface
  exact ⟨.ofSpinBordism W 0, rfl, fun h => hW h.2⟩

end Checks.SpinBordism

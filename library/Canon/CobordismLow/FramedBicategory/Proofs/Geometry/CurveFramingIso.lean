import Canon.CobordismLow.Framed.TwoCell
import Canon.Lemmas.CobordismLow.CurveRotation

/-!
# Framings of a curve up to isomorphism of framed 1-bordisms

In the category of framed 1-bordisms between two objects, two framings of one curve whose change
has an angle vanishing near the ends are isomorphic, hence every framing is a rotation of a given
one, by an angle that only counts through its values at the ends. The uniform turnings of a
bordism between empty manifolds compose by adding the numbers of turns.

## Main results

* `CobordismLow.FramedBordism.IsTurningAngle.nonempty_iso`.
* `CobordismLow.FramedBordism.nonempty_iso_rotate`, `nonempty_rotate_iso_rotate`.
* `CobordismLow.FramedBordism.rotationHom_add`.
-/

open CategoryTheory Set

noncomputable section

namespace CobordismLow

namespace FramedBordism

variable {X Y : FramedPoints} {M N : FramedBordism X Y}

/-- Mutually inverse 2-bordisms give isomorphic framed 1-bordisms. -/
theorem nonempty_iso_of_inverse {S : FramedTwoBordism M N} {T : FramedTwoBordism N M}
    {U : FramedTwoBordism M M} (hU : S.IsVertComp T U)
    (hU' : U.IsEquivalent (FramedTwoBordism.id M)) {V : FramedTwoBordism N N}
    (hV : T.IsVertComp S V) (hV' : V.IsEquivalent (FramedTwoBordism.id N)) : Nonempty (M ≅ N) :=
  ⟨⟨FramedTwoCell.mk S, FramedTwoCell.mk T,
    (FramedTwoCell.vcomp_mk hU).trans (FramedTwoCell.mk_eq_mk_iff.2 hU'),
    (FramedTwoCell.vcomp_mk hV).trans (FramedTwoCell.mk_eq_mk_iff.2 hV')⟩⟩

/-- Framed 1-bordisms on one curve whose change of frame has an angle vanishing near the ends are
isomorphic. -/
theorem IsTurningAngle.nonempty_iso {ψ : ℝ × Ambient → ℝ} (h : IsTurningAngle M N ψ) :
    Nonempty (M ≅ N) := by
  obtain ⟨S, T, ⟨U, hU, hU'⟩, ⟨V, hV, hV'⟩, -⟩ := h.exists_inverse
  exact nonempty_iso_of_inverse hU hU' hV hV'

/-- A framed 1-bordism on the curve of `M` is isomorphic to the rotation of `M` by any angle that
agrees near the ends with a continuous angle of its change of frame. -/
theorem nonempty_iso_rotate {φ χ : ℝ × Ambient → ℝ}
    (hc : M.toSurface.carrier = N.toSurface.carrier)
    (hdet : ∀ q ∈ M.toSurface.carrier,
      0 < det2 (FramedSurface.changeMatrix M.toSurface N.toSurface q))
    (hφ : ContinuousOn φ M.curve)
    (hang : ∀ q ∈ M.toSurface.carrier,
      IsAngle (FramedSurface.changeMatrix M.toSurface N.toSurface q) (φ q.2))
    (hχ : ContDiffOn ℝ (⊤ : ℕ∞) χ M.curve) (h : M.IsWholeNearEnds χ) {a b : ℝ} (ha : 0 < a)
    (heq : ∀ x ∈ M.curve, (x.1 < a ∨ b < x.1) → φ x = χ x) :
    Nonempty (N ≅ M.rotate χ hχ h) :=
  (isTurningAngle_rotate hc hdet hφ hang hχ h ha heq).nonempty_iso.map Iso.symm

/-- Rotations by angles that agree near the ends are isomorphic. -/
theorem nonempty_rotate_iso_rotate {χ χ' : ℝ × Ambient → ℝ}
    (hχ : ContDiffOn ℝ (⊤ : ℕ∞) χ M.curve) (h : M.IsWholeNearEnds χ)
    (hχ' : ContDiffOn ℝ (⊤ : ℕ∞) χ' M.curve) (h' : M.IsWholeNearEnds χ') {a b : ℝ} (ha : 0 < a)
    (heq : ∀ x ∈ M.curve, (x.1 < a ∨ b < x.1) → χ' x = χ x) :
    Nonempty (M.rotate χ hχ h ≅ M.rotate χ' hχ' h') :=
  (isTurningAngle_rotate_rotate hχ h hχ' h' ha heq).nonempty_iso

variable (hX : X.carrier = ∅) (hY : Y.carrier = ∅)

/-- The class of the uniform turning of a bordism between empty manifolds through `k` turns. -/
def rotationHom (M : FramedBordism X Y) (k : ℤ) : M ⟶ M :=
  FramedTwoCell.mk (M.rotation hX hY k)

/-- No turns give the identity cell. -/
theorem rotationHom_zero (M : FramedBordism X Y) : rotationHom hX hY M 0 = 𝟙 M :=
  FramedTwoCell.mk_eq_mk_iff.2 (by
    change FramedSurface.IsEquivalent _ _
    rw [toSurface_rotation_zero hX hY]
    exact FramedSurface.IsEquivalent.refl _)

/-- Uniform turnings compose by adding the numbers of turns. -/
theorem rotationHom_add (M : FramedBordism X Y) (k l : ℤ) :
    rotationHom hX hY M k ≫ rotationHom hX hY M l = rotationHom hX hY M (k + l) := by
  obtain ⟨U, hU, hU'⟩ := M.exists_isVertComp_rotation hX hY k l
  exact (FramedTwoCell.vcomp_mk hU).trans (FramedTwoCell.mk_eq_mk_iff.2 hU')

/-- Every uniform turning is invertible. -/
def rotationIso (M : FramedBordism X Y) (k : ℤ) : M ≅ M where
  hom := rotationHom hX hY M k
  inv := rotationHom hX hY M (-k)
  hom_inv_id := by rw [rotationHom_add, add_neg_cancel, rotationHom_zero]
  inv_hom_id := by rw [rotationHom_add, neg_add_cancel, rotationHom_zero]

end FramedBordism

end CobordismLow

/-
The direction of the twist of the category of framed tangles.
-/
import Canon.Lemmas.Tangle.Ribbon.ClassInvariants
import Canon.Lemmas.Tangle.Ribbon.WritheWeight
import Canon.Tangle.FramedRibbon

/-!
# The direction of the full turn

The twist of the category of framed tangles is the right-handed full turn of the framing.  It obeys
the balancing law with the braiding in which the strand from the bottom left crosses in front.  The
inverse is the left-handed full turn, and it does not obey the law: on two strands the two laws
together would undo four crossings of one sign.

## Main results

* `Checks.FramedTwistDirection.isClassOf_twist_inv`: the inverse of the twist is the left-handed
  full turn.
* `Checks.FramedTwistDirection.not_isTwist_symm`: the inverse is not balanced with the braiding.
-/

open CategoryTheory MonoidalCategory TangleB

namespace Checks.FramedTwistDirection

/-- The inverse of the twist at the word `[true]` is the class of the straight ribbon with one
left-handed full turn. -/
theorem isClassOf_twist_inv :
    FramedHom.IsClassOf (FT.twist.inv.app (FT.of [true])) (FramedTangleB.twist (-1)) := by
  let t (n : ℤ) : FT.of [true] ⟶ FT.of [true] :=
    FramedHom.mk (FramedTangleB.twist n) (FramedHom.twist_hasEnds n)
  have ht (m n : ℤ) : t n ≫ t m = t (m + n) := FramedHom.comp_mk_twist m n
  have h1 : FT.twist.hom.app (FT.of [true]) = t 1 := FT.twistHom_singleton true
  have h0 : t 0 = 𝟙 (FT.of [true]) := by
    rw [← cancel_epi (FT.twist.hom.app (FT.of [true])), h1, ht, zero_add]
    exact (Category.comp_id _).symm
  have h : FT.twist.inv.app (FT.of [true]) = t (-1) := by
    rw [← cancel_epi (FT.twist.hom.app (FT.of [true])), FT.twist.hom_inv_id_app, h1, ht,
      neg_add_cancel, h0]
    rfl
  exact h ▸ FramedHom.isClassOf_mk _ _

/-- **The left-handed full turn is not balanced with the braiding**: the inverse of the twist does
not satisfy the law of a twist. -/
theorem not_isTwist_symm : ¬ TensorCat.IsTwist FT.twist.symm := by
  intro h
  obtain ⟨ψ, h1, h2, h3, h4, ht, hb⟩ := FT.exists_writheWeight
  let X : FT := FT.of [false]
  have hr : ∀ f : X ⟶ X, ψ (f ▷ X) = ψ f := fun f => by
    obtain ⟨s, hs⟩ := h3 X X X
    have h := hs (𝟙 X)
    rw [id_whiskerRight, h1, h1, mul_one] at h
    rw [hs, ← h, one_mul]
  have hl : ∀ f : X ⟶ X, ψ (X ◁ f) = ψ f := fun f => by
    obtain ⟨s, hs⟩ := h4 X X X
    have h := hs (𝟙 X)
    rw [whiskerLeft_id, h1, h1, mul_one] at h
    rw [hs, ← h, one_mul]
  have hm : ∀ f g : X ⟶ X, ψ (f ⊗ₘ g) = ψ f * ψ g := fun f g => by
    rw [MonoidalCategory.tensorHom_def, h2, hr, hl]
  have hinv : ∀ Y : FT, ψ (FT.twist.hom.app Y) * ψ (FT.twist.inv.app Y) = 1 := fun Y => by
    rw [← h2, FT.twist.hom_inv_id_app Y]
    exact h1 Y
  have hpos : ψ (FT.twist.hom.app (X ⊗ X)) = 2 * (2 * (2 * 2)) := by
    refine (congrArg ψ (FT.isTwist_twistIso X X)).trans ?_
    rw [h2, h2, hb]
    exact congrArg (fun q => 2 * (2 * q)) ((hm _ _).trans (congrArg₂ (· * ·) ht ht))
  have hneg : ψ (FT.twist.inv.app (X ⊗ X)) =
      2 * (2 * (ψ (FT.twist.inv.app X) * ψ (FT.twist.inv.app X))) := by
    refine (congrArg ψ (h X X)).trans ?_
    rw [h2, h2, hb]
    exact congrArg (fun q => 2 * (2 * q)) (hm _ _)
  have hX := hinv X
  have hXX := hinv (X ⊗ X)
  rw [show ψ (FT.twist.hom.app X) = 2 from ht] at hX
  rw [hpos, hneg, show ψ (FT.twist.inv.app X) = 2⁻¹ by linarith] at hXX
  norm_num at hXX

end Checks.FramedTwistDirection

import Canon.Coxeter.ArtinTypes
import Canon.GarsideBaxter.DualArtin
import Canon.GroupTheory.Coxeter.Basic

/-!
# The dual presentation of an affine Artin group

For an irreducible affine Coxeter system and a Coxeter element, the Artin group is the dual Artin
group.
-/

namespace GarsideBaxter

/-- **The dual presentation of affine Artin groups** (McCammond–Sulway). Let `(W, S)` be a
Coxeter system of irreducible affine type and `w` a product of the elements of `S` in some order.
Then `S` lies in `[1, w]`, and sending each standard generator of the Artin group to the
generator `[s]` defines an isomorphism onto the dual Artin group.

Catalogue: qt-thm-w-step-dual-presentation-of-affine-artin-groups -/
theorem exists_dualArtinGroup_equiv {B W : Type*} [Finite B] [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (hM : M.IsIrreducibleAffine) {w : W}
    (hw : IsCoxeterElement cs w) :
    ∃ hS : ∀ i, cs.simple i ∈ reflectionInterval cs w,
      ∃ φ : M.BraidGroup ≃* DualArtinGroup cs w,
        ∀ i, φ (M.braidGenerator i) =
          DualArtinGroup.of cs w ⟨cs.simple i, cs.isReflection_simple i, hS i⟩ :=
  sorry

end GarsideBaxter

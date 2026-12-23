/-
The 2-morphisms of the homotopy 2-category as isomorphism classes of 2-morphisms.
-/
import Canon.CobordismLurie.HomotopyBicategory
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects

/-!
# The 2-morphisms of the homotopy 2-category

In the homotopy 2-category of a complete n-fold Segal space `X` a 2-morphism from `f` to `g` is an
isomorphism class of 2-morphisms of `X` from `f` to `g`.

## Main results

* `CobordismLurie.HomotopyBicategory.exists_equiv_twoMorphisms`
-/

universe u

open CategoryTheory Opposite HigherCat FurtherTheory.FusionLoops.HigherCat

namespace CobordismLurie.HomotopyBicategory

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} {hX : IsNFoldSegal X}

/-- **The 2-morphisms of `h₂ X` are the isomorphism classes of 2-morphisms of `X`.** -/
theorem exists_equiv_twoMorphisms (hc : IsCompleteNFoldSegal X) {a b : HomotopyBicategory X hX}
    (f g : a ⟶ b) :
    ∃ e : Quot (IsEquivalentObj ((X.homSpace a.obj b.obj).homSpace f.arrow g.arrow)) ≃ (f ⟶ g),
      ∀ x, e (Quot.mk _ x) = SSet.π₀.mk x := by
  have h := isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hc a.obj b.obj) f.arrow g.arrow)
  have key : ∃ e : Quot (IsEquivalentObj ((X.homSpace a.obj b.obj).homSpace f.arrow g.arrow)) ≃
      SSet.π₀ (((X.homSpace a.obj b.obj).homSpace f.arrow g.arrow).obj (op (zeroIndex n))),
      ∀ x, e (Quot.mk _ x) = SSet.π₀.mk x :=
    ⟨Equiv.ofBijective (Quot.lift SSet.π₀.mk fun x y => (h x y).1)
      ⟨Quot.ind fun x => Quot.ind fun y e => Quot.sound ((h x y).2 e),
        fun φ => (SSet.π₀.mk_surjective φ).imp' (Quot.mk _) fun _ => id⟩, fun _ => rfl⟩
  exact key

end CobordismLurie.HomotopyBicategory

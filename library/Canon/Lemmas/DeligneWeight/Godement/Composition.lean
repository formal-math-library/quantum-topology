/-
Pull-backs of Godement's resolution along composites of continuous maps.
-/
import Canon.Lemmas.DeligneWeight.Godement.Basic

/-!
# The pull-backs of Godement's resolution are a functor

## Main results

* `ComparisonTheorems.DeligneWeight.godementPullback_comp_apply`: the pull-back along a composite is the
  composite of the pull-backs.
-/

open CategoryTheory TopologicalSpace Opposite TopCat.Presheaf
open scoped AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.DeligneWeight

variable {X Y Z : TopCat.{0}}

/-- The pull-back of a discontinuous section along `f`, at the point `x`: if near `f x` the section
is the germ of `t`, the pull-back is the germ of the pull-back of `t`. -/
theorem godementPullback_succ_apply (f : X ⟶ Y) (F : RationalPresheaf X) (n : ℕ) {V W : Opens Y}
    (s : (godement (f _* F) (n + 1)).obj (op V)) (x : (Opens.map f).obj V) (hx : f x.1 ∈ W)
    (t : (godement (f _* F) n).obj (op W))
    (h : s ⟨f x.1, x.2⟩ = (godement (f _* F) n).germ W (f x.1) hx t) :
    (godementPullback f F (n + 1)).app (op V) s x =
      (godement F n).germ ((Opens.map f).obj W) x.1 hx ((godementPullback f F n).app (op W) t) := by
  change (godement F n).stalkPushforward _ f x.1
    (stalkMap (godementPullback f F n) (f x.1) (s ⟨f x.1, x.2⟩)) = _
  rw [h, stalkMap_germ]
  exact ConcreteCategory.congr_hom (stalkPushforward_germ _ f (godement F n) W x.1 hx) _

/-- **The pull-back of Godement's resolution along a composite** is the composite of the
pull-backs. -/
theorem godementPullback_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (F : RationalPresheaf X) (n : ℕ)
    (V : Opens Z) (s : (godement ((f ≫ g) _* F) n).obj (op V)) :
    (godementPullback (f ≫ g) F n).app (op V) s =
      (godementPullback f F n).app (op ((Opens.map g).obj V))
        ((godementPullback g (f _* F) n).app (op V) s) := by
  induction n generalizing V with
  | zero => rfl
  | succ n ih =>
    funext x
    obtain ⟨W, hW, t, ht⟩ := exists_germ_eq (godement ((f ≫ g) _* F) n) (s ⟨g (f x.1), x.2⟩)
    refine (godementPullback_succ_apply (f ≫ g) F n s x hW t ht.symm).trans ?_
    rw [ih]
    exact (godementPullback_succ_apply f F n (V := (Opens.map g).obj V) _ x hW _
      (godementPullback_succ_apply g (f _* F) n s ⟨f x.1, x.2⟩ hW t ht.symm)).symm

end ComparisonTheorems.DeligneWeight

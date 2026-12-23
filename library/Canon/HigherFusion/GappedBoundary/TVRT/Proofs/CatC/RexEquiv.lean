/-
Equivalences of displayed categories.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexHom

/-!
# Equivalences of displayed categories

## Main definitions

* `FurtherProofs.CatC.Displayed.IsEquiv F`: the displayed functor `F` is an equivalence.
* `FurtherProofs.CatC.Displayed.IsSkeletal V`: isomorphic objects are equal.
-/

open CategoryTheory HigherCat

namespace FurtherProofs.CatC.Displayed

variable {m : SegalGamma} {P : Type} [Preorder P] {V V' : Displayed m P}

/-- A displayed functor that is bijective on morphisms, reaches every object up to isomorphism and
keeps scalars. -/
structure IsEquiv (F : V ⟶ V') : Prop where
  /-- It is bijective on morphisms. -/
  bijective : ∀ {i j : P} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {x : V.Ob i r}
    {y : V.Ob j (r ≫ g)}, Function.Bijective (F.map (h := h) (g := g) (x := x) (y := y))
  /-- It reaches every object up to isomorphism. -/
  exists_iso : ∀ {i : P} {k : SegalGamma} {r : m ⟶ k} (y : V'.Fib i r),
    ∃ x : V.Fib i r, Nonempty ((Map.fib F i r).obj x ≅ y)
  /-- It keeps scalars. -/
  map_scal : ∀ {i : P} {r : m ⟶ (1 : ℕ)} (x : V.Ob i r) (z : ℂ),
    F.map (V.scal x z) = V'.scal (F.obj x) z

/-- A displayed category in which isomorphic objects are equal. -/
def IsSkeletal (V : Displayed m P) : Prop :=
  ∀ {i : P} {k : SegalGamma} {r : m ⟶ k} {x y : V.Fib i r}, Nonempty (x ≅ y) → x = y

end FurtherProofs.CatC.Displayed

/-
Right exact functors between displayed categories of families of linear categories.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexFamilies

/-!
# Right exact displayed functors

A family of right exact linear functors gives a displayed functor between the displayed categories
of its sources and targets. It preserves cocartesian morphisms and is right exact and linear over
the maps to `⟨1⟩`.

## Main definitions

* `FurtherProofs.CatC.Displayed.Map.fib`: the functor over a map of finite pointed sets.
* `FurtherProofs.CatC.Displayed.Trans`: transformations of displayed functors.
* `FurtherProofs.CatC.Displayed.IsRexMap`: right exact displayed functors.
-/

open CategoryTheory CategoryTheory.Limits HigherCat

namespace FurtherProofs.CatC.Displayed

variable {m : SegalGamma} {P : Type} [Preorder P] {V V' : Displayed m P}

/-- The functor between the categories of objects over `i` and `r`. -/
@[simps]
def Map.fib (F : Map V V') (i : P) {k : SegalGamma} (r : m ⟶ k) : V.Fib i r ⥤ V'.Fib i r where
  obj x := F.obj x
  map a := F.map a
  map_id x := F.map_id x
  map_comp a b := F.map_comp a b

/-- A transformation of displayed functors. -/
@[ext]
structure Trans (F G : Map V V') where
  /-- The components. -/
  app : ∀ {i : P} {k : SegalGamma} {r : m ⟶ k} (x : V.Ob i r),
    V'.Hom (le_refl i) (𝟙 k) (F.obj x) (G.obj x)
  naturality : ∀ {i j : P} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {x : V.Ob i r}
    {y : V.Ob j (r ≫ g)} (a : V.Hom h g x y),
    (V'.comp (app x) (G.map a) : V'.Hom h g (F.obj x) (G.obj y)) =
      V'.comp (F.map a) (app (r := r ≫ g) y)

/-- A displayed functor that comes from a family of right exact linear functors. -/
structure IsRexMap (F : Map V V') : Prop where
  /-- It preserves cocartesian morphisms. -/
  isCocart : ∀ {i j : P} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {x : V.Ob i r}
    {y : V.Ob j (r ≫ g)} {a : V.Hom h g x y}, V.IsCocart a → V'.IsCocart (F.map a)
  /-- It is right exact over maps to `⟨1⟩`. -/
  preservesFiniteColimits : ∀ (i : P) (r : m ⟶ (1 : ℕ)), PreservesFiniteColimits (F.fib i r)
  /-- It is linear. -/
  map_scal : ∀ {i : P} {r : m ⟶ (1 : ℕ)} (x : V.Ob i r) (z : ℂ),
    F.map (V.scal x z) = V'.scal (F.obj x) z

end FurtherProofs.CatC.Displayed

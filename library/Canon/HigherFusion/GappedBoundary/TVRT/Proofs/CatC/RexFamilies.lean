/-
Displayed categories of families of finitely cocomplete linear categories.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Lifts
import Canon.Lemmas.FurtherProofs.CatC.Kelly

/-!
# Families of finitely cocomplete linear categories as displayed categories

A family of `m` finitely cocomplete `ℂ`-linear categories gives a displayed category over `⟨m⟩`:
its objects over `r : ⟨m⟩ ⟶ ⟨k⟩` are the families of `k` objects of the Kelly products of the
categories with indices in the fibres of `r`. The displayed categories of this kind are singled out
by their universal properties, which pass to restrictions at once. Right exact linear functors give
displayed categories over `[1]`.

## Main definitions

* `FurtherProofs.CatC.Displayed.Fib W i r`: the category of objects over `i` and `r`.
* `FurtherProofs.CatC.Displayed.PushFunctor`: functors that move objects by cocartesian morphisms.
* `FurtherProofs.CatC.Displayed.IsRexFamily`: displayed categories of families of finitely
  cocomplete linear categories.
* `FurtherProofs.CatC.Displayed.IsRexEdge`: displayed categories of families of right exact
  linear functors.
-/

open CategoryTheory CategoryTheory.Limits HigherCat

namespace FurtherProofs.CatC.Displayed

variable {m m' : SegalGamma} {P Q : Type} [Preorder P] [Preorder Q] (W : Displayed m P)

/-- The category of objects over `i` and `r`. -/
def Fib (i : P) {k : SegalGamma} (r : m ⟶ k) : Type :=
  W.Ob i r

instance {i : P} {k : SegalGamma} {r : m ⟶ k} : Category (W.Fib i r) where
  Hom x y := W.Hom (le_refl i) (𝟙 k) x y
  id x := W.id x
  comp a b := W.comp a b
  id_comp a := W.id_comp a
  comp_id a := W.comp_id a
  assoc a b c := W.assoc a b c

/-- A cocartesian morphism: morphisms out of its source over a composite factor uniquely through
it. -/
def IsCocart {i j : P} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {x : W.Ob i r}
    {y : W.Ob j (r ≫ g)} (a : W.Hom h g x y) : Prop :=
  ∀ {n : P} (h' : j ≤ n) {l' : SegalGamma} (g' : l ⟶ l') (z : W.Ob n (r ≫ g ≫ g')),
    Function.Bijective fun b : W.Hom h' (r := r ≫ g) g' y z =>
      (W.comp a b : W.Hom (h.trans h') (g ≫ g') x z)

/-- A functor that moves the objects over `i` and `r` along `i ≤ j` and `g` by cocartesian
morphisms. -/
structure PushFunctor {i j : P} (h : i ≤ j) {k l : SegalGamma} (r : m ⟶ k) (g : k ⟶ l) where
  /-- The functor. -/
  functor : W.Fib i r ⥤ W.Fib j (r ≫ g)
  /-- The cocartesian morphisms. -/
  arrow : ∀ x : W.Fib i r, W.Hom h g x (functor.obj x)
  isCocart : ∀ x, W.IsCocart (arrow x)
  naturality : ∀ {x y : W.Fib i r} (f : x ⟶ y),
    (W.comp f (arrow y) : W.Hom h g x (functor.obj y)) = W.comp (arrow x) (functor.map f)

variable {W}

/-- Restriction of functors that move objects. -/
def PushFunctor.restrict (f : m ⟶ m') (t : Q →o P) {i j : Q} {h : i ≤ j} {k l : SegalGamma}
    {r : m' ⟶ k} {g : k ⟶ l} (F : W.PushFunctor (t.monotone h) (f ≫ r) g) :
    (W.restrict f t).PushFunctor h r g where
  functor := F.functor
  arrow := F.arrow
  isCocart x := fun h' _ g' z => F.isCocart x (t.monotone h') g' z
  naturality := F.naturality

/-- A displayed category over `⟨m⟩` that comes from a family of `m` finitely cocomplete linear
categories: objects move along maps of finite pointed sets, they are families of objects over maps
to `⟨1⟩`, these form finitely cocomplete linear categories with the given scalars, and moving
objects along a map to `⟨1⟩` is a Kelly product in the variables that the map does not forget. -/
structure IsRexFamily (V : Displayed m (Fin 1)) : Prop where
  /-- Objects move along maps of finite pointed sets. -/
  exists_isCocart : ∀ {k l : SegalGamma} {r : m ⟶ k} (g : k ⟶ l) (x : V.Ob 0 r),
    ∃ (y : V.Ob 0 (r ≫ g)) (a : V.Hom (le_refl 0) g x y), V.IsCocart a
  /-- Families of objects over maps to `⟨1⟩` come from an object. -/
  exists_obj : ∀ {k : ℕ} {r : m ⟶ k}
    (x : ∀ j : Fin k, V.Ob 0 (r ≫ SegalGamma.segalMorphism k j)),
    ∃ (y : V.Ob 0 r) (a : ∀ j, V.Hom (le_refl 0) (SegalGamma.segalMorphism k j) y (x j)),
      ∀ j, V.IsCocart (a j)
  /-- Morphisms to an object are families of morphisms to its images over maps to `⟨1⟩`. -/
  bijective : ∀ {k : SegalGamma} {l : ℕ} {r : m ⟶ k} {g : k ⟶ l} {x : V.Ob 0 r}
    {y : V.Ob 0 (r ≫ g)} {z : ∀ j : Fin l, V.Ob 0 (r ≫ g ≫ SegalGamma.segalMorphism l j)}
    (a : ∀ j, V.Hom (le_refl 0) (r := r ≫ g) (SegalGamma.segalMorphism l j) y (z j)),
    (∀ j, V.IsCocart (a j)) → Function.Bijective fun (b : V.Hom (le_refl 0) g x y) (j : Fin l) =>
      (V.comp b (a j) : V.Hom (le_refl 0) (g ≫ SegalGamma.segalMorphism l j) x (z j))
  /-- The categories of objects over maps to `⟨1⟩` are finitely cocomplete. -/
  hasFiniteColimits : ∀ r : m ⟶ (1 : ℕ), HasFiniteColimits (V.Fib 0 r)
  /-- They are linear, with the given scalars, and moving objects is a Kelly product. -/
  exists_isKelly : ∃ (_ : ∀ r : m ⟶ (1 : ℕ), Preadditive (V.Fib 0 r))
    (_ : ∀ r : m ⟶ (1 : ℕ), Linear ℂ (V.Fib 0 r)),
    (∀ {r : m ⟶ (1 : ℕ)} (x : V.Fib 0 r) (z : ℂ), z • 𝟙 x = V.scal x z) ∧
    ∀ {k : SegalGamma} (r : m ⟶ k) (g : k ⟶ (1 : ℕ)),
      ∃ (π : ∀ j : Fin k, V.PushFunctor (le_refl 0) r (SegalGamma.segalMorphism k j))
        (γ : V.PushFunctor (le_refl 0) r g)
        (q : (∀ j : Fin k, V.Fib 0 (r ≫ SegalGamma.segalMorphism k j)) ⥤ V.Fib 0 (r ≫ g)),
        Nonempty (Functor.pi' (fun j => (π j).functor) ⋙ q ≅ γ.functor) ∧
          IsKelly {j | g.hom.toFun j.succ ≠ 0} q

theorem IsRexFamily.restrict {V : Displayed m (Fin 1)} (hV : V.IsRexFamily) (f : m ⟶ m') :
    (V.restrict f OrderHom.id).IsRexFamily where
  exists_isCocart {k l r} g x := by
    obtain ⟨y, a, ha⟩ := hV.exists_isCocart (r := f ≫ r) g x
    exact ⟨y, a, fun {n} h' _ g' z => ha (n := n) h' g' z⟩
  exists_obj {k r} x := by
    obtain ⟨y, a, ha⟩ := hV.exists_obj (r := f ≫ r) x
    exact ⟨y, a, fun j {n} h' _ g' z => ha j (n := n) h' g' z⟩
  bijective {k l r g x y z} a ha :=
    hV.bijective (r := f ≫ r) a fun j {n} h' _ g' z => ha j (n := n) h' g' z
  hasFiniteColimits r := hV.hasFiniteColimits (f ≫ r)
  exists_isKelly := by
    obtain ⟨a, b, hab, h⟩ := hV.exists_isKelly
    refine ⟨fun r => a (f ≫ r), fun r => b (f ≫ r), fun x z => hab x z, fun r g => ?_⟩
    obtain ⟨π, γ, q, e, hq⟩ := h (f ≫ r) g
    exact ⟨fun j => (π j).restrict f OrderHom.id, γ.restrict f OrderHom.id, q, e, hq⟩

/-- A displayed category over `⟨m⟩` and `[1]` that comes from a family of right exact linear
functors. -/
structure IsRexEdge (W : Displayed m (Fin 2)) : Prop where
  /-- The vertices are families of finitely cocomplete linear categories. -/
  isRexFamily : ∀ i, IsRexFamily ((vertex i).obj W)
  /-- Objects move along maps of finite pointed sets and the edge. -/
  exists_isCocart : ∀ {i j : Fin 2} (h : i ≤ j) {k l : SegalGamma} {r : m ⟶ k} (g : k ⟶ l)
    (x : W.Ob i r), ∃ (y : W.Ob j (r ≫ g)) (a : W.Hom h g x y), W.IsCocart a
  /-- Moving objects over maps to `⟨1⟩` along the edge is right exact. -/
  exists_preservesFiniteColimits : ∀ {i j : Fin 2} (h : i ≤ j) (r : m ⟶ (1 : ℕ)),
    ∃ F : W.PushFunctor h r (𝟙 _), PreservesFiniteColimits F.functor
  /-- It is linear. -/
  scal_comp : ∀ {i j : Fin 2} {h : i ≤ j} {r : m ⟶ (1 : ℕ)} {x : W.Ob i r} {y : W.Ob j r}
    (a : W.Hom h (𝟙 _) x y) (z : ℂ),
    (W.comp (W.scal x z) a : W.Hom h (𝟙 _) x y) = W.comp a (W.scal y z)

theorem IsRexEdge.restrict {W : Displayed m (Fin 2)} (hW : W.IsRexEdge) (f : m ⟶ m')
    (t : Fin 2 →o Fin 2) : (W.restrict f t).IsRexEdge where
  isRexFamily i := (hW.isRexFamily (t i)).restrict f
  exists_isCocart {i j} h {k l r} g x := by
    obtain ⟨y, a, ha⟩ := hW.exists_isCocart (t.monotone h) (r := f ≫ r) g x
    exact ⟨y, a, fun {n} h' _ g' z => ha (t.monotone h') g' z⟩
  exists_preservesFiniteColimits {i j} h r := by
    obtain ⟨F, hF⟩ := hW.exists_preservesFiniteColimits (t.monotone h) (f ≫ r)
    exact ⟨F.restrict f t, hF⟩
  scal_comp a z := hW.scal_comp a z

end FurtherProofs.CatC.Displayed

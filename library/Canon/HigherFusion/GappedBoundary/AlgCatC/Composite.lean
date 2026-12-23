/-
Composition in the Morita 3-category of finitely cocomplete categories: relative
Deligne–Kelly products of bimodule categories.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Bicategory
import Canon.TensorCat.BimoduleAssociator
import Canon.TensorCat.RelativeDeligneKelly

/-!
# Composition in `Alg₁(Cat_k)`

The composite of `M : A → B` and `N : B → C` is the relative Deligne–Kelly product
`N ⊠_B M`, with the left action of `C` and the right action of `A`. It is presented by its
universal property and not constructed.

* `HigherFusion.BimodCatC.Composite M N P`: `P` is presented as the composite.
* `HigherFusion.BimodCatC.Composite.IsInduced`: composition of 2-morphisms along an object.
* `HigherFusion.BimodCatC.Composite.IsAssociator`: the associativity equivalence.
-/

namespace HigherFusion

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w

variable {k : Type w} [Field k]

namespace BimodCatC

/-- A presentation of `P : A → C` as the composite of the 1-morphisms `M : A → B` and
`N : B → C` of `Alg₁(Cat_k)`, that is, as the relative Deligne–Kelly product `N ⊠_B M`: a
`B`-balanced functor `(n, m) ↦ n ⊠ m`, universal among balanced functors into linear categories
with finite colimits, that commutes coherently with the left actions of `C` and the right
actions of `A`.

Convention: no product is chosen; composites are presentations by the universal property.

See more: freed-teleman-gapped-boundary-3d p.5 -/
structure Composite {A B C : TensorCatC k} (M : BimodCatC k A B) (N : BimodCatC k B C)
    (P : BimodCatC k A C) where
  /-- The balanced functor `(n, m) ↦ n ⊠ m`. -/
  functor : BalancedFunctor k B.carrier N.carrier M.carrier P.carrier
  /-- The balanced functor is universal. -/
  isRelativeDeligneKellyProduct : IsRelativeDeligneKellyProduct k functor
  /-- For every `m` the functor `n ↦ n ⊠ m` commutes with the left actions of `C`. -/
  leftLinear : ∀ m : M.carrier, Functor.LeftLinear (functor.functor.flip.obj m) C.carrier
  /-- For every `n` the functor `m ↦ n ⊠ m` commutes with the right actions of `A`. -/
  rightLinear : ∀ n : N.carrier, Functor.RightLinear (functor.functor.obj n) A.carrier
  /-- The two families of linear structures are compatible with each other and with the
  balancing. -/
  isBimoduleBalanced : functor.IsBimoduleBalanced C.carrier A.carrier

namespace Composite

section

variable {A B C : TensorCatC k} {M : BimodCatC k A B} {N : BimodCatC k B C}
  {P : BimodCatC k A C}

/-- In a composite, `n ↦ n ⊠ m` commutes with the left actions of the last object. -/
instance instLeftLinear (c : Composite M N P) (m : M.carrier) :
    Functor.LeftLinear (c.functor.functor.flip.obj m) C.carrier :=
  c.leftLinear m

/-- In a composite, `m ↦ n ⊠ m` commutes with the right actions of the first object. -/
instance instRightLinear (c : Composite M N P) (n : N.carrier) :
    Functor.RightLinear (c.functor.functor.obj n) A.carrier :=
  c.rightLinear n

end

variable {A B : TensorCatC k}

section Induced

variable {C : TensorCatC k} {M M' : BimodCatC k A B} {N N' : BimodCatC k B C}
  {P P' : BimodCatC k A C}

/-- The 2-morphism `H : P ⟶ P'` is the composite along an object of the 2-morphisms
`F : M ⟶ M'` and `G : N ⟶ N'`, for presentations of `P` and `P'` as composites: there are
isomorphisms `H (n ⊠ m) ≅ G n ⊠ F m`, natural in both variables, that respect the balancing and
the two outer families of lineators.

See more: freed-teleman-gapped-boundary-3d p.5
See more: dsps-dualizable-tensor-categories p.42 -/
def IsInduced (c : Composite M N P) (c' : Composite M' N' P') (F : M ⟶ M') (G : N ⟶ N')
    (H : P ⟶ P') : Prop :=
  ∃ e : ∀ (n : N.carrier) (m : M.carrier),
      H.toFunctor.obj ((c.functor.functor.obj n).obj m) ≅
        (c'.functor.functor.obj (G.toFunctor.obj n)).obj (F.toFunctor.obj m),
    (∀ {n n' : N.carrier} {m m' : M.carrier} (g : n ⟶ n') (f : m ⟶ m'),
      H.toFunctor.map ((c.functor.functor.map g).app m ≫ (c.functor.functor.obj n').map f) ≫
          (e n' m').hom =
        (e n m).hom ≫ (c'.functor.functor.map (G.toFunctor.map g)).app (F.toFunctor.obj m) ≫
          (c'.functor.functor.obj (G.toFunctor.obj n')).map (F.toFunctor.map f)) ∧
    (∀ (n : N.carrier) (β : B.carrier) (m : M.carrier),
      H.toFunctor.map (c.functor.balancing n β m).hom ≫ (e n (β ⊙ₗ m)).hom ≫
          (c'.functor.functor.obj (G.toFunctor.obj n)).map (δₗ F.toFunctor β m) =
        (e (n ⊙ᵣ β) m).hom ≫
          (c'.functor.functor.map (δᵣ G.toFunctor n β)).app (F.toFunctor.obj m) ≫
            (c'.functor.balancing (G.toFunctor.obj n) β (F.toFunctor.obj m)).hom) ∧
    (∀ (γ : C.carrier) (n : N.carrier) (m : M.carrier),
      H.toFunctor.map (δₗ (c.functor.functor.flip.obj m) γ n) ≫
          δₗ H.toFunctor γ ((c.functor.functor.obj n).obj m) ≫ (γ ⊴ₗ (e n m).hom) =
        (e (γ ⊙ₗ n) m).hom ≫
          (c'.functor.functor.map (δₗ G.toFunctor γ n)).app (F.toFunctor.obj m) ≫
            δₗ (c'.functor.functor.flip.obj (F.toFunctor.obj m)) γ (G.toFunctor.obj n)) ∧
    ∀ (n : N.carrier) (m : M.carrier) (α : A.carrier),
      H.toFunctor.map (δᵣ (c.functor.functor.obj n) m α) ≫
          δᵣ H.toFunctor ((c.functor.functor.obj n).obj m) α ≫ ((e n m).hom ⊵ᵣ α) =
        (e n (m ⊙ᵣ α)).hom ≫
          (c'.functor.functor.obj (G.toFunctor.obj n)).map (δᵣ F.toFunctor m α) ≫
            δᵣ (c'.functor.functor.obj (G.toFunctor.obj n)) (F.toFunctor.obj m) α

end Induced

/-- The 2-morphism `a : X ⟶ Y` is the associativity equivalence
`(L ⊠ N) ⊠ M ≃ L ⊠ (N ⊠ M)` of the composition of `M : A → B`, `N : B → C` and `L : C → D`,
where `cR` presents `R = L ⊠ N`, `cX` presents `X` as the composite of `M` and `R`, `cQ`
presents `Q = N ⊠ M` and `cY` presents `Y` as the composite of `Q` and `L`.

See more: freed-teleman-gapped-boundary-3d p.5
See more: standard notion (associativity of relative tensor products) -/
def IsAssociator {C D : TensorCatC k} {M : BimodCatC k A B} {N : BimodCatC k B C}
    {L : BimodCatC k C D} {R : BimodCatC k B D} {Q : BimodCatC k A C} {X Y : BimodCatC k A D}
    (cR : Composite N L R) (cX : Composite M R X) (cQ : Composite M N Q)
    (cY : Composite Q L Y) (a : X ⟶ Y) : Prop :=
  TensorCat.IsAssociator cR.functor cX.functor cQ.functor cY.functor a

end Composite

end BimodCatC

end HigherFusion

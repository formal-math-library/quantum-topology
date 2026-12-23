import Canon.HigherCat.EssentiallyConstant
import Canon.HigherCat.Core.Sanity
import Canon.HigherCat.NFold.Sanity
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherCat.DiscreteDouble

/-!
# Tests for essential constancy through the constant diagram

* The map from the constant diagram is the identity at the multi-index `(0, …, 0)`, its
  components are the degeneracy maps, and every map from a constant diagram to `X` factors
  through it in exactly one way.
* The condition is the essential constancy `IsEssentiallyConstant` of n-fold Segal spaces: each
  degeneracy map from the level `(0, …, 0)` is a weak homotopy equivalence. Equivalently `X`
  receives a levelwise weak equivalence from some constant diagram, and equivalently all its
  structure maps are weak homotopy equivalences.
* Constant diagrams are essentially constant, and so is every diagram without directions. With
  discrete levels the condition says that all degeneracy maps from the level `(0, …, 0)` are
  bijective.
* The nerve of the order `0 < 1` is not essentially constant: it has an arrow that is not an
  identity. A diagram that is constant in one direction only is not essentially constant.
* An essentially constant diagram need not be constant: the nerves of the codiscrete
  categories on the simplices of a nerve have contractible levels, and a degeneracy map that is
  not an isomorphism.
* In an n-fold Segal space, the diagrams behind an index `0` are essentially constant.
-/

namespace HigherCat

namespace EssentiallyConstantSanity

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

variable {n : ℕ}

/-! ### The map from the constant diagram -/

/-- The component of the map from the constant diagram at a multi-index `k` is the degeneracy
map from the level `(0, …, 0)` to the level `k`. -/
theorem constCoreMap_app (X : NUpleSimplicialSpace.{u} n) (k : Fin n → SimplexCategory) :
    X.constCoreMap.app (op k) = X.map (toZero k).op :=
  rfl

/-- At the multi-index `(0, …, 0)` the map from the constant diagram is the identity. -/
theorem constCoreMap_app_zero (X : NUpleSimplicialSpace.{u} n) :
    X.constCoreMap.app (op (zeroIndex n)) = 𝟙 X.core :=
  CoreSanity.coreInclusion_app_zero X

/-- Composition with the map from the constant diagram is a bijection from the maps of a
simplicial set `K` to the level `(0, …, 0)` of `X` onto the maps from the constant n-uple
simplicial space at `K` to `X`. -/
theorem bijective_const_map_comp_constCoreMap (K : SSet.{u}) (X : NUpleSimplicialSpace.{u} n) :
    Function.Bijective fun f : K ⟶ X.core =>
      (Functor.const (Fin n → SimplexCategory)ᵒᵖ).map f ≫ X.constCoreMap :=
  CoreSanity.bijective_const_map_comp_coreInclusion K X

/-! ### Equivalent forms -/

/-- The condition is essential constancy in the form used for n-fold Segal spaces: each
degeneracy map from the level `(0, …, 0)` to a level `k` is a weak homotopy equivalence. -/
theorem isEssentiallyConstantDiagram_iff_isEssentiallyConstant (X : NUpleSimplicialSpace.{u} n) :
    IsEssentiallyConstantDiagram X ↔ IsEssentiallyConstant X :=
  ⟨fun h k => h (op k), fun h k => h k.unop⟩

/-- An n-uple simplicial space is essentially constant exactly when it receives a levelwise
weak homotopy equivalence from some constant diagram. -/
theorem isEssentiallyConstantDiagram_iff_exists_const (X : NUpleSimplicialSpace.{u} n) :
    IsEssentiallyConstantDiagram X ↔
      ∃ (K : SSet.{u}) (φ : NUpleSimplicialSpace.const n K ⟶ X),
        ∀ k, IsWeakEquivalence (φ.app k) :=
  (isEssentiallyConstantDiagram_iff_isEssentiallyConstant X).trans
    (isEssentiallyConstant_iff_exists_const X)

/-- An n-uple simplicial space is essentially constant exactly when all its structure maps are
weak homotopy equivalences. -/
theorem isEssentiallyConstantDiagram_iff_forall_map (X : NUpleSimplicialSpace.{u} n) :
    IsEssentiallyConstantDiagram X ↔
      ∀ {k l : (Fin n → SimplexCategory)ᵒᵖ} (f : k ⟶ l), IsWeakEquivalence (X.map f) :=
  (isEssentiallyConstantDiagram_iff_isEssentiallyConstant X).trans
    (isEssentiallyConstant_iff_forall_map X)

/-! ### Examples -/

/-- A constant n-uple simplicial space is essentially constant. -/
theorem isEssentiallyConstantDiagram_const (n : ℕ) (K : SSet.{u}) :
    IsEssentiallyConstantDiagram (NUpleSimplicialSpace.const n K) :=
  (isEssentiallyConstantDiagram_iff_isEssentiallyConstant _).2 (isEssentiallyConstant_const n K)

/-- With discrete levels, essential constancy says that every degeneracy map from the level
`(0, …, 0)` is bijective. -/
theorem isEssentiallyConstantDiagram_comp_discrete_iff
    (V : (Fin n → SimplexCategory)ᵒᵖ ⥤ Type u) :
    IsEssentiallyConstantDiagram (V ⋙ discrete) ↔
      ∀ k : Fin n → SimplexCategory, Function.Bijective (V.map (toZero k).op) :=
  (isEssentiallyConstantDiagram_iff_isEssentiallyConstant _).trans
    (isEssentiallyConstant_comp_discrete_iff (V := V))

/-- The nerve of the order `0 < 1`, a simplicial space with discrete levels, is not essentially
constant: the degeneracy map from its objects to its arrows misses the arrow from `0` to
`1`. -/
theorem not_isEssentiallyConstantDiagram_nerve_fin_two :
    ¬ IsEssentiallyConstantDiagram (discreteSpace.obj (nerve (Fin 2))) := by
  intro h
  have h1 := (isEssentiallyConstantDiagram_comp_discrete_iff
    ((Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve (Fin 2))).1 h fun _ => ⦋1⦌
  exact not_surjective_nerve_fin_two_degeneracy h1.2

/-- A diagram that is constant in one direction only is not essentially constant: the 2-uple
space `(k, l) ↦ N(Fin 2)_l`. -/
theorem not_isEssentiallyConstantDiagram_secondDirection_nerve_fin_two :
    ¬ IsEssentiallyConstantDiagram (secondDirection (discreteLevels (nerve (Fin 2)))) :=
  fun h => not_isEssentiallyConstant_secondDirection_nerve_fin_two
    ((isEssentiallyConstantDiagram_iff_isEssentiallyConstant _).1 h)

/-- An essentially constant diagram need not be constant. The simplicial space whose level `k`
is the nerve of the codiscrete category on the set of `k`-simplices of the nerve of the category
with two objects and exactly one arrow between any two of them has contractible levels, so it
is essentially constant. -/
theorem isEssentiallyConstantDiagram_codiscrete :
    IsEssentiallyConstantDiagram ((Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙
      (nerve (Codiscrete Bool) ⋙ Codiscrete.functorToCat ⋙ nerveFunctor)) :=
  (isEssentiallyConstantDiagram_iff_isEssentiallyConstant _).2
    isEssentiallyConstant_oneDirection_codiscrete_and_not_isIso.1

/-- In that diagram the map from the constant diagram is not an isomorphism at the level
`1`. -/
theorem not_isIso_constCoreMap_app_codiscrete :
    ¬ IsIso ((constCoreMap ((Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙
      (nerve (Codiscrete Bool) ⋙ Codiscrete.functorToCat ⋙ nerveFunctor))).app
        (op fun _ => ⦋1⦌)) :=
  isEssentiallyConstant_oneDirection_codiscrete_and_not_isIso.2

/-! ### n-fold Segal spaces -/

/-- In an n-fold Segal space the diagram behind an index `0` is essentially constant: for every
place `i` and all values `k` of the indices before it, the diagram
`X_{k_1, …, k_{i-1}, 0, •, …, •}` is essentially constant. -/
theorem IsNFoldSegal.isEssentiallyConstantDiagram_freeze {X : NUpleSimplicialSpace.{u} n}
    (hX : IsNFoldSegal X) (i : Fin n) (k : Fin n → SimplexCategory) :
    IsEssentiallyConstantDiagram ((freezeFunctor i k).op ⋙ X) :=
  (isEssentiallyConstantDiagram_iff_isEssentiallyConstant _).2 (hX.2 i k)

/-- Reindexing an essentially constant diagram along any functor of multi-indices gives an
essentially constant diagram. -/
theorem IsEssentiallyConstantDiagram.comp {m : ℕ} {Z : NUpleSimplicialSpace.{u} n}
    (h : IsEssentiallyConstantDiagram Z)
    (G : (Fin m → SimplexCategory) ⥤ (Fin n → SimplexCategory)) :
    IsEssentiallyConstantDiagram (G.op ⋙ Z) :=
  (isEssentiallyConstantDiagram_iff_isEssentiallyConstant _).2
    (((isEssentiallyConstantDiagram_iff_isEssentiallyConstant Z).1 h).comp G)

end EssentiallyConstantSanity

end HigherCat

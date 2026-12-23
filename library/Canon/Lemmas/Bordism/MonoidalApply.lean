/-
The comparison maps of a field theory with values in modules, on elements.
-/
import Canon.Bordism.TQFT
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The comparison maps of a field theory with values in modules, on elements

A topological quantum field theory `Z` with values in modules over `k` comes with comparison
maps `μ : Z(X) ⊗ Z(Y) → Z(X ⊔ Y)` and `ε : k → Z(∅)`.  The laws of a symmetric monoidal functor
are recorded here as equations between elements: how `Z` of a disjoint union of morphisms, of
the associativity, symmetry and unit morphisms acts on `μ (a ⊗ b)`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

open scoped TensorProduct

universe u

namespace BordismB

namespace TQFT

variable {m : ℕ} {k : Type u} [CommRing k] (Z : TQFT m (ModuleCat.{u} k))
  {X Y X' Y' W : ClosedOrientedManifold m}

/-- The theory on a disjoint union of two morphisms acts on each factor of a tensor. -/
theorem map_tensorHom_μ_apply (f : X ⟶ Y) (g : X' ⟶ Y') (a : Z.obj X) (b : Z.obj X') :
    (Z.map (f ⊗ₘ g)).hom ((μ Z.toFunctor X X').hom (a ⊗ₜ[k] b)) =
      (μ Z.toFunctor Y Y').hom ((Z.map f).hom a ⊗ₜ[k] (Z.map g).hom b) :=
  (congrArg (fun φ : Z.obj X ⊗ Z.obj X' ⟶ Z.obj (Y ⊗ Y') => φ.hom (a ⊗ₜ[k] b))
    (μ_natural Z.toFunctor f g)).symm

/-- The theory on a morphism with a manifold adjoined on the left acts on the second factor of
a tensor. -/
theorem map_whiskerLeft_μ_apply (g : X' ⟶ Y') (a : Z.obj X) (b : Z.obj X') :
    (Z.map (X ◁ g)).hom ((μ Z.toFunctor X X').hom (a ⊗ₜ[k] b)) =
      (μ Z.toFunctor X Y').hom (a ⊗ₜ[k] (Z.map g).hom b) :=
  (congrArg (fun φ : Z.obj X ⊗ Z.obj X' ⟶ Z.obj (X ⊗ Y') => φ.hom (a ⊗ₜ[k] b))
    (μ_natural_right Z.toFunctor X g)).symm

/-- The theory on the associativity morphism regroups a threefold tensor. -/
theorem map_associator_μ_apply (a : Z.obj X) (b : Z.obj Y) (c : Z.obj W) :
    (Z.map (α_ X Y W).hom).hom
        ((μ Z.toFunctor (X ⊗ Y) W).hom ((μ Z.toFunctor X Y).hom (a ⊗ₜ[k] b) ⊗ₜ[k] c)) =
      (μ Z.toFunctor X (Y ⊗ W)).hom (a ⊗ₜ[k] (μ Z.toFunctor Y W).hom (b ⊗ₜ[k] c)) :=
  congrArg (fun φ : (Z.obj X ⊗ Z.obj Y) ⊗ Z.obj W ⟶ Z.obj (X ⊗ Y ⊗ W) =>
    φ.hom ((a ⊗ₜ[k] b) ⊗ₜ[k] c)) (associativity Z.toFunctor X Y W)

/-- The theory on the symmetry morphism exchanges the factors of a tensor. -/
theorem map_braiding_μ_apply (a : Z.obj X) (b : Z.obj Y) :
    (Z.map (β_ X Y).hom).hom ((μ Z.toFunctor X Y).hom (a ⊗ₜ[k] b)) =
      (μ Z.toFunctor Y X).hom (b ⊗ₜ[k] a) :=
  congrArg (fun φ : Z.obj X ⊗ Z.obj Y ⟶ Z.obj (Y ⊗ X) => φ.hom (a ⊗ₜ[k] b))
    (Functor.LaxBraided.braided (F := Z.toFunctor) X Y)

/-- The theory on the right unit morphism multiplies by the scalar of the empty manifold. -/
theorem map_rightUnitor_μ_apply (a : Z.obj X) (r : k) :
    (Z.map (ρ_ X).hom).hom
        ((μ Z.toFunctor X (𝟙_ (ClosedOrientedManifold m))).hom
          (a ⊗ₜ[k] (ε Z.toFunctor).hom r)) = r • a :=
  (congrArg (fun φ : Z.obj X ⊗ 𝟙_ (ModuleCat.{u} k) ⟶ Z.obj X => φ.hom (a ⊗ₜ[k] r))
    (right_unitality Z.toFunctor X)).symm.trans
      (ModuleCat.MonoidalCategory.rightUnitor_hom_apply a r)

/-- The theory on the inverse of the unit morphism of the empty manifold doubles the unit
vector. -/
theorem map_leftUnitor_inv_ε_apply (r : k) :
    (Z.map (λ_ (𝟙_ (ClosedOrientedManifold m))).inv).hom ((ε Z.toFunctor).hom r) =
      (μ Z.toFunctor (𝟙_ (ClosedOrientedManifold m)) (𝟙_ (ClosedOrientedManifold m))).hom
        ((ε Z.toFunctor).hom 1 ⊗ₜ[k] (ε Z.toFunctor).hom r) := by
  have h : (Z.map (λ_ (𝟙_ (ClosedOrientedManifold m))).hom).hom
      ((μ Z.toFunctor (𝟙_ (ClosedOrientedManifold m)) (𝟙_ (ClosedOrientedManifold m))).hom
        ((ε Z.toFunctor).hom 1 ⊗ₜ[k] (ε Z.toFunctor).hom r)) = (ε Z.toFunctor).hom r :=
    (congrArg (fun φ : 𝟙_ (ModuleCat.{u} k) ⊗ Z.obj (𝟙_ (ClosedOrientedManifold m)) ⟶
        Z.obj (𝟙_ (ClosedOrientedManifold m)) => φ.hom ((1 : k) ⊗ₜ[k] (ε Z.toFunctor).hom r))
      (left_unitality Z.toFunctor (𝟙_ (ClosedOrientedManifold m)))).symm.trans
        ((ModuleCat.MonoidalCategory.leftUnitor_hom_apply (1 : k) ((ε Z.toFunctor).hom r)).trans
          (one_smul k _))
  have h2 : ∀ y : Z.obj (𝟙_ (ClosedOrientedManifold m) ⊗ 𝟙_ (ClosedOrientedManifold m)),
      (Z.map (λ_ (𝟙_ (ClosedOrientedManifold m))).inv).hom
        ((Z.map (λ_ (𝟙_ (ClosedOrientedManifold m))).hom).hom y) = y := fun y =>
    congrArg (fun φ : Z.obj (𝟙_ (ClosedOrientedManifold m) ⊗ 𝟙_ (ClosedOrientedManifold m)) ⟶
        Z.obj (𝟙_ (ClosedOrientedManifold m) ⊗ 𝟙_ (ClosedOrientedManifold m)) => φ.hom y)
      (Z.toFunctor.mapIso (λ_ (𝟙_ (ClosedOrientedManifold m)))).hom_inv_id
  exact (congrArg (Z.map (λ_ (𝟙_ (ClosedOrientedManifold m))).inv).hom h.symm).trans (h2 _)

end TQFT

end BordismB

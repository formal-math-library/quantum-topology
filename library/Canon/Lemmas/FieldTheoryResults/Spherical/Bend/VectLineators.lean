/-
Composites of bimodule categories, one of whose outer categories is vector spaces, from one
lineator.
-/
import Canon.Lemmas.TensorCat.ActionCounit
import Canon.Lemmas.TensorCat.CommModules.ScalarFunctor
import Canon.Lemmas.TensorCat.Dual.BalancedLeftLineator
import Canon.Lemmas.TensorCat.Dual.DualOpBimodule
import Canon.Lemmas.TensorCat.Dual.VectTensorator
import Canon.Lemmas.TensorCat.FiniteModules.VectLinearFunctor
import Canon.TensorCat.TC.Composite
import Canon.TensorCat.TC.Vect

/-!
# Composites with vector spaces on one side

Linear functors commute with actions of finite-dimensional vector spaces in one way only. So a
universal balanced functor out of a product of bimodule categories with vector spaces as one outer
category presents the composite as soon as it has a lineator for the other outer category: the
lineator of vector spaces and its laws are determined by their values at the one-dimensional
space.

## Main results

* `FieldTheoryResults.Spherical.nonempty_composite_of_leftLineator`: vector spaces on the right.
* `FieldTheoryResults.Spherical.nonempty_composite_of_rightLineator`: vector spaces on the left.
-/

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w

namespace FieldTheoryResults.Spherical

variable {k : Type w} [Field k]
variable {B : Type (w + 1)} [Category.{w} B] [MonoidalCategory B]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction B M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N]
variable {L : Type (w + 1)} [Category.{w} L] [Preadditive L] [Linear k L]
variable {F : BalancedFunctor k B M N L}

section Right

variable [MonoidalRightAction (FGModuleCat.{w} k) N] [MonoidalRightAction (FGModuleCat.{w} k) L]
  (hN : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) N))
  (hL : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) L))

variable (F) in
/-- The isomorphism `F (m, n) ⊙ᵣ c ≅ F (m, n ⊙ᵣ c)` for a vector space `c`. -/
noncomputable def vectRightIso (m : M) (n : N) (c : FGModuleCat.{w} k) :
    (F.functor.obj m).obj n ⊙ᵣ c ≅ (F.functor.obj m).obj (n ⊙ᵣ c) :=
  CommModules.rightLineatorIso hN hL (F.isRightExactBilinear.1 m)
    (FiniteModules.map_rightScalar_of_isRightExactLinear hN hL (F.isRightExactBilinear.1 m)) n c

/-- It is natural in the vector space. -/
theorem vectRightIso_naturality (m : M) (n : N) {c c' : FGModuleCat.{w} k} (f : c ⟶ c') :
    (F.functor.obj m).obj n ⊴ᵣ f ≫ (vectRightIso F hN hL m n c').hom =
      (vectRightIso F hN hL m n c).hom ≫ (F.functor.obj m).map (n ⊴ᵣ f) :=
  CommModules.rightLineatorIso_naturality_right _ _ _ _ n f

/-- Its value at the one-dimensional space. -/
theorem vectRightIso_unit (m : M) (n : N) :
    (vectRightIso F hN hL m n (𝟙_ (FGModuleCat.{w} k))).hom =
      (ρᵣ ((F.functor.obj m).obj n)).hom ≫ (F.functor.obj m).map (ρᵣ n).inv :=
  CommModules.rightLineatorIso_unit _ _ _ _ n

/-- It is natural in the first variable. -/
theorem vectRightIso_map {m m' : M} (f : m ⟶ m') (n : N) (c : FGModuleCat.{w} k) :
    (F.functor.map f).app (n ⊙ᵣ c) ≫ (vectRightIso F hN hL m' n c).inv =
      (vectRightIso F hN hL m n c).inv ≫ (F.functor.map f).app n ⊵ᵣ c := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  refine CommModules.eq_of_natural_of_unit
    (Φ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) L).flip.obj
      ((F.functor.obj m).obj n))
    (Ψ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) N).flip.obj n ⋙
      F.functor.obj m')
    (hL.2 _)
    (fun X => (vectRightIso F hN hL m n X).hom ≫ (F.functor.map f).app (n ⊙ᵣ X))
    (fun X => (F.functor.map f).app n ⊵ᵣ X ≫ (vectRightIso F hN hL m' n X).hom) ?_ ?_ ?_ c
  · intro X X' g
    change (F.functor.obj m).obj n ⊴ᵣ g ≫ (vectRightIso F hN hL m n X').hom ≫
        (F.functor.map f).app (n ⊙ᵣ X') =
      ((vectRightIso F hN hL m n X).hom ≫ (F.functor.map f).app (n ⊙ᵣ X)) ≫
        (F.functor.obj m').map (n ⊴ᵣ g)
    rw [reassoc_of% vectRightIso_naturality hN hL m n g, Category.assoc,
      (F.functor.map f).naturality]
  · intro X X' g
    change (F.functor.obj m).obj n ⊴ᵣ g ≫ (F.functor.map f).app n ⊵ᵣ X' ≫
        (vectRightIso F hN hL m' n X').hom =
      ((F.functor.map f).app n ⊵ᵣ X ≫ (vectRightIso F hN hL m' n X).hom) ≫
        (F.functor.obj m').map (n ⊴ᵣ g)
    rw [MonoidalRightAction.action_exchange_assoc, vectRightIso_naturality, Category.assoc]
  · change (vectRightIso F hN hL m n (𝟙_ (FGModuleCat.{w} k))).hom ≫ (F.functor.map f).app _ =
      (F.functor.map f).app n ⊵ᵣ 𝟙_ (FGModuleCat.{w} k) ≫
        (vectRightIso F hN hL m' n (𝟙_ (FGModuleCat.{w} k))).hom
    rw [vectRightIso_unit, vectRightIso_unit,
      ← MonoidalRightAction.actionUnitIso_hom_naturality_assoc, Category.assoc,
      (F.functor.map f).naturality]

/-- It commutes with a lineator for left actions. -/
theorem vectRightIso_leftLineator {A : Type (w + 1)} [Category.{w} A] [MonoidalCategory A]
    [MonoidalLeftAction A M] [MonoidalLeftAction A L]
    [BimoduleCategory A (FGModuleCat.{w} k) L] {a : A} {m : M}
    (τ : ∀ n : N, (F.functor.obj (a ⊙ₗ m)).obj n ⟶ a ⊙ₗ (F.functor.obj m).obj n)
    (hτn : ∀ {n₁ n₂ : N} (h : n₁ ⟶ n₂), (F.functor.obj (a ⊙ₗ m)).map h ≫ τ n₂ =
      τ n₁ ≫ a ⊴ₗ (F.functor.obj m).map h)
    (n : N) (c : FGModuleCat.{w} k) :
    τ (n ⊙ᵣ c) ≫ a ⊴ₗ (vectRightIso F hN hL m n c).inv =
      (vectRightIso F hN hL (a ⊙ₗ m) n c).inv ≫ τ n ⊵ᵣ c ≫
        (BimoduleCategory.middleAssocIso a ((F.functor.obj m).obj n) c).hom := by
  have key : τ n ⊵ᵣ c ≫ (BimoduleCategory.middleAssocIso a ((F.functor.obj m).obj n) c).hom ≫
      a ⊴ₗ (vectRightIso F hN hL m n c).hom =
        (vectRightIso F hN hL (a ⊙ₗ m) n c).hom ≫ τ (n ⊙ᵣ c) := by
    refine CommModules.eq_of_natural_of_unit
      (Φ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) L).flip.obj
        ((F.functor.obj (a ⊙ₗ m)).obj n))
      (Ψ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) N).flip.obj n ⋙
        F.functor.obj m ⋙ (MonoidalLeftAction.curriedAction A L).obj a)
      (hL.2 _)
      (fun X => τ n ⊵ᵣ X ≫ (BimoduleCategory.middleAssocIso a ((F.functor.obj m).obj n) X).hom ≫
        a ⊴ₗ (vectRightIso F hN hL m n X).hom)
      (fun X => (vectRightIso F hN hL (a ⊙ₗ m) n X).hom ≫ τ (n ⊙ᵣ X)) ?_ ?_ ?_ c
    · intro X X' g
      change (F.functor.obj (a ⊙ₗ m)).obj n ⊴ᵣ g ≫ τ n ⊵ᵣ X' ≫
          (BimoduleCategory.middleAssocIso a ((F.functor.obj m).obj n) X').hom ≫
            a ⊴ₗ (vectRightIso F hN hL m n X').hom =
        (τ n ⊵ᵣ X ≫ (BimoduleCategory.middleAssocIso a ((F.functor.obj m).obj n) X).hom ≫
          a ⊴ₗ (vectRightIso F hN hL m n X).hom) ≫ a ⊴ₗ (F.functor.obj m).map (n ⊴ᵣ g)
      rw [MonoidalRightAction.action_exchange_assoc,
        reassoc_of% BimoduleCategory.actionHomRight_middleAssocIso_hom a
          ((F.functor.obj m).obj n) g,
        ← MonoidalLeftAction.actionHomRight_comp, vectRightIso_naturality,
        MonoidalLeftAction.actionHomRight_comp]
      simp only [Category.assoc]
    · intro X X' g
      change (F.functor.obj (a ⊙ₗ m)).obj n ⊴ᵣ g ≫
          (vectRightIso F hN hL (a ⊙ₗ m) n X').hom ≫ τ (n ⊙ᵣ X') =
        ((vectRightIso F hN hL (a ⊙ₗ m) n X).hom ≫ τ (n ⊙ᵣ X)) ≫
          a ⊴ₗ (F.functor.obj m).map (n ⊴ᵣ g)
      rw [reassoc_of% vectRightIso_naturality hN hL (a ⊙ₗ m) n g, Category.assoc, hτn]
    · change τ n ⊵ᵣ 𝟙_ (FGModuleCat.{w} k) ≫
          (BimoduleCategory.middleAssocIso a _ (𝟙_ (FGModuleCat.{w} k))).hom ≫
            a ⊴ₗ (vectRightIso F hN hL m n (𝟙_ (FGModuleCat.{w} k))).hom =
        (vectRightIso F hN hL (a ⊙ₗ m) n (𝟙_ (FGModuleCat.{w} k))).hom ≫ τ _
      rw [vectRightIso_unit, vectRightIso_unit, Category.assoc, hτn,
        MonoidalLeftAction.actionHomRight_comp,
        reassoc_of% BimoduleCategory.triangle_right (D := FGModuleCat.{w} k) a
          ((F.functor.obj m).obj n),
        MonoidalRightAction.actionUnitIso_hom_naturality_assoc]
  rw [Iso.eq_inv_comp, ← reassoc_of% key]
  simp

/-- It commutes with the balancing. -/
theorem vectRightIso_balancing [BimoduleCategory B (FGModuleCat.{w} k) N] (m : M) (β : B) (n : N)
    (c : FGModuleCat.{w} k) :
    (F.balancing m β (n ⊙ᵣ c)).hom ≫
        (F.functor.obj m).map (BimoduleCategory.middleAssocIso β n c).inv ≫
          (vectRightIso F hN hL m (β ⊙ₗ n) c).inv =
      (vectRightIso F hN hL (m ⊙ᵣ β) n c).inv ≫ (F.balancing m β n).hom ⊵ᵣ c := by
  have bal : ∀ {n₁ n₂ : N} (h : n₁ ⟶ n₂),
      (F.functor.obj (m ⊙ᵣ β)).map h ≫ (F.balancing m β n₂).hom =
        (F.balancing m β n₁).hom ≫ (F.functor.obj m).map (β ⊴ₗ h) := by
    intro n₁ n₂ h
    simpa using F.balancing_naturality (𝟙 m) (𝟙 β) h
  have key : (F.balancing m β n).hom ⊵ᵣ c ≫ (vectRightIso F hN hL m (β ⊙ₗ n) c).hom =
      (vectRightIso F hN hL (m ⊙ᵣ β) n c).hom ≫ (F.balancing m β (n ⊙ᵣ c)).hom ≫
        (F.functor.obj m).map (BimoduleCategory.middleAssocIso β n c).inv := by
    refine CommModules.eq_of_natural_of_unit
      (Φ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) L).flip.obj
        ((F.functor.obj (m ⊙ᵣ β)).obj n))
      (Ψ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) N).flip.obj (β ⊙ₗ n) ⋙
        F.functor.obj m)
      (hL.2 _)
      (fun X => (F.balancing m β n).hom ⊵ᵣ X ≫ (vectRightIso F hN hL m (β ⊙ₗ n) X).hom)
      (fun X => (vectRightIso F hN hL (m ⊙ᵣ β) n X).hom ≫ (F.balancing m β (n ⊙ᵣ X)).hom ≫
        (F.functor.obj m).map (BimoduleCategory.middleAssocIso β n X).inv) ?_ ?_ ?_ c
    · intro X X' g
      change (F.functor.obj (m ⊙ᵣ β)).obj n ⊴ᵣ g ≫ (F.balancing m β n).hom ⊵ᵣ X' ≫
          (vectRightIso F hN hL m (β ⊙ₗ n) X').hom =
        ((F.balancing m β n).hom ⊵ᵣ X ≫ (vectRightIso F hN hL m (β ⊙ₗ n) X).hom) ≫
          (F.functor.obj m).map ((β ⊙ₗ n) ⊴ᵣ g)
      rw [MonoidalRightAction.action_exchange_assoc, vectRightIso_naturality, Category.assoc]
    · intro X X' g
      change (F.functor.obj (m ⊙ᵣ β)).obj n ⊴ᵣ g ≫ (vectRightIso F hN hL (m ⊙ᵣ β) n X').hom ≫
          (F.balancing m β (n ⊙ᵣ X')).hom ≫
            (F.functor.obj m).map (BimoduleCategory.middleAssocIso β n X').inv =
        ((vectRightIso F hN hL (m ⊙ᵣ β) n X).hom ≫ (F.balancing m β (n ⊙ᵣ X)).hom ≫
          (F.functor.obj m).map (BimoduleCategory.middleAssocIso β n X).inv) ≫
          (F.functor.obj m).map ((β ⊙ₗ n) ⊴ᵣ g)
      rw [reassoc_of% vectRightIso_naturality hN hL (m ⊙ᵣ β) n g, reassoc_of% bal,
        ← Functor.map_comp,
        BimoduleCategory.actionHomRight_actionHomRight_middleAssocIso_inv β n g,
        Functor.map_comp]
      simp only [Category.assoc]
    · change (F.balancing m β n).hom ⊵ᵣ 𝟙_ (FGModuleCat.{w} k) ≫
          (vectRightIso F hN hL m (β ⊙ₗ n) (𝟙_ (FGModuleCat.{w} k))).hom =
        (vectRightIso F hN hL (m ⊙ᵣ β) n (𝟙_ (FGModuleCat.{w} k))).hom ≫
          (F.balancing m β (n ⊙ᵣ 𝟙_ (FGModuleCat.{w} k))).hom ≫
            (F.functor.obj m).map (BimoduleCategory.middleAssocIso β n _).inv
      have h : β ⊴ₗ (ρᵣ[FGModuleCat.{w} k] n).inv ≫
          (BimoduleCategory.middleAssocIso β n (𝟙_ (FGModuleCat.{w} k))).inv =
            (ρᵣ (β ⊙ₗ n)).inv := by
        rw [Iso.comp_inv_eq, Iso.eq_inv_comp,
          ← BimoduleCategory.triangle_right (D := FGModuleCat.{w} k) β n, Category.assoc,
          MonoidalLeftAction.actionHomRight_hom_inv, Category.comp_id]
      rw [vectRightIso_unit, vectRightIso_unit, Category.assoc, reassoc_of% bal,
        ← Functor.map_comp, h, MonoidalRightAction.actionUnitIso_hom_naturality_assoc]
  rw [Iso.eq_inv_comp, ← reassoc_of% key]
  simp

end Right

section Left

variable [MonoidalLeftAction (FGModuleCat.{w} k) M] [MonoidalLeftAction (FGModuleCat.{w} k) L]
  (hM : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M))
  (hL : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) L))

variable (F) in
/-- The isomorphism `a ⊙ₗ F (m, n) ≅ F (a ⊙ₗ m, n)` for a vector space `a`. -/
noncomputable def vectLeftIso (a : FGModuleCat.{w} k) (m : M) (n : N) :
    a ⊙ₗ (F.functor.obj m).obj n ≅ (F.functor.obj (a ⊙ₗ m)).obj n :=
  CommModules.leftLineatorIso hM hL (F.isRightExactBilinear.2 n)
    (FiniteModules.map_leftScalar_of_isRightExactLinear hM hL (F.isRightExactBilinear.2 n)) a m

/-- It is natural in the vector space. -/
theorem vectLeftIso_naturality {a a' : FGModuleCat.{w} k} (f : a ⟶ a') (m : M) (n : N) :
    f ⊵ₗ (F.functor.obj m).obj n ≫ (vectLeftIso F hM hL a' m n).hom =
      (vectLeftIso F hM hL a m n).hom ≫ (F.functor.map (f ⊵ₗ m)).app n :=
  CommModules.leftLineatorIso_naturality_left hM hL (F.isRightExactBilinear.2 n)
    (FiniteModules.map_leftScalar_of_isRightExactLinear hM hL (F.isRightExactBilinear.2 n)) f m

/-- Its value at the one-dimensional space. -/
theorem vectLeftIso_unit (m : M) (n : N) :
    (vectLeftIso F hM hL (𝟙_ (FGModuleCat.{w} k)) m n).hom =
      (λₗ ((F.functor.obj m).obj n)).hom ≫ (F.functor.map (λₗ m).inv).app n :=
  CommModules.leftLineatorIso_unit hM hL (F.isRightExactBilinear.2 n)
    (FiniteModules.map_leftScalar_of_isRightExactLinear hM hL (F.isRightExactBilinear.2 n)) m

/-- It is natural in the second variable. -/
theorem vectLeftIso_map (a : FGModuleCat.{w} k) (m : M) {n n' : N} (g : n ⟶ n') :
    (F.functor.obj (a ⊙ₗ m)).map g ≫ (vectLeftIso F hM hL a m n').inv =
      (vectLeftIso F hM hL a m n).inv ≫ a ⊴ₗ (F.functor.obj m).map g := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  refine CommModules.eq_of_natural_of_unit
    (Φ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) L).flip.obj
      ((F.functor.obj m).obj n))
    (Ψ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M).flip.obj m ⋙
      F.functor.flip.obj n')
    (hL.2 _)
    (fun X => (vectLeftIso F hM hL X m n).hom ≫ (F.functor.obj (X ⊙ₗ m)).map g)
    (fun X => X ⊴ₗ (F.functor.obj m).map g ≫ (vectLeftIso F hM hL X m n').hom) ?_ ?_ ?_ a
  · intro X X' f
    change f ⊵ₗ (F.functor.obj m).obj n ≫ (vectLeftIso F hM hL X' m n).hom ≫
        (F.functor.obj (X' ⊙ₗ m)).map g =
      ((vectLeftIso F hM hL X m n).hom ≫ (F.functor.obj (X ⊙ₗ m)).map g) ≫
        (F.functor.map (f ⊵ₗ m)).app n'
    rw [reassoc_of% vectLeftIso_naturality hM hL f m n, Category.assoc,
      (F.functor.map (f ⊵ₗ m)).naturality]
  · intro X X' f
    change f ⊵ₗ (F.functor.obj m).obj n ≫ X' ⊴ₗ (F.functor.obj m).map g ≫
        (vectLeftIso F hM hL X' m n').hom =
      (X ⊴ₗ (F.functor.obj m).map g ≫ (vectLeftIso F hM hL X m n').hom) ≫
        (F.functor.map (f ⊵ₗ m)).app n'
    rw [← MonoidalLeftAction.action_exchange_assoc, vectLeftIso_naturality, Category.assoc]
  · change (vectLeftIso F hM hL (𝟙_ (FGModuleCat.{w} k)) m n).hom ≫ (F.functor.obj _).map g =
      𝟙_ (FGModuleCat.{w} k) ⊴ₗ (F.functor.obj m).map g ≫
        (vectLeftIso F hM hL (𝟙_ (FGModuleCat.{w} k)) m n').hom
    rw [vectLeftIso_unit, vectLeftIso_unit,
      ← MonoidalLeftAction.actionUnitIso_hom_naturality_assoc, Category.assoc,
      (F.functor.map (λₗ m).inv).naturality]

/-- It commutes with a lineator for right actions. -/
theorem vectLeftIso_rightLineator {C : Type (w + 1)} [Category.{w} C] [MonoidalCategory C]
    [MonoidalRightAction C N] [MonoidalRightAction C L]
    [BimoduleCategory (FGModuleCat.{w} k) C L] {n : N} {c : C}
    (σ : ∀ m : M, (F.functor.obj m).obj (n ⊙ᵣ c) ⟶ (F.functor.obj m).obj n ⊙ᵣ c)
    (hσn : ∀ {m₁ m₂ : M} (h : m₁ ⟶ m₂), (F.functor.map h).app (n ⊙ᵣ c) ≫ σ m₂ =
      σ m₁ ≫ (F.functor.map h).app n ⊵ᵣ c)
    (a : FGModuleCat.{w} k) (m : M) :
    (vectLeftIso F hM hL a m (n ⊙ᵣ c)).inv ≫ a ⊴ₗ σ m =
      σ (a ⊙ₗ m) ≫ (vectLeftIso F hM hL a m n).inv ⊵ᵣ c ≫
        (BimoduleCategory.middleAssocIso a ((F.functor.obj m).obj n) c).hom := by
  have key : a ⊴ₗ σ m ≫ (BimoduleCategory.middleAssocIso a ((F.functor.obj m).obj n) c).inv ≫
      (vectLeftIso F hM hL a m n).hom ⊵ᵣ c =
        (vectLeftIso F hM hL a m (n ⊙ᵣ c)).hom ≫ σ (a ⊙ₗ m) := by
    refine CommModules.eq_of_natural_of_unit
      (Φ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) L).flip.obj
        ((F.functor.obj m).obj (n ⊙ᵣ c)))
      (Ψ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M).flip.obj m ⋙
        F.functor.flip.obj n ⋙ (MonoidalRightAction.curriedAction C L).obj c)
      (hL.2 _)
      (fun X => X ⊴ₗ σ m ≫
        (BimoduleCategory.middleAssocIso X ((F.functor.obj m).obj n) c).inv ≫
          (vectLeftIso F hM hL X m n).hom ⊵ᵣ c)
      (fun X => (vectLeftIso F hM hL X m (n ⊙ᵣ c)).hom ≫ σ (X ⊙ₗ m)) ?_ ?_ ?_ a
    · intro X X' f
      change f ⊵ₗ (F.functor.obj m).obj (n ⊙ᵣ c) ≫ X' ⊴ₗ σ m ≫
          (BimoduleCategory.middleAssocIso X' ((F.functor.obj m).obj n) c).inv ≫
            (vectLeftIso F hM hL X' m n).hom ⊵ᵣ c =
        (X ⊴ₗ σ m ≫ (BimoduleCategory.middleAssocIso X ((F.functor.obj m).obj n) c).inv ≫
          (vectLeftIso F hM hL X m n).hom ⊵ᵣ c) ≫ (F.functor.map (f ⊵ₗ m)).app n ⊵ᵣ c
      rw [← MonoidalLeftAction.action_exchange_assoc, BimoduleCategory.actionHomLeft_middleAssocIso_inv_assoc,
        ← MonoidalRightAction.comp_actionHomLeft, vectLeftIso_naturality,
        MonoidalRightAction.comp_actionHomLeft]
      simp only [Category.assoc]
    · intro X X' f
      change f ⊵ₗ (F.functor.obj m).obj (n ⊙ᵣ c) ≫
          (vectLeftIso F hM hL X' m (n ⊙ᵣ c)).hom ≫ σ (X' ⊙ₗ m) =
        ((vectLeftIso F hM hL X m (n ⊙ᵣ c)).hom ≫ σ (X ⊙ₗ m)) ≫
          (F.functor.map (f ⊵ₗ m)).app n ⊵ᵣ c
      rw [reassoc_of% vectLeftIso_naturality hM hL f m (n ⊙ᵣ c), Category.assoc, hσn]
    · change 𝟙_ (FGModuleCat.{w} k) ⊴ₗ σ m ≫
          (BimoduleCategory.middleAssocIso (𝟙_ (FGModuleCat.{w} k)) _ c).inv ≫
            (vectLeftIso F hM hL (𝟙_ (FGModuleCat.{w} k)) m n).hom ⊵ᵣ c =
        (vectLeftIso F hM hL (𝟙_ (FGModuleCat.{w} k)) m (n ⊙ᵣ c)).hom ≫ σ _
      have h : (BimoduleCategory.middleAssocIso (𝟙_ (FGModuleCat.{w} k))
            ((F.functor.obj m).obj n) c).inv ≫
          (λₗ[FGModuleCat.{w} k] ((F.functor.obj m).obj n)).hom ⊵ᵣ c =
            (λₗ ((F.functor.obj m).obj n ⊙ᵣ c)).hom := by
        rw [Iso.inv_comp_eq, BimoduleCategory.triangle_left]
      rw [vectLeftIso_unit, vectLeftIso_unit, Category.assoc, hσn,
        MonoidalRightAction.comp_actionHomLeft, reassoc_of% h,
        MonoidalLeftAction.actionUnitIso_hom_naturality_assoc]
  rw [Iso.inv_comp_eq, ← reassoc_of% key]
  simp

/-- It commutes with the balancing. -/
theorem vectLeftIso_balancing [BimoduleCategory (FGModuleCat.{w} k) B M] (a : FGModuleCat.{w} k)
    (m : M) (β : B) (n : N) :
    (F.balancing (a ⊙ₗ m) β n).hom ≫ (vectLeftIso F hM hL a m (β ⊙ₗ n)).inv =
      (F.functor.map (BimoduleCategory.middleAssocIso a m β).hom).app n ≫
        (vectLeftIso F hM hL a (m ⊙ᵣ β) n).inv ≫ a ⊴ₗ (F.balancing m β n).hom := by
  have bal : ∀ {m₁ m₂ : M} (h : m₁ ⟶ m₂),
      (F.functor.map (h ⊵ᵣ β)).app n ≫ (F.balancing m₂ β n).hom =
        (F.balancing m₁ β n).hom ≫ (F.functor.map h).app (β ⊙ₗ n) := by
    intro m₁ m₂ h
    simpa using F.balancing_naturality h (𝟙 β) (𝟙 n)
  have key : a ⊴ₗ (F.balancing m β n).hom ≫ (vectLeftIso F hM hL a m (β ⊙ₗ n)).hom =
      (vectLeftIso F hM hL a (m ⊙ᵣ β) n).hom ≫
        (F.functor.map (BimoduleCategory.middleAssocIso a m β).inv).app n ≫
          (F.balancing (a ⊙ₗ m) β n).hom := by
    refine CommModules.eq_of_natural_of_unit
      (Φ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) L).flip.obj
        ((F.functor.obj (m ⊙ᵣ β)).obj n))
      (Ψ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M).flip.obj m ⋙
        F.functor.flip.obj (β ⊙ₗ n))
      (hL.2 _)
      (fun X => X ⊴ₗ (F.balancing m β n).hom ≫ (vectLeftIso F hM hL X m (β ⊙ₗ n)).hom)
      (fun X => (vectLeftIso F hM hL X (m ⊙ᵣ β) n).hom ≫
        (F.functor.map (BimoduleCategory.middleAssocIso X m β).inv).app n ≫
          (F.balancing (X ⊙ₗ m) β n).hom) ?_ ?_ ?_ a
    · intro X X' f
      change f ⊵ₗ (F.functor.obj (m ⊙ᵣ β)).obj n ≫ X' ⊴ₗ (F.balancing m β n).hom ≫
          (vectLeftIso F hM hL X' m (β ⊙ₗ n)).hom =
        (X ⊴ₗ (F.balancing m β n).hom ≫ (vectLeftIso F hM hL X m (β ⊙ₗ n)).hom) ≫
          (F.functor.map (f ⊵ₗ m)).app (β ⊙ₗ n)
      rw [← MonoidalLeftAction.action_exchange_assoc, vectLeftIso_naturality, Category.assoc]
    · intro X X' f
      change f ⊵ₗ (F.functor.obj (m ⊙ᵣ β)).obj n ≫ (vectLeftIso F hM hL X' (m ⊙ᵣ β) n).hom ≫
          (F.functor.map (BimoduleCategory.middleAssocIso X' m β).inv).app n ≫
            (F.balancing (X' ⊙ₗ m) β n).hom =
        ((vectLeftIso F hM hL X (m ⊙ᵣ β) n).hom ≫
          (F.functor.map (BimoduleCategory.middleAssocIso X m β).inv).app n ≫
            (F.balancing (X ⊙ₗ m) β n).hom) ≫ (F.functor.map (f ⊵ₗ m)).app (β ⊙ₗ n)
      rw [reassoc_of% vectLeftIso_naturality hM hL f (m ⊙ᵣ β) n, ← NatTrans.comp_app_assoc,
        ← Functor.map_comp, BimoduleCategory.actionHomLeft_middleAssocIso_inv f m β,
        Functor.map_comp, NatTrans.comp_app, Category.assoc, bal]
      simp only [Category.assoc]
    · change 𝟙_ (FGModuleCat.{w} k) ⊴ₗ (F.balancing m β n).hom ≫
          (vectLeftIso F hM hL (𝟙_ (FGModuleCat.{w} k)) m (β ⊙ₗ n)).hom =
        (vectLeftIso F hM hL (𝟙_ (FGModuleCat.{w} k)) (m ⊙ᵣ β) n).hom ≫
          (F.functor.map (BimoduleCategory.middleAssocIso _ m β).inv).app n ≫
            (F.balancing (𝟙_ (FGModuleCat.{w} k) ⊙ₗ m) β n).hom
      have h : (λₗ[FGModuleCat.{w} k] (m ⊙ᵣ β)).inv ≫
          (BimoduleCategory.middleAssocIso (𝟙_ (FGModuleCat.{w} k)) m β).inv =
            (λₗ[FGModuleCat.{w} k] m).inv ⊵ᵣ β := by
        rw [← cancel_mono ((λₗ[FGModuleCat.{w} k] m).hom ⊵ᵣ β),
          ← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
          MonoidalRightAction.id_actionHomLeft, Category.assoc,
          ← BimoduleCategory.triangle_left]
        simp
      rw [vectLeftIso_unit, vectLeftIso_unit, Category.assoc, ← NatTrans.comp_app_assoc,
        ← Functor.map_comp, h, bal, MonoidalLeftAction.actionUnitIso_hom_naturality_assoc]
  rw [← cancel_epi ((F.functor.map (BimoduleCategory.middleAssocIso a m β).inv).app n),
    ← cancel_epi (vectLeftIso F hM hL a (m ⊙ᵣ β) n).hom, ← reassoc_of% key]
  simp

end Left

variable {A B C : FinTensorCat.{w, w, w + 1} k}

/-- **Vector spaces on the right**: a universal balanced functor with a lineator for the left
actions presents the composite. -/
theorem nonempty_composite_of_leftLineator {M : FinBimodCat k A B}
    {N : FinBimodCat k B (FinTensorCat.vect k)} {L : FinBimodCat k A (FinTensorCat.vect k)}
    (F : BalancedFunctor k B.carrier M.carrier N.carrier L.carrier)
    (hF : IsRelativeDeligneProduct k F) (T : F.toBalancedData.LeftLineator A.carrier) :
    Nonempty (FinBimodCat.Composite M N L) := by
  let _ : MonoidalRightAction (FGModuleCat.{w} k) N.carrier := N.rightAction
  let _ : MonoidalRightAction (FGModuleCat.{w} k) L.carrier := L.rightAction
  let _ : BimoduleCategory B.carrier (FGModuleCat.{w} k) N.carrier := N.bimodule
  let _ : BimoduleCategory A.carrier (FGModuleCat.{w} k) L.carrier := L.bimodule
  let lL : ∀ n : N.carrier, Functor.LeftLinear (F.functor.flip.obj n) A.carrier := fun n =>
    leftLinearOfLineator (F.functor.flip.obj n) (fun a m => T.iso a m n)
      (fun f m => T.naturality_left f m n) (fun a _ _ g => T.naturality_middle a g n)
      (fun a a' m => T.associativity a a' m n) (fun m => T.unitality m n)
  let rL : ∀ m : M.carrier, Functor.RightLinear (F.functor.obj m) (FGModuleCat.{w} k) := fun m =>
    CommModules.rightLinearOfScalar N.rightAction_bilinear L.rightAction_bilinear
      (F.isRightExactBilinear.1 m)
      (FiniteModules.map_rightScalar_of_isRightExactLinear N.rightAction_bilinear
        L.rightAction_bilinear (F.isRightExactBilinear.1 m))
      (isRightExactBilinear_curriedTensor_fgModuleCat k)
  exact ⟨{
    functor := F
    isRelativeDeligneProduct := hF
    leftLinear := lL
    rightLinear := rL
    isBimoduleBalanced := ⟨fun a m _ _ g => T.naturality_right a m g,
      fun f n c => vectRightIso_map N.rightAction_bilinear L.rightAction_bilinear f n c,
      fun a m n c =>
        vectRightIso_leftLineator N.rightAction_bilinear L.rightAction_bilinear
          (fun n' => (T.iso a m n').hom) (fun h => T.naturality_right a m h) n c,
      fun a m β n => T.balancing a m β n,
      fun m β n c =>
        vectRightIso_balancing N.rightAction_bilinear L.rightAction_bilinear m β n c⟩ }⟩

/-- **Vector spaces on the left**: a universal balanced functor with a lineator for the right
actions presents the composite. -/
theorem nonempty_composite_of_rightLineator {M : FinBimodCat k (FinTensorCat.vect k) B}
    {N : FinBimodCat k B C} {L : FinBimodCat k (FinTensorCat.vect k) C}
    (F : BalancedFunctor k B.carrier M.carrier N.carrier L.carrier)
    (hF : IsRelativeDeligneProduct k F) (T : F.toBalancedData.RightLineator C.carrier) :
    Nonempty (FinBimodCat.Composite M N L) := by
  let _ : MonoidalLeftAction (FGModuleCat.{w} k) M.carrier := M.leftAction
  let _ : MonoidalLeftAction (FGModuleCat.{w} k) L.carrier := L.leftAction
  let _ : BimoduleCategory (FGModuleCat.{w} k) B.carrier M.carrier := M.bimodule
  let _ : BimoduleCategory (FGModuleCat.{w} k) C.carrier L.carrier := L.bimodule
  let rL : ∀ m : M.carrier, Functor.RightLinear (F.functor.obj m) C.carrier := fun m =>
    rightLinearOfLineator (F.functor.obj m) (fun n c => T.iso m n c)
      (fun n _ _ f => T.naturality_right m n f) (fun g c => T.naturality_middle m g c)
      (fun n c c' => T.associativity m n c c') (fun n => T.unitality m n)
  let lL : ∀ n : N.carrier, Functor.LeftLinear (F.functor.flip.obj n) (FGModuleCat.{w} k) :=
    fun n => CommModules.leftLinearOfScalar M.leftAction_bilinear L.leftAction_bilinear
      (F.isRightExactBilinear.2 n)
      (FiniteModules.map_leftScalar_of_isRightExactLinear M.leftAction_bilinear
        L.leftAction_bilinear (F.isRightExactBilinear.2 n))
      (isRightExactBilinear_curriedTensor_fgModuleCat k)
  exact ⟨{
    functor := F
    isRelativeDeligneProduct := hF
    leftLinear := lL
    rightLinear := rL
    isBimoduleBalanced := ⟨
      fun a m _ _ g => vectLeftIso_map M.leftAction_bilinear L.leftAction_bilinear a m g,
      fun f n c => T.naturality_left f n c,
      fun a m n c =>
        vectLeftIso_rightLineator M.leftAction_bilinear L.leftAction_bilinear
          (fun m' => (T.iso m' n c).hom) (fun h => T.naturality_left h n c) a m,
      fun a m β n => vectLeftIso_balancing M.leftAction_bilinear L.leftAction_bilinear a m β n,
      fun m β n c => T.balancing m β n c⟩ }⟩

end FieldTheoryResults.Spherical

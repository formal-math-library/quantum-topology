/-
State resolutions given by matrices.
-/
import Canon.Lemmas.DefectTQFT.StateResolution
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# State resolutions given by matrices

A state sum gives every triangulated surface the functions on its finite set of colourings, and
every bordism between triangulated surfaces a matrix.

## Main definitions

* `DefectTQFT.MatrixResolution`: the colourings and the matrices, with disjoint unions.
* `DefectTQFT.MatrixResolution.resolution`: the maps of the spaces of functions.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe v u w z

noncomputable section

namespace DefectTQFT

/-- States with finite sets of colours over the objects of `C`, and matrices over its morphisms,
which compose through every state and respect products, unitors, associators and symmetries. -/
structure MatrixResolution (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (k : Type z) [Field k] where
  /-- The states over an object. -/
  State : C → Type w
  /-- Every object has a state. -/
  nonempty : ∀ X, Nonempty (State X)
  /-- The colours of a state. -/
  Colour : ∀ {X}, State X → Type
  /-- There are finitely many. -/
  [fintype : ∀ {X} (t : State X), Fintype (Colour t)]
  /-- The matrix of a morphism between two states. -/
  value : ∀ {X Y : C}, (X ⟶ Y) → ∀ (t : State X) (u : State Y), Matrix (Colour u) (Colour t) k
  /-- Matrices compose through any state. -/
  value_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (t : State X) (u : State Y) (v : State Z),
    value (f ≫ g) t v = value g u v * value f t u
  /-- The state over the unit. -/
  unit : State (𝟙_ C)
  /-- It has one colour. -/
  [unique : Unique (Colour unit)]
  /-- Its matrix is the identity. -/
  value_unit : value (𝟙 _) unit unit default default = 1
  /-- The product of two states. -/
  tensor : ∀ {X Y}, State X → State Y → State (X ⊗ Y)
  /-- A colour of a product is a pair of colours. -/
  split : ∀ {X Y} (t : State X) (u : State Y), Colour (tensor t u) ≃ Colour t × Colour u
  /-- Matrices respect products. -/
  value_tensor : ∀ {X Y X' Y'} (f : X ⟶ Y) (g : X' ⟶ Y') (t : State X) (u : State Y)
    (t' : State X') (u' : State Y') (c' : Colour (tensor u u')) (c : Colour (tensor t t')),
    value (f ⊗ₘ g) (tensor t t') (tensor u u') c' c =
      value f t u (split _ _ c').1 (split _ _ c).1 * value g t' u' (split _ _ c').2 (split _ _ c).2
  /-- Products are associative. -/
  value_associator : ∀ {X Y Z} (t : State X) (u : State Y) (v : State Z)
    (c' : Colour (tensor t (tensor u v))) (c : Colour (tensor (tensor t u) v)),
    value (α_ X Y Z).hom (tensor (tensor t u) v) (tensor t (tensor u v)) c' c =
      value (𝟙 X) t t (split _ _ c').1 (split _ _ (split _ _ c).1).1 *
        (value (𝟙 Y) u u (split _ _ (split _ _ c').2).1 (split _ _ (split _ _ c).1).2 *
          value (𝟙 Z) v v (split _ _ (split _ _ c').2).2 (split _ _ c).2)
  /-- The unit state is a left unit. -/
  value_leftUnitor : ∀ {X} (t : State X) (c' : Colour t) (c : Colour (tensor unit t)),
    value (λ_ X).hom (tensor unit t) t c' c = value (𝟙 X) t t c' (split _ _ c).2
  /-- The unit state is a right unit. -/
  value_rightUnitor : ∀ {X} (t : State X) (c' : Colour t) (c : Colour (tensor t unit)),
    value (ρ_ X).hom (tensor t unit) t c' c = value (𝟙 X) t t c' (split _ _ c).1
  /-- Products are symmetric. -/
  value_braiding : ∀ {X Y} (t : State X) (u : State Y) (c' : Colour (tensor u t))
    (c : Colour (tensor t u)),
    value (β_ X Y).hom (tensor t u) (tensor u t) c' c =
      value (𝟙 Y) u u (split _ _ c').1 (split _ _ c).2 *
        value (𝟙 X) t t (split _ _ c').2 (split _ _ c).1

namespace MatrixResolution

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {k : Type z}
  [Field k]

section Functions

variable {A B D : Type} [Fintype D] [DecidableEq D]

/-- Functions on a set of pairs are tensors of functions on the factors. -/
def tensorEquiv (e : A ≃ B × D) : (B → k) ⊗[k] (D → k) ≃ₗ[k] (A → k) :=
  (TensorProduct.piScalarRight k k (B → k) D).trans
    { toFun x a := x (e a).2 (e a).1
      invFun y d b := y (e.symm (b, d))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv x := by simp
      right_inv y := by simp }

/-- The tensor of two functions is their product. -/
theorem tensorEquiv_tmul (e : A ≃ B × D) (f : B → k) (g : D → k) (a : A) :
    tensorEquiv e (f ⊗ₜ g) a = f (e a).1 * g (e a).2 := by
  simp [tensorEquiv, mul_comm]

end Functions

variable (R : MatrixResolution.{v, u, w, z} C k)

/-- The colours of a state are finitely many. -/
instance instFintypeColour {X : C} (t : R.State X) : Fintype (R.Colour t) := R.fintype t

/-- The unit state has one colour. -/
instance instUniqueColour : Unique (R.Colour R.unit) := R.unique

/-- The resolution by the spaces of functions on the colours. -/
abbrev resolution : StateResolution.{v, u, z, z + 1, w} C (ModuleCat.{z} k) where
  State := R.State
  nonempty := R.nonempty
  obj t := ModuleCat.of k (R.Colour t → k)
  map f t u := ModuleCat.ofHom (Matrix.mulVecLin (R.value f t u))
  map_comp f g t u v := by
    rw [← ModuleCat.ofHom_comp, R.value_comp f g t u v, Matrix.mulVecLin_mul]

/-- A sum of products over pairs is a product of sums. -/
theorem sum_split {A B D : Type} [Fintype A] [Fintype B] [Fintype D] (e : A ≃ B × D) (F : B → k)
    (G : D → k) : ∑ a, F (e a).1 * G (e a).2 = (∑ b, F b) * ∑ d, G d := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← e.sum_comp]

open Classical in
/-- Disjoint unions of states. -/
def tensorData : R.resolution.TensorData where
  unit := R.unit
  tensor := R.tensor
  εIso := (LinearEquiv.funUnique (R.Colour R.unit) k k).symm.toModuleIso
  μIso t u := (tensorEquiv (R.split t u)).toModuleIso
  proj_unit := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => funext fun c => ?_)
    obtain rfl := Subsingleton.elim default c
    change ∑ d, R.value (𝟙 _) R.unit R.unit default d * a d = a default
    rw [Fintype.sum_unique, R.value_unit, one_mul]
  map_tensor f g t u t' u' := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun a b => funext fun c' => ?_
    change tensorEquiv (R.split u u') (Matrix.mulVec (R.value f t u) a ⊗ₜ
      Matrix.mulVec (R.value g t' u') b) c' = ∑ c, R.value (f ⊗ₘ g) (R.tensor t t')
        (R.tensor u u') c' c * tensorEquiv (R.split t t') (a ⊗ₜ b) c
    simp only [tensorEquiv_tmul, R.value_tensor, mul_mul_mul_comm]
    exact (sum_split (R.split t t') _ _).symm
  associativity {X Y Z} t u v := by
    refine ModuleCat.MonoidalCategory.tensor_ext₃' fun a b d => funext fun c' => ?_
    change ∑ c, R.value (α_ X Y Z).hom (R.tensor (R.tensor t u) v) (R.tensor t (R.tensor u v)) c'
        c * tensorEquiv (R.split (R.tensor t u) v) (tensorEquiv (R.split t u) (a ⊗ₜ b) ⊗ₜ d) c =
      tensorEquiv (R.split t (R.tensor u v)) (Matrix.mulVec (R.value (𝟙 X) t t) a ⊗ₜ
        tensorEquiv (R.split u v) (Matrix.mulVec (R.value (𝟙 Y) u u) b ⊗ₜ
          Matrix.mulVec (R.value (𝟙 Z) v v) d)) c'
    simp only [tensorEquiv_tmul, R.value_associator]
    refine (Finset.sum_congr rfl fun c _ => ?_).trans ((sum_split (R.split (R.tensor t u) v)
      (fun c => R.value (𝟙 X) t t (R.split _ _ c').1 (R.split _ _ c).1 * a (R.split _ _ c).1 *
        (R.value (𝟙 Y) u u (R.split _ _ (R.split _ _ c').2).1 (R.split _ _ c).2 *
          b (R.split _ _ c).2))
      (fun e => R.value (𝟙 Z) v v (R.split _ _ (R.split _ _ c').2).2 e * d e)).trans ?_)
    · ring
    · rw [sum_split (R.split t u) (fun e => R.value (𝟙 X) t t (R.split _ _ c').1 e * a e)
        (fun e => R.value (𝟙 Y) u u (R.split _ _ (R.split _ _ c').2).1 e * b e), mul_assoc]
      rfl
  left_unitality {X} t := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun r a => funext fun c' => ?_
    change ∑ c, R.value (λ_ X).hom (R.tensor R.unit t) t c' c *
      tensorEquiv (R.split R.unit t) ((fun _ => r) ⊗ₜ a) c =
        Matrix.mulVec (R.value (𝟙 X) t t) (r • a) c'
    simp only [tensorEquiv_tmul, R.value_leftUnitor]
    refine (Finset.sum_congr rfl fun c _ => ?_).trans ((sum_split (R.split R.unit t)
      (fun _ => r) fun e => R.value (𝟙 X) t t c' e * a e).trans ?_)
    · ring
    · rw [Finset.univ_unique (α := R.Colour R.unit), Finset.sum_singleton, Matrix.mulVec_smul]
      rfl
  right_unitality {X} t := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun a r => funext fun c' => ?_
    change ∑ c, R.value (ρ_ X).hom (R.tensor t R.unit) t c' c *
      tensorEquiv (R.split t R.unit) (a ⊗ₜ fun _ => r) c =
        Matrix.mulVec (R.value (𝟙 X) t t) (r • a) c'
    simp only [tensorEquiv_tmul, R.value_rightUnitor]
    refine (Finset.sum_congr rfl fun c _ => ?_).trans ((sum_split (R.split t R.unit)
      (fun e => R.value (𝟙 X) t t c' e * a e) fun _ => r).trans ?_)
    · ring
    · rw [Finset.univ_unique (α := R.Colour R.unit), Finset.sum_singleton, Matrix.mulVec_smul,
        mul_comm]
      rfl

/-- The unit of the functor of images, read in a state over the unit. -/
theorem inclusion_unitIso (t : R.State (𝟙_ C)) (c : R.Colour t) :
    (R.resolution.inclusion t).hom (R.tensorData.unitIso.hom.hom (1 : k)) c =
      R.value (𝟙 _) R.unit t c default := by
  rw [← R.resolution.inclusion_map_id R.unit t]
  refine (congrArg (fun g => (R.resolution.map (𝟙 _) R.unit t).hom (g.hom (1 : k)) c)
    R.tensorData.unitIso_hom_inclusion).trans ?_
  change ∑ d, R.value (𝟙 _) R.unit t c d * 1 = _
  rw [Fintype.sum_unique, mul_one]

open Classical in
/-- A product in the functor of images, read in a state over the product in which the identity has
the matrix of a product. -/
theorem inclusion_tensorIso {X Y : C} {t : R.State X} {u : R.State Y} {s : R.State (X ⊗ Y)}
    {c : R.Colour s} {a : R.Colour t} {b : R.Colour u}
    (h : ∀ d, R.value (𝟙 (X ⊗ Y)) (R.tensor t u) s c d =
      R.value (𝟙 X) t t a (R.split t u d).1 * R.value (𝟙 Y) u u b (R.split t u d).2)
    (y : R.resolution.toFunctor.obj X) (z : R.resolution.toFunctor.obj Y) :
    (R.resolution.inclusion s).hom ((R.tensorData.tensorIso X Y).hom.hom (y ⊗ₜ z)) c =
      (R.resolution.inclusion t).hom y a * (R.resolution.inclusion u).hom z b := by
  rw [← R.resolution.inclusion_map_id (R.tensor t u) s]
  refine (congrArg (fun g => (R.resolution.map (𝟙 _) (R.tensor t u) s).hom (g.hom (y ⊗ₜ z)) c)
    (R.tensorData.tensorIso_hom_inclusion t u)).trans ?_
  have hy := congrArg (fun g => g.hom y a) (R.resolution.inclusion_proj t)
  have hz := congrArg (fun g => g.hom z b) (R.resolution.inclusion_proj u)
  rw [← hy, ← hz]
  change ∑ d, R.value (𝟙 _) (R.tensor t u) s c d * tensorEquiv (R.split t u)
    ((R.resolution.inclusion t).hom y ⊗ₜ (R.resolution.inclusion u).hom z) d = _
  refine (Finset.sum_congr rfl fun d _ => ?_).trans (sum_split (R.split t u)
    (fun e => R.value (𝟙 X) t t a e * (R.resolution.inclusion t).hom y e)
    fun e => R.value (𝟙 Y) u u b e * (R.resolution.inclusion u).hom z e)
  rw [h, tensorEquiv_tmul, mul_mul_mul_comm]

open Classical in
/-- The functor of the images of the idempotents of the states is braided. -/
@[implicit_reducible]
def braided : R.resolution.toFunctor.Braided :=
  R.tensorData.braided fun {X Y} t u => by
    refine ModuleCat.MonoidalCategory.tensor_ext fun a b =>
      funext fun c' : R.Colour (R.tensor u t) => ?_
    change ∑ c, R.value (β_ X Y).hom (R.tensor t u) (R.tensor u t) c' c *
      tensorEquiv (R.split t u) (a ⊗ₜ b) c = tensorEquiv (R.split u t)
        (Matrix.mulVec (R.value (𝟙 Y) u u) b ⊗ₜ Matrix.mulVec (R.value (𝟙 X) t t) a) c'
    simp only [tensorEquiv_tmul, R.value_braiding]
    refine (Finset.sum_congr rfl fun c _ => ?_).trans ((sum_split (R.split t u)
      (fun e => R.value (𝟙 X) t t (R.split _ _ c').2 e * a e)
      fun e => R.value (𝟙 Y) u u (R.split _ _ c').1 e * b e).trans (mul_comm _ _))
    ring

end MatrixResolution

end DefectTQFT

end

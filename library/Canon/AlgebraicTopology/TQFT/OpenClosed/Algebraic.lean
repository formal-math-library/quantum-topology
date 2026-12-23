import Canon.AlgebraicTopology.TQFT.CobordismHypothesis
import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Canon.AlgebraicTopology.TQFT.HilbertSpaceCat
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Topology.Algebra.LinearMapCompletion
import Canon.AlgebraicTopology.TQFT.OpenClosed.Knowledgeable
import Canon.Geometry.Manifold.Bordism.OpenClosed
import Canon.RingTheory.Frobenius.Basic
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Open and closed topological field theories in two dimensions, after Moore and Segal

A theory gives a vector space to every disjoint union of circles and of intervals whose ends are
labelled by boundary conditions, and a linear map to every cobordism, and takes disjoint unions to
tensor products.  Its algebraic form is a commutative Frobenius algebra for the circle, a category
of boundary conditions with traces for the intervals, and two maps between them.

## Main definitions

* `ClosedStringAlgebra K`: the algebra of the circle.
* `OpenSectorAlgebra K B₀`: the spaces of the intervals with their products and traces, and
  `OpenSectorAlgebra.BoundaryCondition`, the category that they form.
* `OpenClosedTransition C A`: the maps from closed to open strings and back.
-/

open CategoryTheory
open scoped TensorProduct

noncomputable section

universe u v w

namespace OpenClosedObject
variable {S : Type v}

/-- The circle, as an object with one component. -/
def circle : OpenClosedObject S :=
  ⟨1, fun _ => 0, fun _ => none, fun _ => none,
    fun _ => by simp only [Option.isSome_none, Bool.false_eq_true, Fin.isValue, zero_ne_one],
    fun _ => by simp only [Option.isSome_none, Bool.false_eq_true, Fin.isValue, zero_ne_one]⟩

/-- The interval whose ends are labelled `a` and `b`, as an object with one component. -/
def interval (a b : S) : OpenClosedObject S :=
  ⟨1, fun _ => 1, fun _ => some b, fun _ => some a,
    fun _ => by simp only [Option.isSome_some, Fin.isValue],
    fun _ => by simp only [Option.isSome_some, Fin.isValue]⟩

/-- The component `j` of an object, as an object of its own. -/
def component (x : OpenClosedObject S) (j : Fin x.length) : OpenClosedObject S :=
  ⟨1, fun _ => x.seq j, fun _ => x.colourPlus j, fun _ => x.colourMinus j,
    fun _ => x.isSome_colourPlus j, fun _ => x.isSome_colourMinus j⟩

theorem component_append_inl (x x' : OpenClosedObject S) (i : Fin x.length) :
    (x.append x').component (finSumFinEquiv (.inl i)) = x.component i := by
  simp only [component, append, finSumFinEquiv_apply_left, Fin.append_left]

theorem component_append_inr (x x' : OpenClosedObject S) (i : Fin x'.length) :
    (x.append x').component (finSumFinEquiv (.inr i)) = x'.component i := by
  simp only [component, append, finSumFinEquiv_apply_right, Fin.append_right]

/-- When the space of every object is the tensor product of the spaces of its components, the space
of a disjoint union is the tensor product of the two spaces. -/
def splitEquiv {K : Type w} [Field K] {V : OpenClosedObject S → Type w} [∀ x, AddCommGroup (V x)]
    [∀ x, Module K (V x)]
    (e : ∀ x : OpenClosedObject S, V x ≃ₗ[K] ⨂[K] j : Fin x.length, V (x.component j))
    (z z' : OpenClosedObject S) : V (z.append z') ≃ₗ[K] V z ⊗[K] V z' :=
  e (z.append z') ≪≫ₗ
    PiTensorProduct.reindex K (fun j => V ((z.append z').component j)) finSumFinEquiv.symm ≪≫ₗ
    (PiTensorProduct.tmulEquivDep K
      (fun k => V ((z.append z').component (finSumFinEquiv k)))).symm ≪≫ₗ
    TensorProduct.congr
      (PiTensorProduct.congr (fun i => LinearEquiv.cast (M := V)
        (component_append_inl z z' i)) ≪≫ₗ (e z).symm)
      (PiTensorProduct.congr (fun i => LinearEquiv.cast (M := V)
        (component_append_inr z z' i)) ≪≫ₗ (e z').symm)

end OpenClosedObject

/-- The algebra of the closed string, a commutative Frobenius algebra. -/
abbrev ClosedStringAlgebra (K : Type w) [Field K] : Type max w (u + 1) :=
  CommFrobeniusAlgebra.{w, u} K

/-- The spaces `O_ab` of the open strings with their associative products
`O_ab × O_bc → O_ac`, their units and the traces that make the `O_aa` Frobenius algebras. -/
structure OpenSectorAlgebra (K : Type w) [Field K] (B₀ : Type v) where
  /-- The space of the open strings with the ends `a` and `b`. -/
  O : B₀ → B₀ → Type u
  [addCommGroup : ∀ a b, AddCommGroup (O a b)]
  [module : ∀ a b, Module K (O a b)]
  /-- The product. -/
  mul : ∀ a b c : B₀, O a b →ₗ[K] O b c →ₗ[K] O a c
  /-- The units. -/
  one : ∀ a : B₀, O a a
  mul_assoc : ∀ (a b c d : B₀) (x : O a b) (y : O b c) (z : O c d),
    mul a c d (mul a b c x y) z = mul a b d x (mul b c d y z)
  one_mul : ∀ (a b : B₀) (x : O a b), mul a a b (one a) x = x
  mul_one : ∀ (a b : B₀) (x : O a b), mul a b b x (one b) = x
  /-- The traces. -/
  trace : ∀ a : B₀, O a a →ₗ[K] K
  finite : ∀ a : B₀, Module.Finite K (O a a)
  nondegenerate : ∀ a : B₀, ((mul a a a).compr₂ (trace a)).Nondegenerate

attribute [instance] OpenSectorAlgebra.addCommGroup OpenSectorAlgebra.module

namespace OpenSectorAlgebra
variable {K : Type w} [Field K] {B₀ : Type v} (A : OpenSectorAlgebra.{u} K B₀)

/-- The boundary conditions, as the objects of the category whose morphisms from `b` to `a` are the
open strings `O_ab`. -/
@[nolint unusedArguments]
def BoundaryCondition (_A : OpenSectorAlgebra.{u} K B₀) : Type v := B₀

instance : Category.{u} A.BoundaryCondition where
  Hom b a := A.O a b
  id a := A.one a
  comp {c b a} ψ₂ ψ₁ := A.mul a b c ψ₁ ψ₂
  id_comp f := A.mul_one _ _ f
  comp_id f := A.one_mul _ _ f
  assoc f g h := (A.mul_assoc _ _ _ _ h g f).symm

instance : Preadditive A.BoundaryCondition where
  homGroup b a := A.addCommGroup a b
  add_comp (P Q R : B₀) f f' g := (A.mul R Q P g).map_add f f'
  comp_add (P Q R : B₀) f g g' := LinearMap.map_add₂ (A.mul R Q P) g g' f

instance : Linear K A.BoundaryCondition where
  homModule b a := A.module a b
  smul_comp (P Q R : B₀) r f g := (A.mul R Q P g).map_smul r f
  comp_smul (P Q R : B₀) f r g := LinearMap.map_smul₂ (A.mul R Q P) r g f

/-- The pairing of `O_ab` and `O_ba`, the trace of the product. -/
def pairing (a b : B₀) : A.O a b →ₗ[K] A.O b a →ₗ[K] K := (A.mul a b a).compr₂ (A.trace a)

/-- The pairings of `O_ab` and `O_ba` are perfect and symmetric. -/
structure HasPerfectPairing : Prop where
  isPerfPair : ∀ a b : B₀, (A.pairing a b).IsPerfPair
  symm : ∀ (a b : B₀) (ψ₁ : A.O a b) (ψ₂ : A.O b a), A.pairing a b ψ₁ ψ₂ = A.pairing b a ψ₂ ψ₁

end OpenSectorAlgebra

/-- The maps between closed and open strings: a unital and multiplicative map with central values
from the closed strings to each `O_aa`, and its adjoint for the two traces. -/
structure OpenClosedTransition {K : Type w} [Field K] {B₀ : Type v}
    (C : ClosedStringAlgebra.{u} K) (A : OpenSectorAlgebra.{u} K B₀) where
  /-- The map from closed to open strings. -/
  closedToOpen : ∀ a : B₀, C.carrier →ₗ[K] A.O a a
  /-- The map from open to closed strings. -/
  openToClosed : ∀ a : B₀, A.O a a →ₗ[K] C.carrier
  map_mul : ∀ (a : B₀) (φ₁ φ₂ : C.carrier),
    closedToOpen a (φ₁ * φ₂) = A.mul a a a (closedToOpen a φ₁) (closedToOpen a φ₂)
  map_one : ∀ a : B₀, closedToOpen a 1 = A.one a
  central : ∀ (a b : B₀) (φ : C.carrier) (ψ : A.O a b),
    A.mul a a b (closedToOpen a φ) ψ = A.mul a b b ψ (closedToOpen b φ)
  adjoint : ∀ (a : B₀) (ψ : A.O a a) (φ : C.carrier),
    C.form (openToClosed a ψ * φ) = A.trace a (A.mul a a a ψ (closedToOpen a φ))

/-
Algebras in the category of representations of the h-adic quantum group.
-/
import Mathlib.Algebra.Algebra.Bilinear
import Canon.QuantumGroup.HadicWeightRepTensor

/-!
# Algebras in the category of representations of the h-adic quantum group

An algebra in `Rep_ħ G` is an associative algebra over `ℂ⟦X⟧` which is a locally finite
representation of the h-adic quantum group, with a product and a unit that are morphisms of
representations.

## Main definitions

* `FurtherTheory.HadicRepAlgebra Λ B α`: the algebras in `Rep_ħ G`.
-/

open PowerSeries TensorProduct QuantumGroup

noncomputable section

namespace FurtherTheory

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The operator on a weight representation of a generator of the h-adic quantum group: `H x` for
an element `x` of `𝔥`, and `E i` and `F i` for a simple root `α i`. -/
def generatorOp (W : HadicWeightRep Λ B α) : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ W.M :=
  Sum.elim W.H (Sum.elim W.E W.F)

/-- The linear map `f` from a weight representation `W` to a module `A` commutes with the
generators of the quantum group, which act on `A` by the operators `op g`. -/
def IsEquivariant {A : Type*} [AddCommGroup A] [Module ℂ⟦X⟧ A] (op : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ A)
    (W : HadicWeightRep Λ B α) (f : W.M →ₗ[ℂ⟦X⟧] A) : Prop :=
  ∀ g, f ∘ₗ generatorOp W g = op g ∘ₗ f

variable (Λ B α) in
/-- An **algebra in the category** `Rep_ħ G` of locally finite representations of the h-adic
quantum group `H = U_ħ(𝔤)`, or `H`-module algebra: an associative algebra `A` over `ℂ⟦X⟧` with an
action of `H`, given by an operator `op g` for each generator `g`, such that

* the linear maps to `A` from weight representations of finite rank that commute with the
  generators have images that span `A`: so the relations of `H` hold on `A`, which is a locally
  finite representation;
* the unit is a morphism: the generators, on which the counit vanishes, send `1` to `0`;
* the product is a morphism: if `f : W → A` and `f' : W' → A` commute with the generators, so does
  the map `w ⊗ w' ↦ f w * f' w'` on the tensor product of the two representations.

See more: egno-tensor-categories p.159
Convention: `A` is locally finite, hence an ind-object (Remark 7.8.2) of quotients of weight representations of finite rank, and ħ-torsion is allowed: without it `A` is a union of free ones; the quantum group `H = U_ħ(𝔤)` acts through its generators, weights in `Λ`. -/
structure HadicRepAlgebra where
  /-- The underlying algebra over `ℂ⟦X⟧`. -/
  A : Type*
  [ring : Ring A]
  [algebra : Algebra ℂ⟦X⟧ A]
  /-- The action of the generators of the quantum group. -/
  op : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ A
  iSup_range : ⨆ (W : HadicWeightRep Λ B α) (f : W.M →ₗ[ℂ⟦X⟧] A) (_ : IsEquivariant op W f),
    LinearMap.range f = ⊤
  op_one : ∀ g, op g 1 = 0
  isEquivariant_mul : ∀ (W W' : HadicWeightRep Λ B α) (f : W.M →ₗ[ℂ⟦X⟧] A)
    (f' : W'.M →ₗ[ℂ⟦X⟧] A), IsEquivariant op W f → IsEquivariant op W' f' →
      IsEquivariant op (W.tensorObj W') (LinearMap.mul' ℂ⟦X⟧ A ∘ₗ TensorProduct.map f f')

namespace HadicRepAlgebra

instance : CoeSort (HadicRepAlgebra Λ B α) (Type _) :=
  ⟨A⟩

instance (X : HadicRepAlgebra Λ B α) : Ring X :=
  X.ring

instance (X : HadicRepAlgebra Λ B α) : Algebra ℂ⟦X⟧ X :=
  X.algebra

end HadicRepAlgebra

end FurtherTheory

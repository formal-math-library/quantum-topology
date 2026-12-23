/-
Representations of bialgebras and Hopf algebras: homomorphisms, tensor product, dual.
-/
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Operations on representations of a Hopf algebra

A representation of an `R`-algebra `A` on an `R`-module `V` is an algebra homomorphism
`ρ : A →ₐ[R] Module.End R V`. For a bialgebra `A` with coproduct `Δ` and counit `ε`, and a Hopf
algebra with antipode `S`:

* `Hopf.IsRepHom ρ σ f`: the linear map `f` intertwines `ρ` and `σ`;
* `Hopf.tensorRep ρ σ`: the action on `V ⊗ W` given by `(ρ ⊗ σ) (Δ a)`, whose unit is
  `Hopf.trivialRep R A`, the action of `A` on `R` through `ε`;
* `Hopf.dualRep ρ`: the action on the dual module given by the transpose of `ρ (S a)`.
-/

open HopfAlgebra
open scoped TensorProduct

namespace Hopf

section Algebra

variable {R A V W : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- A linear map `f : V → W` is a *homomorphism of representations* from `ρ` to `σ` (an
intertwiner) when `f ∘ ρ a = σ a ∘ f` for every `a`.

See more: bartlett-thesis-categorical-aspects-tqft p.17 -/
def IsRepHom (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) (f : V →ₗ[R] W) : Prop :=
  ∀ a : A, f ∘ₗ ρ a = σ a ∘ₗ f

end Algebra

section Bialgebra

variable (R A : Type*) [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- The trivial representation of a bialgebra `A` over `R`: `a` acts on `R` as multiplication
by the counit `ε a`. It is the unit for the tensor product of representations. -/
def trivialRep : A →ₐ[R] Module.End R R :=
  (Algebra.lmul R R).comp (Bialgebra.counitAlgHom R A)

end Bialgebra

section Tensor

variable {R A V W : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- The *tensor product* of two representations of a bialgebra: `a` acts on `V ⊗ W` through the
coproduct, as `(ρ ⊗ σ) (Δ a) = ∑ ρ a₁ ⊗ σ a₂`.

See more: egno-tensor-categories p.109 -/
noncomputable def tensorRep (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) :
    A →ₐ[R] Module.End R (V ⊗[R] W) :=
  (Module.endTensorEndAlgHom (R := R) (S := R) (A := R) (M := V) (N := W)).comp
    ((Algebra.TensorProduct.map ρ σ).comp (Bialgebra.comulAlgHom R A))

end Tensor

section Dual

variable {R A V : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]
  [AddCommMonoid V] [Module R V]

/-- The *dual* of a representation of a Hopf algebra with antipode `S`: `a` acts on the dual
module of `V` by the transpose of `ρ (S a)`, that is, `(a • φ) v = φ (S a • v)`.

Convention: this is the left dual, defined with the antipode `S`; the right dual, defined with the inverse of `S`, is another representation.

See more: egno-tensor-categories p.112 -/
noncomputable def dualRep (ρ : A →ₐ[R] Module.End R V) :
    A →ₐ[R] Module.End R (Module.Dual R V) :=
  AlgHom.ofLinearMap
    (Module.Dual.transpose (R := R) ∘ₗ ρ.toLinearMap ∘ₗ antipode R)
    (by
      ext φ v
      simp [Module.Dual.transpose_apply])
    (fun a b => by
      ext φ v
      simp [Module.Dual.transpose_apply, antipode_mul_antidistrib])

end Dual

end Hopf

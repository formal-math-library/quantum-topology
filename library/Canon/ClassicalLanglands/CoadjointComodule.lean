import Canon.ClassicalLanglands.AdjointComodule
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.ClassicalLanglands.Representation.Regular
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# The coadjoint representation

The dual of a representation `M` of an affine group acts on linear forms by the transpose of the
inverse.  The dual of the adjoint representation is the coadjoint representation on the dual of
the Lie algebra; a vector of it with coefficients in an algebra is nilpotent when every invariant
polynomial without constant term vanishes at it.

## Main definitions

* `HopfAlgebra.coadjointComodule k H`: the coadjoint representation;
* `HopfAlgebra.IsNilpotentCoadjoint s`: nilpotent coadjoint vectors.
-/

noncomputable section

open TensorProduct

universe u v w

namespace HopfAlgebra

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- The coadjoint representation of `G = Spec H`, on linear forms on its Lie algebra.  Here `G` is
any affine group of finite type over a field; the source has a reductive group over an
algebraically closed field of characteristic zero.

See more: arinkin-gaitsgory-singular-support p.103 -/
def coadjointComodule : FDComod.{u, u} k H :=
  (adjointComodule k H).dual

variable {k H}

/-- The linear form `ξ ↦ ⟨s, ξ⟩` on the Lie algebra given by a coadjoint vector `s` with
coefficients in `A`. -/
def coadjointValue {A : Type w} [CommRing A] [Algebra k A]
    (s : A ⊗[k] Module.Dual k (PointDerivation k H)) : PointDerivation k H →ₗ[k] A :=
  (TensorProduct.lift (LinearMap.mk₂ k
    (fun (a : A) (f : Module.Dual k (PointDerivation k H)) => f.smulRight a)
    (fun a b f => by ext; simp) (fun c a f => by ext; simp [smul_comm c])
    (fun a f g => by ext; simp [add_smul]) (fun c a f => by ext; simp [mul_smul]))) s

/-- The action of a `k`-point on the polynomial functions on the dual of the Lie algebra. -/
def adjointOnPolynomials (g : WithConv (H →ₐ[k] k)) :
    SymmetricAlgebra k (PointDerivation k H) →ₐ[k] SymmetricAlgebra k (PointDerivation k H) :=
  SymmetricAlgebra.lift (SymmetricAlgebra.ι k _ ∘ₗ lieAdjointRepresentation k H g)

variable (k H) in
/-- The coaction of the group scheme `G = Spec H` on the polynomial functions on the dual of its
Lie algebra: the map of algebras that extends the adjoint coaction.  The polynomials `f` that it
sends to `f ⊗ 1` are those invariant under `G`. -/
def adjointPolynomialCoact :
    SymmetricAlgebra k (PointDerivation k H) →ₐ[k]
      SymmetricAlgebra k (PointDerivation k H) ⊗[k] H :=
  SymmetricAlgebra.lift
    ((SymmetricAlgebra.ι k (PointDerivation k H)).rTensor H ∘ₗ (adjointComodule k H).coact)

/-- A coadjoint vector `s` with coefficients in an algebra `A` is *nilpotent* if the Chevalley map
to the characteristic variety sends it to `0`: every homogeneous polynomial of positive degree that
is invariant under the group scheme vanishes at it.

See more: arinkin-gaitsgory-singular-support p.103
Convention: `f` is invariant when the adjoint coaction sends it to `f ⊗ 1`; where `k` is algebraically closed of characteristic zero, as in the source, this says that the `k`-points fix it; for reductive groups these are the nilpotent elements. Here `k` is any field and `G` any affine group of finite type. -/
def IsNilpotentCoadjoint {A : Type w} [CommRing A] [Algebra k A]
    (s : A ⊗[k] Module.Dual k (PointDerivation k H)) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ f ∈ (LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H))) ^ n,
    adjointPolynomialCoact k H f = f ⊗ₜ[k] 1 → SymmetricAlgebra.lift (coadjointValue s) f = 0

end HopfAlgebra

end

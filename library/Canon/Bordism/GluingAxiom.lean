/-
The gluing (trace) axiom of a field theory on the oriented bordism category.
-/
import Canon.Bordism.Bend
import Canon.Bordism.Category
import Canon.Bordism.Cylinder
import Canon.Bordism.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The gluing axiom of a field theory

A bordism whose incoming and outgoing boundaries both contain a copy of a closed manifold `S`
can be glued to itself along the two copies.  The gluing axiom of Segal asks a field theory to
send the glued bordism to the partial trace, over the state space of `S`, of the map which it
assigns to the bordism itself.

## Main definitions

* `BordismB.SatisfiesGluingAxiom.selfGlue f`: the class from `A` to `B` obtained from a class
  `f` of bordisms from `S ⊔ A` to `S ⊔ B` by gluing the two ends `S` to each other.
* `BordismB.SatisfiesGluingAxiom.diagonalBlock v g i`: the linear map `⟨vⁱ| g |vᵢ⟩` from `A` to
  `B` cut out of a linear map `g` from `V ⊗ A` to `V ⊗ B` by the `i`-th vector of a basis `v` of
  `V` and the `i`-th coordinate form.
* `BordismB.SatisfiesGluingAxiom Φ φ`: the gluing axiom for a functor `Φ` on the bordism
  category with comparison isomorphisms `φ`.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace BordismB

variable {m : ℕ}

namespace SatisfiesGluingAxiom

/-- The self-gluing of a class of bordisms along a pair of ends.  Let `f` be a class of bordisms
from `S ⊔ A` to `S ⊔ B`.  The cylinder over `S` with its incoming end bent to the outgoing side,
followed by the exchange of its two ends, is a class from the empty manifold to `S̄ ⊔ S`; the
cylinder over `S` with its outgoing end bent to the incoming side is a class from `S̄ ⊔ S` to
the empty manifold.  The first is put before `f` and the second after it, the end `S̄` running
alongside `f`.  The composite is a class from `A` to `B`: the outgoing end `S` of `f` is joined
to its incoming end `S` by a cylinder over `S`. -/
def selfGlue {S A B : ClosedOrientedManifold m} (f : S ⊗ A ⟶ S ⊗ B) : A ⟶ B :=
  (λ_ A).inv ≫
    ((Hom.mk (cylinder S).bendIn : 𝟙_ (ClosedOrientedManifold m) ⟶ S ⊗ S.reverse) ≫
      (β_ S S.reverse).hom) ▷ A ≫
    (α_ S.reverse S A).hom ≫ S.reverse ◁ f ≫ (α_ S.reverse S B).inv ≫
    (Hom.mk (cylinder S).bendOut : S.reverse ⊗ S ⟶ 𝟙_ (ClosedOrientedManifold m)) ▷ B ≫
    (λ_ B).hom

/-- The diagonal block `⟨vⁱ| g |vᵢ⟩` of a linear map `g` from `V ⊗ A` to `V ⊗ B` at the index `i`
of a basis `v` of `V`: the linear map from `A` to `B` which sends `a` to `g (vᵢ ⊗ a)` with its
factor in `V` replaced by its `i`-th coordinate in the basis `v`. -/
def diagonalBlock {V A B : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] {ι : Type*} (v : Module.Basis ι ℂ V)
    (g : V ⊗[ℂ] A →ₗ[ℂ] V ⊗[ℂ] B) (i : ι) : A →ₗ[ℂ] B :=
  (TensorProduct.lid ℂ B).toLinearMap ∘ₗ (v.coord i).rTensor B ∘ₗ g ∘ₗ
    TensorProduct.mk ℂ V A (v i)

end SatisfiesGluingAxiom

open SatisfiesGluingAxiom

/-- The **gluing axiom**, or trace axiom, of a field theory.  A field theory of dimension
`m + 1` is here a functor `Φ` from the category of closed oriented `m`-manifolds and classes of
oriented bordisms to the complex vector spaces, with an isomorphism `φ X Y` from
`Φ(X) ⊗ Φ(Y)` to `Φ(X ⊔ Y)` for all `X` and `Y`.  Let `f` be a class of bordisms from `S ⊔ A`
to `S ⊔ B`, and let `g` be `Φ(f)` read through `φ` as a linear map from `Φ(S) ⊗ Φ(A)` to
`Φ(S) ⊗ Φ(B)`.  The axiom asks, for every basis `v` of `Φ(S)` and every vector `a` of `Φ(A)`,
that the vectors `⟨vⁱ| g |vᵢ⟩ a` vanish for all `i` outside a finite set of indices and that
their sum over this set is the value at `a` of `Φ` on the self-gluing of `f` along `S`.

The isomorphisms `φ` are the multiplicativity of the theory, and no coherence is asked of them.
The class of a cylinder is an identity of the category and the diagonal blocks of an identity
map are identity maps, so the state spaces of a theory which satisfies the axiom are
finite-dimensional: the sums are finite for every basis, and no other kind of basis comes in.

See more: standard textbooks
Convention: a wider domain: `Φ` is any functor and `φ` its multiplicativity isomorphisms; their coherence and `Φ(∅) = ℂ` are not used by the axiom and not asked. On a TQFT, `φ` its tensor comparisons, this is the source's axiom; its spaces are then finite-dimensional, so bases are algebraic. -/
def SatisfiesGluingAxiom (Φ : ClosedOrientedManifold m ⥤ ModuleCat.{0} ℂ)
    (φ : ∀ X Y : ClosedOrientedManifold m, Φ.obj X ⊗ Φ.obj Y ≅ Φ.obj (X ⊗ Y)) : Prop :=
  ∀ (S A B : ClosedOrientedManifold m) (f : S ⊗ A ⟶ S ⊗ B) (ι : Type)
    (v : Module.Basis ι ℂ (Φ.obj S)) (a : Φ.obj A),
    ∃ s : Finset ι,
      (∀ i ∉ s, diagonalBlock v ((φ S A).hom ≫ Φ.map f ≫ (φ S B).inv).hom i a = 0) ∧
        (Φ.map (selfGlue f)).hom a =
          ∑ i ∈ s, diagonalBlock v ((φ S A).hom ≫ Φ.map f ≫ (φ S B).inv).hom i a

end BordismB

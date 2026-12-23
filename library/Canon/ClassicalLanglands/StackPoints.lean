import Canon.ClassicalLanglands.AlgebraicStack
import Canon.Comodule.Basic
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Endomorphism

/-!
# Quasi-compact stacks and automorphism groups of their points

For a stack given by a category over schemes this file says when it is quasi-compact and, over a
field, when the automorphism group of a rational point is a unipotent algebraic group.

## Main definitions

* `CategoryTheory.Functor.IsQuasiCompact`: an algebraic stack with an atlas from an affine scheme.
* `CategoryTheory.Functor.HasUnipotentAutomorphismGroup`: the automorphisms of a rational point and
  of its pullbacks are the points of a unipotent algebraic group.
-/

noncomputable section

universe w v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj TensorProduct

namespace CategoryTheory.Functor

/-- The algebraic stack `p` is **quasi-compact**: there is a smooth surjection onto it from an
affine scheme.

Original citation: Laumon, Moret-Bailly, Champs algébriques.
See more: standard notion (Stacks Project, Tag 04YC; Drinfeld–Gaitsgory, On some finiteness questions for
algebraic stacks, arXiv:1108.5351, Definition 1.1.6)
Convention: quasi-compactness is the absolute one, which over a field is the one over the base. -/
def IsQuasiCompact {B : Scheme.{u}} {𝒳 : Type w} [Category.{v} 𝒳] (p : 𝒳 ⥤ Over B) : Prop :=
  p.IsAlgebraicStack ∧
    ∃ x : 𝒳, p.IsSchematicAt (@Smooth ⊓ @Surjective) x ∧ IsAffine (p.obj x).left

variable {k : Type u} [Field k] {𝒳 : Type w} [Category.{v} 𝒳]
  (p : 𝒳 ⥤ Over (Spec (CommRingCat.of k)))

/-- The **automorphism group** of the object `x` over `Spec k` **is unipotent**: there is a
unipotent algebraic group `G` over `k`, the spectrum of a Hopf algebra `A`, with an isomorphism
`e` from its functor of points to the automorphisms of `x`. An object `a` over `x` is the pullback
of `x` to the scheme `T` beneath `a`, and `e a` identifies `G(T)` with the group of automorphisms
of `a` over the identity of `T`. For a map `f : a ⟶ b` over `x` and a point `g` of `G` beneath `b`
the restriction of `g` goes to the pullback of the automorphism `e b g` along `f`. The group `G`
is unipotent if each nonzero finite-dimensional representation of it, a comodule `V` of `A`, has a
nonzero fixed vector.

See more: standard notion (automorphism group of a point of a stack; unipotent algebraic group)
Convention: `p` need only be fibred in groupoids. -/
def HasUnipotentAutomorphismGroup (x : 𝒳) : Prop :=
  p.IsFiberedInGroupoids ∧ IsIso (p.obj x).hom ∧
    ∃ A : CommHopfAlgCat.{u} k, Algebra.FiniteType k A ∧
      (∀ V : FDComod k A, Nontrivial V → ∃ v : V, v ≠ 0 ∧ V.coact v = v ⊗ₜ 1) ∧
        ∃ e : ∀ a : Over x, (p.obj a.left ⟶ ((hopfSpec (.of k)).obj (.op A)).X) ≃*
            (p.mapAut a.left).ker,
          ∀ (a b : Over x) (f : a ⟶ b) (g : p.obj b.left ⟶ _),
            (e a (p.map f.left ≫ g)).1.hom ≫ f.left = f.left ≫ (e b g).1.hom

end CategoryTheory.Functor

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.AffineFppf
import Canon.ClassicalLanglands.LoopQuotient
import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Types.Basic

/-!
# The affine Grassmannian as the quotient sheaf `LG/L⁺G`

The fppf sheaf associated with the presheaf of cosets `R ↦ LG(R)/L⁺G(R)` of an affine group scheme
`G = Spec H` over `k`, as a functor on commutative `k`-algebras, with the projection `LG → LG/L⁺G`.
For a smooth group it is the quotient for the fpqc topology too.

## Main definitions

* `AlgebraicGeometry.loopQuotientSheaf`: the quotient sheaf `LG/L⁺G`.
* `AlgebraicGeometry.loopQuotient`: its functor of points.
* `AlgebraicGeometry.loopQuotientPoint`: the projection `LG → LG/L⁺G`.
-/

noncomputable section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

variable (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- The **affine Grassmannian** `Gr = LG/L⁺G` of `G = Spec H` as a quotient of sheaves: the fppf
sheaf associated with the presheaf of cosets `R ↦ LG(R)/L⁺G(R)`.

See more: zhu-intro-affine-grassmannians p.14
Convention: an equivalent form of the fpqc quotient: the quotient is taken for the fppf topology in place of the fpqc one, and for a smooth group, as in the source, the result is a sheaf for the fpqc topology too; for a group that is not smooth, where the two may differ, it is a default value. The group is constant, `G = Spec H` over `k`; the source also has smooth group schemes over `k⟦t⟧` that do not come from `k`. `k` may be any commutative ring, where the source has a field. -/
def loopQuotientSheaf :
    Sheaf (affineFppfTopology (CommRingCat.of k)) (Type (u + 1)) :=
  (presheafToSheaf _ _).obj
    (unopUnop _ ⋙ loopCosetFunctor k H ⋙ uliftFunctor.{u + 1})

/-- The functor of points of the quotient sheaf `LG/L⁺G` on commutative `k`-algebras: the affine
Grassmannian as a covariant functor on algebras.

See more: zhu-intro-affine-grassmannians p.14, zhu-intro-affine-grassmannians p.5
Convention: a sheaf on affine schemes over `k` is read as a covariant functor on algebras in the universe of `k`; the quotient is fppf, an equivalent form of the fpqc one for a smooth group, as in the source, and a default value for other groups. The group is constant, given over `k`, where the source also has smooth group schemes over `k⟦t⟧`; `k` may be any commutative ring, not only a field. -/
abbrev loopQuotient : CommAlgCat.{u} k ⥤ Type (u + 1) :=
  opOp _ ⋙ (loopQuotientSheaf k H).obj

/-- The projection `LG → LG/L⁺G` at an algebra `R`: it takes a loop `g ∈ G(R((t)))` to its class
`g L⁺G` in the quotient sheaf.

See more: zhu-intro-affine-grassmannians p.14
Convention: the projection of the `L⁺G`-torsor `LG → Gr`, that is `A ↦ (E⁰, A)`, where the pair is read as the class `A L⁺G`; the isomorphism of `LG(R)` with the triples `(E, β, ε)` is a property of this map. The group is constant, given over `k`, where the source also has smooth group schemes over `k⟦t⟧`; `k` may be any commutative ring, not only a field. -/
def loopQuotientPoint (R : CommAlgCat.{u} k) (g : LoopGroup k H R) :
    (loopQuotient k H).obj R :=
  (toSheafify (affineFppfTopology (CommRingCat.of k))
    (unopUnop _ ⋙ loopCosetFunctor k H ⋙ uliftFunctor.{u + 1})).app (op (op R))
      (ULift.up (AffineGrassmannian.ofLoop k H R g))

end AlgebraicGeometry

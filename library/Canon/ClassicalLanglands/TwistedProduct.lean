/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.TwistedProduct.Quotient
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The convolution map and the parts of the twisted product `Gr ×̃ Gr`

On the twisted product `LG ×^{L⁺G} Gr` multiplication `(g, x) ↦ g x` induces the convolution map to
`Gr` and `(g, x) ↦ g L⁺G` the first projection.  For subfunctors `A`, `B` of `Gr` the part `A ×̃ B`
consists of the points that are fppf locally the class of a pair lying over `A` and `B`.

## Main definitions

* `AlgebraicGeometry.convolutionMul`: the convolution map `m`.
* `AlgebraicGeometry.twistedFst`: the first projection.
* `AlgebraicGeometry.twistedSubfunctor`: the twisted product `A ×̃ B` of two subfunctors of `Gr`.
* `AlgebraicGeometry.twistedPoints`: the strata `Gr_μ₁ ×̃ Gr_μ₂`, on points.
-/

noncomputable section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

variable (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- Multiplication `(g, x) ↦ g x` on the presheaves. -/
def twistedCosetMul : twistedCosetFunctor k H ⟶ loopCosetFunctor k H where
  app R := TypeCat.ofHom (Quotient.lift (fun p => p.1 • p.2) fun p q ⟨h, h₁, h₂⟩ => by
    rw [h₁, h₂, mul_smul])
  naturality R S φ := ConcreteCategory.hom_ext _ _ fun a => by
    induction a using Quotient.inductionOn with
    | h p => exact (loopCosetFunctor_map_smul k H φ p.1 p.2).symm

/-- The projection `(g, x) ↦ g L⁺G` on the presheaves. -/
def twistedCosetFst : twistedCosetFunctor k H ⟶ loopCosetFunctor k H where
  app R := TypeCat.ofHom (Quotient.lift (fun p => AffineGrassmannian.ofLoop k H R p.1)
    fun p q ⟨h, h₁, _⟩ => by
      refine QuotientGroup.eq.2 ⟨h⁻¹, ?_⟩
      rw [h₁, map_inv]; group)
  naturality R S φ := ConcreteCategory.hom_ext _ _ fun a => by
    induction a using Quotient.inductionOn with
    | h p => rfl

/-- The **convolution map** `m : Gr ×̃ Gr → Gr`, the map of sheaves induced by multiplication
`(g, x) ↦ g x`.  As for `twistedSquare`, `G` is a constant group, smooth or not, over any
commutative ring `k`; the source has smooth group schemes over `k⟦t⟧` for a field `k`.

See more: zhu-intro-affine-grassmannians p.14, zhu-intro-affine-grassmannians p.11 -/
def convolutionMul : twistedSquare k H ⟶ loopQuotient k H :=
  Functor.whiskerLeft (opOp _)
    ((presheafToSheaf (affineFppfTopology (CommRingCat.of k)) (Type (u + 1))).map
      (Functor.whiskerLeft (unopUnop _)
        (Functor.whiskerRight (twistedCosetMul k H) uliftFunctor.{u + 1}))).hom

/-- The projection `Gr ×̃ Gr → Gr`, `[g, x] ↦ g L⁺G`.  The source has the projection `X ×̃ Y → X` of
any twisted product over a field; here `X = Y = Gr`, for an affine group over any commutative ring.

See more: zhu-intro-affine-grassmannians p.6 -/
def twistedFst : twistedSquare k H ⟶ loopQuotient k H :=
  Functor.whiskerLeft (opOp _)
    ((presheafToSheaf (affineFppfTopology (CommRingCat.of k)) (Type (u + 1))).map
      (Functor.whiskerLeft (unopUnop _)
        (Functor.whiskerRight (twistedCosetFst k H) uliftFunctor.{u + 1}))).hom

theorem convolutionMul_point (R : CommAlgCat.{u} k) (g x : LoopGroup k H R) :
    (convolutionMul k H).app R (twistedSquarePoint k H R g x) =
      loopQuotientPoint k H R (g * x) :=
  (congrArg (fun f => f.app (op (op R)) (ULift.up
      (Quotient.mk (twistedSetoid k H R) (g, AffineGrassmannian.ofLoop k H R x))))
    (toSheafify_naturality (affineFppfTopology (CommRingCat.of k))
      (Functor.whiskerLeft (unopUnop _)
        (Functor.whiskerRight (twistedCosetMul k H) uliftFunctor.{u + 1})))).symm

theorem twistedFst_point (R : CommAlgCat.{u} k) (g x : LoopGroup k H R) :
    (twistedFst k H).app R (twistedSquarePoint k H R g x) = loopQuotientPoint k H R g :=
  (congrArg (fun f => f.app (op (op R)) (ULift.up
      (Quotient.mk (twistedSetoid k H R) (g, AffineGrassmannian.ofLoop k H R x))))
    (toSheafify_naturality (affineFppfTopology (CommRingCat.of k))
      (Functor.whiskerLeft (unopUnop _)
        (Functor.whiskerRight (twistedCosetFst k H) uliftFunctor.{u + 1})))).symm

variable {k H}

theorem loopQuotientPoint_map {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (g : LoopGroup k H R) :
    (loopQuotient k H).map φ (loopQuotientPoint k H R g) =
      loopQuotientPoint k H S ((loopGroupPresheaf k H).map φ g) :=
  (congrArg (fun f => f (ULift.up (AffineGrassmannian.ofLoop k H R g)))
    ((toSheafify (affineFppfTopology (CommRingCat.of k))
      (unopUnop _ ⋙ loopCosetFunctor k H ⋙ uliftFunctor.{u + 1})).naturality φ.op.op)).symm

theorem twistedSquarePoint_map {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (g x : LoopGroup k H R) :
    (twistedSquare k H).map φ (twistedSquarePoint k H R g x) =
      twistedSquarePoint k H S ((loopGroupPresheaf k H).map φ g)
        ((loopGroupPresheaf k H).map φ x) :=
  (congrArg (fun f => f (ULift.up
      (Quotient.mk (twistedSetoid k H R) (g, AffineGrassmannian.ofLoop k H R x))))
    ((toSheafify (affineFppfTopology (CommRingCat.of k))
      (unopUnop _ ⋙ twistedCosetFunctor k H ⋙ uliftFunctor.{u + 1})).naturality φ.op.op)).symm

/-- The pairs over `A` and `B`, as a subfunctor of the twisted product: the classes `[g, x]` with
`g L⁺G` in `A` and `x L⁺G` in `B`. -/
def twistedImage (A B : Subfunctor (loopQuotient k H)) :
    Subfunctor (twistedSquareSheaf k H).obj where
  obj U := {p | ∃ g x : LoopGroup k H U.unop.unop,
    loopQuotientPoint k H U.unop.unop g ∈ A.obj U.unop.unop ∧
      loopQuotientPoint k H U.unop.unop x ∈ B.obj U.unop.unop ∧
      p = twistedSquarePoint k H U.unop.unop g x}
  map {U V} φ := by
    rintro _ ⟨g, x, hg, hx, rfl⟩
    refine ⟨(loopGroupPresheaf k H).map φ.unop.unop g, (loopGroupPresheaf k H).map φ.unop.unop x,
      ?_, ?_, twistedSquarePoint_map φ.unop.unop g x⟩
    · rw [← loopQuotientPoint_map]
      exact A.map _ hg
    · rw [← loopQuotientPoint_map]
      exact B.map _ hx

/-- The **twisted product** `A ×̃ B ⊆ Gr ×̃ Gr` of two subfunctors of `Gr`: the points that are,
fppf locally, classes `[g, x]` with `g L⁺G` in `A` and `x L⁺G` in `B`.  The source takes Schubert
varieties of a reductive group for `A` and `B`; here they are any subfunctors, and `G` is any affine
group over any commutative ring `k`.  If `A` and `B` are sheaves and `B` is stable under the arc
group, as in the source, a class `[g, x]` is a point of `A ×̃ B` exactly if `g L⁺G` lies in `A` and
`x L⁺G` in `B` (`FurtherNotions.twistedSquarePoint_mem_iff`).

See more: zhu-intro-affine-grassmannians p.28, zhu-intro-affine-grassmannians p.6
Convention: the subfunctors need not be stable under the arc group; for stable ones this is the twisted product of the sources. -/
def twistedSubfunctor (A B : Subfunctor (loopQuotient k H)) : Subfunctor (twistedSquare k H) where
  obj R := ((twistedImage A B).sheafify (affineFppfTopology (CommRingCat.of k))).obj (op (op R))
  map φ := ((twistedImage A B).sheafify (affineFppfTopology (CommRingCat.of k))).map φ.op.op

/-- The relative position of a bundle and its modification by a loop `g`, given by its orbit in
`Gr`: the classes of the loops `a g` for the arcs `a`. -/
def modificationPosition (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    (g : LoopGroup k H k) : Set ((loopQuotient k H).obj (CommAlgCat.of k k)) :=
  Set.range fun a : ArcGroup k H k =>
    loopQuotientPoint k H (CommAlgCat.of k k) (ArcGroup.toLoopGroup k H k a * g)

/-- The **stratum** `Gr_μ₁ ×̃ Gr_μ₂` of the twisted product, on `k`-points: the classes `[g, x]` of
two successive modifications, by `g` and by `x`, whose relative positions are `s = Gr_μ₁` and
`t = Gr_μ₂`.  The twisted product of subfunctors is `twistedSubfunctor`.  The source has a reductive
group `G`, whose relative positions are the dominant coweights; here `G` is any affine group.

See more: zhu-intro-affine-grassmannians p.28
Convention: this is the stratum `Gr_μ•` of the source for `n = 2`. A relative position `μ` is given by its orbit `Gr_μ`, so `Inv(β₁) = μ₁` and `Inv(β₂) = μ₂`; sets that are no orbits give no points. Its `k`-points determine the stratum as a reduced subspace, since `k` is algebraically closed. -/
def twistedPoints (k H : Type u) [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
    (s t : Set ((loopQuotient k H).obj (CommAlgCat.of k k))) :
    Set ((twistedSquare k H).obj (CommAlgCat.of k k)) :=
  {p | ∃ g x : LoopGroup k H k,
    modificationPosition k H g = s ∧ modificationPosition k H x = t ∧
      p = twistedSquarePoint k H (CommAlgCat.of k k) g x}

end AlgebraicGeometry

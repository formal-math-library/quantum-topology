import Canon.CategoryTheory.Monoidal.Fusion.Braided
import Canon.CategoryTheory.Monoidal.Ribbon.Modular
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.RepresentationTheory.Character

/-!
# Numerical data of a complex ribbon category

For a ribbon category over the complex numbers, given by the class
`CategoryTheory.RibbonCategory`, this file reads off the numbers that Rowell and Wang attach to
it: traces, twists, the S-matrix with a dual on its first index, the dimension and the Gauss sum.
It is modular when it is fusion and that matrix is non-singular.  These are the names used with
the class; the same numbers for a twist given as an automorphism of the identity functor, over
any field, are those of `Canon.TensorCat.Modular` and `Canon.TensorCat.GaussSum`.

## Main definitions

* `CategoryTheory.RibbonCategory.qtrace`, `CategoryTheory.RibbonCategory.twistScalar`
* `CategoryTheory.RibbonCategory.sMatrix`, `CategoryTheory.RibbonCategory.IsModular`
* `CategoryTheory.RibbonCategory.globalDim`, `CategoryTheory.RibbonCategory.gaussSum`
* `Matrix.dynkinEdgeMultiplicity`
-/

noncomputable section

universe v u

namespace CategoryTheory

open MonoidalCategory Limits

namespace RibbonCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] [Preadditive C] [Linear ℂ C]
  [IsAbsolutelySimple ℂ (𝟙_ C)]

/-- The trace of an endomorphism `f` of an object `X` of a ribbon category over `ℂ`, as a number:
close `f`, followed by the pivotal map `X ⟶ Xᘁᘁ` of the ribbon structure, into a loop with the
coevaluation of `X` and the evaluation of `Xᘁ`, and read the endomorphism of `𝟙_ C` so obtained as
a scalar.  The trace of the identity is the quantum dimension.

Convention: the trace in the entries of the S-matrix of the modular data, taken for the pivotal structure of the twist, the Drinfeld morphism after `θ`; for it left and right traces agree, and the loop written is the one with `X` on the left.

See more: rowell-wang-math-tqc p.12 -/
def qtrace {X : C} (f : X ⟶ X) : ℂ :=
  IsAbsolutelySimple.scalar ℂ (η_ X Xᘁ ≫ (f ≫ canonicalPivotal X) ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ)

/-- The twist of an object `X` as a number: the `c : ℂ` with `θ_X = c • 𝟙 X`.  For a simple object
with scalar endomorphisms there is exactly one, and these numbers are the diagonal entries of the
T-matrix.

Convention: the source's labels are simple objects; for another object the value is that scalar when there is exactly one, and an unspecified number otherwise.

See more: rowell-wang-math-tqc p.39 -/
def twistScalar (X : C) : ℂ :=
  Classical.epsilon fun c : ℂ => (BalancedCategory.twist X).hom = c • 𝟙 X

variable (C) in
/-- The S-matrix of a ribbon category over `ℂ` in Rowell and Wang's form: its entry at two
classes `i`, `j` of simple objects is the trace of the double braiding of the dual of a
representative of `i` with a representative of `j`, so it is `s_{i*,j}` in the notation where
`s_{X,Y}` pairs `X` with `Y` itself.  There is no normalising factor.

Convention: the dual is on the first index, as in Rowell and Wang: the entry at `(i, j)` is the entry at `(i*, j)` of the sources that pair the representatives themselves. The hypotheses of a premodular category other than the ribbon structure and a unit with scalar endomorphisms are dropped.

See more: rowell-wang-math-tqc p.12 -/
def sMatrix : Matrix (SimpleClass C) (SimpleClass C) ℂ :=
  Matrix.of fun i j => qtrace ((β_ (i.1.out)ᘁ j.1.out).hom ≫ (β_ j.1.out (i.1.out)ᘁ).hom)

variable (C) in
/-- The categorical dimension of a ribbon category over `ℂ`: the squares of the quantum dimensions
added up over the classes of simple objects, each read on a representative.

Convention: when infinitely many classes contribute, which does not happen in a fusion category, the value is `0`.

See more: rowell-wang-math-tqc p.13 -/
def globalDim : ℂ := ∑ᶠ i : SimpleClass C, qdim ℂ i.1.out ^ 2

variable (C) in
/-- The Gauss sum `p₊` of a ribbon category over `ℂ`: over the classes of simple objects, the
square of the quantum dimension times the twist, each read on a representative.  A modular
category of positive dimensions is chiral when `p₊` is not the positive root of its dimension.

Convention: when infinitely many classes contribute, which does not happen in a fusion category, the value is `0`.

See more: rowell-wang-math-tqc p.30 -/
def gaussSum : ℂ := ∑ᶠ i : SimpleClass C, qdim ℂ i.1.out ^ 2 * twistScalar i.1.out

/-- `A` is the algebra `Fun(G)` of a Tannakian Müger centre `C' ≅ Rep(G)`: a commutative separable
(étale) algebra of transparent objects with trivial twist, `Hom(𝟙, A) = ℂ`, and `[A : X] = d_X` for
every transparent simple `X`. When `C' ≅ Rep(G)`, a connected étale algebra there is `Fun(G/H)`, and
the multiplicities force `H = 1`, so `A` is the regular algebra. Separability is needed: `ℂ[x]/x²`
(`x` odd) in `Rep(ℤ/2)` satisfies every other condition.
See more: rowell-wang-math-tqc, §6.2.2, unnumbered, citing [15].
Catalogue: qt-def-modularization-of-a-ribbon-fusion-category. -/
structure IsModularizationAlgebra (A : C) [MonObj A] : Prop where
  mul_comm : (β_ A A).hom ≫ MonObj.mul = MonObj.mul
  /-- Separability: the multiplication has a section `s` that is an `A`-bimodule map. -/
  separable : ∃ s : A ⟶ A ⊗ A, s ≫ MonObj.mul = 𝟙 A ∧
    MonObj.mul ≫ s = A ◁ s ≫ (α_ A A A).inv ≫ MonObj.mul ▷ A ∧
    MonObj.mul ≫ s = s ▷ A ≫ (α_ A A A).hom ≫ A ◁ MonObj.mul
  transparent : BraidedCategory.IsTransparent A
  twist_eq : (BalancedCategory.twist A).hom = 𝟙 A
  finrank_unit : Module.finrank ℂ (𝟙_ C ⟶ A) = 1
  finrank_simple (X : C) : Simple X → BraidedCategory.IsTransparent X →
    (Module.finrank ℂ (X ⟶ A) : ℂ) = qdim ℂ X

variable (C) in
/-- The modularization `C_G`: the category of `A`-modules in `C` for the algebra `A = Fun(G)` of
the Müger centre (`IsModularizationAlgebra`). The relative tensor product `⊗_A` that makes it a
modular category is not built here.
See more: rowell-wang-math-tqc, §6.2.2, unnumbered, citing [15].
Catalogue: qt-def-modularization-of-a-ribbon-fusion-category. -/
abbrev Modularization (A : C) [MonObj A] : Type _ := Mod C A

end RibbonCategory

namespace RibbonCategory

variable (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsAbsolutelySimple ℂ (𝟙_ C)]

/-- A ribbon category over `ℂ` is modular when it is a fusion category and its S-matrix is
non-singular, stated as: only the zero vector is killed by the matrix acting from the right.  With
finitely many classes of simple objects this is invertibility of the matrix.

Convention: the ground field is `ℂ`, as in Rowell and Wang; `TensorCat.IsModularTensorCategory` is the notion over any field.

See more: rowell-wang-math-tqc p.12 -/
def IsModular : Prop :=
  IsFusionCategory ℂ C ∧ ∀ x : SimpleClass C → ℂ, (∀ j, ∑ᶠ i, x i * sMatrix C i j = 0) → x = 0

end RibbonCategory

end CategoryTheory

/-- The edge multiplicity `m` of a Dynkin diagram: the largest `A_ij A_ji` over nodes `i ≠ j`
of its Cartan matrix, and at least `1`. A diagram without edges, such as `A₁`, has `m = 1`.
`A` is meant to be the Cartan matrix of a simple `g`. On other integer matrices the value is
only the value of the formula: negative products count as `0`, and the empty index type gives
`1`. On Mathlib's Cartan matrices the formula gives `1` on `A n`, `D n`, `E₆`, `E₇`, `E₈`, `2` on
`B n` and `C n` for `2 ≤ n`, `2` on `F₄` and `3` on `G₂` (`dynkin_F4`, `dynkin_G2`). Every
product `A i j * A j i` with `i ≠ j` lies in `{0, 1, 2, 3}` (conditional lemma
`mul_mem_of_dynkinEdgeMultiplicity_le_three`).

That these products lie in `{0, 1, 2, 3}` for every Cartan matrix is not proved
here.

See more: rowell-wang-math-tqc, §6.1.3, unnumbered.
Catalogue: qt-not-dynkin-diagram-edge-multiplicity-m. -/
def Matrix.dynkinEdgeMultiplicity {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) : ℕ :=
  max 1 (Finset.univ.sup fun p : ι × ι =>
    if p.1 = p.2 then 0 else (A p.1 p.2 * A p.2 p.1).toNat)

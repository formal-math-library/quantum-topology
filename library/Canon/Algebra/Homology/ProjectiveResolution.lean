import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Augment
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Finiteness.Defs

universe w v u

open CategoryTheory Limits

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- A projective chain complex: a non-negatively graded chain complex `⋯ → P₂ → P₁ → P₀` in
which every `P_i` is a projective object. This is a condition on each degree separately.
It is *not* the condition of being a projective object of the category of chain complexes
(those are split exact).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 2.21(1).
See more: Goerss–Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537, §1.1.
Catalogue: ht-def-projective-chain-complex. -/
def IsDegreewiseProjective (K : ChainComplex C ℕ) : Prop :=
  ∀ n : ℕ, Projective (K.X n)

end ChainComplex

namespace ModuleCat

variable {R : Type u} [Ring R]

/-- A free resolution of an `R`-module `M`: an exact sequence `⋯ → F₂ → F₁ → F₀ → M → 0` in which
every `F_n` is a free `R`-module. This is a projective resolution (free modules are projective),
with freeness of each term recorded as the extra field.
Original citation: Hatcher, Algebraic Topology, §3.1.
See more: Sutherland, 18.785 Number theory I, Lecture 23; Cohen, Bundles, Manifolds, and Homotopy;
Löh, Group Cohomology & Bounded Cohomology.
Catalogue: ht-def-free-resolution. -/
structure FreeResolution (M : ModuleCat.{v} R) extends ProjectiveResolution M where
  /-- Every term `F_n` of the resolution is a free `R`-module. -/
  free (n : ℕ) : Module.Free R (complex.X n)

namespace FreeResolution

variable {M : ModuleCat.{v} R} (F : FreeResolution M)

/-- The dual complex of a free resolution `F` with coefficients in `G`: apply `Hom(-, G)` to the
augmented sequence `⋯ → F₁ → F₀ → M → 0`, giving `0 → M* → F₀* → F₁* → ⋯`. In degree `0` it has
`M* = Hom(M, G)`, and in degree `n + 1` it has `F_n* = Hom(F_n, G)`.
Original citation: Hatcher, Algebraic Topology, §3.1.
See more: Sutherland, 18.785 Number theory I, Lecture 23; Cohen, Bundles, Manifolds, and Homotopy;
Löh, Group Cohomology & Bounded Cohomology.
Catalogue: ht-not-notation-h-n-f-g-for-the-cohomology-of-a-free-resolution. -/
noncomputable def dualComplex (G : ModuleCat.{v} R) :
    HomologicalComplex AddCommGrpCat.{v} (ComplexShape.down ℕ).symm :=
  ((preadditiveYoneda.obj G).mapHomologicalComplex _).obj
    (F.complex.augment (F.π.f 0) F.complex_d_comp_π_f_zero).op

/-- Hatcher's `H^n(F; G)`: the group `Ker f*_{n+1} / Im f*_n` of the dual complex at `F_n*`. Here
`f₀ : F₀ → M` is the augmentation, so `f₀* : M* → F₀*` is the first map. Left exactness of
`Hom(-, G)` gives `H⁰(F; G) = 0`, and `H¹(F; G) = Ext(M, G)`. This is not the cohomology of the
dual of the deleted resolution, which is `Hom(M, G)` in degree `0`.
Original citation: Hatcher, Algebraic Topology, §3.1.
See more: Sutherland, 18.785 Number theory I, Lecture 23; Cohen, Bundles, Manifolds, and Homotopy;
Löh, Group Cohomology & Bounded Cohomology.
Catalogue: ht-not-notation-h-n-f-g-for-the-cohomology-of-a-free-resolution. -/
noncomputable def cohomology (G : ModuleCat.{v} R) (n : ℕ) : AddCommGrpCat.{v} :=
  (F.dualComplex G).homology (n + 1)

end FreeResolution

end ModuleCat

/-- The homological (global) dimension `hdim R` of a ring: the least upper bound of the projective
dimensions of the finitely generated `R`-modules. A module has projective dimension at most `n`
exactly when it has a projective resolution with `P_k = 0` for `k > n`. Values lie in
`WithBot ℕ∞`: the value `⊤` means unbounded, and the zero module has projective dimension `⊥`.
So the zero ring, all of whose modules are zero, has dimension `⊥`. Every nonzero ring has
dimension `≥ 0`, because `R` is a nonzero projective module.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 37.
See more: Stacks Project, Algebra, Definition 10.109.10 and Lemma 10.109.12; Schapira, An introduction
to D-modules.
Catalogue: ht-def-global-homological-dimension-of-a-ring. -/
noncomputable def ringHomologicalDim (R : Type u) [Ring R] : WithBot ℕ∞ :=
  ⨆ (M : ModuleCat.{u} R) (_ : Module.Finite R M), projectiveDimension M

namespace Algebra

/-- Cohen–Macaulay in the topologists' sense, over a coefficient ring `k`: the `k`-algebra `A`
contains a polynomial subring `k[x₁, …, x_n]` (the image of an injective `k`-algebra map,
`n ≥ 0`), and `A` is a finitely generated free module over it by left multiplication. The
definition ignores gradings. The condition depends on `k`. Taking `k = ℤ` does not give an
absolute notion, and not every ring satisfies it over `ℤ`. A ring of positive characteristic,
such as `ZMod 2`, has no injective `ℤ`-algebra map from `ℤ[x₁, …, x_n]`, so it never satisfies
the condition over `ℤ`, although it does over `ZMod 2` (with `n = 0`). Because the map must be
injective, the zero ring is never Cohen–Macaulay over a nonzero `k`.
Original citation: Hatcher, Algebraic Topology, Example 3.24.
See more: Blum-Smith, Two inquiries about finite groups and well-behaved quotients, arXiv:1803.08417,
Corollary 2.4.19.
Catalogue: ht-def-cohen-macaulay-ring. -/
def IsFiniteFreeOverPolynomial (k : Type u) (A : Type v) [CommRing k] [Ring A] [Algebra k A] :
    Prop :=
  ∃ (n : ℕ) (f : MvPolynomial (Fin n) k →ₐ[k] A), Function.Injective f ∧
    letI : Module (MvPolynomial (Fin n) k) A := Module.compHom A f.toRingHom
    Module.Free (MvPolynomial (Fin n) k) A ∧ Module.Finite (MvPolynomial (Fin n) k) A

end Algebra

import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs

universe u v

namespace SteenrodAlgebra

section General

variable {A : Type u} [Ring A]

/-- The *Margolis homology* `H(M; q) = ker(q) / im(q)` of an `A`-module `M` with respect to an
element `q ∈ A`, where `q` acts on `M` by left multiplication. It is the quotient of the kernel of
`x ↦ q • x` by the part of its image that lies in the kernel. When `q² = 0`, as for the Milnor
operators `Qᵢ`, this is the whole image, and `H(M; q)` is the homology of the complex
`⋯ → M → M → ⋯` with every differential `q`.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, Definition D.1.
Catalogue: qt-def-margolis-homology. -/
abbrev margolisHomology (q : A) (M : Type v) [AddCommGroup M] [Module A M] : Type v :=
  (DistribSMul.toAddMonoidHom M q).ker ⧸
    (DistribSMul.toAddMonoidHom M q).range.addSubgroupOf (DistribSMul.toAddMonoidHom M q).ker

/-- The degree-`n` Margolis homology `H_n(M; q)` of a graded `A`-module `M`, with grading
`𝓜 : ℤ → AddSubgroup M`, with respect to `q ∈ A` of degree `d`. It is the kernel of `q` in degree
`n`, modulo the `q`-images of elements of degree `n - d` that lie in it.
Definition D.1 (p. 124) writes the Margolis homology with only the subscript `∗`: it specifies
neither a grading of `M` nor a degree of `Q_i`. The grading `𝓜` and the degree `d` are
arguments supplied here.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, Definition D.1.
Catalogue: qt-def-margolis-homology. -/
abbrev gradedMargolisHomology (q : A) (d : ℤ) {M : Type v} [AddCommGroup M] [Module A M]
    (𝓜 : ℤ → AddSubgroup M) (n : ℤ) : Type v :=
  ↥((DistribSMul.toAddMonoidHom M q).ker ⊓ 𝓜 n) ⧸
    ((𝓜 (n - d)).map (DistribSMul.toAddMonoidHom M q)).addSubgroupOf
      ((DistribSMul.toAddMonoidHom M q).ker ⊓ 𝓜 n)

end General

/-- An *`A(1)`-structure* on an `𝔽₂`-algebra `A`: elements `Sq¹, Sq² ∈ A` satisfying the defining
relations of the subalgebra `A(1) = ⟨Sq¹, Sq²⟩` of the mod 2 Steenrod algebra. The relations are
`Sq¹Sq¹ = 0`, `Sq²Sq² = Sq¹Sq²Sq¹` (the Adem relation `Sq²Sq² = Sq³Sq¹` with `Sq³ = Sq¹Sq²`) and
`Sq¹Sq²Sq¹Sq² = Sq²Sq¹Sq²Sq¹`. Equivalently, it is an algebra map `A(1) → A`.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, Definition D.1.
Catalogue: qt-def-margolis-homology. -/
structure AOneGenerators (A : Type u) [Ring A] [Algebra (ZMod 2) A] where
  /-- The Steenrod square `Sq¹`. -/
  sq1 : A
  /-- The Steenrod square `Sq²`. -/
  sq2 : A
  /-- `Sq¹Sq¹ = 0`. -/
  sq1_mul_sq1 : sq1 * sq1 = 0
  /-- `Sq²Sq² = Sq¹Sq²Sq¹`. -/
  sq2_mul_sq2 : sq2 * sq2 = sq1 * sq2 * sq1
  /-- `Sq¹Sq²Sq¹Sq² = Sq²Sq¹Sq²Sq¹` (the top element of `A(1)`, of degree 6). -/
  sq1_sq2_sq1_sq2 : sq1 * sq2 * sq1 * sq2 = sq2 * sq1 * sq2 * sq1

namespace AOneGenerators

variable {A : Type u} [Ring A] [Algebra (ZMod 2) A] (g : AOneGenerators A)

/-- The Milnor operators `Q₀ = Sq¹` and `Q₁ = Sq¹Sq² + Sq²Sq¹ = [Sq², Sq¹]` of `A(1)`. They
generate the exterior subalgebra `E[Q₀, Q₁] ⊂ A(1)`.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, Definition D.1.
Catalogue: qt-def-margolis-homology. -/
def milnorQ : Fin 2 → A
  | 0 => g.sq1
  | 1 => g.sq1 * g.sq2 + g.sq2 * g.sq1

/-- The degree `|Qᵢ| = 2^{i+1} - 1` of the Milnor operator `Qᵢ`, so `|Q₀| = 1` and `|Q₁| = 3`.
Definition D.1 (p. 124) gives no degree of `Q_i`. The value is supplied here: it is the degree
of `Q₀ = Sq¹` and of `Q₁` as defined in the source, when `Sqⁱ` has degree `i`.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, Definition D.1.
Catalogue: qt-def-margolis-homology. -/
def milnorDegree (i : Fin 2) : ℤ :=
  2 ^ ((i : ℕ) + 1) - 1

/-- The `i`-th *Margolis homology* `H(M; Qᵢ) = ker(Qᵢ) / im(Qᵢ)` of an `A(1)`-module `M`, for
`i = 0, 1`.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, Definition D.1.
Catalogue: qt-def-margolis-homology. -/
abbrev margolisHomology (i : Fin 2) (M : Type v) [AddCommGroup M] [Module A M] : Type v :=
  SteenrodAlgebra.margolisHomology (g.milnorQ i) M

/-- The degree-`n` piece `H_n(M; Qᵢ)` of the Margolis homology of a graded `A(1)`-module `M` with
grading `𝓜`. It is the kernel of `Qᵢ` in degree `n`, modulo `Qᵢ` of degree `n - |Qᵢ|`.
The grading and the degree are supplied here: the page prints only the subscript `∗` (see
`SteenrodAlgebra.gradedMargolisHomology` and `milnorDegree`).
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, Definition D.1.
Catalogue: qt-def-margolis-homology. -/
abbrev gradedMargolisHomology (i : Fin 2) {M : Type v} [AddCommGroup M] [Module A M]
    (𝓜 : ℤ → AddSubgroup M) (n : ℤ) : Type v :=
  SteenrodAlgebra.gradedMargolisHomology (g.milnorQ i) (milnorDegree i) 𝓜 n

/-- The element `Sq²Sq²Sq²` of `A(1)`. It equals `Sq¹Sq²Sq¹Sq²`, the nonzero element of top
degree 6 of `A(1)`.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 126, prose.
Catalogue: qt-con-the-b-operator-on-a1-modules. -/
def topElement : A :=
  g.sq2 * g.sq2 * g.sq2

/-- The operator `b(x) = Sq²Sq²Sq²(x)` on an `A(1)`-module `M`: left multiplication by the top
element of `A(1)`. Through the Frobenius structure of `A(1)`, it detects free submodules: a
homogeneous `x` with `b(x) ≠ 0` generates a free summand `A(1) · x`.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 126, prose.
Catalogue: qt-con-the-b-operator-on-a1-modules. -/
def bOperator (M : Type v) [AddCommGroup M] [Module A M] : M →+ M :=
  DistribSMul.toAddMonoidHom M g.topElement

end AOneGenerators

end SteenrodAlgebra

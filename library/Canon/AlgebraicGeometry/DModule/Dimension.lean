import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Topology.KrullDimension
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.Order.RelSeries
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs

noncomputable section

open Filter Topology CategoryTheory IsLocalRing Polynomial

universe u v w

namespace AlgebraicGeometry.Scheme

/-- The dimension `dim(x)` of a point `x` (closed or not) of a scheme: the Krull dimension of the
closure of `{x}`, i.e. the supremum of lengths of chains of irreducible closed subsets of
`{x}‾`. For `X` separated of finite type over a field `k` it equals `tr.deg_k k(x)`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §4.0, unnumbered, prose (preceding
(4.0.1)–(4.0.2)).
Catalogue: rt-def-dimension-dim-point-finite-type-k-scheme. -/
def pointDim (X : Scheme.{u}) (x : X) : WithBot ℕ∞ :=
  topologicalKrullDim (closure ({x} : Set X))

/-- The ring `O_x^form` of formal power series on `X` at `x`: the completion of the local ring
`O_{X,x}` at its maximal ideal `m_x`. At a smooth point of a variety of dimension `n` over `k` it
is `k(x)[[t₁, …, tₙ]]`.
See more: Bernstein, *Algebraic theory of D-modules*, §10, unnumbered.
Catalogue: rt-not-rings-convergent-formal-power-series-point. -/
abbrev formalStalk (X : Scheme.{u}) (x : X) : Type u :=
  AdicCompletion (maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x)

end AlgebraicGeometry.Scheme

namespace Module

variable (A : Type u) (M : Type v) [CommRing A] [IsLocalRing A] [AddCommGroup M] [Module A M]

/-- The Hilbert–Samuel function `p ↦ length_A(M / mᵖ M)` of a module `M` over a local ring `A`
with maximal ideal `m` (`m⁰ M = M`, so its value at `0` is `0`).
See more: Miličić, *Lectures on algebraic theory of D-modules*, pp. 6–7, prose, unnumbered.
Catalogue: rt-def-hilbert-samuel-multiplicity. -/
def hilbertSamuelFunction (p : ℕ) : ℕ∞ :=
  Module.length A (M ⧸ (maximalIdeal A ^ p • ⊤ : Submodule A M))

open Classical in
/-- The Hilbert–Samuel polynomial: the polynomial `P ∈ ℚ[X]` with `length_A(M / mᵖ M) = P(p)`
(finite) for all large `p`; it is unique when it exists (two polynomials agreeing at infinitely
many points are equal), and exists for `M` finitely generated over `A` noetherian. It is `0`
when no such polynomial exists.
See more: Miličić, *Lectures on algebraic theory of D-modules*, pp. 6–7, prose, unnumbered.
Catalogue: rt-def-hilbert-samuel-multiplicity. -/
def hilbertSamuelPoly : ℚ[X] :=
  if h : ∃ P : ℚ[X], ∀ᶠ p in atTop, hilbertSamuelFunction A M p ≠ ⊤ ∧
      ((hilbertSamuelFunction A M p).toNat : ℚ) = P.eval (p : ℚ) then h.choose else 0

/-- The dimension `d(M)` of a module over a local ring: the degree of its Hilbert–Samuel
polynomial, so that `length_A(M / mᵖ M) ~ e(M) p^{d(M)} / d(M)!`. The zero module has
`d(M) = ⊥` (the degree of the zero polynomial).
See more: Miličić, *Lectures on algebraic theory of D-modules*, pp. 6–7, prose, unnumbered.
Catalogue: rt-def-hilbert-samuel-multiplicity. -/
def hilbertSamuelDim : WithBot ℕ :=
  (hilbertSamuelPoly A M).degree

/-- The multiplicity `e(M)` of a module over a local ring: `d! ·` the leading coefficient of its
Hilbert–Samuel polynomial, `d = d(M)`, so that the leading term is `e(M) pᵈ / d!`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, pp. 6–7, prose, unnumbered.
Catalogue: rt-def-hilbert-samuel-multiplicity. -/
def hilbertSamuelMultiplicity : ℚ :=
  ((hilbertSamuelPoly A M).natDegree.factorial : ℚ) * (hilbertSamuelPoly A M).leadingCoeff

end Module

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- The length `ℓ(V)` of an object `V`: the height of `⊤` in the lattice of subobjects of `V`,
the supremum of the lengths `n` of chains `0 = V₀ ⊊ V₁ ⊊ ⋯ ⊊ Vₙ = V` of subobjects (`⊤` when
unbounded). For `V` of finite length in an abelian category it is the length of any composition
series (Jordan–Hölder).
See more: Miličić, *Lectures on algebraic theory of D-modules*, §2, p. 82, unnumbered.
Catalogue: rt-def-module-finite-length. -/
def subobjectLength (V : C) : ℕ∞ :=
  Order.height (⊤ : Subobject V)

/-- An object `V` of an abelian category is of finite length if it has a finite filtration
`0 = V₀ ⊊ V₁ ⊊ ⋯ ⊊ Vₙ = V` by subobjects with each step a covering in the subobject lattice,
i.e. with each `Vₚ / Vₚ₋₁` simple (irreducible).
See more: Miličić, *Lectures on algebraic theory of D-modules*, §2, p. 82, unnumbered.
Catalogue: rt-def-module-finite-length. -/
def IsFiniteLengthBySubobjects [Abelian C] (V : C) : Prop :=
  ∃ s : RelSeries {(a, b) : Subobject V × Subobject V | a ⋖ b}, s.head = ⊥ ∧ s.last = ⊤

end CategoryTheory

section Analytic

variable (𝕜 : Type u) [NontriviallyNormedField 𝕜] {E : Type v} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- The ring `O_a^an` of convergent power series at a point `a` of a normed `𝕜`-space (for
`𝕜 = ℂ`, `E = ℂⁿ`: the local ring at `a` of a smooth complex variety, in local coordinates): the
germs at `a` of functions `E → 𝕜` analytic at `a`, a subring of all germs at `a`.
See more: Bernstein, *Algebraic theory of D-modules*, §10, unnumbered.
Catalogue: rt-not-rings-convergent-formal-power-series-point. -/
def analyticGerms (a : E) : Subring ((𝓝 a).Germ 𝕜) where
  carrier := {g | ∃ f : E → 𝕜, (f : (𝓝 a).Germ 𝕜) = g ∧ AnalyticAt 𝕜 f a}
  mul_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    exact ⟨f * g, rfl, hf.mul hg⟩
  one_mem' := ⟨fun _ => 1, rfl, analyticAt_const⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    exact ⟨f + g, rfl, hf.add hg⟩
  zero_mem' := ⟨fun _ => 0, rfl, analyticAt_const⟩
  neg_mem' := by
    rintro _ ⟨f, rfl, hf⟩
    exact ⟨-f, rfl, hf.neg⟩

end Analytic

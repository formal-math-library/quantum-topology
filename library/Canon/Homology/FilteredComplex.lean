import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.SupIndep

/-!
# Filtered complexes of modules

A complex of modules of a shape `c` is recorded here as one module, the sum of its terms, with an
endomorphism; a decreasing filtration of it by subcomplexes as the steps `piece i p` inside the
terms. The maps and submodules that `Canon.Homology.SpectralSequence` takes are read off these
directly. The shape `ComplexShape.up ℤ` is that of cochain complexes, and
`ComplexShape.up' (1, 0)` on `ℤ × ℤ` that of complexes of graded modules.

## Main definitions

* `FilteredComplex.OfModules R c`: a filtered complex of `R`-modules of shape `c`.
* `FilteredComplex.OfModules.HasFiniteLength`: its filtration has finite length.
-/

namespace FilteredComplex

universe u v w

/-- A **filtered complex of modules** of shape `c` over a ring `R`: a module `space`, the direct
sum of the submodules `component i`, the terms of the complex; an endomorphism `differential` with
square zero that maps the term `i` into the term that follows it in `c`, and to zero when none
does; and a decreasing family `piece i` of submodules of each term such that the steps of one
index form a subcomplex. Nothing is asked of the ends of the filtration; finite length is
`HasFiniteLength`.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.511.
See more: Stacks Project, Tag 012L; Miller, Lectures on Algebraic Topology
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.510.
See more: Stacks Project, Tag 012L; Miller, Lectures on Algebraic Topology
Convention: complexes of any shape, `ComplexShape.up ℤ` giving cochain complexes and `ComplexShape.down ℤ` chain complexes; any ring; decreasing filtrations `F^p`, an increasing `F_p` being `F^(-p)`; the complex is recorded inside the direct sum of its terms. -/
structure OfModules (R : Type u) [Ring R] {ι : Type w} (c : ComplexShape ι) where
  /-- The sum of all the terms. -/
  space : ModuleCat.{v} R
  /-- The differential. -/
  differential : space →ₗ[R] space
  /-- The term of degree `i`. -/
  component : ι → Submodule R space
  /-- The part of degree `i` of the step `p` of the filtration. -/
  piece : ι → ℤ → Submodule R space
  /-- The filtration decreases. -/
  antitone : ∀ i, Antitone (piece i)
  /-- The steps in degree `i` lie in the term of degree `i`. -/
  piece_le_component : ∀ i p, piece i p ≤ component i
  /-- The terms are independent. -/
  iSupIndep_component : iSupIndep component
  /-- The terms span the module. -/
  iSup_component : ⨆ i, component i = ⊤
  /-- The differential squares to zero. -/
  differential_comp_self : differential ∘ₗ differential = 0
  /-- The differential maps each term into the next one. -/
  component_le_comap : ∀ i k, c.Rel i k → component i ≤ (component k).comap differential
  /-- The differential kills a term with no next one. -/
  component_le_ker : ∀ i, (∀ k, ¬ c.Rel i k) → component i ≤ LinearMap.ker differential
  /-- The differential preserves the filtration. -/
  piece_le_comap : ∀ i k p, c.Rel i k → piece i p ≤ (piece k p).comap differential

/-- When two submodules are the unions of their steps, a map that preserves the steps maps one
into the other. -/
theorem iSup_le_comap_iSup {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {d : M →ₗ[R] M}
    {F G : ℤ → Submodule R M} (h : ∀ p, F p ≤ (G p).comap d) :
    ⨆ p, F p ≤ (⨆ p, G p).comap d :=
  iSup_le fun p => (h p).trans (Submodule.comap_mono (le_iSup G p))

/-- A filtered complex **has finite length**: there are integers `p₀` and `p₁` with every step up
to `p₀` the whole complex and every step from `p₁` on zero, in all degrees.

See more: rasmussen-slice-genus p.6
Convention: decreasing as the index grows, so the source's `C_m = C` is the step `p₀` and its `C_n = 0` the step `p₁`; the steps beyond the two ends are the whole complex and zero. -/
def OfModules.HasFiniteLength {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
    (C : OfModules.{u, v} R c) : Prop :=
  ∃ p₀ p₁ : ℤ, ∀ i, ∀ p : ℤ, (p ≤ p₀ → C.piece i p = C.component i) ∧ (p₁ ≤ p → C.piece i p = ⊥)

end FilteredComplex

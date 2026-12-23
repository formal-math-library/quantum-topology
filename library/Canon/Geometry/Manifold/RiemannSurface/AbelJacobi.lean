import Canon.Geometry.Manifold.RiemannSurface.Differential

open Filter Set
open scoped Topology unitInterval

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The abelian integral `∫_γ ω = c` of a differential `ω` (given by its local coefficients
`ω e`, e.g. `g(Y) dX` on the curve `f(X, Y) = 0`) along a path `γ` from `P` to `Q`: there is a
primitive `F` of `ω` along `γ` with `F(1) - F(0) = c`, i.e. near each `t ∈ [0, 1]`, `F = G ∘ z ∘ γ`
for a chart `z` at `γ(t)` and a function `G` holomorphic on an open `U ⊆ z(dom z)` around
`z(γ(t))` with `G' = f_z` on `U` off a discrete set.
Original citation: Milne, Abelian Varieties, §18.
See more: Kleiman, The Picard scheme, arXiv:math/0504020, §1.
Catalogue: nt-def-abelian-integral. -/
def HasAbelianIntegral (ω : atlas ℂ X → ℂ → ℂ) {P Q : X} (γ : Path P Q) (c : ℂ) : Prop :=
  ∃ F : I → ℂ, F 1 - F 0 = c ∧ ∀ t : I, ∃ e : atlas ℂ X, γ t ∈ e.1.source ∧
    ∃ U ⊆ e.1.target, IsOpen U ∧ e.1 (γ t) ∈ U ∧ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧
      (∀ᶠ z in codiscreteWithin U, deriv G z = ω e z) ∧ ∀ᶠ s in 𝓝 t, F s = G (e.1 (γ s))

variable (X) in
/-- The space `Γ(X, Ω¹)` of holomorphic differentials `ω` on `X`: families of coefficients
`f_e`, one for each chart `e` of the atlas, holomorphic on the chart target `e(U_e)` and `0` off
it, with `f_{e'}(z) = f_e(w(z)) w'(z)` on `e'(U_e ∩ U_{e'})` for the transition `w = e ∘ e'⁻¹`.
Original citation: Milne, Abelian Varieties, §2.
See more: Sutherland, 18.786 Number Theory II, Lecture 7, Definition 7.1; Teleman, Riemann Surfaces.
Original citation: Milne, Abelian Varieties, §18.
See more: Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405, Definition 1.3; Teleman,
Riemann Surfaces; Looijenga, Riemann Surfaces.
Original citation: Milne, Modular Functions and Modular Forms, p. 115.
See more: Taylor, Notes on Compact Riemann Surfaces.
Catalogue: nt-con-jacobian-variety-classical-analytic-construction. -/
def holomorphicOneForms : Submodule ℂ (atlas ℂ X → ℂ → ℂ) where
  carrier := {ω | ∀ e e' : atlas ℂ X, DifferentiableOn ℂ (ω e) e.1.target ∧
    EqOn (ω e) 0 e.1.targetᶜ ∧ ∀ z ∈ (e'.1.symm.trans e.1).source,
      ω e' z = ω e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z}
  zero_mem' e e' := ⟨differentiableOn_const 0, fun _ _ => rfl, fun z _ => by
    simp only [Pi.zero_apply, zero_mul]⟩
  add_mem' {a b} ha hb e e' := by
    refine ⟨(ha e e').1.add (hb e e').1, fun z hz => ?_, fun z hz => ?_⟩
    · simp only [Pi.add_apply, (ha e e').2.1 hz, (hb e e').2.1 hz, Pi.zero_apply, add_zero]
    · simp only [Pi.add_apply, (ha e e').2.2 z hz, (hb e e').2.2 z hz]
      ring
  smul_mem' c a ha e e' := by
    refine ⟨(ha e e').1.const_smul c, fun z hz => ?_, fun z hz => ?_⟩
    · simp only [Pi.smul_apply, (ha e e').2.1 hz, Pi.zero_apply, smul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, (ha e e').2.2 z hz]
      ring

/-- `v` is the period vector of the loop `δ` for the differentials `ω_i`, `i ∈ ι`: `v_i = ∮_δ ω_i`.
In the usual setting `ω_1, …, ω_g` is a basis of `Γ(C, Ω¹)` (take `ω i = (b i).1` for a basis `b` of
`holomorphicOneForms X`), `δ` represents a class `δ_j` of a canonical basis of `H₁(C, ℤ)`, and
`v = λ_j ∈ ℂ^g`.
Original citation: Milne, Abelian Varieties, §18.
See more: Kleiman, The Picard scheme, arXiv:math/0504020, §1.
Catalogue: nt-def-period-vector. -/
def HasPeriodVector {ι : Type*} (ω : ι → atlas ℂ X → ℂ → ℂ) {P : X} (δ : Path P P)
    (v : ι → ℂ) : Prop :=
  ∀ i, HasAbelianIntegral (ω i) δ (v i)

variable (X) in
/-- The period lattice, the image of `H₁(X, ℤ)` in `Γ(X, Ω¹)^∨` under `δ ↦ (ω ↦ ∮_δ ω)`: the
`ℤ`-span of the functionals `φ` with `φ(ω) = ∮_δ ω` for all `ω`, over all loops `δ` in `X`.
Original citation: Milne, Abelian Varieties, §2.
See more: Sutherland, 18.786 Number Theory II, Lecture 7, Definition 7.1; Teleman, Riemann Surfaces.
Original citation: Milne, Abelian Varieties, §18.
See more: Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405, Definition 1.3; Teleman,
Riemann Surfaces; Looijenga, Riemann Surfaces.
Original citation: Milne, Modular Functions and Modular Forms, p. 115.
See more: Looijenga, Riemann Surfaces (2007 course notes), Proposition-Definition 7.1;
Darmon–Diamond–Taylor, Fermat's Last Theorem.
Catalogue: nt-con-jacobian-variety-classical-analytic-construction. -/
def periodLattice : Submodule ℤ (Module.Dual ℂ (holomorphicOneForms X)) :=
  Submodule.span ℤ {φ | ∃ (P : X) (δ : Path P P), ∀ ω : holomorphicOneForms X,
    HasAbelianIntegral ω.1 δ (φ ω)}

variable (X) in
/-- The classical (analytic) Jacobian `J^an = Γ(X, Ω¹)^∨ / H₁(X, ℤ)` of `X`: the dual of the space
of holomorphic differentials modulo the period lattice, topologised by
`RiemannSurface.Jacobian.instTopologicalSpace`.
Original citation: Milne, Abelian Varieties, §2.
See more: Sutherland, 18.786 Number Theory II, Lecture 7, Definition 7.1; Teleman, Riemann Surfaces.
Original citation: Milne, Abelian Varieties, §18.
See more: Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405, Definition 1.3; Teleman,
Riemann Surfaces; Looijenga, Riemann Surfaces.
Original citation: Milne, Modular Functions and Modular Forms, p. 115.
See more: Looijenga, Riemann Surfaces (2007 course notes), Proposition-Definition 7.1;
Darmon–Diamond–Taylor, Fermat's Last Theorem.
Catalogue: nt-con-jacobian-variety-classical-analytic-construction. -/
abbrev Jacobian : Type _ :=
  Module.Dual ℂ (holomorphicOneForms X) ⧸ (periodLattice X).toAddSubgroup

variable (X) in
/-- The topology of `J^an = Γ(X, Ω¹)^∨ / H₁(X, ℤ)`: the quotient topology of the module topology
of `Γ(X, Ω¹)^∨` over `ℂ` (`moduleTopology`). The Riemann form, and
with it the structure of an abelian variety, is not built: it needs the intersection pairing on
`H₁(X, ℤ)`.
Original citation: Milne, Abelian Varieties, §2.
See more: Sutherland, 18.786 Number Theory II, Lecture 7, Definition 7.1; Teleman, Riemann Surfaces.
Original citation: Milne, Abelian Varieties, §18.
See more: Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405, Definition 1.3; Teleman,
Riemann Surfaces; Looijenga, Riemann Surfaces.
Original citation: Milne, Modular Functions and Modular Forms, p. 115.
See more: Looijenga, Riemann Surfaces (2007 course notes), Proposition-Definition 7.1;
Darmon–Diamond–Taylor, Fermat's Last Theorem.
Catalogue: nt-con-jacobian-variety-classical-analytic-construction. -/
noncomputable instance Jacobian.instTopologicalSpace : TopologicalSpace (Jacobian X) :=
  letI := moduleTopology ℂ (Module.Dual ℂ (holomorphicOneForms X))
  QuotientAddGroup.instTopologicalSpace _

/-- The Abel–Jacobi map `φ_P : X → J^an` with base point `P`: `φ_P(Q)` is the class of the
functional `ω ↦ ∫_P^Q ω`, integrating along a path `γ` from `P` to `Q` (chosen; two paths differ
by a loop, so the class does not depend on `γ`).
Original citation: Milne, Abelian Varieties, §18.
See more: Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405, Definition 1.3; Teleman,
Riemann Surfaces; Looijenga, Riemann Surfaces.
See more: eynard-orantin-topological-recursion, §3.1.3, unnumbered, eq. (3-10).
Catalogue: nt-con-abel-jacobi-map. -/
noncomputable def abelJacobi (P Q : X) : Jacobian X :=
  QuotientAddGroup.mk (Classical.epsilon fun φ : Module.Dual ℂ (holomorphicOneForms X) =>
    ∃ γ : Path P Q, ∀ ω : holomorphicOneForms X, HasAbelianIntegral ω.1 γ (φ ω))

end RiemannSurface

import Canon.AlgebraicGeometry.Perverse.Equidistribution
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Character

universe u v w

open MeasureTheory

noncomputable section

namespace ConjClasses

variable {α : Type*} [Monoid α]

/-- The `n`-th power `xⁿ` of a conjugacy class `x` (the class of `aⁿ` for `a ∈ x`).
See more: Deligne, *La conjecture de Weil. II*, §2.1, unnumbered, before (2.1.11), p. 192.
Catalogue: rt-con-graded-set-conjugacy-classes-g-measures-s-s. -/
def npow (n : ℕ) : ConjClasses α → ConjClasses α :=
  Quotient.map (· ^ n) fun _ _ h => IsConj.pow n h

end ConjClasses

namespace Representation

variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The character `x ↦ Tr ρ(g)` (`g ∈ x`) of a finite-dimensional representation `ρ`, as a
function on `G^ = ConjClasses G` (well defined: the trace is a class function).
See more: Deligne, *La conjecture de Weil. II*, (2.1.4.3)-(2.1.4.6), p. 189.
Catalogue: rt-def-fourier-transform-locally-compact-group. -/
def classCharacter [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) : ConjClasses G → ℂ :=
  Quotient.lift ρ.character fun a _ h => by
    obtain ⟨c, rfl⟩ := isConj_iff.mp h
    exact (ρ.char_conj a c).symm

end Representation

namespace MeasureTheory.Measure

variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The Fourier–Laplace transform `μ̂(ρ) = ∫ Tr ρ(g) dμ(g)` of a measure `μ` on `G` at a
finite-dimensional representation `ρ`; for `ρ` unitary and `μ` of finite mass it is the
Fourier transform `μ̂(T)`.
See more: Deligne, *La conjecture de Weil. II*, (2.1.4.3)-(2.1.4.6), p. 189.
Catalogue: rt-def-fourier-transform-locally-compact-group. -/
def fourierLaplace [MeasurableSpace G] [FiniteDimensional ℂ V] (μ : Measure G)
    (ρ : Representation ℂ G V) : ℂ :=
  ∫ g, LinearMap.trace ℂ V (ρ g) ∂μ

/-- The Fourier–Laplace transform of `μ` at the virtual representation `ρ₁ - ρ₂`:
`μ̂(ρ₁) - μ̂(ρ₂)`.
See more: Deligne, *La conjecture de Weil. II*, (2.1.4.3)-(2.1.4.6), p. 189.
Catalogue: rt-def-fourier-transform-locally-compact-group. -/
def fourierLaplaceVirtual [MeasurableSpace G] [FiniteDimensional ℂ V] {W : Type w}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (μ : Measure G) (ρ₁ : Representation ℂ G V) (ρ₂ : Representation ℂ G W) : ℂ :=
  μ.fourierLaplace ρ₁ - μ.fourierLaplace ρ₂

/-- The Fourier–Laplace transform `ν̂(ρ) = ∫ Tr ρ(x) dν(x)` of a measure `ν` on the set
`G^ = ConjClasses G` of conjugacy classes at a finite-dimensional representation `ρ`, through
the character of `ρ` as a class function; for `ρ` unitary and `ν` of finite mass it is the
Fourier transform `ν̂(T)`.
See more: Deligne, *La conjecture de Weil. II*, (2.1.4.3)-(2.1.4.6), p. 189.
Catalogue: rt-def-fourier-transform-locally-compact-group. -/
def fourierLaplaceClass [MeasurableSpace (ConjClasses G)] [FiniteDimensional ℂ V]
    (ν : Measure (ConjClasses G)) (ρ : Representation ℂ G V) : ℂ :=
  ∫ x, ρ.classCharacter x ∂ν

/-- The Fourier–Laplace transform of a measure `ν` on `ConjClasses G` at the virtual
representation `ρ₁ - ρ₂`: `ν̂(ρ₁) - ν̂(ρ₂)`.
See more: Deligne, *La conjecture de Weil. II*, (2.1.4.3)-(2.1.4.6), p. 189.
Catalogue: rt-def-fourier-transform-locally-compact-group. -/
def fourierLaplaceClassVirtual [MeasurableSpace (ConjClasses G)] [FiniteDimensional ℂ V]
    {W : Type w} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ν : Measure (ConjClasses G)) (ρ₁ : Representation ℂ G V) (ρ₂ : Representation ℂ G W) : ℂ :=
  ν.fourierLaplaceClass ρ₁ - ν.fourierLaplaceClass ρ₂

end MeasureTheory.Measure

namespace EquidistributionDatum

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- `deg(x) ∈ ℤ` of a conjugacy class `x` (the degree is a class function); the fibre over `n`
is `G_n^`, so this is the grading of `G^ = ⊔ G_n^`.
See more: Deligne, *La conjecture de Weil. II*, (2.1.1), p. 187.
Catalogue: rt-con-abstract-data-axioms-hadamard-de-la-vall-e-poussin-method. -/
def degClass (D : EquidistributionDatum.{u, v} G) (x : ConjClasses G) : ℤ :=
  Multiplicative.toAdd (ConjClasses.mkEquiv.symm (ConjClasses.map D.deg x))

/-- `N_v = ω_{-1}(x_v) = q^{deg x_v}`.
See more: Deligne, *La conjecture de Weil. II*, (2.1.1), p. 187.
Catalogue: rt-con-abstract-data-axioms-hadamard-de-la-vall-e-poussin-method. -/
def absNorm (D : EquidistributionDatum.{u, v} G) (v : D.S) : ℝ :=
  D.q ^ D.degClass (D.x v)

/-- Hypothesis (A) of (2.1.1) for `Γ ≅ ℤ`, i.e. (A″): the centre of `G` maps onto a subgroup of
finite index of `Γ`.
See more: Deligne, *La conjecture de Weil. II*, (2.1.1), p. 187.
Catalogue: rt-con-abstract-data-axioms-hadamard-de-la-vall-e-poussin-method. -/
def HypothesisA (D : EquidistributionDatum.{u, v} G) : Prop :=
  ((Subgroup.center G).map D.deg).FiniteIndex

/-- Hypothesis (B) of (2.1.1): (B′) `N_v > 1` for every `v`, and (B″) `Σ_v N_v^{-σ}` converges
(absolutely) for every real `σ > 1`, i.e. `∏_v (1 - N_v^{-s})⁻¹` converges absolutely for
`Re s > 1`.
See more: Deligne, *La conjecture de Weil. II*, (2.1.1), p. 187.
Catalogue: rt-con-abstract-data-axioms-hadamard-de-la-vall-e-poussin-method. -/
def HypothesisB (D : EquidistributionDatum.{u, v} G) : Prop :=
  (∀ v, 1 < D.absNorm v) ∧ ∀ σ : ℝ, 1 < σ → Summable fun v => D.absNorm v ^ (-σ)

/-- `μ_S = Σ_{v ∈ S, n > 0} deg(v) N_v^{-n} δ[x_vⁿ]` on `G^ = ConjClasses G` (so `μ_S^ = μ_S`);
a weight with `deg(v) ≤ 0`, excluded by (B′), is taken as `0`.
See more: Deligne, *La conjecture de Weil. II*, §2.1, unnumbered, before (2.1.11), p. 192.
Catalogue: rt-con-graded-set-conjugacy-classes-g-measures-s-s. -/
def frobeniusMeasure [MeasurableSpace (ConjClasses G)] (D : EquidistributionDatum.{u, v} G) :
    Measure (ConjClasses G) :=
  Measure.sum fun p : D.S × ℕ+ =>
    ENNReal.ofReal (D.degClass (D.x p.1) * D.absNorm p.1 ^ (-(p.2 : ℤ))) •
      Measure.dirac ((D.x p.1).npow p.2)

variable [MeasurableSpace G] [BorelSpace G]

/-- `dg`: the Haar measure on `G` giving `G° = ker deg` volume `1` (`G°` is compact and open,
so it is a compact set with nonempty interior).
See more: Deligne, *La conjecture de Weil. II*, §2.1, unnumbered, before (2.1.11), p. 192.
Catalogue: rt-con-graded-set-conjugacy-classes-g-measures-s-s. -/
def haar (D : EquidistributionDatum.{u, v} G) : Measure G :=
  Measure.haarMeasure ⟨⟨D.deg.ker, D.isCompact_ker⟩, by
    rw [D.isOpen_ker.interior_eq]; exact ⟨1, D.deg.ker.one_mem⟩⟩

/-- `μ`: the Haar measure `dg` restricted to the set of `g` with `1 < ω₁(g)⁻¹`, i.e. with
`ω_{-1}(g) > 1` (where `ω_{-1}(g) = ω₁(g)⁻¹`).
See more: Deligne, *La conjecture de Weil. II*, §2.1, unnumbered, before (2.1.11), p. 192.
Catalogue: rt-con-graded-set-conjugacy-classes-g-measures-s-s. -/
def haarPos (D : EquidistributionDatum.{u, v} G) : Measure G :=
  D.haar.restrict {g | 1 < (D.omega₁ g)⁻¹}

end EquidistributionDatum

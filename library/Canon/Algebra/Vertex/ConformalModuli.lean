import Canon.Algebra.Vertex.Virasoro.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Filter MeasureTheory Topology

noncomputable section

namespace VirasoroAlgebra

variable {H : Type*} [AddCommGroup H] [Module ℂ H]
  [LieRingModule (VirasoroAlgebra × VirasoroAlgebra) H]
  [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H]

/-- A marginal operator: a primary field `ψ(z, z̄)` (coefficients `ψ a b` of `z^a z̄^b`) on a
`Vir × Vir`-module of conformal weights `(h, h̄) = (1, 1)`, so that `ψ` transforms as a density and
`S ↦ S + δgⁱ ∫ d²z ψᵢ` is a first-order deformation preserving the conformal symmetry and `c`.
See more: Dijkgraaf thesis, §2.3, eq. (2.51), pp. 29-30.
Catalogue: qt-def-marginal-operator-weight-1-1-primary-field. -/
def IsMarginalOperator (ψ : ℝ → ℝ → Module.End ℂ H) : Prop :=
  IsPrimaryField ψ 1 1

end VirasoroAlgebra

namespace CFT

variable {Φ H ι M : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A configuration of insertions `φᵢ(zᵢ, z̄ᵢ)` at which a radial quantization defines the
correlator: points of the punctured plane at pairwise distinct radial times.
See more: Dijkgraaf thesis, §2.3, p. 29.
Catalogue: qt-def-moduli-space-of-conformal-field-theories. -/
def IsConfiguration (l : List (Φ × ℂ)) : Prop :=
  (∀ p ∈ l, p.2 ≠ 0) ∧ l.Pairwise fun p q => radialTime p.2 ≠ radialTime q.2

/-- The correlation functions `⟨∏ φᵢ(zᵢ, z̄ᵢ)⟩` of a theory, as a function of the configuration.
See more: Dijkgraaf thesis, §2.3, p. 29.
Catalogue: qt-def-moduli-space-of-conformal-field-theories. -/
def RadialQuantization.correlators (Q : RadialQuantization Φ H) :
    {l : List (Φ × ℂ) // IsConfiguration l} → ℂ :=
  fun l => Q.corr l.1

end CFT

namespace ComplementaryLemmas

open CFT
open scoped MatrixGroups

variable {Φ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The images of the insertion points under the conformal map `z ↦ (az + b) / (cz + d)` of the
sphere with the matrix `g = (a b; c d)`. -/
def moveInsertions (g : SL(2, ℂ)) (l : List (Φ × ℂ)) : List (Φ × ℂ) :=
  l.map fun p => (p.1, (g 0 0 * p.2 + g 0 1) / (g 1 0 * p.2 + g 1 1))

/-- The correlator at the images of the insertion points under a conformal map of the sphere, times
the factors by which fields `φ` of conformal weights `w φ = (h, h̄)` transform. -/
def transformedCorr (Q : RadialQuantization Φ H) (w : Φ → ℝ × ℝ) (g : SL(2, ℂ))
    (l : List (Φ × ℂ)) : ℂ :=
  (l.map fun p => conformalFactor g (w p.1).1 (w p.1).2 p.2).prod * Q.corr (moveInsertions g l)

/-- The numbers `w φ = (h, h̄)` are possible conformal weights: the spin `h - h̄` of each field is
an integer or half of one. -/
def AreWeights (w : Φ → ℝ × ℝ) : Prop :=
  ∀ φ, ∃ k : ℤ, 2 * ((w φ).1 - (w φ).2) = k

/-- The theory is a **conformal** field theory on the sphere: its fields have conformal weights,
with which the correlators are covariant under the conformal maps of the sphere, the fractional
linear ones.  So the labels stand for quasi-primary fields.  The correlators of the stress tensor,
which the conformal Ward identities express by these, are no part of the data. -/
def IsConformal (Q : RadialQuantization Φ H) : Prop :=
  ∃ w, AreWeights w ∧ ∀ g l, IsConfiguration l → IsConfiguration (moveInsertions g l) →
    transformedCorr Q w g l = Q.corr l

/-- The number `c` is the **finite part** of `F δ` for `δ → 0⁺`: up to terms that tend to zero,
`F δ` is the sum of `c`, a multiple of `log δ` and multiples of finitely many negative powers
of `δ`. -/
def HasFinitePart (F : ℝ → ℂ) (c : ℂ) : Prop :=
  ∃ (a : ℂ) (s : Finset ℝ) (b : ℝ → ℂ), (∀ x ∈ s, 0 < x) ∧ Tendsto
    (fun δ => F δ - a * (Real.log δ : ℝ) - ∑ x ∈ s, b x * (δ ^ (-x) : ℝ)) (𝓝[>] 0) (𝓝 c)

end ComplementaryLemmas

namespace CFT

open ComplementaryLemmas

variable {Φ H ι M : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The two-point functions `⟨ψᵢ(z, z̄) ψⱼ(w, w̄)⟩` of a family `ψ : ι → Φ` of fields of a theory.
See more: Dijkgraaf thesis, §2.3, eq. (2.56), p. 31.
Catalogue: qt-def-zamolodchikov-metric. -/
def RadialQuantization.twoPoint (Q : RadialQuantization Φ H) (ψ : ι → Φ) (i j : ι) (z w : ℂ) :
    ℂ :=
  Q.corr [(ψ i, z), (ψ j, w)]

/-- `G` is the Zamolodchikov metric of the two-point functions `F i j z w = ⟨ψᵢ(z, z̄)ψⱼ(w, w̄)⟩`:
`F i j z w = Gᵢⱼ / |z - w|⁴` at every pair of nonzero points at distinct radial times.
See more: Dijkgraaf thesis, §2.3, eq. (2.56), p. 31.
Catalogue: qt-def-zamolodchikov-metric. -/
def HasZamolodchikovMetric (F : ι → ι → ℂ → ℂ → ℂ) (G : Matrix ι ι ℂ) : Prop :=
  ∀ i j z w, z ≠ 0 → w ≠ 0 → ‖z‖ ≠ ‖w‖ → F i j z w = G i j / ((‖z - w‖ ^ 4 : ℝ) : ℂ)

open Classical in
/-- The Zamolodchikov metric `Gᵢⱼ` of marginal operators: the coefficient in
`⟨ψᵢ(z, z̄)ψⱼ(w, w̄)⟩ = Gᵢⱼ / |z - w|⁴` (junk value `0` if the two-point functions have no such
form).
See more: Dijkgraaf thesis, §2.3, eq. (2.56), p. 31.
Catalogue: qt-def-zamolodchikov-metric. -/
def zamolodchikovMetric (F : ι → ι → ℂ → ℂ → ℂ) : Matrix ι ι ℂ :=
  if h : ∃ G, HasZamolodchikovMetric F G then h.choose else 0

/-- The truncated plane `{z : |z| < 1/δ, |z - zₖ| > δ for every insertion zₖ}` over which the
integral of the variation formula (2.52) is taken before the limit `δ → 0⁺`.
See more: Dijkgraaf thesis, §2.3, eq. (2.52), p. 30.
Catalogue: qt-def-exactly-integrable-marginal-operator. -/
def truncatedPlane (l : List (Φ × ℂ)) (δ : ℝ) : Set ℂ :=
  Metric.ball 0 δ⁻¹ ∩ {z | ∀ p ∈ l, δ < ‖z - p.2‖}

/-- The variation formula (2.52) along `t ↦ Q t` at the coupling `g`:
`∂_g ⟨O⟩_g = (1/π) ∫ d²z ⟨ψ(z, z̄) O⟩_g` (`d²z = dx dy`) at every configuration `O`.  The integral
is regularised: it is the finite part of the integral over `truncatedPlane O δ` for `δ → 0⁺`, and
thus the limit where there is one.  The divergent terms that are dropped belong to the normalisation
of the fields in `O` and to their mixing with fields of lower dimension.
See more: Dijkgraaf thesis, §2.3, eq. (2.52), p. 30.
Catalogue: qt-def-exactly-integrable-marginal-operator. -/
def HasMarginalVariation (Q : ℝ → RadialQuantization Φ H) (ψ : Φ) (g : ℝ) : Prop :=
  ∀ l, IsConfiguration l → ∃ D, HasDerivAt (fun t => (Q t).corr l) D g ∧
    (∀ δ > 0, IntegrableOn (fun z => (Q g).corr ((ψ, z) :: l)) (truncatedPlane l δ)) ∧
    HasFinitePart (fun δ => ∫ z in truncatedPlane l δ, (Q g).corr ((ψ, z) :: l)) (Real.pi * D)

/-- `g ↦ Q g` is a finite deformation of `Q 0` by the field `ψ`: for every coupling `g` near `0`,
`ψ` keeps weight `(1, 1)` in `Q g` (`⟨ψψ⟩_g = G(g)/|z - w|⁴` with `G(g) ≠ 0`), the variation
formula (2.52) holds at `g` (`HasMarginalVariation`), and the theory `Q g` is conformal.
See more: Dijkgraaf thesis, §2.3, eq. (2.52), p. 30.
Catalogue: qt-def-exactly-integrable-marginal-operator. -/
def IsMarginalDeformation (Q : ℝ → RadialQuantization Φ H) (ψ : Φ) : Prop :=
  ∀ᶠ g in 𝓝 0, (∃ G, G ≠ 0 ∧ HasZamolodchikovMetric ((Q g).twoPoint fun _ : Unit => ψ) G) ∧
    HasMarginalVariation Q ψ g ∧ IsConformal (Q g)

/-- An exactly (integrable) marginal operator of `Q₀`: a field `ψ` whose first-order variation
formula (2.52) integrates, to all orders, to a finite deformation `g ↦ Q g` of `Q 0 = Q₀`.
See more: Dijkgraaf thesis, §2.3, eq. (2.52), p. 30.
Catalogue: qt-def-exactly-integrable-marginal-operator. -/
def IsExactlyMarginal (Q₀ : RadialQuantization Φ H) (ψ : Φ) : Prop :=
  ∃ Q : ℝ → RadialQuantization Φ H, Q 0 = Q₀ ∧ IsMarginalDeformation Q ψ

/-- An infinitesimal deformation of `Q₀`: a variation `v` of the correlators `⟨O⟩` (at every
configuration `O`) that is the first-order variation `v O = ∂_t ⟨O⟩_{Q t} |_{t = 0}` along some
curve `t ↦ Q t` of theories through `Q 0 = Q₀` that is conformal to first order: with suitable
conformal weights `w t` of the fields a conformal map of the sphere changes the correlators of `Q t`
by `o(t)` only.  To higher orders the theories `Q t` need not be conformal.
See more: Dijkgraaf thesis, §2.3, p. 29.
Catalogue: qt-def-moduli-space-of-conformal-field-theories. -/
def IsInfinitesimalDeformation (Q₀ : RadialQuantization Φ H)
    (v : {l : List (Φ × ℂ) // IsConfiguration l} → ℂ) : Prop :=
  ∃ Q : ℝ → RadialQuantization Φ H, Q 0 = Q₀ ∧
    (∀ l, HasDerivAt (fun t => (Q t).correlators l) (v l) 0) ∧
    ∃ w : ℝ → Φ → ℝ × ℝ, (∀ t, AreWeights (w t)) ∧
      ∀ g l, IsConfiguration l → IsConfiguration (moveInsertions g l) →
        (fun t => transformedCorr (Q t) (w t) g l - (Q t).corr l) =o[𝓝 0] fun t => t

/-- A moduli space of CFTs with fields labelled by `Φ` on the state space `H`: a space `M` of
conformal theories, pairwise inequivalent (no two points have correlators differing by a relabelling
`σ` of the fields) and topologised by their correlators (pointwise convergence of the correlators).
The source means the space of all theories of some kind.  Here `M` need not contain them all, so
that a subspace of a moduli space is a moduli space again, and so is a single conformal theory.
See more: Dijkgraaf thesis, §2.3, p. 29.
Catalogue: qt-def-moduli-space-of-conformal-field-theories. -/
structure ModuliSpace (M Φ H : Type*) [TopologicalSpace M] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] where
  /-- The theory at each point. -/
  theory : M → RadialQuantization Φ H
  isConformal : ∀ x, IsConformal (theory x)
  isInducing : IsInducing fun x => (theory x).correlators
  eq_of_relabel : ∀ (x y : M) (σ : Φ ≃ Φ),
    (∀ l, IsConfiguration l → (theory y).corr (l.map (Prod.map σ id)) = (theory x).corr l) → x = y

namespace ModuliSpace

variable [TopologicalSpace M]

/-- The number of independent exactly marginal operators of the theory at `x`, in `ℕ∞`: the
largest `n` such that some exactly marginal `ψ : Fin n → Φ` have a nondegenerate Zamolodchikov
metric (`det Gᵢⱼ ≠ 0`), so that null fields and repeated fields are not counted.
See more: Dijkgraaf thesis, §2.3, unnumbered, p. 31.
Catalogue: qt-def-multi-critical-point-of-cft-moduli-space. -/
def marginalCount (S : ModuliSpace M Φ H) (x : M) : ℕ∞ :=
  ⨆ (n : ℕ) (ψ : Fin n → Φ) (_ : (∀ i, IsExactlyMarginal (S.theory x) (ψ i)) ∧
    (zamolodchikovMetric ((S.theory x).twoPoint ψ)).det ≠ 0), (n : ℕ∞)

/-- A multi-critical point: the number of exactly marginal operators jumps there, i.e. exceeds its
value at points arbitrarily close to `x`.
See more: Dijkgraaf thesis, §2.3, unnumbered, p. 31.
Catalogue: qt-def-multi-critical-point-of-cft-moduli-space. -/
def IsMultiCritical (S : ModuliSpace M Φ H) (x : M) : Prop :=
  ∃ᶠ y in 𝓝 x, S.marginalCount y < S.marginalCount x

/-- An orbifold chart `ℝⁿ/Γ` of the moduli space at `x`: couplings `g ∈ U` (a `Γ`-stable open
neighbourhood of `0`) of marginal operators `ψᵢ`, with `point : U → M` continuous and open,
`point 0 = x`, and fibres exactly the orbits of the finite group `Γ` acting linearly on the
couplings, so that `U/Γ ≃ point '' U`. The theories are carried before the quotient: `lift g` is
the theory at `point g` up to a relabelling of the fields, `Γ` acts on the fields by relabellings
that are symmetries of the theory at `x` and carry `lift g` to `lift (γ • g)`, and the theory at
`g + t eᵢ` is the deformation of `lift g` by `ψᵢ`.
See more: Dijkgraaf thesis, §2.3, unnumbered, p. 31.
Catalogue: qt-con-orbifold-structure-of-cft-moduli-space-at-a-multi-critical-p. -/
structure OrbifoldChart (S : ModuliSpace M Φ H) (x : M) (n : ℕ) (Γ : Type*) [Group Γ] [Finite Γ]
    [DistribMulAction Γ (Fin n → ℝ)] [SMulCommClass Γ ℝ (Fin n → ℝ)] where
  /-- The marginal operators whose couplings are the coordinates. -/
  ψ : Fin n → Φ
  /-- The domain of the couplings. -/
  U : Set (Fin n → ℝ)
  isOpen_U : IsOpen U
  zero_mem : 0 ∈ U
  smul_mem : ∀ (γ : Γ), ∀ g ∈ U, γ • g ∈ U
  /-- The point of the moduli space at coupling `g`. -/
  point : (Fin n → ℝ) → M
  point_zero : point 0 = x
  continuousOn : ContinuousOn point U
  isOpenMap : ∀ V ⊆ U, IsOpen V → IsOpen (point '' V)
  point_eq_iff : ∀ g ∈ U, ∀ g' ∈ U, point g = point g' ↔ ∃ γ : Γ, γ • g = g'
  /-- The theory at coupling `g`, before the quotient by `Γ`. -/
  lift : (Fin n → ℝ) → RadialQuantization Φ H
  lift_relabel : ∀ g ∈ U, ∃ σ : Equiv.Perm Φ, ∀ l, IsConfiguration l →
    (S.theory (point g)).corr (l.map (Prod.map σ id)) = (lift g).corr l
  /-- The action of `Γ` on the fields, by relabellings. -/
  relabel : Γ →* Equiv.Perm Φ
  relabel_symm : ∀ (γ : Γ) l, IsConfiguration l →
    (S.theory x).corr (l.map (Prod.map (relabel γ) id)) = (S.theory x).corr l
  lift_smul : ∀ (γ : Γ), ∀ g ∈ U, ∀ l, IsConfiguration l →
    (lift (γ • g)).corr (l.map (Prod.map (relabel γ) id)) = (lift g).corr l
  deformation : ∀ g ∈ U, ∀ i, IsMarginalDeformation (fun t => lift (g + Pi.single i t)) (ψ i)

end ModuliSpace

end CFT

import Canon.Algebra.Vertex.FreeBoson.RationalTorus
import Canon.Geometry.Manifold.RiemannSurface.PeriodMatrix
import Canon.Topology.MappingClassGroup.Torelli
import Mathlib.RingTheory.LaurentSeries

/-!
# Free bosons on surfaces of higher genus

Path-integral data and correlation functions on a surface, string amplitudes as sums over genera,
partition functions of compactified bosons and of spin models, and loop momenta.
-/

open Complex MeasureTheory
open scoped Real ContDiff Manifold

noncomputable section

variable {g : ℕ}

namespace ConformalFieldTheory

/-- Euclidean path-integral data of a two-dimensional field theory on a surface `X`: a space of
field configurations, the unnormalised measure `e^{-S[φ]} Dφ` on it, and the vertex operators
`V_q(z)` (`q : ι`; for the gaussian and orbifold models `ι = ℝ × ℝ`, `V_{q,q̄}`) as observables.
The surface `X` may live in any universe.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.39), p. 126.
Catalogue: qt-not-n-point-function-of-vertex-operators. -/
structure PathIntegral.{v} (ι : Type) (X : Type v) where
  /-- The field configurations `φ`. -/
  Config : Type
  /-- The measurable structure on configurations. -/
  [measurableSpace : MeasurableSpace Config]
  /-- The unnormalised path-integral measure `e^{-S[φ]} Dφ`. -/
  measure : Measure Config
  /-- The vertex operator `V_q(z)` evaluated on the configuration `φ`. -/
  vertex : ι → X → Config → ℂ

attribute [instance] PathIntegral.measurableSpace

/-- The `n`-point function `⟨∏_{i=1}^n V_{q_i}(z_i)⟩_Σ = ∫ ∏_i V_{q_i}(z_i)[φ] e^{-S[φ]} Dφ` of
vertex operators inserted at `z_i` on the surface; unnormalised, so `n = 0` gives the partition
function.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.39), p. 126.
Catalogue: qt-not-n-point-function-of-vertex-operators. -/
def nPointFunction {ι : Type} {X : Type*} (P : PathIntegral ι X) {n : ℕ} (q : Fin n → ι)
    (z : Fin n → X) : ℂ :=
  ∫ φ, ∏ i, P.vertex (q i) (z i) φ ∂P.measure

set_option linter.checkUnivs false in
/-- The data of an `n`-particle string amplitude: for each genus `g`, the moduli space `M_{g,n}`
of `n`-punctured genus-`g` surfaces with the ghost measure `μ_g`, and at each point `m` the surface
`Σ_m`, its punctures `z_i`, and the matter theory on `Σ_m` with the vertex operators `V_i`.
`M_{g,n}` lives in any universe `u` (the library's moduli spaces are quotients of structures
carrying a type, in `Type 1`) and `Σ_m` in any universe `v`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Ch.7 introduction, p.114, prose.
Catalogue: qt-con-string-scattering-amplitude-polyakov-path-integral-form. -/
structure PolyakovData.{u, v} (ι : Type) (n : ℕ) where
  /-- The moduli space `M_{g,n}`. -/
  moduli : ℕ → Type u
  /-- The measurable structure on `M_{g,n}`. -/
  [measurableSpace : ∀ g, MeasurableSpace (moduli g)]
  /-- The ghost measure `μ` on `M_{g,n}`. -/
  ghostMeasure : ∀ g, Measure (moduli g)
  /-- The surface `Σ_m` represented by `m ∈ M_{g,n}`. -/
  surface : ∀ g, moduli g → Type v
  /-- The punctures `z_1, …, z_n` of `Σ_m`. -/
  puncture : ∀ g (m : moduli g), Fin n → surface g m
  /-- The matter theory (with ghosts, total `c = 0`) on `Σ_m`. -/
  theory : ∀ g (m : moduli g), PathIntegral ι (surface g m)
  /-- The vertex operators `V_1, …, V_n` of the scattered particles. -/
  particle : Fin n → ι

attribute [instance] PolyakovData.measurableSpace

/-- The genus-`g` term `A_{g,n} = ∫_{M_{g,n}} μ_g ⟨∏_i V_i(z_i, z̄_i)⟩_{Σ_m}` of the string
amplitude: the `n`-point function of the matter theory on `Σ_m` at its punctures, integrated over
the moduli space against the ghost measure.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Ch.7 introduction, p.114, prose.
Catalogue: qt-con-string-scattering-amplitude-polyakov-path-integral-form. -/
def PolyakovData.genusAmplitude {ι : Type} {n : ℕ} (D : PolyakovData ι n) (g : ℕ) : ℂ :=
  ∫ m, nPointFunction (D.theory g m) D.particle (D.puncture g m) ∂D.ghostMeasure g

/-- The string scattering amplitude `A_n = Σ_g λ^{2g-2+n} A_{g,n}` as the perturbative genus
expansion, a formal Laurent series in the coupling `λ`: the genus-`g` term `A_{g,n}`
(`PolyakovData.genusAmplitude`) is the coefficient of `λ^{2g-2+n} = λ^{-χ(Σ_{g,n})}`, and the
coefficients of `λ^{2g-1+n}` vanish. The series is formal (the genus sum need not converge).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Ch.7 introduction, p.114, prose.
Catalogue: qt-con-string-scattering-amplitude-polyakov-path-integral-form. -/
def PolyakovData.amplitude {ι : Type} {n : ℕ} (D : PolyakovData ι n) : LaurentSeries ℂ :=
  HahnSeries.single ((n : ℤ) - 2) (1 : ℂ) *
    HahnSeries.ofPowerSeries ℤ ℂ
      (PowerSeries.mk fun k => if Even k then D.genusAmplitude (k / 2) else 0)

end ConformalFieldTheory

namespace FreeBoson

/-- The partition function of the bosonic spin model, the sum over all `2^{2g}` spin structures
`α, β ∈ (½ℤ/ℤ)^g`: `Z^{spin} = Σ_{α,β} |det ∂̄_0|⁻¹ |ϑ[α;β](0|τ)|²`, `s = (2α, 2β)`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §7.1.1, eq. (7.9).
Catalogue: qt-def-partition-function-of-the-bosonic-spin-model-sum-over-spin-s. -/
def spinModelPartitionFunction (detDbar0 : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) : ℝ :=
  ∑ s : (Fin g → ZMod 2) × (Fin g → ZMod 2), ‖detDbar0‖⁻¹ *
    Complex.normSq (riemannThetaChar τ (fun i => ((s.2 i).val : ℤ)) (fun i => ((s.1 i).val : ℤ)) 0)

/-- The classical (instanton) part `Z_cl(R) = Σ_{p,p̄ ∈ Γ_R} exp[iπ(p·τ·p - p̄·τ̄·p̄)]` of the
compactified boson at genus `g`: `(p_i, p̄_i)` ranges over the momentum lattice `Γ_R` of `Basic`
independently for each `A`-cycle. The printed `p̄·τ·p̄` is read `p̄·τ̄·p̄` (else divergent).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §7.1.2, eqs. (7.10a)-(7.10b).
Catalogue: qt-def-compactified-free-boson-partition-function. -/
def classicalPartitionFunction (R : ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  ∑' p : Fin g → momentumLattice R,
    cexp (π * I * ∑ i, ∑ j, ((p i : ℝ × ℝ).1 : ℂ) * τ i j * ((p j : ℝ × ℝ).1 : ℂ) -
      π * I * ∑ i, ∑ j, ((p i : ℝ × ℝ).2 : ℂ) * starRingEnd ℂ (τ i j) * ((p j : ℝ × ℝ).2 : ℂ))

/-- The partition function `Z(R) = Z_qu Z_cl(R)` of a boson with values in the circle of radius `R`,
on a surface of genus `g` with period matrix `τ`, `Z_qu = |det ∂̄_0|⁻¹`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §7.1.2, eqs. (7.10a)-(7.10b).
Catalogue: qt-def-compactified-free-boson-partition-function. -/
def compactifiedPartitionFunction (R : ℝ) (detDbar0 : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  (‖detDbar0‖⁻¹ : ℝ) * classicalPartitionFunction R τ

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The loop momentum `p_i = ∮_{A_i} (dz/2πi) ∂φ(z)` of a field `φ` (given by the coefficient
`dφ` of its `(1,0)`-part `∂φ dz`) around the `A`-cycle `A_i`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §7.1.2, eq. (7.11).
Catalogue: qt-def-momentum-and-winding-operators-around-the-a-cycles. -/
def loopMomentum (A : Fin g → ℝ → X) (dφ : X → ℂ) (i : Fin g) : ℂ :=
  TopologicalRecursion.integralAlong dφ (A i) / (2 * π * I)

/-- The loop momentum `p̄_i = ∮_{A_i} (dz̄/2πi) ∂̄φ(z̄)` of the `(0,1)`-part `∂̄φ dz̄` (coefficient
`dbarφ`). The contour of `z̄` runs counterclockwise in the `z̄`-plane, so `∮ dz̄/(2πi z̄) = 1` as for
`z`, and `p̄_i` is the complex conjugate of the loop momentum of the conjugate of `∂̄φ`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §7.1.2, eq. (7.11).
Catalogue: qt-def-momentum-and-winding-operators-around-the-a-cycles. -/
def loopMomentumBar (A : Fin g → ℝ → X) (dbarφ : X → ℂ) (i : Fin g) : ℂ :=
  starRingEnd ℂ (loopMomentum A (fun x => starRingEnd ℂ (dbarφ x)) i)

/-- The genus-`g` character
`χ_k(τ) = (det ∂̄_0)^{-1/2} Σ_{n ∈ ℤ^g} exp[iπN (n + k/N)·τ·(n + k/N)]` of the theory with chiral
algebra `A_N`, the representation `k_i ∈ ℤ_N` propagating around the `i`-th handle; `c` is the
chiral factor `(det ∂̄_0)^{-1/2}` (`1/η(τ)` at genus one, giving the `A_N` character (6.51)).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §7.1.2, eqs. (7.14)-(7.15), Figure 12.
Catalogue: qt-def-genus-g-characters-of-a-rational-free-boson-gaussian-cft. -/
def genusCharacter (N : ℕ) (c : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g → ZMod N) : ℂ :=
  c * ∑' n : Fin g → ℤ, cexp (π * I * N * ∑ i, ∑ j,
    ((n i : ℂ) + (k i).val / N) * τ i j * ((n j : ℂ) + (k j).val / N))

/-- The `ℤ₂` orbifold partition function `Z_orb(R) = 2^{-g} Σ_{[δ;ε]} Z_{ε,δ}(R)`, the normalised
sum over the `2^{2g}` sectors (eq. (7.16); at genus one the `½ Σ` of eq. (6.28)): the sectors are
the topological sectors of double-valued fields, indexed by their monodromies `[δ;ε]` around the
`A`- and `B`-cycles, and `Z_{ε,δ}(R)` are the sector partition functions. The prefactor is
`2^{-g}`, fixed by the genus.
See more: Dijkgraaf, *A Geometrical Approach to Two-Dimensional Conformal Field Theory* (thesis),
Eq. (7.16)-(7.17).
Catalogue: qt-def-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
def orbifoldPartitionFunction (Z : (Fin g → ZMod 2) × (Fin g → ZMod 2) → ℂ) : ℂ :=
  (2 : ℂ)⁻¹ ^ g * ∑ s, Z s

end FreeBoson

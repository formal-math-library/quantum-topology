import Canon.Algebra.Vertex.Orbifold.Basic
import Canon.Algebra.Vertex.Orbifold.Modular
import Canon.Algebra.Vertex.Virasoro.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.ContinuousMap.Basic

noncomputable section

open scoped ContDiff Real

namespace MulAction

section

variable (G M : Type*) [Group G] [MulAction G M]

/-- The singular points of the orbifold `M₀/G`: the orbits of points `x` whose isotropy group is
strictly larger than the kernel of the action (the isotropy group of a generic point of an
effective action), i.e. where the order of the orbit jumps. A free action has none; a group
acting trivially (e.g. on a point) has none.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.1, unnumbered (p. 59).
Catalogue: qt-def-orbifold. -/
def orbifoldSingularLocus : Set (orbitRel.Quotient G M) :=
  Quotient.mk (orbitRel G M) '' {x | stabilizer G x ≠ (toPermHom G M).ker}

end

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) (G M : Type*) [Group G] [MulAction G M]
  [TopologicalSpace M] [ChartedSpace H M]

/-- The action of a discrete symmetry group `G` on space-time `M₀` from which the orbifold
`M₀/G = MulAction.orbitRel.Quotient G M₀` is formed: `M₀` is a smooth manifold, each `g` acts by a
smooth map, and the action is properly discontinuous (`G` is discrete; finite groups always are).
The action need not be free (fixed points give the singularities) nor faithful.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.1, unnumbered (p. 59).
Catalogue: qt-def-orbifold. -/
structure IsOrbifoldAction : Prop where
  isManifold : IsManifold I ∞ M
  contMDiff_smul : ∀ g : G, ContMDiff I I ∞ fun x : M => g • x
  properlyDiscontinuous : ProperlyDiscontinuousSMul G M

end MulAction

namespace Orbifold

section Twisted

variable {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M]

/-- The `g`-twisted sector of closed strings on `M₀/G`: the configurations `x : ℝ → M₀`
(`σ` mod `2π`) closed only up to `g`, `x(σ + 2π) = g · x(σ)`. For `g = 1` these are the ordinary
closed strings (the untwisted sector). The quantised sector `H_g` is
`Orbifold.TwistedSectors.sector g`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5, p. 57, prose.
Catalogue: qt-def-twisted-sector. -/
def twistedLoops (g : G) : Set C(ℝ, M) :=
  {x | ∀ σ, x (σ + 2 * π) = g • x σ}

/-- The field configurations on the torus `S¹ × S¹` (`σ, σ'` mod `2π`) with monodromies `(g, h)`,
`x(σ + 2π, σ') = g · x(σ, σ')` and `x(σ, σ' + 2π) = h · x(σ, σ')`, the domain of the path
integral `Z(g, h)`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.1.2, eq. (5.7)-(5.9).
Catalogue: qt-con-dhvw-orbifold-partition-function. -/
def twistedTorusMaps (g h : G) : Set C(ℝ × ℝ, M) :=
  {x | ∀ σ σ', x (σ + 2 * π, σ') = g • x (σ, σ') ∧ x (σ, σ' + 2 * π) = h • x (σ, σ')}

end Twisted

section PointParticle

variable {k G M V : Type*} [CommRing k] [Group G] [MulAction G M] [AddCommGroup V] [Module k V]

/-- The action of `G` on wave functions `ψ : M₀ → V` of a particle with internal states `V` on
which `G` acts by `U`: `(g · ψ)(x) = U_g ψ(g⁻¹ · x)`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.1, eq. (5.1).
Catalogue: qt-def-orbifold-spectrum-for-a-point-particle. -/
def waveFunctionRep (U : Representation k G V) : Representation k G (M → V) where
  toFun g := (U g).compLeft M ∘ₗ LinearMap.funLeft k V fun x : M => g⁻¹ • x
  map_one' := by ext ψ x; simp
  map_mul' g h := by ext ψ x; simp [mul_smul]

/-- `(g · ψ)(x) = U_g ψ(g⁻¹ · x)`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.1, eq. (5.1).
Catalogue: qt-def-orbifold-spectrum-for-a-point-particle. -/
@[simp] lemma waveFunctionRep_apply (U : Representation k G V) (g : G) (ψ : M → V) (x : M) :
    waveFunctionRep U g ψ x = U g (ψ (g⁻¹ • x)) := rfl

variable (M) in
/-- The spectrum of a point particle on the orbifold `M₀/G`: the `G`-invariant states
`H = Inv_G(H₀)` of the wave functions `ψ : M₀ → V`, i.e. those with `ψ(g · x) = U_g ψ(x)`.
For `U` trivial these are the functions constant on orbits (functions on `M₀/G`).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.1, eq. (5.1).
Catalogue: qt-def-orbifold-spectrum-for-a-point-particle. -/
def pointParticleSpectrum (U : Representation k G V) : Submodule k (M → V) :=
  (waveFunctionRep (M := M) U).invariants

end PointParticle

section Model

attribute [local instance 100] LieRing.ofAssociativeRing

open Complex ComplexConjugate
open scoped UpperHalfPlane

variable {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W]

/-- The `(L₀, L̄₀)`-weight space `{w ∈ H_g | L₀ w = μ w, L̄₀ w = ν w}` of the `g`-twisted sector
`H_g = sector g`, for a `Vir × Vir` action `V` on `W` (`L₀ = V (L 0, 0)`, `L̄₀ = V (0, L 0)`).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5, p. 57, prose; eqs. (5.39)-(5.41).
Catalogue: qt-con-orbifold-conformal-field-theory. -/
def weightSpace (sector : G → Submodule ℂ W)
    (V : VirasoroAlgebra × VirasoroAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W) (g : G) (μ ν : ℂ) :
    Submodule ℂ W :=
  sector g ⊓ (V (VirasoroAlgebra.L 0, 0)).eigenspace μ ⊓ (V (0, VirasoroAlgebra.L 0)).eigenspace ν

open Classical in
/-- The trace `Tr(h | H_g, L₀ = μ, L̄₀ = ν)` of `ρ h` on the weight space
`weightSpace sector V g μ ν` (`0` if `ρ h` does not preserve it; in an orbifold model every `h`
commuting with `g` does).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5, p. 57, prose; eqs. (5.39)-(5.41).
Catalogue: qt-con-orbifold-conformal-field-theory. -/
def weightTrace (ρ : Representation ℂ G W) (sector : G → Submodule ℂ W)
    (V : VirasoroAlgebra × VirasoroAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W) (g h : G) (μ ν : ℂ) : ℂ :=
  if hP : ∀ x ∈ weightSpace sector V g μ ν, ρ h x ∈ weightSpace sector V g μ ν then
    LinearMap.trace ℂ _ ((ρ h).restrict hP) else 0

/-- The term `Tr(h | L₀ = μ, L̄₀ = ν in H_g) q^{μ-c/24} q̄^{ν-c̄/24}` of the twisted torus function
at `p = (μ, ν)`, with `q^a = e^{2πiτa}` and `q̄^b = e^{-2πiτ̄b}`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5, p. 57, prose; §5.1.2, eq. (5.7)-(5.9).
Catalogue: qt-con-orbifold-conformal-field-theory. -/
def torusTerm (ρ : Representation ℂ G W) (sector : G → Submodule ℂ W)
    (V : VirasoroAlgebra × VirasoroAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W) (c cbar : ℂ) (g h : G) (τ : ℍ)
    (p : ℂ × ℂ) : ℂ :=
  weightTrace ρ sector V g h p.1 p.2 * cexp (2 * π * I * (τ : ℂ) * (p.1 - c / 24)) *
    cexp (-2 * π * I * conj (τ : ℂ) * (p.2 - cbar / 24))

/-- The twisted torus function `Z(g, h)(τ) = Tr_{H_g} h q^{L₀-c/24} q̄^{L̄₀-c̄/24}`, `q = e^{2πiτ}`:
the sum of the trace series `torusTerm` over all weights `(μ, ν)`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5, p. 57, prose; §5.1.2, eq. (5.7)-(5.9).
Catalogue: qt-con-orbifold-conformal-field-theory. -/
def torusFunction (ρ : Representation ℂ G W) (sector : G → Submodule ℂ W)
    (V : VirasoroAlgebra × VirasoroAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W) (c cbar : ℂ) (g h : G) (τ : ℍ) :
    ℂ :=
  ∑' p : ℂ × ℂ, torusTerm ρ sector V c cbar g h τ p

end Model

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- An orbifold model `C/G` of a conformal theory `C` with state space `H`, a `Vir × Vir` action
`L` of central charges `(c, c̄)` (`L (x, 0)` holomorphic, `L (0, x)` antiholomorphic) and discrete
symmetry `U`: twisted sectors `W = ⊕_g H_g` with a `Vir × Vir` action of the same central charges
commuting with `G` and preserving every `H_g`, each `H_g` graded by `(L₀, L̄₀)` with
finite-dimensional weight spaces, and an identification of the untwisted sector `H_1` with `H`
intertwining `U` and `L`. The twisted sectors are constrained by modular invariance: the trace
series `Z(g, h) = Tr_{H_g} h q^{L₀-c/24} q̄^{L̄₀-c̄/24}` converge on `ℍ` and
`Z(g, h)(Mτ) = Z(M(g, h))(τ)` for every `M ∈ SL(2, ℤ)` (5.48). The Hilbert space of `C/G` is
`hilbertSpace = W^G` (`⊕_{[g]} Inv_{N_g} H_g`), whose untwisted part is `Inv_G(H)`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5, p. 57, prose; §5.3.2, eq. (5.48).
Catalogue: qt-con-orbifold-conformal-field-theory. -/
structure Model {G H : Type*} [Group G] [DecidableEq G] [AddCommGroup H] [Module ℂ H]
    (c cbar : ℂ) (L : VirasoroAlgebra × VirasoroAlgebra →ₗ⁅ℂ⁆ Module.End ℂ H)
    (U : Representation ℂ G H) (W : Type*) [AddCommGroup W] [Module ℂ W]
    extends TwistedSectors ℂ G W where
  /-- `C` has central charges `(c, c̄)`: `(C, 0)` acts as `c` and `(0, C)` as `c̄`. -/
  central_charge : L (VirasoroAlgebra.C, 0) = c • 1 ∧ L (0, VirasoroAlgebra.C) = cbar • 1
  /-- The `Vir × Vir` action on all sectors. -/
  virasoro : VirasoroAlgebra × VirasoroAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W
  /-- The action on `W` has the same central charges `(c, c̄)`. -/
  virasoro_central_charge :
    virasoro (VirasoroAlgebra.C, 0) = c • 1 ∧ virasoro (0, VirasoroAlgebra.C) = cbar • 1
  /-- `G` acts by conformal symmetries: each `ρ g` commutes with the Virasoro action. -/
  commute_virasoro : ∀ g x, Commute (ρ g) (virasoro x)
  /-- The Virasoro action preserves every twisted sector `H_g`. -/
  mem_sector_virasoro : ∀ g x, ∀ w ∈ sector g, virasoro x w ∈ sector g
  /-- The `(L₀, L̄₀)`-weight spaces of each `H_g` are finite-dimensional. -/
  finiteDimensional_weightSpace :
    ∀ g μ ν, FiniteDimensional ℂ (weightSpace sector virasoro g μ ν)
  /-- Each `H_g` is the sum of its `(L₀, L̄₀)`-weight spaces. -/
  iSup_weightSpace : ∀ g, ⨆ p : ℂ × ℂ, weightSpace sector virasoro g p.1 p.2 = sector g
  /-- The trace series `Z(g, h)(τ)` of commuting `g, h` converges at every `τ ∈ ℍ`. -/
  summable_torusTerm : ∀ g h, Commute g h → ∀ τ,
    Summable (torusTerm ρ sector virasoro c cbar g h τ)
  /-- Modular invariance: `Z(g, h)(Mτ) = Z(M(g, h))(τ)` for every `M ∈ SL(2, ℤ)`. -/
  transformsUnder : ∀ M, TransformsUnder (torusFunction ρ sector virasoro c cbar) M 1
  /-- The untwisted sector `H_1` is the state space of `C`. -/
  untwisted : H ≃ₗ[ℂ] sector 1
  /-- The identification `H ≃ H_1` intertwines `U` with the action of `G` on `W`. -/
  untwisted_symm : ∀ g v, (untwisted (U g v) : W) = ρ g (untwisted v)
  /-- The identification `H ≃ H_1` intertwines the Virasoro actions. -/
  untwisted_virasoro : ∀ x v, (untwisted (L x v) : W) = virasoro x (untwisted v)

/-- The DHVW orbifold partition function of a finite group `G`:
`Z = |G|⁻¹ Σ_{gh = hg} Z(g, h)`, from the twisted partition functions `Z(g, h)` (defined on
commuting pairs only), valued in any `ℚ`-module (numbers, or functions of the modulus `τ`).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.1.2, eq. (5.7)-(5.9).
Catalogue: qt-con-dhvw-orbifold-partition-function. -/
def partitionFunction {G R : Type*} [Group G] [Finite G] [AddCommGroup R] [Module ℚ R]
    (Z : {p : G × G // Commute p.1 p.2} → R) : R :=
  (Nat.card G : ℚ)⁻¹ • ∑ᶠ p, Z p

end Orbifold

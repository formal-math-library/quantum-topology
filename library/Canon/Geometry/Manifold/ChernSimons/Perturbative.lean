import Canon.Geometry.Manifold.ChernSimons.Action
import Canon.Geometry.Manifold.ChernSimons.PhaseSpace
import Canon.Geometry.Manifold.ChernSimons.WKB
import Canon.Topology.Knot.Polynomial.Jones
import Mathlib.Analysis.Analytic.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.LinearAlgebra.UnitaryGroup

open MeasureTheory Set Complex ContinuousLinearMap
open scoped Manifold ContDiff Real

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

open Classical in
def zetaRegularizedDet (ev : ℕ → ℝ) : ℝ :=
  if h : ∃ (ζ : ℂ → ℂ) (U : Set ℂ) (s₀ : ℝ), IsOpen U ∧ IsPreconnected U ∧ (0 : ℂ) ∈ U ∧
      AnalyticOnNhd ℂ ζ U ∧ {s : ℂ | s₀ < s.re} ⊆ U ∧ ∀ s : ℂ, s₀ < s.re →
        HasSum (fun n ↦ if ev n = 0 then 0 else ((|ev n| : ℝ) : ℂ) ^ (-s)) (ζ s)
  then Real.exp (-(deriv h.choose 0).re) else 0

namespace ChernSimons

def rayTorsion (specΔ specL : ℕ → ℝ) : ℝ :=
  zetaRegularizedDet specΔ ^ 2 / |zetaRegularizedDet specL|

def isotropyGroup {Γ G : Type*} [Group Γ] [Group G] (ρ : Γ →* G) : Subgroup G :=
  Subgroup.centralizer (Set.range ρ)

variable {𝔤 ι : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] {o : HQFT.ManifoldOrientation (𝓡 3) M}
  (tr : GaugeTrace 𝔤 ι) (V : OrientedVolume M o)

def GaugeField.IsFlat (A : GaugeField ι M) : Prop :=
  A.IsSmooth ∧ ∀ (x : M) (u v : TangentSpace (𝓡 3) x) (c : ι), (dForm A.re x u v c : ℂ) +
    I * dForm A.im x u v c + ∑ a, ∑ b, A.coeff x u a * A.coeff x v b *
      (tr.basis.repr ⁅tr.basis a, tr.basis b⁆ c : ℂ) = 0

def wilsonLoopExpectation [MeasurableSpace (∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ))]
    (DA : Measure (∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ))) (k : ℤ) (K : Link M 1) {N : ℕ}
    (ρ : 𝔤 →ₗ⁅ℝ⁆ ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ))) : ℂ :=
  (∫ w, exp (I * chernSimonsAction tr V k 0 ⟨w, 0⟩) * wilsonLine tr.basis ⟨w, 0⟩ (K.component 0) ρ ∂DA) /
    ∫ w, exp (I * chernSimonsAction tr V k 0 ⟨w, 0⟩) ∂DA

variable {R : Type*} [NormedAddCommGroup R] [NormedSpace ℂ R]

def holonomy (A : GaugeField ι M) (γ : SmoothLoop M) (ρ : 𝔤 →ₗ⁅ℝ⁆ (R →L[ℂ] R)) : R →L[ℂ] R :=
  Classical.epsilon (fun U : ℝ → R →L[ℂ] R ↦ U 0 = 1 ∧ ∀ t, HasDerivAt U
    (U t * ∑ a, A.coeff (γ.toFun t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ.toFun t (1 : ℝ)) a • ρ (tr.basis a))
      t) 1

def holonomySector (γl γm : SmoothLoop M) (ρ : 𝔤 →ₗ⁅ℝ⁆ (R →L[ℂ] R)) (p : ℂˣ × ℂˣ) :
    Set (GaugeField ι M) :=
  {A | ∃ v : R, v ≠ 0 ∧ holonomy tr A γl ρ v = (p.1 : ℂ) • v ∧ holonomy tr A γm ρ v = (p.2 : ℂ) • v}

def neumannZagierForm (w : ℂ × ℂ) : (ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  .ofSubsingleton ℝ _ ℂ 0 ((1 / (4 * π) : ℂ) • (w.2 • fst ℝ ℂ ℂ - w.1 • snd ℝ ℂ ℂ +
    (w.1 • snd ℝ ℂ ℂ + w.2 • fst ℝ ℂ ℂ)))

def IsNeumannZagierPotential {E' H : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] (J : ModelWithCorners ℝ E' H) {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] (ι : N → ℂ × ℂ) (F : N → ℂ) : Prop :=
  Symplectic.IsActionIntegral J neumannZagierForm ι F

def torusKnotLagrangian (r s : ℤ) : Set (ℂ × ℂ) :=
  {w | w.1.re + r * s * w.2.re = 0 ∧ w.1.im + r * s * w.2.im - π = 0}

def torusKnotDarboux (w : ℂ × ℂ) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (![w.1.re, w.2.im], ![w.2.re, w.1.im])

/-- The canonical commutator at level `k`, for `σ = 0`, of two real-linear functions `f` and `g` on
`ℂ²` with coordinates `(u, v)`: `[f, g] = (2πi/k) Σᵢ (∂f/∂pᵢ ∂g/∂qᵢ - ∂f/∂qᵢ ∂g/∂pᵢ)` for the
coordinates `q = (Re u, Im v)` and `p = (Re v, Im u)` of `torusKnotDarboux`. So
`[Re v, Re u] = [Im u, Im v] = 2πi/k`, as in (B.3), and `[pᵢ, qⱼ] = (2πi/k) δᵢⱼ`.
The sign comes from the rule by which the source quantises, `{f, g} → i [f, g]` (§3.1): here
`i [f, g]` is the Poisson bracket `poissonBracket k 0`. Dirac's rule `[f, g] = i {f, g}` would give
the opposite sign.
See more: gukov-a-polynomial, eq. (B.3)-(B.5). -/
def torusKnotCommutator (k : ℤ) (f g : ℂ × ℂ →L[ℝ] ℝ) : ℂ :=
  2 * π * I / k * (f (0, 1) * g (1, 0) - f (1, 0) * g (0, 1) + f (I, 0) * g (0, I) -
    f (0, I) * g (I, 0))

end ChernSimons

import Canon.Geometry.Manifold.ChernSimons.Action
import Canon.Geometry.Manifold.ChernSimons.PhaseSpace
import Canon.Geometry.Manifold.ChernSimons.WKB.SmoothDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set MulOpposite ContinuousLinearMap Asymptotics
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace Symplectic

variable {E E' H F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (I : ModelWithCorners ℝ E' H) {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

def pullbackOneForm (θ : E → E [⋀^Fin 1]→L[ℝ] F) (ι : N → E) (x : N) : E' [⋀^Fin 1]→L[ℝ] F :=
  (θ (ι x)).compContinuousLinearMap (mfderiv I 𝓘(ℝ, E) ι x)

def dFun (S : N → F) (x : N) : E' [⋀^Fin 1]→L[ℝ] F :=
  .ofSubsingleton ℝ E' F 0 (mfderiv I 𝓘(ℝ, F) S x)

def exactOneForms : Submodule ℝ (N → E' [⋀^Fin 1]→L[ℝ] F) :=
  Submodule.span ℝ {α | ∃ S : N → F, MDifferentiable I 𝓘(ℝ, F) S ∧ α = dFun I S}

def liouvilleClass (θ : E → E [⋀^Fin 1]→L[ℝ] F) (ι : N → E) :
    (N → E' [⋀^Fin 1]→L[ℝ] F) ⧸ exactOneForms (N := N) (F := F) I :=
  Submodule.Quotient.mk (pullbackOneForm I θ ι)

/-- The map `ι` is a Lagrangian immersion into a symplectic manifold `P`: it is an immersion, its
source has half the dimension of `P`, and the symplectic form `Ω` vanishes on its tangent spaces.
The manifold `P` is an open subset of the vector space `E` that contains the image of `ι`: the form
`Ω` is smooth, closed and nondegenerate near this image. The form may have values in `F = ℂ`, as the
form of complex Chern–Simons theory has.

See more: S. Bates and A. Weinstein, Lectures on the geometry of quantization, §3.1 -/
structure IsLagrangianImmersion [FiniteDimensional ℝ E] (Ω : E → E [⋀^Fin 2]→L[ℝ] F)
    (ι : N → E) : Prop where
  contDiffAt_form (x : N) : ContDiffAt ℝ ∞ Ω (ι x)
  extDeriv_form (x : N) : ∀ᶠ z in 𝓝 (ι x), extDeriv Ω z = 0
  nondegenerate (x : N) (v : E) (hv : ∀ w, Ω (ι x) ![v, w] = 0) : v = 0
  contMDiff : ContMDiff I 𝓘(ℝ, E) ∞ ι
  injective_mfderiv (x : N) : Function.Injective (mfderiv I 𝓘(ℝ, E) ι x)
  finrank_eq : 2 * Module.finrank ℝ E' = Module.finrank ℝ E
  isotropic (x : N) (v w : E') :
    Ω (ι x) ![mfderiv I 𝓘(ℝ, E) ι x v, mfderiv I 𝓘(ℝ, E) ι x w] = 0

variable {I} in
/-- Lagrangian immersions into a symplectic vector space: here the form is constant, so that it is
smooth and closed. -/
theorem IsLagrangianImmersion.of_const [FiniteDimensional ℝ E] {τ : E [⋀^Fin 2]→L[ℝ] F}
    (hτ : ∀ v, (∀ w, τ ![v, w] = 0) → v = 0) {ι : N → E} (hι : ContMDiff I 𝓘(ℝ, E) ∞ ι)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, E) ι x))
    (hrank : 2 * Module.finrank ℝ E' = Module.finrank ℝ E)
    (hiso : ∀ x (v w : E'), τ ![mfderiv I 𝓘(ℝ, E) ι x v, mfderiv I 𝓘(ℝ, E) ι x w] = 0) :
    IsLagrangianImmersion I (fun _ ↦ τ) ι where
  contDiffAt_form _ := contDiffAt_const
  extDeriv_form _ := .of_forall fun z ↦ by
    ext v
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  nondegenerate _ := hτ
  contMDiff := hι
  injective_mfderiv := hinj
  finrank_eq := hrank
  isotropic := hiso

/-- A Lagrangian immersion `ι : N → P` is exact if its Liouville class is zero: the class of
`θ|_N` modulo the differentials of functions, for a given form `θ` with `dθ = Ω`.

See more: standard textbooks -/
structure IsExactLagrangianImmersion [FiniteDimensional ℝ E] (Ω : E → E [⋀^Fin 2]→L[ℝ] F)
    (θ : E → E [⋀^Fin 1]→L[ℝ] F) (ι : N → E) : Prop extends IsLagrangianImmersion I Ω ι where
  contDiffAt_potential (x : N) : ContDiffAt ℝ ∞ θ (ι x)
  extDeriv_potential (x : N) : ∀ᶠ z in 𝓝 (ι x), extDeriv θ z = Ω z
  liouvilleClass_eq_zero : liouvilleClass I θ ι = 0

def IsActionIntegral (θ : E → E [⋀^Fin 1]→L[ℝ] F) (ι : N → E) (S : N → F) : Prop :=
  MDifferentiable I 𝓘(ℝ, F) S ∧ dFun I S = pullbackOneForm I θ ι

variable {I} in
/-- An exact Lagrangian immersion has an action integral. -/
theorem IsExactLagrangianImmersion.exists_isActionIntegral [FiniteDimensional ℝ E]
    {Ω : E → E [⋀^Fin 2]→L[ℝ] F} {θ : E → E [⋀^Fin 1]→L[ℝ] F} {ι : N → E}
    (h : IsExactLagrangianImmersion I Ω θ ι) : ∃ S, IsActionIntegral I θ ι S := by
  have key : ∀ α ∈ exactOneForms (N := N) (F := F) I, ∃ S : N → F,
      MDifferentiable I 𝓘(ℝ, F) S ∧ dFun I S = α := fun α hα ↦ by
    induction hα using Submodule.span_induction with
    | mem α hα => exact hα.imp fun S hS ↦ ⟨hS.1, hS.2.symm⟩
    | zero =>
      refine ⟨fun _ ↦ 0, mdifferentiable_const, funext fun x ↦ ?_⟩
      ext v
      simp only [dFun, mfderiv_const]
      rfl
    | add α β _ _ hα hβ =>
      obtain ⟨S, hS, rfl⟩ := hα
      obtain ⟨T, hT, rfl⟩ := hβ
      refine ⟨S + T, fun x ↦ (hS x).add (hT x), funext fun x ↦ ?_⟩
      ext v
      exact congrArg (fun D ↦ D (v 0)) (mfderiv_add (hS x) (hT x))
    | smul c α _ hα =>
      obtain ⟨S, hS, rfl⟩ := hα
      refine ⟨c • S, fun x ↦ (hS x).const_smul c, funext fun x ↦ ?_⟩
      ext v
      exact congrArg (fun D ↦ D (v 0)) (const_smul_mfderiv (hS x) c)
  exact key _ ((Submodule.Quotient.mk_eq_zero _).1 h.liouvilleClass_eq_zero)

def loopPeriod [CompleteSpace F] (θ : E → E [⋀^Fin 1]→L[ℝ] F) (ι : N → E) (γ : ℝ → N) : F :=
  ∫ t in (0 : ℝ)..1, pullbackOneForm I θ ι (γ t) (![mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)] : Fin 1 → E')

def IsBohrSommerfeld {𝕜 : Type*} [RCLike 𝕜] (θ : E → E [⋀^Fin 1]→L[ℝ] 𝕜) (ι : N → E) (ħ : ℝ) :
    Prop :=
  ∀ γ : ℝ → N, Function.Periodic γ 1 → ContMDiff 𝓘(ℝ, ℝ) I ∞ γ →
    ∃ m : ℤ, loopPeriod I θ ι γ = ((2 * π * ħ * m : ℝ) : 𝕜)

def IsAdmissible [FiniteDimensional ℝ E] {𝕜 : Type*} [RCLike 𝕜] (Ω : E → E [⋀^Fin 2]→L[ℝ] 𝕜)
    (θ : E → E [⋀^Fin 1]→L[ℝ] 𝕜) (ι : N → E) (ħ : ℝ) : Prop :=
  IsLagrangianImmersion I Ω ι ∧ IsBohrSommerfeld I θ ι ħ

def IsQuantizable [FiniteDimensional ℝ E] {𝕜 : Type*} [RCLike 𝕜] (Ω : E → E [⋀^Fin 2]→L[ℝ] 𝕜)
    (θ : E → E [⋀^Fin 1]→L[ℝ] 𝕜) (ι : N → E) : Prop :=
  IsLagrangianImmersion I Ω ι ∧ ∃ ħ : ℝ, ħ ≠ 0 ∧ IsBohrSommerfeld I θ ι ħ

variable {n : ℕ}

variable {I} in
/-- The half-density `ψ` on the Lagrangian submanifold `ι : N → P` solves the transport equation of
the function `f` on `P`, which vanishes on the submanifold: the Hamiltonian vector field of `f` is
tangent to the submanifold, where it is the vector field `Y`, and the Lie derivative of `ψ` along
`Y` is zero. -/
def SolvesTransportEquation [FiniteDimensional ℝ E'] [IsManifold I ∞ N]
    {h : Module.finrank ℝ E' = n} (Ω : E → E [⋀^Fin 2]→L[ℝ] ℂ) (ι : N → E) (f : E → ℂ)
    (ψ : C((Bundle.frameBundle E' (TangentSpace I : N → Type _) h).E, ℂ)) : Prop :=
  ∃ Y : (x : N) → TangentSpace I x,
    (∀ x w, Ω (ι x) ![mfderiv I 𝓘(ℝ, E) ι x (Y x), w] = fderiv ℝ f (ι x) w) ∧
      Manifold.IsInvariantDensity ψ Y

/-- The sum `∑ ψ e^{iS/ħ} e^{iπη/4}` over finitely many branches, each with an amplitude `ψ`, a
phase `S` and a Maslov index `η`. -/
def wkbSum {α : Type*} [Fintype α] (ψ S : α → ℂ) (η : α → ℤ) (ħ : ℝ) : ℂ :=
  ∑ a, ψ a * Complex.exp (Complex.I * S a / ħ) * Complex.exp (Complex.I * π * η a / 4)

variable (N) in
/-- A wave function `Z` on the space `N` of positions, with its semi-classical (WKB) approximation
`Z ~ ∑ ψ e^{iS/ħ} e^{iπη/4} + O(ħ)`.

The phase space is an open subset of `E` with the symplectic form `Ω = dθ`, and `q z` is the
position of its point `z`. The position map `q` is the first projection unless another one is given,
as for the points `(q, p)` of a cotangent bundle. It is a real polarization: it is smooth, and `Ω`
vanishes on the vectors tangent to its fibres.

The sum runs over the branches `a : α` of a Lagrangian submanifold `L`, given by equations `f = 0`.
A branch has exactly one point `sheet a x` over every position `x`. It has a phase `S` with
`dS = θ|_L`, a half-density `ψ` as amplitude, which solves the transport equation, and a Maslov
index `η`.

See more: standard textbooks
See more: gukov-a-polynomial, §3.1 (real polarization), eqs. (3.18)-(3.20).
Catalogue: qt-def-wkb-approximation-with-maslov-correction.
Convention: no branch turns back over `N` (no caustics), so `η` is constant on a branch, and it may be any integer; `O(ħ)` is an error in each amplitude `ψ`, so that it can be compared with `e^{iS/ħ}` when `S` is not real. -/
structure WKBAnsatz [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ N]
    (h : Module.finrank ℝ E' = n) (Ω : E → E [⋀^Fin 2]→L[ℝ] ℂ) (θ : E → E [⋀^Fin 1]→L[ℝ] ℂ)
    (α : Type*) [Fintype α] (q : E → N := by exact Prod.fst) where
  /-- The branch `a` of `L`, as the map that sends a position to the point of the branch over it. -/
  sheet : α → N → E
  /-- The point that a branch assigns to the position `x` lies over `x`. -/
  position_sheet (a : α) (x : N) : q (sheet a x) = x
  /-- Two branches are disjoint, so that no point of `L` is counted twice. -/
  sheet_ne ⦃a b : α⦄ (hab : a ≠ b) (x : N) : sheet a x ≠ sheet b x
  /-- Every branch is an exact Lagrangian immersion. -/
  isExactLagrangianImmersion (a : α) : IsExactLagrangianImmersion I Ω θ (sheet a)
  /-- The position map is smooth near `L`. -/
  contMDiffAt_position (a : α) (x : N) : ContMDiffAt 𝓘(ℝ, E) I ∞ q (sheet a x)
  /-- Near `L` the fibres of the position map are isotropic. -/
  isotropic_position (a : α) (x : N) : ∀ᶠ z in 𝓝 (sheet a x), ∀ v w : E,
    mfderiv 𝓘(ℝ, E) I q z v = 0 → mfderiv 𝓘(ℝ, E) I q z w = 0 → Ω z ![v, w] = 0
  /-- The functions `f` of the equations `f = 0` of `L`. -/
  equations : Set (E → ℂ)
  /-- These functions are smooth near `L`. -/
  contDiffAt_equation (f : E → ℂ) (hf : f ∈ equations) (a : α) (x : N) :
    ContDiffAt ℝ ∞ f (sheet a x)
  /-- These functions vanish on `L`. -/
  equation_sheet (f : E → ℂ) (hf : f ∈ equations) (a : α) (x : N) : f (sheet a x) = 0
  /-- A vector on which their differentials vanish is tangent to `L`. -/
  mem_range_mfderiv (a : α) (x : N) (v : E)
    (hv : ∀ f ∈ equations, fderiv ℝ f (sheet a x) v = 0) :
    v ∈ range (mfderiv I 𝓘(ℝ, E) (sheet a) x)
  /-- The phase `S` of each branch. -/
  phase : α → N → ℂ
  /-- The phase is an action integral: `dS = θ|_L`. -/
  isActionIntegral (a : α) : IsActionIntegral I θ (sheet a) (phase a)
  /-- The amplitude `ψ` of each branch, a function on the frames of `N`. -/
  amplitude : α → C((Bundle.frameBundle E' (TangentSpace I : N → Type _) h).E, ℂ)
  /-- The amplitude is a smooth half-density. -/
  isSmoothDensity_amplitude (a : α) : Manifold.IsSmoothDensity I h (1 / 2) (amplitude a)
  /-- The amplitude solves the transport equation. -/
  solvesTransportEquation (f : E → ℂ) (hf : f ∈ equations) (a : α) :
    SolvesTransportEquation Ω (sheet a) f (amplitude a)
  /-- The Maslov index `η` of each branch. -/
  maslov : α → ℤ
  /-- The wave function `Z` for each value of `ħ`, a half-density. -/
  wave : ℝ → (Bundle.frameBundle E' (TangentSpace I : N → Type _) h).halfDensities
  /-- The wave function is approximated by the sum over the branches as `ħ` goes to `0`. -/
  wave_eq (p : (Bundle.frameBundle E' (TangentSpace I : N → Type _) h).E) :
    ∃ r : α → ℝ → ℂ, (∀ a, r a =O[𝓝[>] 0] fun ħ ↦ ħ) ∧
      ∀ᶠ ħ in 𝓝[>] 0, (wave ħ : C(_, ℂ)) p = wkbSum (fun a ↦ amplitude a p + r a ħ)
        (fun a ↦ phase a ((Bundle.frameBundle E' (TangentSpace I) h).proj p)) maslov ħ

variable {I} in
/-- The leading term `∑ ψ e^{iS/ħ} e^{iπη/4}` of the wave function, as a function on the frames `p`
of the position space: at the position `x` of the frame it adds up one contribution from every
point of `L` over `x`.

At `ħ = 0`, which the source excludes, division by zero makes every factor `e^{iS/ħ}` equal to `1`.

See more: gukov-a-polynomial, eq. (3.19).
Catalogue: qt-def-wkb-approximation-with-maslov-correction. -/
def WKBAnsatz.waveFunction [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ N]
    {h : Module.finrank ℝ E' = n} {Ω : E → E [⋀^Fin 2]→L[ℝ] ℂ} {θ : E → E [⋀^Fin 1]→L[ℝ] ℂ}
    {α : Type*} [Fintype α] {q : E → N} (Z : WKBAnsatz I N h Ω θ α q) (ħ : ℝ)
    (p : (Bundle.frameBundle E' (TangentSpace I : N → Type _) h).E) : ℂ :=
  wkbSum (fun a ↦ Z.amplitude a p)
    (fun a ↦ Z.phase a ((Bundle.frameBundle E' (TangentSpace I) h).proj p)) Z.maslov ħ

end Symplectic

namespace ChernSimons

def thetaK (w : ℂ × ℂ) : (ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
  .ofSubsingleton ℝ _ ℝ 0
    (w.2.re • (Complex.reCLM ∘L fst ℝ ℂ ℂ) + w.1.im • (Complex.imCLM ∘L snd ℝ ℂ ℂ))

def thetaSigma (w : ℂ × ℂ) : (ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
  .ofSubsingleton ℝ _ ℝ 0
    (-w.1.re • (Complex.imCLM ∘L snd ℝ ℂ ℂ) + w.2.re • (Complex.imCLM ∘L fst ℝ ℂ ℂ))

def canonicalOneForm (k : ℤ) (s : ℂ) (w : ℂ × ℂ) : (ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  ((k / π : ℂ)) • Complex.ofRealCLM.compContinuousAlternatingMap (thetaK w) +
    (Complex.I * sigma s / π) • Complex.ofRealCLM.compContinuousAlternatingMap (thetaSigma w)

end ChernSimons

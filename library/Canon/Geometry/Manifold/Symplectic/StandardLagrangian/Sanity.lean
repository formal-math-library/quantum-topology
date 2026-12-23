/-
Tests and examples for the standard Lagrangians of a cotangent bundle and their perturbations.
-/
import Canon.Geometry.Manifold.Symplectic.StandardLagrangian
import Canon.Lemmas.ComplementaryLemmas.Cotangent.BaseFunction
import Canon.Lemmas.ComplementaryLemmas.Cotangent.FlatGeodesic
import Canon.Lemmas.ComplementaryLemmas.Cotangent.HalfLine
import Canon.Lemmas.ComplementaryLemmas.StandardLagrangian.Cutoff
import Canon.Lemmas.ComplementaryLemmas.StandardLagrangian.Interval
import Canon.Lemmas.ComplementaryLemmas.StandardLagrangian.Radius
import Canon.Lemmas.ComplementaryLemmas.StandardLagrangian.Translates
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Module

noncomputable section

namespace StandardLagrangianSanity

open Manifold Set Filter ComplementaryLemmas ComplementaryLemmas.CotangentLine
open MicrolocalSheaf (ofPair toPair)
open scoped Manifold Topology ContDiff

universe u

/-- Test (`Y` open): for `Y = ℝ`, `m = exp`, `(x, dx) ∈ L_{Y,m} = Γ_{d log m}`.
Catalogue: rt-def-standard-lagrangian-associated-arbitrary-submanifold. -/
theorem mem_standardLagrangian_id_exp (x : ℝ) :
    (⟨x, ContinuousLinearMap.id ℝ ℝ⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ) ∈
      standardLagrangian 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) Real.exp := by
  refine ⟨Real.exp_pos x, x, rfl, fun v => ?_⟩
  simp [mfderiv_id]
  rfl

/-- Test (`Y` open): the zero covector `(x, 0)` is not on `Γ_{d log exp}`.
Catalogue: rt-def-standard-lagrangian-associated-arbitrary-submanifold. -/
theorem zero_notMem_standardLagrangian_id_exp (x : ℝ) :
    (⟨x, 0⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ) ∉
      standardLagrangian 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) Real.exp := by
  rintro ⟨-, a, -, hv⟩
  have h1 := hv (1 : ℝ)
  simp [mfderiv_id] at h1
  change (0 : ℝ) - 1 = 0 at h1
  norm_num at h1

/-- Point `Y = {0}`, `m = 1`: `L_{Y,m} = T*_0ℝ` contains the nonzero covector `(0, dx)`.
Catalogue: rt-def-standard-lagrangian-associated-arbitrary-submanifold. -/
theorem fibre_mem_standardLagrangian_point :
    (⟨0, ContinuousLinearMap.id ℝ ℝ⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ) ∈
      standardLagrangian 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 0 → ℝ) (fun _ : Fin 0 → ℝ => (0 : ℝ)) fun _ => 1 := by
  refine ⟨one_pos, 0, rfl, fun v => ?_⟩
  have hv : v = 0 := funext fun i => Fin.elim0 i
  simp [hv]
  exact map_zero _

/-- Degenerate: if `m ≡ 0` (`∂Y = X`) the standard Lagrangian is empty.
Catalogue: rt-def-standard-lagrangian-associated-arbitrary-submanifold. -/
theorem notMem_standardLagrangian_zero (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    p ∉ standardLagrangian 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) fun _ => 0 :=
  fun h => lt_irrefl (0 : ℝ) h.1

section Brane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY} {Y : Type u}
  [TopologicalSpace Y] [ChartedSpace HY Y] {k : Type u} [Field k] {j : Y → M} {m : M → ℝ} {n : ℕ}
  {b : BraneBackground I M n} {HL : Type*} [TopologicalSpace HL]
  {IL : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) HL} {L : Type*} [TopologicalSpace L]
  [ChartedSpace HL L] [IsManifold IL ∞ L]

/-- The defining function of `∂Y` is positive on `Y` (`Y ∩ ∂Y = ∅`), so `log m` is regular there.
Catalogue: rt-def-standard-lagrangian-brane. -/
theorem standardBrane_pos (B : StandardBrane I IY k j m b IL L) (y : Y) : 0 < m (j y) := by
  refine lt_of_le_of_ne (B.isDefiningFunction.nonneg _) fun h0 => ?_
  have hy : j y ∈ m ⁻¹' {0} := h0.symm
  rw [B.isDefiningFunction.preimage_zero] at hy
  exact hy.2 ⟨y, rfl⟩

/-- Degenerate: the standard brane of the empty submanifold is empty (`L_{∅,m} = ∅`).
Catalogue: rt-def-standard-lagrangian-brane. -/
theorem standardBrane_isEmpty (B : StandardBrane I IY k j m b IL L) [IsEmpty Y] : IsEmpty L := by
  refine ⟨fun l => ?_⟩
  have h : B.toFun l ∈ standardLagrangian I IY j m := B.range_eq ▸ ⟨l, rfl⟩
  obtain ⟨-, a, -⟩ := h
  exact IsEmpty.false a

/-- A nonempty `Y` has a nonempty standard brane: `(j y, d log m_{j y}) ∈ L_{Y,m}` lies on it.
Catalogue: rt-def-standard-lagrangian-brane. -/
theorem standardBrane_nonempty (B : StandardBrane I IY k j m b IL L) [Nonempty Y] :
    Nonempty L := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  let p : CotangentBundle I M :=
    ⟨j y, mfderiv I 𝓘(ℝ, ℝ) (fun x => Real.log (m x)) (j y)⟩
  have hp : p ∈ standardLagrangian I IY j m := by
    refine ⟨standardBrane_pos B y, y, rfl, fun v => ?_⟩
    change ((mfderiv I 𝓘(ℝ, ℝ) (fun x => Real.log (m x)) (j y) : E →L[ℝ] ℝ) -
      mfderiv I 𝓘(ℝ, ℝ) (fun x => Real.log (m x)) (j y)) (mfderiv IY I j y v) = 0
    rw [sub_self]
    rfl
  rw [← B.range_eq] at hp
  obtain ⟨l, -⟩ := hp
  exact ⟨l⟩

/-- The brane lies over `Y`.
Catalogue: rt-def-standard-lagrangian-brane. -/
theorem standardBrane_proj_mem (B : StandardBrane I IY k j m b IL L) (l : L) :
    (B.toFun l).proj ∈ range j := by
  have h : B.toFun l ∈ standardLagrangian I IY j m := B.range_eq ▸ ⟨l, rfl⟩
  obtain ⟨-, a, ha, -⟩ := h
  exact ⟨a, ha⟩

end Brane

/-- A cutoff profile stays above `k` (it is increasing from the value `(k + ℓ)/2`).
Catalogue: rt-con-cutoff-hamiltonian-g-k-flow. -/
theorem cutoffProfile_lt_toFun {k ℓ : ℝ} (c : CutoffProfile k ℓ) (r : ℝ) : k < c.toFun r := by
  have hmid : k < (k + ℓ) / 2 := by linarith [c.lt]
  rcases le_total r k with h | h
  · rw [c.eq_mid r h]; exact hmid
  · calc k < (k + ℓ) / 2 := hmid
      _ = c.toFun k := (c.eq_mid k le_rfl).symm
      _ ≤ c.toFun r := c.monotone h

/-- A cutoff profile rises by `(ℓ - k)/2` across `[k, ℓ]`.
Catalogue: rt-con-cutoff-hamiltonian-g-k-flow. -/
theorem cutoffProfile_rise {k ℓ : ℝ} (c : CutoffProfile k ℓ) :
    c.toFun ℓ - c.toFun k = (ℓ - k) / 2 := by
  rw [c.eq_self ℓ le_rfl, c.eq_mid k le_rfl]; ring

section Flows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (g : ∀ x : M, TangentSpace I x ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ))

/-- `G_{k,ℓ} = |ξ|` for `|ξ| ≥ ℓ`.
Catalogue: rt-con-cutoff-hamiltonian-g-k-flow. -/
theorem cutoffHamiltonian_of_ge {k ℓ : ℝ} (c : CutoffProfile k ℓ) (p : CotangentBundle I M)
    (hp : ℓ ≤ CotangentSpace.covectorNorm (g p.proj) p.2) :
    cutoffHamiltonian g c p = CotangentSpace.covectorNorm (g p.proj) p.2 :=
  c.eq_self _ hp

/-- `G_{k,ℓ} = (k + ℓ)/2` for `|ξ| ≤ k`.
Catalogue: rt-con-cutoff-hamiltonian-g-k-flow. -/
theorem cutoffHamiltonian_of_le {k ℓ : ℝ} (c : CutoffProfile k ℓ) (p : CotangentBundle I M)
    (hp : CotangentSpace.covectorNorm (g p.proj) p.2 ≤ k) : cutoffHamiltonian g c p = (k + ℓ) / 2 :=
  c.eq_mid _ hp

/-- The cutoff flow is the identity where `|ξ| < k`.
Catalogue: rt-con-cutoff-hamiltonian-g-k-flow. -/
theorem cutoffFlow_of_lt {k ℓ : ℝ} (c : CutoffProfile k ℓ)
    (γ : ℝ → CotangentBundle I M → CotangentBundle I M) (hγ : ∀ p, γ 0 p = p) (t : ℝ)
    (p : CotangentBundle I M) (hp : CotangentSpace.covectorNorm (g p.proj) p.2 < k) :
    cutoffFlow g c γ t p = p := by
  have he : c.toFun =ᶠ[𝓝 (CotangentSpace.covectorNorm (g p.proj) p.2)] fun _ => (k + ℓ) / 2 := by
    filter_upwards [Iio_mem_nhds hp] with r hr using c.eq_mid r (le_of_lt hr)
  have hd : deriv c.toFun (CotangentSpace.covectorNorm (g p.proj) p.2) = 0 := by
    rw [he.deriv_eq, deriv_const]
  simp only [cutoffFlow, hd, zero_mul, hγ]

/-- The cutoff flow is the geodesic flow `γ_t` where `|ξ| > ℓ`.
Catalogue: rt-con-cutoff-hamiltonian-g-k-flow. -/
theorem cutoffFlow_of_gt {k ℓ : ℝ} (c : CutoffProfile k ℓ)
    (γ : ℝ → CotangentBundle I M → CotangentBundle I M) (t : ℝ) (p : CotangentBundle I M)
    (hp : ℓ < CotangentSpace.covectorNorm (g p.proj) p.2) : cutoffFlow g c γ t p = γ t p := by
  have he : c.toFun =ᶠ[𝓝 (CotangentSpace.covectorNorm (g p.proj) p.2)] fun r => r := by
    filter_upwards [Ioi_mem_nhds hp] with r hr using c.eq_self r (le_of_lt hr)
  have hd : deriv c.toFun (CotangentSpace.covectorNorm (g p.proj) p.2) = 1 := by
    rw [he.deriv_eq, deriv_id'']
  simp only [cutoffFlow, hd, one_mul]

/-- `h_κ(0) = 0`.
Catalogue: rt-con-rescaled-geodesic-perturbation-flow-h-t-standard-lagrangians. -/
theorem rescaledGeodesicRadius_zero (κ : ℝ) : rescaledGeodesicRadius κ 0 = 0 := by
  simp [rescaledGeodesicRadius]

/-- `Z = d log m` where `|d log m| < r₀` (no truncation near the zero section).
Catalogue: rt-con-rescaled-geodesic-perturbation-flow-h-t-standard-lagrangians. -/
theorem truncatedLogGraph_of_lt (c : ConicalCutoff) (m : M → ℝ) (x : M)
    (h : CotangentSpace.covectorNorm (g x) (mfderiv I 𝓘(ℝ, ℝ) (fun y => Real.log (m y)) x) <
      c.r₀) :
    let ξ : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) (fun y => Real.log (m y)) x
    truncatedLogGraph g c m x = ξ := by
  simp only [truncatedLogGraph, c.bump_of_lt _ h, sub_zero]
  exact one_smul _ _

/-- `Z = 0` where `|d log m| > r₁` (the graph is truncated near its singularities).
Catalogue: rt-con-rescaled-geodesic-perturbation-flow-h-t-standard-lagrangians. -/
theorem truncatedLogGraph_of_gt (c : ConicalCutoff) (m : M → ℝ) (x : M)
    (h : c.r₁ <
      CotangentSpace.covectorNorm (g x) (mfderiv I 𝓘(ℝ, ℝ) (fun y => Real.log (m y)) x)) :
    truncatedLogGraph g c m x = 0 := by
  simp only [truncatedLogGraph, c.bump_of_gt _ h, sub_self]
  exact zero_smul _ _

/-- `H` vanishes on the translated zero section `Z`.
Catalogue: rt-con-rescaled-geodesic-perturbation-flow-h-t-standard-lagrangians. -/
theorem rescaledGeodesicHamiltonian_on_graph (c : ConicalCutoff) (κ : ℝ) (m : M → ℝ) (x : M) :
    rescaledGeodesicHamiltonian g c κ m ⟨x, truncatedLogGraph g c m x⟩ = 0 := by
  simp [rescaledGeodesicHamiltonian, CotangentSpace.covectorNorm, rescaledGeodesicRadius]

/-- `H(x, Z(x) + ξ) = h_κ(|ξ|)`: `H` is `h_κ(|·|)` transported by `τ_Z`.
Catalogue: rt-con-rescaled-geodesic-perturbation-flow-h-t-standard-lagrangians. -/
theorem rescaledGeodesicHamiltonian_translate (c : ConicalCutoff) (κ : ℝ) (m : M → ℝ) (x : M)
    (ξ : TangentSpace I x →L[ℝ] ℝ) :
    rescaledGeodesicHamiltonian g c κ m ⟨x, truncatedLogGraph g c m x + ξ⟩ =
      rescaledGeodesicRadius κ (CotangentSpace.covectorNorm (g x) ξ) := by
  simp [rescaledGeodesicHamiltonian]

/-- The rescaled geodesic flow at time `0` is the identity.
Catalogue: rt-con-rescaled-geodesic-perturbation-flow-h-t-standard-lagrangians. -/
theorem rescaledGeodesicFlow_zero [IsManifold I ∞ M] (c : ConicalCutoff) (κ : ℝ) (m : M → ℝ)
    (p q : CotangentBundle I M) : (p, q) ∈ rescaledGeodesicFlow g c κ m 0 ↔ q = p :=
  mem_hamiltonianFlow_zero_iff

end Flows

/-- `D_{a,b} = -log √(ab)` on the zero set of `m`.
Catalogue: rt-con-variable-dilation-hamiltonian-flow-standard-lagrangian. -/
theorem variableDilationPotential_of_eq_zero {a b : ℝ}
    (c : CutoffProfile (Real.log a) (Real.log b)) (m : ℝ → ℝ) (x : ℝ) (h : m x = 0) :
    variableDilationPotential c m x = -((Real.log a + Real.log b) / 2) := by
  rw [variableDilationPotential, if_pos h]

/-- `D_{a,b} = -log m` where `m ≥ b`.
Catalogue: rt-con-variable-dilation-hamiltonian-flow-standard-lagrangian. -/
theorem variableDilationPotential_of_ge {a b : ℝ} (c : CutoffProfile (Real.log a) (Real.log b))
    (m : ℝ → ℝ) (x : ℝ) (h0 : m x ≠ 0) (h : Real.log b ≤ Real.log (m x)) :
    variableDilationPotential c m x = -Real.log (m x) := by
  rw [variableDilationPotential, if_neg h0, c.eq_self _ h]

/-- `D_{a,b}` takes its zero-set value `-log √(ab)` where `0 < m ≤ a`: it is constant near `m = 0`.
Catalogue: rt-con-variable-dilation-hamiltonian-flow-standard-lagrangian. -/
theorem variableDilationPotential_of_le {a b : ℝ} (c : CutoffProfile (Real.log a) (Real.log b))
    (m : ℝ → ℝ) (x : ℝ) (h0 : m x ≠ 0) (h : Real.log (m x) ≤ Real.log a) :
    variableDilationPotential c m x = -((Real.log a + Real.log b) / 2) := by
  rw [variableDilationPotential, if_neg h0, c.eq_mid _ h]

/-- For `m = exp` and `x > log b`, `φ_{D,t}(x, ξ) = (x, ξ - t dx)`.
Catalogue: rt-con-variable-dilation-hamiltonian-flow-standard-lagrangian. -/
theorem variableDilationFlow_exp_of_gt {a b : ℝ} (c : CutoffProfile (Real.log a) (Real.log b))
    (x : ℝ) (hx : Real.log b < x) (t : ℝ) (ξ : ℝ →L[ℝ] ℝ) :
    variableDilationFlow c Real.exp t (⟨x, ξ⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ) =
      ⟨x, ξ - t • ContinuousLinearMap.id ℝ ℝ⟩ := by
  have hpot : variableDilationPotential c Real.exp =ᶠ[𝓝 x] -id := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    show variableDilationPotential c Real.exp y = -y
    rw [variableDilationPotential, if_neg (Real.exp_pos y).ne', Real.log_exp,
      c.eq_self _ (le_of_lt hy)]
  have h2 := ((hasFDerivAt_id (𝕜 := ℝ) x).neg).congr_of_eventuallyEq hpot
  have key : ξ + t • -ContinuousLinearMap.id ℝ ℝ = ξ - t • ContinuousLinearMap.id ℝ ℝ := by
    module
  simp only [variableDilationFlow, mfderiv_eq_fderiv, h2.fderiv]
  exact congrArg (fun f : ℝ →L[ℝ] ℝ => (⟨x, f⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ)) key

/-- Over `m ≥ b`, `φ_{D,t}` moves `Γ_{d log m}` to `(1 - t) Γ_{d log m}` (`m = exp`).
Catalogue: rt-con-variable-dilation-hamiltonian-flow-standard-lagrangian. -/
theorem variableDilationFlow_graph_of_gt {a b : ℝ} (c : CutoffProfile (Real.log a) (Real.log b))
    (x : ℝ) (hx : Real.log b < x) (t : ℝ) :
    variableDilationFlow c Real.exp t
        (⟨x, ContinuousLinearMap.id ℝ ℝ⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ) =
      ⟨x, (1 - t) • ContinuousLinearMap.id ℝ ℝ⟩ := by
  have key : (ContinuousLinearMap.id ℝ ℝ - t • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) =
      (1 - t) • ContinuousLinearMap.id ℝ ℝ := by module
  exact (variableDilationFlow_exp_of_gt c x hx t _).trans
    (congrArg (fun f : ℝ →L[ℝ] ℝ => (⟨x, f⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ)) key)

/-- Over `m < a`, `φ_{D,t}` fixes `Γ_{d log m}` (`m = exp`).
Catalogue: rt-con-variable-dilation-hamiltonian-flow-standard-lagrangian. -/
theorem variableDilationFlow_exp_of_lt {a b : ℝ} (c : CutoffProfile (Real.log a) (Real.log b))
    (x : ℝ) (hx : x < Real.log a) (t : ℝ) :
    variableDilationFlow c Real.exp t
        (⟨x, ContinuousLinearMap.id ℝ ℝ⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ) =
      ⟨x, ContinuousLinearMap.id ℝ ℝ⟩ := by
  have hpot : variableDilationPotential c Real.exp =ᶠ[𝓝 x]
      fun _ => -((Real.log a + Real.log b) / 2) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [variableDilationPotential, if_neg (Real.exp_pos y).ne', Real.log_exp,
      c.eq_mid _ (le_of_lt hy)]
  have h2 := (hasFDerivAt_const (𝕜 := ℝ) (-((Real.log a + Real.log b) / 2)) x).congr_of_eventuallyEq
    hpot
  have key : ContinuousLinearMap.id ℝ ℝ + t • (0 : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.id ℝ ℝ := by
    simp
  simp only [variableDilationFlow, mfderiv_eq_fderiv, h2.fderiv]
  exact congrArg (fun f : ℝ →L[ℝ] ℝ => (⟨x, f⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ)) key

section Collection

variable (g : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x ≃ₗ[ℝ] (TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ))

/-- One Lagrangian, without geodesic flow: over `m_i > b_i` the perturbed Lagrangian is the dilation
`σ_i L_i`, `σ_i = 1 - s_i`.
Catalogue: rt-con-perturbation-collection-standard-lagrangians-good-position. -/
theorem perturbedStandardLagrangian_exp {d : ℕ} (P : PerturbationParameters d) (i : ZMod (d + 1))
    (x : ℝ) (hx : Real.log (P.b i) < x) :
    (⟨x, (1 - P.s i) • ContinuousLinearMap.id ℝ ℝ⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ) ∈
      perturbedStandardLagrangian g P (fun _ => Real.exp) (fun _ q => q) i :=
  ⟨_, ⟨⟨x, ContinuousLinearMap.id ℝ ℝ⟩, mem_standardLagrangian_id_exp x,
    variableDilationFlow_graph_of_gt (P.dilation i) x hx (P.s i)⟩, rfl⟩

/-- Degenerate: `m_i ≡ 0` gives an empty perturbed Lagrangian.
Catalogue: rt-con-perturbation-collection-standard-lagrangians-good-position. -/
theorem notMem_perturbedStandardLagrangian_zero {d : ℕ} (P : PerturbationParameters d)
    (γ : ℝ → CotangentBundle 𝓘(ℝ, ℝ) ℝ → CotangentBundle 𝓘(ℝ, ℝ) ℝ) (i : ZMod (d + 1))
    (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    p ∉ perturbedStandardLagrangian g P (fun _ _ => 0) γ i := by
  rintro ⟨_, ⟨_, ⟨hz, -⟩, -⟩, -⟩
  exact lt_irrefl (0 : ℝ) hz

/-- Without the second step (`δ = 0`) the dilations are composed: for `m = exp` the covector
`(x, (1 - s₁ - s₂) dx)` lies on the perturbed Lagrangian past both `log b`'s.
Catalogue: rt-con-third-perturbation-step-multiple-standard-lagrangians. -/
theorem threeStepPerturbation_exp {a₁ b₁ a₂ b₂ : ℝ}
    (c₁ : CutoffProfile (Real.log a₁) (Real.log b₁))
    (c₂ : CutoffProfile (Real.log a₂) (Real.log b₂))
    (s₁ s₂ κ : ℝ) (b : ConicalCutoff) (x : ℝ) (h₁ : Real.log b₁ < x) (h₂ : Real.log b₂ < x) :
    (⟨x, (1 - s₁ - s₂) • ContinuousLinearMap.id ℝ ℝ⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ) ∈
      threeStepPerturbation 𝓘(ℝ, ℝ) g (id : ℝ → ℝ) Real.exp c₁ s₁ b κ 0 c₂ s₂ := by
  have key : (1 - s₁) • ContinuousLinearMap.id ℝ ℝ - s₂ • ContinuousLinearMap.id ℝ ℝ =
      (1 - s₁ - s₂) • ContinuousLinearMap.id ℝ ℝ := (sub_smul _ _ _).symm
  refine ⟨⟨x, (1 - s₁) • ContinuousLinearMap.id ℝ ℝ⟩, ⟨_, ⟨⟨x, ContinuousLinearMap.id ℝ ℝ⟩,
    mem_standardLagrangian_id_exp x, variableDilationFlow_graph_of_gt c₁ x h₁ s₁⟩,
    (rescaledGeodesicFlow_zero g b κ Real.exp _ _).2 rfl⟩, ?_⟩
  exact (variableDilationFlow_exp_of_gt c₂ x h₂ s₂ _).trans
    (congrArg (fun f : ℝ →L[ℝ] ℝ => (⟨x, f⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ)) key)

/-- Degenerate: `m ≡ 0` gives an empty three-step perturbation.
Catalogue: rt-con-third-perturbation-step-multiple-standard-lagrangians. -/
theorem notMem_threeStepPerturbation_zero {a₁ b₁ a₂ b₂ : ℝ}
    (c₁ : CutoffProfile (Real.log a₁) (Real.log b₁))
    (c₂ : CutoffProfile (Real.log a₂) (Real.log b₂))
    (s₁ s₂ κ δ : ℝ) (b : ConicalCutoff) (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    p ∉ threeStepPerturbation 𝓘(ℝ, ℝ) g (id : ℝ → ℝ) (fun _ => 0) c₁ s₁ b κ δ c₂ s₂ := by
  rintro ⟨_, ⟨_, ⟨_, ⟨hz, -⟩, -⟩, -⟩, -⟩
  exact lt_irrefl (0 : ℝ) hz

end Collection

section Hamiltonian

/-- **The variable dilation flow is a Hamiltonian flow**, that of `-D_{a,b}`. -/
theorem variableDilationFlow_mem_hamiltonianFlow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {a b : ℝ}
    (c : CutoffProfile (Real.log a) (Real.log b)) (m : M → ℝ) (t : ℝ) {p : CotangentBundle I M}
    (h : MDifferentiableAt I 𝓘(ℝ, ℝ) (variableDilationPotential c m) p.proj) :
    (p, variableDilationFlow c m t p) ∈
      hamiltonianFlow I (fun q => -variableDilationPotential c m q.proj) t := by
  have h1 : ∀ ξ D : E →L[ℝ] ℝ, ξ + t • D = ξ - t • -D := fun ξ D => by
    rw [smul_neg, sub_neg_eq_add]
  have h2 : variableDilationFlow c m t p = ⟨p.proj, _⟩ :=
    congrArg (Bundle.TotalSpace.mk p.proj) (h1 p.2 _)
  rw [h2]
  exact mem_hamiltonianFlow_comp_proj h.hasMFDerivAt.neg p.2 t

/-- **The cutoff flow is a Hamiltonian flow**, that of `G_{k,ℓ}`, for a Euclidean space. -/
theorem cutoffFlow_mem_hamiltonianFlow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {k ℓ : ℝ} (c : CutoffProfile k ℓ) (t : ℝ) (p : CotangentBundle 𝓘(ℝ, E) E) :
    (p, cutoffFlow flatMetric c flatGeodesicFlow t p) ∈
      hamiltonianFlow 𝓘(ℝ, E) (cutoffHamiltonian flatMetric c) t := by
  refine (mem_hamiltonianFlow_comp_covectorNorm_iff c.toFun).2 (Prod.ext ?_ rfl)
  unfold cutoffFlow
  rw [covectorNorm_flatMetric p.proj (toPair p).2]
  refine congrArg (fun v => (toPair p).1 + v) ?_
  rw [smul_smul, smul_smul]
  congr 1
  ring

end Hamiltonian

section Rescaled

/-- `h_κ` has the derivative `(-1 + √(1 + 4r²κ))/(2r)`. -/
theorem hasDerivAt_rescaledGeodesicRadius {κ : ℝ} (hκ : 0 ≤ κ) (r : ℝ) :
    HasDerivAt (rescaledGeodesicRadius κ) ((-1 + √(1 + 4 * r ^ 2 * κ)) / (2 * r)) r :=
  hasDerivAt_integral_neg_one_add_sqrt_div hκ r

/-- For `m = exp (a x + u(y))` on the plane the Hamiltonian does not depend on `x`, and the flow
preserves the `x`-component of covectors. -/
theorem rescaledGeodesicFlow_momentum (c : ConicalCutoff) (κ a t : ℝ) (u : ℝ → ℝ)
    {p q : CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}
    (h : (p, q) ∈ rescaledGeodesicFlow flatMetric c κ
      (fun x => Real.exp (a * x 0 + u (x 1))) t) :
    (toPair q).2 (EuclideanSpace.single 0 1) = (toPair p).2 (EuclideanSpace.single 0 1) := by
  refine apply_eq_of_mem_hamiltonianFlow (fun x ξ s => ?_) h
  have h1 : ∀ x : EuclideanSpace ℝ (Fin 2), fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) =>
      Real.log (Real.exp (a * y 0 + u (y 1)))) (x + s • EuclideanSpace.single 0 1) =
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) =>
      Real.log (Real.exp (a * y 0 + u (y 1)))) x := by
    intro x
    rw [← fderiv_comp_add_right]
    have h2 : (fun y : EuclideanSpace ℝ (Fin 2) => Real.log (Real.exp
        (a * (y + s • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) 0 +
          u ((y + s • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) 1)))) =
        fun y => Real.log (Real.exp (a * y 0 + u (y 1))) + a * s := by
      funext y
      simp
      ring
    rw [h2, fderiv_add_const]
  have h3 : (truncatedLogGraph flatMetric c (fun x : EuclideanSpace ℝ (Fin 2) =>
      Real.exp (a * x 0 + u (x 1))) (x + s • EuclideanSpace.single 0 1) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) = truncatedLogGraph flatMetric c
        (fun x : EuclideanSpace ℝ (Fin 2) => Real.exp (a * x 0 + u (x 1))) x := by
    simp only [truncatedLogGraph, mfderiv_eq_fderiv]
    exact congrArg (fun η : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ =>
      (1 - c.bump (CotangentSpace.covectorNorm (flatMetric x) η)) • η) (h1 x)
  exact congrArg (fun η : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => rescaledGeodesicRadius κ
    (CotangentSpace.covectorNorm (flatMetric x) (ξ - η))) h3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- For `m = 1` the graph `Z` is zero. -/
theorem truncatedLogGraph_const (g : ∀ x : E, TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℝ]
    (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)) (c : ConicalCutoff) (x : E) :
    truncatedLogGraph g c (fun _ => 1) x = (0 : E →L[ℝ] ℝ) := by
  have h : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun _ : E => Real.log 1) x : E →L[ℝ] ℝ) = 0 := mfderiv_const
  exact (congrArg (fun η : E →L[ℝ] ℝ => (1 - c.bump (CotangentSpace.covectorNorm (g x) η)) • η)
    h).trans (smul_zero (A := E →L[ℝ] ℝ) _)

/-- On a Euclidean space and for `m = 1` the rescaled geodesic flow moves the base point of `ξ` in
the direction of `ξ` with the speed `h_κ' |ξ|`. -/
theorem mem_rescaledGeodesicFlow_one_iff (c : ConicalCutoff) {κ : ℝ} (hκ : 0 ≤ κ) (t : ℝ)
    {p q : CotangentBundle 𝓘(ℝ, E) E} :
    (p, q) ∈ rescaledGeodesicFlow flatMetric c κ (fun _ => 1) t ↔
      toPair q = ((toPair p).1 + t • ((-1 + √(1 + 4 * ‖(toPair p).2‖ ^ 2 * κ)) /
        (2 * ‖(toPair p).2‖) / ‖(toPair p).2‖) • (InnerProductSpace.toDual ℝ E).symm (toPair p).2,
        (toPair p).2) := by
  have h1 : rescaledGeodesicHamiltonian (flatMetric (E := E)) c κ (fun _ => 1) = fun r =>
      rescaledGeodesicRadius κ (CotangentSpace.covectorNorm (flatMetric r.proj) r.2) := by
    funext r
    unfold rescaledGeodesicHamiltonian
    rw [truncatedLogGraph_const]
    exact congrArg (fun η : E →L[ℝ] ℝ => rescaledGeodesicRadius κ
      (CotangentSpace.covectorNorm (flatMetric r.proj) η)) (sub_zero (toPair r).2)
  unfold rescaledGeodesicFlow
  rw [h1, mem_hamiltonianFlow_comp_covectorNorm_iff,
    (hasDerivAt_rescaledGeodesicRadius hκ _).deriv]

omit [CompleteSpace E] in
/-- For `m = 1` the variable dilation does nothing. -/
theorem variableDilationFlow_one {a b : ℝ} (c : CutoffProfile (Real.log a) (Real.log b)) (s : ℝ)
    (p : CotangentBundle 𝓘(ℝ, E) E) : variableDilationFlow c (fun _ => 1) s p = p := by
  have h : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (variableDilationPotential c fun _ : E => 1) p.proj :
      E →L[ℝ] ℝ) = 0 := mfderiv_const
  refine congrArg (Bundle.TotalSpace.mk p.proj) ?_
  have h1 : ∀ η : E →L[ℝ] ℝ, η + s • (0 : E →L[ℝ] ℝ) = η := fun η => by simp
  exact (congrArg (fun η : E →L[ℝ] ℝ => (toPair p).2 + s • η) h).trans (h1 _)

omit [CompleteSpace E] in
/-- The standard Lagrangian of a point is its cotangent space. -/
theorem standardLagrangian_point (x : E) :
    standardLagrangian 𝓘(ℝ, E) 𝓘(ℝ, Fin 0 → ℝ) (fun _ : Fin 0 → ℝ => x) (fun _ => 1) =
      {p | p.proj = x} := by
  ext p
  constructor
  · rintro ⟨-, a, ha, -⟩
    exact ha.symm
  · intro h
    refine ⟨one_pos, 0, h.symm, fun v => ?_⟩
    have hv : v = 0 := funext fun i => Fin.elim0 i
    rw [hv, map_zero]
    exact ContinuousLinearMap.map_zero (_ : E →L[ℝ] ℝ)

/-- **The perturbation of the cotangent space of a point** of a Euclidean space is the graph of the
differential of `-log (κ - |x|²) / 2` over the ball of radius `√κ`. -/
theorem threeStepPerturbation_point {a₁ b₁ a₂ b₂ κ : ℝ} (hκ : 0 < κ)
    (c₁ : CutoffProfile (Real.log a₁) (Real.log b₁)) (s₁ : ℝ) (b : ConicalCutoff)
    (c₂ : CutoffProfile (Real.log a₂) (Real.log b₂)) (s₂ : ℝ) (p : CotangentBundle 𝓘(ℝ, E) E) :
    p ∈ threeStepPerturbation 𝓘(ℝ, Fin 0 → ℝ) flatMetric (fun _ : Fin 0 → ℝ => (0 : E))
        (fun _ => 1) c₁ s₁ b κ 1 c₂ s₂ ↔
      ‖p.proj‖ ^ 2 < κ ∧
        (InnerProductSpace.toDual ℝ E).symm (toPair p).2 = (κ - ‖p.proj‖ ^ 2)⁻¹ • p.proj := by
  have h1 : p ∈ threeStepPerturbation 𝓘(ℝ, Fin 0 → ℝ) flatMetric (fun _ : Fin 0 → ℝ => (0 : E))
      (fun _ => 1) c₁ s₁ b κ 1 c₂ s₂ ↔ ∃ r : CotangentBundle 𝓘(ℝ, E) E, r.proj = 0 ∧
        (r, p) ∈ rescaledGeodesicFlow flatMetric b κ (fun _ => 1) 1 := by
    unfold threeStepPerturbation
    rw [standardLagrangian_point]
    simp only [variableDilationFlow_one, image_id']
    rfl
  have h2 : ∀ (x : E) (ξ : E →L[ℝ] ℝ), x = ((-1 + √(1 + 4 * ‖ξ‖ ^ 2 * κ)) / (2 * ‖ξ‖) / ‖ξ‖) •
      (InnerProductSpace.toDual ℝ E).symm ξ ↔ ‖x‖ ^ 2 < κ ∧
        (InnerProductSpace.toDual ℝ E).symm ξ = (κ - ‖x‖ ^ 2)⁻¹ • x := fun x ξ => by
    rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E).symm ξ]
    exact eq_radius_smul_iff hκ
  refine h1.trans (Iff.trans ⟨?_, fun h => ⟨ofPair (0, (toPair p).2), rfl, ?_⟩⟩
    (h2 p.proj (toPair p).2))
  · rintro ⟨r, hr, h⟩
    have h3 := (mem_rescaledGeodesicFlow_one_iff b hκ.le 1).1 h
    have h4 : (toPair p).2 = (toPair r).2 := (Prod.ext_iff.1 h3).2
    refine (Prod.ext_iff.1 h3).1.trans ?_
    rw [h4]
    change r.proj + _ = _
    rw [hr, zero_add, one_smul]
  · refine (mem_rescaledGeodesicFlow_one_iff b hκ.le 1).2 (Prod.ext (h.trans ?_) rfl)
    change _ = (0 : E) + _
    rw [zero_add, one_smul]

/-- For `m = exp (a x + u(y))` on the plane every covector of `L_{Y,m}` has the `x`-component `a`,
and so has every covector of its perturbation by the rescaled geodesic flow. -/
theorem threeStepPerturbation_momentum {a₁ b₁ a₂ b₂ : ℝ}
    (c₁ : CutoffProfile (Real.log a₁) (Real.log b₁))
    (c₂ : CutoffProfile (Real.log a₂) (Real.log b₂))
    (b : ConicalCutoff) (κ δ a : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    {p : CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}
    (h : p ∈ threeStepPerturbation 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) flatMetric id
      (fun x : EuclideanSpace ℝ (Fin 2) => Real.exp (a * x 0 + u (x 1))) c₁ 0 b κ δ c₂ 0) :
    (toPair p).2 (EuclideanSpace.single 0 1) = a := by
  have h0 : ∀ {a b : ℝ} (c : CutoffProfile (Real.log a) (Real.log b))
      (m : EuclideanSpace ℝ (Fin 2) → ℝ)
      (r : CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))),
      variableDilationFlow c m 0 r = r := by
    intro a b c m r
    have h1 : ∀ η θ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ, η + (0 : ℝ) • θ = η := fun η θ => by simp
    exact congrArg (Bundle.TotalSpace.mk r.proj) (h1 (toPair r).2 _)
  have h1 : ∀ x : EuclideanSpace ℝ (Fin 2), fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) =>
      Real.log (Real.exp (a * y 0 + u (y 1)))) x (EuclideanSpace.single 0 1) = a := by
    intro x
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) =>
        Real.log (Real.exp (a * y 0 + u (y 1))))
        (a • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          deriv u (x 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
      simp only [Real.log_exp]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul a).add
        ((hu (x 1)).hasDerivAt.comp_hasFDerivAt x
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt)
    rw [h2.fderiv]
    simp
  obtain ⟨q, ⟨r, ⟨r', ⟨-, y, hy, hr⟩, rfl⟩, hq⟩, rfl⟩ := h
  rw [h0, rescaledGeodesicFlow_momentum b κ a δ u hq, h0]
  have h2 := hr (EuclideanSpace.single 0 1)
  rw [mfderiv_id] at h2
  have h3 := h1 r'.proj
  rw [← mfderiv_eq_fderiv] at h3
  refine (sub_eq_zero.1 ?_).trans h3
  exact h2

end Rescaled

section GoodPosition

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g : ∀ x : M, TangentSpace I x ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ)}
  {γ : ℝ → CotangentBundle I M → CotangentBundle I M}

/-- The geodesic times of good-position data are positive (they lie in a fringed set).
Catalogue: rt-con-perturbation-collection-standard-lagrangians-good-position. -/
theorem goodPositionData_δ_pos {d : ℕ} {m : ZMod (d + 1) → M → ℝ} (P : GoodPositionData g γ m)
    (i : ZMod (d + 1)) : 0 < P.δ i := by
  have hF := P.isFringedSet
  have hm := P.δ_mem
  cases d with
  | zero =>
    obtain ⟨r, -, hR⟩ := hF
    rw [hR] at hm
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [hi]
    exact hm.1
  | succ d =>
    obtain ⟨hpos, -⟩ := hF
    exact hpos _ hm i

/-- Two Lagrangians with a common point at infinity get different geodesic times.
Catalogue: rt-con-perturbation-collection-standard-lagrangians-good-position. -/
theorem goodPositionData_δ_ne {d : ℕ} {m : ZMod (d + 1) → M → ℝ} (P : GoodPositionData g γ m)
    {i j : ZMod (d + 1)} (hij : i ≠ j) {hg : IsRiemannianMetric g} {q : CotangentBundle I M}
    (hi : q ∈ boundaryAtInfinity hg (standardLagrangian I I id (m i)))
    (hj : q ∈ boundaryAtInfinity hg (standardLagrangian I I id (m j))) : P.δ i ≠ P.δ j :=
  fun h => disjoint_left.1 (P.separates P.δ P.δ_mem i j hij) ⟨q, hi, rfl⟩ ⟨q, hj, by rw [h]⟩

end General

/-- The defining function `xⁿ` of the complement of the half-line `x > 0`. -/
def halfLinePow (n : ℕ) (x : ℝ) : ℝ := max x 0 ^ n

theorem halfLinePow_pos_iff {n : ℕ} (hn : n ≠ 0) {x : ℝ} : 0 < halfLinePow n x ↔ 0 < x := by
  refine ⟨fun h => ?_, fun h => pow_pos (lt_max_of_lt_left h) n⟩
  by_contra h1
  rw [halfLinePow, max_eq_right (not_lt.1 h1), zero_pow hn] at h
  exact lt_irrefl 0 h

theorem hasFDerivAt_log_halfLinePow (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasFDerivAt (fun y => Real.log (halfLinePow n y)) ((n / x) • ContinuousLinearMap.id ℝ ℝ) x := by
  have h1 : HasDerivAt (fun y => Real.log (halfLinePow n y)) (n / x) x := by
    refine (((Real.hasDerivAt_log hx.ne').const_mul (n : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [halfLinePow, max_eq_left hy.le, Real.log_pow]
  refine h1.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
  simp

theorem standardLagrangian_halfLinePow {n : ℕ} (hn : n ≠ 0) :
    standardLagrangian 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id (halfLinePow n) = halfLineGraph n := by
  ext p
  let D : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun y => Real.log (halfLinePow n y)) p.proj
  have h1 : 0 < p.proj → D = (n / p.proj) • ContinuousLinearMap.id ℝ ℝ := fun hx =>
    mfderiv_eq_fderiv.trans (hasFDerivAt_log_halfLinePow n hx).fderiv
  constructor
  · rintro ⟨h2, y, hy, h3⟩
    have hx := (halfLinePow_pos_iff hn).1 h2
    refine ⟨hx, ?_⟩
    have h4 := h3 (1 : ℝ)
    rw [mfderiv_id] at h4
    have h5 : (toPair p).2 1 - D 1 = 0 := h4
    rw [h1 hx] at h5
    refine (sub_eq_zero.1 h5).trans ?_
    simp
  · rintro ⟨hx, h2⟩
    refine ⟨(halfLinePow_pos_iff hn).2 hx, p.proj, rfl, fun v => ?_⟩
    have h3 : (toPair p).2 = D := by
      rw [h1 hx]
      refine ContinuousLinearMap.ext_ring (h2.trans ?_)
      simp
    exact DFunLike.congr_fun (sub_eq_zero.2 h3 : (toPair p).2 - D = 0) _

/-- A smooth cutoff profile on `[k, ℓ]`, for any `k < ℓ`. -/
def cutoffProfile (k ℓ : ℝ) (h : k < ℓ) : CutoffProfile k ℓ where
  toFun := cutoffIdentity k ℓ
  lt := h
  monotone := monotone_cutoffIdentity h
  contDiff := contDiff_cutoffIdentity k ℓ
  eq_self _ hr := cutoffIdentity_of_ge h hr
  eq_mid _ hr := cutoffIdentity_of_le_middle h (by linarith)

/-- The fringed set `{0 < x₁ < x₀ < 1}`. -/
def triangle : Set (Fin 2 → ℝ) := {x | 0 < x 1 ∧ x 1 < x 0 ∧ x 0 < 1}

theorem isFringedSet_triangle : IsFringedSet 1 triangle := by
  refine ⟨?_, ?_, ⟨1, one_pos, ?_⟩, ?_⟩
  · rintro x ⟨h1, h2, -⟩ i
    fin_cases i
    · exact h1.trans h2
    · exact h1
  · have c0 : Continuous fun x : Fin 2 → ℝ => x 0 := continuous_apply 0
    have c1 : Continuous fun x : Fin 2 → ℝ => x 1 := continuous_apply 1
    exact (isOpen_lt continuous_const c1).inter ((isOpen_lt c1 c0).inter
      (isOpen_lt c0 continuous_const))
  · ext y
    constructor
    · rintro ⟨x, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨h1.trans h2, h3⟩
    · rintro ⟨h0, h1⟩
      refine ⟨Fin.snoc y (y 0 / 2), ⟨?_, ?_, ?_⟩, Fin.init_snoc _ _⟩
      · simp [Fin.snoc]; linarith
      · simp [Fin.snoc]; linarith
      · simpa [Fin.snoc] using h1
  · rintro x ⟨-, h2, h3⟩ t ht htx
    refine ⟨?_, ?_, ?_⟩
    · simpa [Function.update] using ht
    · have : t < x 0 := htx.trans h2
      simpa [Function.update] using this
    · simpa [Function.update] using h3

/-- The exponents `2, 1` of the defining functions `x²` and `x`. -/
def halfLineExponent (i : ZMod 2) : ℕ := if i = 0 then 2 else 1

/-- Parameters for the defining functions `x²` and `x` of the half-line: the geodesic times are
`1/2` and `1/4`, and no dilation is needed. -/
def halfLineParameters : PerturbationParameters 1 where
  a _ := 1
  b _ := 2
  k _ := 2
  ℓ _ := 3
  s _ := 0
  η _ := 4
  δ i := if i = 0 then 1 / 2 else 1 / 4
  dilation _ := cutoffProfile _ _ (Real.log_lt_log one_pos one_lt_two)
  cutoff _ := cutoffProfile 2 3 (by norm_num)
  a_pos _ := one_pos
  a_lt_b _ := one_lt_two
  b_lt_η _ := by norm_num
  k_pos _ := two_pos
  s_lt_one _ := one_pos

theorem halfLineExponent_ne_zero (i : ZMod 2) : halfLineExponent i ≠ 0 := by
  unfold halfLineExponent
  split_ifs <;> norm_num

/-- The perturbed Lagrangians are the curves `x = n/u + δ c'(u)`, `u > 0`. -/
theorem of_mem_perturbedStandardLagrangian_halfLine {i : ZMod 2} {q : CotangentBundle 𝓘(ℝ, ℝ) ℝ}
    (h : q ∈ perturbedStandardLagrangian flatMetric halfLineParameters
      (fun i => halfLinePow (halfLineExponent i)) flatGeodesicFlow i) :
    0 < coeff q ∧ q.proj = halfLineExponent i / coeff q +
      deriv (cutoffIdentity 2 3) (coeff q) * halfLineParameters.δ i := by
  have hn := halfLineExponent_ne_zero i
  obtain ⟨r, ⟨p, hp, rfl⟩, rfl⟩ := h
  rw [standardLagrangian_halfLinePow hn] at hp
  have h1 : variableDilationFlow (halfLineParameters.dilation i) (halfLinePow (halfLineExponent i))
      (halfLineParameters.s i) p = p := by
    have h2 : ∀ η θ : ℝ →L[ℝ] ℝ, η + (0 : ℝ) • θ = η := fun η θ => by simp
    exact congrArg (Bundle.TotalSpace.mk p.proj) (h2 (toPair p).2 _)
  have h3 : 0 < coeff p := hp.2 ▸ div_pos (by positivity) hp.1
  rw [h1]
  unfold cutoffFlow
  rw [covectorNorm_eq_abs_coeff, coeff_flatGeodesicFlow, proj_flatGeodesicFlow, abs_of_pos h3,
    inv_mul_cancel₀ h3.ne', mul_one]
  refine ⟨h3, congrArg₂ (· + ·) ?_ rfl⟩
  rw [hp.2, div_div_cancel₀ (by positivity)]

/-- **Example**: the standard Lagrangians of the half-line for the defining functions `x²` and `x`,
the curves `x u = 2` and `x u = 1`, which have the same point at infinity. They are in good position
after the geodesic flow for the times `δ₀ > δ₁`. -/
def goodPositionHalfLines :
    GoodPositionData flatMetric flatGeodesicFlow fun i => halfLinePow (halfLineExponent i) where
  toPerturbationParameters := halfLineParameters
  isNormalizedGeodesicFlow := isNormalizedGeodesicFlow_flatMetric_iff.2 rfl
  isDefiningFunction i :=
    ⟨fun x => by unfold halfLinePow; positivity, rfl, by unfold halfLinePow; fun_prop⟩
  contMDiffOn i := by
    rw [contMDiffOn_iff_contDiffOn]
    refine (contDiff_id.pow (halfLineExponent i)).contDiffOn.congr fun x hx => ?_
    rw [halfLinePow, max_eq_left ((halfLinePow_pos_iff (halfLineExponent_ne_zero i)).1 hx).le]
    rfl
  R := triangle
  isFringedSet := isFringedSet_triangle
  separates δ' hδ i j hij := by
    have h1 : δ' i ≠ δ' j := by
      obtain ⟨-, h1, -⟩ := hδ
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h1.ne'
      · exact h1.ne
      · exact absurd rfl hij
    rw [standardLagrangian_halfLinePow (halfLineExponent_ne_zero i),
      standardLagrangian_halfLinePow (halfLineExponent_ne_zero j),
      boundaryAtInfinity_halfLineGraph (by exact_mod_cast (halfLineExponent_ne_zero i).bot_lt),
      boundaryAtInfinity_halfLineGraph (by exact_mod_cast (halfLineExponent_ne_zero j).bot_lt),
      image_singleton, image_singleton, disjoint_singleton]
    intro h2
    have h3 := congrArg Bundle.TotalSpace.proj h2
    simp only [proj_flatGeodesicFlow, proj_covector, coeff_covector] at h3
    exact h1 (by simpa using h3)
  δ_mem := by
    change (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    norm_num
  h := 1
  h_pos := one_pos
  h_lt_k _ := one_lt_two
  length_lt_k i x hx := by
    have h0 : 4 ≤ halfLinePow (halfLineExponent i) x := hx
    have hx0 : 0 < x := (halfLinePow_pos_iff (halfLineExponent_ne_zero i)).1 (by linarith)
    let D : ℝ →L[ℝ] ℝ :=
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun y => Real.log (halfLinePow (halfLineExponent i) y)) x
    have hD : D = (halfLineExponent i / x) • ContinuousLinearMap.id ℝ ℝ :=
      mfderiv_eq_fderiv.trans (hasFDerivAt_log_halfLinePow _ hx0).fderiv
    change CotangentSpace.covectorNorm (flatMetric x) ((1 - (0 : ℝ)) • D) < 2
    refine (covectorNorm_eq_abs_coeff ⟨x, (1 - (0 : ℝ)) • D⟩).trans_lt ?_
    have h1 : coeff ⟨x, (1 - (0 : ℝ)) • D⟩ = halfLineExponent i / x := by
      change (1 - (0 : ℝ)) * D 1 = _
      rw [hD]
      simp
    rw [h1, abs_of_nonneg (by positivity), div_lt_iff₀ hx0]
    rw [halfLinePow, max_eq_left hx0.le] at h0
    fin_cases i
    · change 4 ≤ x ^ 2 at h0
      change ((2 : ℕ) : ℝ) < 2 * x
      push_cast
      nlinarith
    · change 4 ≤ x ^ 1 at h0
      change ((1 : ℕ) : ℝ) < 2 * x
      push_cast
      linarith
  inter_subset i j hij := by
    rintro q ⟨hi, hj⟩
    exfalso
    wlog h : i = 0 generalizing i j
    · refine this j i hij.symm hj hi ?_
      fin_cases i
      · exact absurd rfl h
      · fin_cases j
        · rfl
        · exact absurd rfl hij
    have h' : j = 1 := by
      subst h
      fin_cases j
      · exact absurd rfl hij
      · rfl
    subst h h'
    obtain ⟨hu, h1⟩ := of_mem_perturbedStandardLagrangian_halfLine hi
    obtain ⟨-, h2⟩ := of_mem_perturbedStandardLagrangian_halfLine hj
    have h3 : (2 : ℝ) / coeff q + deriv (cutoffIdentity 2 3) (coeff q) * (1 / 2) =
        1 / coeff q + deriv (cutoffIdentity 2 3) (coeff q) * (1 / 4) := by
      have h4 := h1.symm.trans h2
      simpa [halfLineExponent, halfLineParameters] using h4
    have h4 : 0 ≤ deriv (cutoffIdentity 2 3) (coeff q) :=
      (monotone_cutoffIdentity (by norm_num)).deriv_nonneg
    have h5 : 0 < 1 / coeff q := by positivity
    have h6 : (2 : ℝ) / coeff q = 2 * (1 / coeff q) := by ring
    rw [h6] at h3
    linarith

/-- The half-line has the same point at infinity for the defining functions `x²` and `x`, so the two
Lagrangians are not in good position when they are moved for the same time.
Catalogue: rt-con-perturbation-collection-standard-lagrangians-good-position. -/
theorem goodPositionData_halfLines_δ_ne
    {γ : ℝ → CotangentBundle 𝓘(ℝ, ℝ) ℝ → CotangentBundle 𝓘(ℝ, ℝ) ℝ}
    (P : GoodPositionData flatMetric γ fun i => halfLinePow (halfLineExponent i)) :
    P.δ 0 ≠ P.δ 1 := by
  have h : ∀ i : ZMod 2, covector 0 1 ∈ boundaryAtInfinity isRiemannianMetric_flatMetric
      (standardLagrangian 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id (halfLinePow (halfLineExponent i))) := fun i => by
    rw [standardLagrangian_halfLinePow (halfLineExponent_ne_zero i),
      boundaryAtInfinity_halfLineGraph (by exact_mod_cast (halfLineExponent_ne_zero i).bot_lt)]
    rfl
  exact goodPositionData_δ_ne P (by decide) (h 0) (h 1)

/-- **Two copies of one unbounded Lagrangian** are not in good position when they are moved for the
same time.
Catalogue: rt-con-perturbation-collection-standard-lagrangians-good-position. -/
theorem goodPositionData_copies_δ_ne
    {γ : ℝ → CotangentBundle 𝓘(ℝ, ℝ) ℝ → CotangentBundle 𝓘(ℝ, ℝ) ℝ}
    (P : GoodPositionData flatMetric γ fun (_ : ZMod (1 + 1)) x => max x 0) : P.δ 0 ≠ P.δ 1 := by
  have h1 : standardLagrangian 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id (fun x => max x 0) = halfLineGraph 1 := by
    have h2 := standardLagrangian_halfLinePow one_ne_zero
    rw [Nat.cast_one] at h2
    rw [← h2]
    congr 1
    funext x
    exact (pow_one _).symm
  have h2 : covector 0 1 ∈ boundaryAtInfinity isRiemannianMetric_flatMetric
      (standardLagrangian 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id fun x => max x 0) := by
    rw [h1, boundaryAtInfinity_halfLineGraph one_pos]
    rfl
  exact goodPositionData_δ_ne P (by decide) h2 h2

end GoodPosition

section Interval

open LineBrane

/-- **Example**: the standard brane of the interval from `0` to `1`, for the defining function
`|x (1 - x)|` of its boundary. The Lagrangian is the graph of `(1 - 2x)/(x (1 - x)) dx` over the
interval, with the canonical grading; the local system is constant. -/
def standardBraneInterval : StandardBrane 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ Real.sigmoid intervalFunction
    background 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) where
  toLagrangianBrane := intervalBrane
  isSmoothEmbedding_j := isSmoothEmbedding_sigmoid
  isDefiningFunction :=
    ⟨fun _ => abs_nonneg _, preimage_intervalFunction_zero, continuous_intervalFunction⟩
  contMDiffOn := contMDiffOn_intervalFunction
  range_eq := range_curve_intervalCurve
  localSystem := constantSystem ℝ (TopCat.of ℝ)

/-- **A function that jumps** from `1` on the interval to `0` at its end points defines no standard
brane: its standard Lagrangian is an open segment of the zero section, which is not closed. -/
theorem isEmpty_standardBrane_jump : IsEmpty (StandardBrane 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ Real.sigmoid jump
    background 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) :=
  ⟨fun B => not_isClosed_jump (B.range_eq.subst (motive := IsClosed) B.isClosed_range)⟩

end Interval

section Perturbation

/-- **Example**: the translates of the standard Lagrangian of an interval are a perturbation of it.
The length of its covectors tends to infinity at both ends of the interval. -/
def translatePerturbation : BranePerturbation flatMetric (LineBrane.translateBrane 0) where
  isRiemannianMetric := isRiemannianMetric_flatMetric
  member := LineBrane.translateBrane
  member_zero := rfl
  isSmoothEmbedding := LineBrane.isSmoothEmbedding_translate
  continuous_grading := LineBrane.continuous_grading_translateBrane
  pin := LineBrane.pinFamily _
  restrict_pin _ := rfl
  r := 1
  r_pos := one_pos
  isProperMap := LineBrane.isProperMap_translate 1
  surjective_mfderiv _ h := LineBrane.surjective_mfderiv_translate (one_pos.trans h)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
  {b : BraneBackground 𝓘(ℝ, E) E n} {L : Type*} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) L] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ L]
  {B : LagrangianBrane b 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) L}

/-- If the covectors of a brane are bounded, so are those of its perturbations. -/
theorem branePerturbation_bounded (P : BranePerturbation (flatMetric (E := E)) B) {C : ℝ}
    (hB : ∀ y, ‖(toPair (B.toFun y)).2‖ ≤ C) (t : ℝ) (y : L) :
    ‖(toPair ((P.member t).toFun y)).2‖ ≤ P.r := by
  set U := {q : ℝ × L | P.r < CotangentSpace.covectorNorm
    (flatMetric ((P.member q.1).toFun q.2).proj) ((P.member q.1).toFun q.2).2} with hU
  let f : U → ℝ × Ioi P.r := fun q => (q.1.1, ⟨_, q.2⟩)
  let F : ℝ × L → ℝ × ℝ := fun q => (q.1, ‖(toPair ((P.member q.1).toFun q.2)).2‖)
  have hF : ∀ q : U, F q = ((f q).1, ((f q).2 : ℝ)) := fun q =>
    Prod.ext rfl (covectorNorm_flatMetric _ _).symm
  have hclosed : IsClosed (range f) := P.isProperMap.isClosedMap.isClosed_range
  have hopen : IsOpen (range f) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨q, rfl⟩
    have hq : P.r < (F q).2 := q.2.trans_eq (covectorNorm_flatMetric _ _)
    have h0 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, ℝ × ℝ) ∞ F q := by
      have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, E × (E →L[ℝ] ℝ)) ∞
          fun q : ℝ × L => toPair ((P.member q.1).toFun q.2) :=
        contMDiff_toPair.comp P.isSmoothEmbedding.contMDiff.fst
      have h2 : (toPair ((P.member q.1.1).toFun q.1.2)).2 ≠ 0 :=
        norm_pos_iff.1 (P.r_pos.trans hq)
      exact contMDiffAt_fst.prodMk_space ((contDiffAt_norm_dual h2).contMDiffAt.comp q.1
        ((ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)).contDiff.contMDiff.contMDiffAt.comp q.1
          h1.contMDiffAt))
    have h1 : map F (𝓝 q.1) = 𝓝 (F q) := by
      refine map_nhds_eq_of_surjective_mfderiv (h0.of_le (by simp)) ?_ ?_
      · have h2 : (fun q' : ℝ × L => (q'.1, CotangentSpace.covectorNorm
            (flatMetric ((P.member q'.1).toFun q'.2).proj) ((P.member q'.1).toFun q'.2).2)) = F :=
          funext fun q' => Prod.ext rfl
            (covectorNorm_flatMetric _ (toPair ((P.member q'.1).toFun q'.2)).2)
        exact h2 ▸ P.surjective_mfderiv q.1 q.2
      · exact BoundarylessManifold.isInteriorPoint
    have h2 : U ∈ 𝓝 q.1 := by
      filter_upwards [h0.continuousAt.snd (lt_mem_nhds hq)] with q' hq'
      exact hq'.trans_eq (covectorNorm_flatMetric _ _).symm
    have h3 : F '' U ∈ 𝓝 (F q) := h1 ▸ image_mem_map h2
    rw [hF] at h3
    have h4 : Continuous fun p : ℝ × Ioi P.r => (p.1, (p.2 : ℝ)) := by fun_prop
    refine mem_of_superset (h4.continuousAt.preimage_mem_nhds h3) ?_
    rintro p ⟨q', hq', h5⟩
    refine ⟨⟨q', hq'⟩, ?_⟩
    have h6 := (hF ⟨q', hq'⟩).symm.trans h5
    exact Prod.ext (Prod.ext_iff.1 h6).1 (Subtype.ext (Prod.ext_iff.1 h6).2)
  have hconn : PreconnectedSpace (Ioi P.r) := Subtype.preconnectedSpace isPreconnected_Ioi
  by_contra h
  have h1 : (t, y) ∈ U := (not_le.1 h).trans_eq (covectorNorm_flatMetric _ _).symm
  have h2 : range f = univ := (isClopen_iff.1 ⟨hclosed, hopen⟩).resolve_left
    (nonempty_iff_ne_empty.1 ⟨_, ⟨(t, y), h1⟩, rfl⟩)
  have h3 : ((0, ⟨max C P.r + 1, mem_Ioi.2 (by linarith [le_max_right C P.r])⟩) :
    ℝ × Ioi P.r) ∈ range f := h2 ▸ mem_univ _
  obtain ⟨⟨⟨s, z⟩, hz⟩, h4⟩ := h3
  have h5 : s = 0 := congrArg Prod.fst h4
  subst h5
  have h6 : ‖(toPair ((P.member 0).toFun z)).2‖ = max C P.r + 1 :=
    (covectorNorm_flatMetric _ _).symm.trans (congrArg (fun p : ℝ × Ioi P.r => (p.2 : ℝ)) h4)
  have h7 := hB z
  rw [← P.member_zero, h6] at h7
  linarith [le_max_left C P.r]

end Perturbation

end StandardLagrangianSanity

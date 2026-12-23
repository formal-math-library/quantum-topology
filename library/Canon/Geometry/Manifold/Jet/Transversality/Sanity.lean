import Canon.Geometry.Manifold.Jet.Transversality
import Canon.Geometry.Manifold.Jet.Transversality.Generic.Sanity
import Canon.Geometry.Manifold.MorseTheory.Fiberwise
import Canon.Lemmas.Analysis.SecondDerivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace JetTransversalitySanity

/-- `id : ℝ → ℝ` as a smooth map. -/
def idR : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨id, contMDiff_id⟩

/-- `cos : ℝ → ℝ` as a smooth map. -/
def cosR : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨Real.cos, contMDiff_iff_contDiff.2 Real.contDiff_cos⟩

/-- The zero function `ℝ → ℝ` as a smooth map. -/
def zeroR : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun _ => 0, contMDiff_const⟩

theorem fderiv_cos (x : ℝ) : fderiv ℝ Real.cos x = (-Real.sin x) • ContinuousLinearMap.id ℝ ℝ := by
  rw [(Real.hasDerivAt_cos x).hasFDerivAt.fderiv]; ext; simp

theorem cos_critical (x : ℝ) (hx : Real.sin x = 0) : fderiv ℝ Real.cos x = 0 := by
  rw [fderiv_cos, hx]; simp

theorem fderiv_fderiv_apply_one (f : ℝ → ℝ) (x : ℝ) :
    fderiv ℝ (fderiv ℝ f) x 1 1 = deriv (deriv f) x := by
  have e : iteratedDeriv 2 f x = deriv (deriv f) x := by simp [iteratedDeriv_succ]
  rw [← e, iteratedDeriv_eq_iteratedFDeriv]
  exact (iteratedFDeriv_two_apply (𝕜 := ℝ) f x fun _ => 1).symm

theorem finrank_clm_real : Module.finrank ℝ (ℝ →L[ℝ] ℝ) = 1 :=
  (ContinuousLinearMap.toSpanSingletonLE ℝ ℝ ℝ).finrank_eq.symm.trans (Module.finrank_self ℝ)

/-- `L_1(ℝ, ℝ) = {0}`. -/
theorem corankLocus_real_one : LinearMap.corankLocus ℝ ℝ ℝ 1 = {0} := by
  ext φ
  change Module.finrank ℝ (LinearMap.range φ) + 1 =
    min (Module.finrank ℝ ℝ) (Module.finrank ℝ ℝ) ↔ φ = 0
  rw [Module.finrank_self, min_self, show ∀ n : ℕ, n + 1 = 1 ↔ n = 0 from fun n => by omega,
    Submodule.finrank_eq_zero, LinearMap.range_eq_bot]

/-- Test (`L_0` is maximal rank `min(dim V, dim W)`): the projection `ℝ × ℝ → ℝ` lies in
`L_0`, though its kernel is a line. -/
theorem fst_mem_corankLocus_zero : LinearMap.fst ℝ ℝ ℝ ∈ LinearMap.corankLocus ℝ (ℝ × ℝ) ℝ 0 := by
  have h : LinearMap.range (LinearMap.fst ℝ ℝ ℝ) = ⊤ :=
    LinearMap.range_eq_top.2 fun a => ⟨(a, 0), rfl⟩
  change Module.finrank ℝ (LinearMap.range (LinearMap.fst ℝ ℝ ℝ)) + 0 =
    min (Module.finrank ℝ (ℝ × ℝ)) (Module.finrank ℝ ℝ)
  rw [h, finrank_top]
  simp

/-- Degenerate: `L_2(ℝ, ℝ) = ∅` (no map drops rank by more than the maximal rank). -/
theorem corankLocus_real_two : LinearMap.corankLocus ℝ ℝ ℝ 2 = ∅ := by
  ext φ
  change Module.finrank ℝ (LinearMap.range φ) + 2 =
    min (Module.finrank ℝ ℝ) (Module.finrank ℝ ℝ) ↔ False
  rw [Module.finrank_self, min_self]
  exact iff_false_intro (by omega)

/-- Property: the loci `L_r(V, W)` partition the space of linear maps: every map drops rank by
exactly one `r`, namely `min(dim V, dim W) - rank φ`. -/
theorem existsUnique_mem_corankLocus {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
    (φ : V →ₗ[K] W) : ∃! r, φ ∈ LinearMap.corankLocus K V W r := by
  have h1 : Module.finrank K (LinearMap.range φ) ≤ Module.finrank K V :=
    LinearMap.finrank_range_le φ
  have h2 : Module.finrank K (LinearMap.range φ) ≤ Module.finrank K W :=
    Submodule.finrank_le _
  refine ⟨min (Module.finrank K V) (Module.finrank K W) - Module.finrank K (LinearMap.range φ),
    ?_, fun r hr => ?_⟩
  · change Module.finrank K (LinearMap.range φ) + _ = min _ _
    omega
  · change Module.finrank K (LinearMap.range φ) + r = min _ _ at hr
    omega

/-- Characterisation of `L_0`: the maps of maximal rank are the injective and the surjective
ones. -/
theorem mem_corankLocus_zero_iff {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
    (φ : V →ₗ[K] W) :
    φ ∈ LinearMap.corankLocus K V W 0 ↔ Function.Injective φ ∨ Function.Surjective φ := by
  have h1 : Module.finrank K (LinearMap.range φ) ≤ Module.finrank K V :=
    LinearMap.finrank_range_le φ
  have h2 : Module.finrank K (LinearMap.range φ) ≤ Module.finrank K W :=
    Submodule.finrank_le _
  have hi : Function.Injective φ ↔ Module.finrank K (LinearMap.range φ) = Module.finrank K V := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero (R := K)]
    have := φ.finrank_range_add_finrank_ker
    omega
  have hs : Function.Surjective φ ↔ Module.finrank K (LinearMap.range φ) = Module.finrank K W := by
    rw [← LinearMap.range_eq_top]
    exact ⟨fun h => by rw [h, finrank_top], fun h => Submodule.eq_top_of_finrank_eq h⟩
  rw [hi, hs]
  change Module.finrank K (LinearMap.range φ) + 0 = min _ _ ↔ _
  omega

/-- Value: between `ℝ × ℝ` and `ℝ` the zero map drops rank by `1`, the maximal rank being
`min(2, 1) = 1`. -/
theorem zero_mem_corankLocus_prod_one :
    (0 : ℝ × ℝ →ₗ[ℝ] ℝ) ∈ LinearMap.corankLocus ℝ (ℝ × ℝ) ℝ 1 := by
  change Module.finrank ℝ (LinearMap.range (0 : ℝ × ℝ →ₗ[ℝ] ℝ)) + 1 =
    min (Module.finrank ℝ (ℝ × ℝ)) (Module.finrank ℝ ℝ)
  rw [LinearMap.range_zero, finrank_bot]
  simp

/-- `id : ℝ → ℝ` is regular at `0`. -/
theorem isRegularPoint_id : IsRegularPoint 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) 0 := by
  refine ⟨mdifferentiableAt_id, ?_⟩
  rw [mfderiv_id]
  exact fun v => ⟨v, rfl⟩

/-- `0` is not a regular point of `cos` (it is a critical point). -/
theorem not_isRegularPoint_cos : ¬ IsRegularPoint 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.cos 0 := by
  rintro ⟨-, hs⟩
  obtain ⟨v, hv⟩ := hs (1 : ℝ)
  have hv' : (fderiv ℝ Real.cos 0 : ℝ →L[ℝ] ℝ) v = 1 := by rw [← mfderiv_eq_fderiv]; exact hv
  rw [cos_critical 0 Real.sin_zero] at hv'
  exact zero_ne_one (α := ℝ) hv'

/-- Degenerate: no point of a `0`-manifold is a regular point of a map to `ℝ` (`df` is injective
there but not surjective). -/
theorem not_isRegularPoint_of_dim_zero (f : (Fin 0 → ℝ) → ℝ) (x : Fin 0 → ℝ) :
    ¬ IsRegularPoint 𝓘(ℝ, Fin 0 → ℝ) 𝓘(ℝ, ℝ) f x := by
  rintro ⟨-, hs⟩
  obtain ⟨v, hv⟩ := hs (1 : ℝ)
  have hv' : (fderiv ℝ f x : (Fin 0 → ℝ) →L[ℝ] ℝ) v = 1 := by rw [← mfderiv_eq_fderiv]; exact hv
  rw [Subsingleton.elim (α := Fin 0 → ℝ) v 0, map_zero] at hv'
  exact zero_ne_one hv'

/-- The differential of `j^1 id (0)` is the identity: it sends `1` to `1`. -/
theorem differential_jet_id : JetSpace.differential le_rfl (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 idR 0) 1 = 1 := by
  have h : JetSpace.differential le_rfl (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 idR 0) =
    ContinuousLinearMap.id ℝ ℝ := mfderiv_id
  rw [h]; rfl

/-- The differential of `j^1 cos (0)` vanishes. -/
theorem differential_jet_cos : JetSpace.differential le_rfl (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 cosR 0) = 0 := by
  have h : JetSpace.differential le_rfl (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 cosR 0) = fderiv ℝ Real.cos 0 :=
    mfderiv_eq_fderiv
  rw [h]; exact cos_critical 0 Real.sin_zero

/-- Characterisation on `ℝ`: `j^k f (x) ∈ S_1` iff `f'(x) = 0`. -/
theorem jet_mem_corankStratum_one_iff {k : ℕ} (hk : 1 ≤ k) (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯)
    (x : ℝ) : jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) k f x ∈ JetSpace.corankStratum 𝓘(ℝ, ℝ) ℝ hk 1 ↔
      fderiv ℝ f x = 0 := by
  have h : JetSpace.differential hk (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) k f x) = fderiv ℝ f x :=
    mfderiv_eq_fderiv
  show Module.finrank ℝ (LinearMap.range (JetSpace.differential hk (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) k f x) :
    ℝ →ₗ[ℝ] ℝ)) + 1 = 1 ↔ _
  rw [h, show ∀ n : ℕ, n + 1 = 1 ↔ n = 0 from fun n => by omega,
    Submodule.finrank_eq_zero, LinearMap.range_eq_bot, ← ContinuousLinearMap.coe_inj,
    ContinuousLinearMap.toLinearMap_zero]

/-- `j^1 id (0)` lies in the regular stratum `S_0`. -/
theorem jet_id_mem_corankStratum_zero :
    jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 idR 0 ∈ JetSpace.corankStratum 𝓘(ℝ, ℝ) ℝ le_rfl 0 := by
  have h : JetSpace.differential le_rfl (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 idR 0) =
    ContinuousLinearMap.id ℝ ℝ := mfderiv_id
  show Module.finrank ℝ (LinearMap.range (JetSpace.differential le_rfl
    (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 idR 0) : ℝ →ₗ[ℝ] ℝ)) + 0 = 1
  rw [h, ContinuousLinearMap.coe_id, LinearMap.range_id, add_zero, finrank_top,
    Module.finrank_self]

/-- `j^1 id (0)` is not critical: it is not in `S_1`. -/
theorem jet_id_not_mem_corankStratum_one :
    jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 idR 0 ∉ JetSpace.corankStratum 𝓘(ℝ, ℝ) ℝ le_rfl 1 := by
  rw [jet_mem_corankStratum_one_iff]
  show fderiv ℝ id 0 ≠ 0
  rw [fderiv_id]
  intro h
  have := congrArg (fun φ : ℝ →L[ℝ] ℝ => φ 1) h
  simp at this

/-- Degenerate: on a `0`-manifold every jet of a function lies in `S_1` (`df = 0`). -/
theorem corankStratum_one_of_dim_zero {k : ℕ} (hk : 1 ≤ k)
    (σ : JetSpace 𝓘(ℝ, Fin 0 → ℝ) 𝓘(ℝ, ℝ) (Fin 0 → ℝ) ℝ k) :
    σ ∈ JetSpace.corankStratum 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ) hk 1 := by
  show Module.finrank ℝ (LinearMap.range (JetSpace.differential hk σ : (Fin 0 → ℝ) →ₗ[ℝ] ℝ)) + 1 = 1
  rw [LinearMap.range_eq_bot.2 (LinearMap.ext fun v => by
    simp only [Subsingleton.elim v 0, map_zero]), finrank_bot]

section CorankStratification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}
  (hk : 1 ≤ k)

/-- The rank of a linear functional is `0` if it vanishes and `1` otherwise. -/
theorem finrank_range_functional (φ : E →L[ℝ] ℝ) :
    (φ = 0 ∧ Module.finrank ℝ (LinearMap.range (φ : E →ₗ[ℝ] ℝ)) = 0) ∨
      (φ ≠ 0 ∧ Module.finrank ℝ (LinearMap.range (φ : E →ₗ[ℝ] ℝ)) = 1) := by
  by_cases h : φ = 0
  · left
    refine ⟨h, ?_⟩
    rw [h, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot]
  · right
    refine ⟨h, ?_⟩
    have hle : Module.finrank ℝ (LinearMap.range (φ : E →ₗ[ℝ] ℝ)) ≤ 1 := by
      simpa only [Module.finrank_self] using
        Submodule.finrank_le (LinearMap.range (φ : E →ₗ[ℝ] ℝ))
    have hne : Module.finrank ℝ (LinearMap.range (φ : E →ₗ[ℝ] ℝ)) ≠ 0 := fun h0 =>
      h (ContinuousLinearMap.coe_inj.1 (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h0)))
    omega

/-- A jet lies in the stratum `S_1` exactly when its differential is the zero map. -/
theorem mem_corankStratum_one_iff (σ : JetSpace I 𝓘(ℝ) M ℝ k) :
    σ ∈ JetSpace.corankStratum I M hk 1 ↔ JetSpace.differential hk σ = 0 := by
  show Module.finrank ℝ (LinearMap.range (JetSpace.differential hk σ : E →ₗ[ℝ] ℝ)) + 1 = 1 ↔ _
  rcases finrank_range_functional (JetSpace.differential hk σ) with ⟨h, hr⟩ | ⟨h, hr⟩
  · rw [hr]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [hr]; exact ⟨fun h1 => absurd h1 (by omega), fun h0 => absurd h0 h⟩

/-- A jet lies in the stratum `S_0` exactly when its differential is not the zero map, that is,
when the differential has rank one. -/
theorem mem_corankStratum_zero_iff (σ : JetSpace I 𝓘(ℝ) M ℝ k) :
    σ ∈ JetSpace.corankStratum I M hk 0 ↔ JetSpace.differential hk σ ≠ 0 := by
  show Module.finrank ℝ (LinearMap.range (JetSpace.differential hk σ : E →ₗ[ℝ] ℝ)) + 0 = 1 ↔ _
  rcases finrank_range_functional (JetSpace.differential hk σ) with ⟨h, hr⟩ | ⟨h, hr⟩
  · rw [hr]; exact ⟨fun h1 => absurd h1 (by omega), fun h0 => absurd h h0⟩
  · rw [hr]; exact ⟨fun _ => h, fun _ => rfl⟩

/-- The two strata `S_0` and `S_1` cover the jet space. -/
theorem corankStratum_zero_union_one :
    JetSpace.corankStratum I M hk 0 ∪ JetSpace.corankStratum I M hk 1 = univ := by
  ext σ
  simp only [mem_union, mem_corankStratum_zero_iff, mem_corankStratum_one_iff, mem_univ,
    iff_true]
  exact ne_or_eq _ _

/-- The two strata `S_0` and `S_1` are disjoint. -/
theorem disjoint_corankStratum_zero_one :
    Disjoint (JetSpace.corankStratum I M hk 0) (JetSpace.corankStratum I M hk 1) := by
  rw [Set.disjoint_left]
  intro σ h0 h1
  exact (mem_corankStratum_zero_iff I M hk σ).1 h0 ((mem_corankStratum_one_iff I M hk σ).1 h1)

/-- There are no further strata: `S_r` is empty for `r ≥ 2`. -/
theorem corankStratum_eq_empty {r : ℕ} (hr : 2 ≤ r) : JetSpace.corankStratum I M hk r = ∅ := by
  ext σ
  simp only [mem_empty_iff_false, iff_false]
  intro h
  have h' : Module.finrank ℝ (LinearMap.range (JetSpace.differential hk σ : E →ₗ[ℝ] ℝ)) + r = 1 :=
    h
  omega

end CorankStratification

/-- Agreement: on `ℝ` the Hessian is Mathlib's iterated Fréchet derivative `D(Df)`. -/
theorem hessian_real (f : ℝ → ℝ) (x : ℝ) : hessian 𝓘(ℝ, ℝ) f x = fderiv ℝ (fderiv ℝ f) x := by
  simp [hessian, writtenInExtChartAt, chartAt_self_eq, mfld_simps]

/-- The Hessian of `x²` at `0` is `2` (not the Taylor coefficient `1`). -/
theorem hessian_sq : hessian 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 2) 0 1 1 = 2 := by
  rw [hessian_real, fderiv_fderiv_apply_one]
  have : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := by funext x; simp
  rw [this]; simp

/-- The Hessian of `cos` at `0` is `-1`. -/
theorem hessian_cos : hessian 𝓘(ℝ, ℝ) Real.cos 0 1 1 = -1 := by
  rw [hessian_real, fderiv_fderiv_apply_one, Real.deriv_cos']
  simp

/-- Agreement with `Manifold.secondDerivInChart` (`Canon.Geometry.Manifold.MorseTheory.Fiberwise`):
for a boundaryless model the two Hessians are the same bilinear form. -/
theorem hessian_eq_chartHessian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (f : M → ℝ) (x : M) :
    hessian I f x = secondDerivInChart I f x := by
  simp only [hessian, secondDerivInChart, writtenInExtChartAt, I.range_eq_univ, fderivWithin_univ,
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp]

theorem jet_cos_mem_S1_two :
    jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 cosR 0 ∈ JetSpace.corankStratum 𝓘(ℝ, ℝ) ℝ one_le_two 1 :=
  (jet_mem_corankStratum_one_iff _ _ _).2 (cos_critical 0 Real.sin_zero)

/-- The Hessian of the critical `2`-jet `j^2 cos (0)` is `-1`. -/
theorem jetHessian_cos : JetSpace.hessian ⟨_, jet_cos_mem_S1_two⟩ 1 1 = -1 :=
  hessian_cos

/-- `0` is a nondegenerate critical point of `cos`. -/
theorem isNondegenerateCriticalPoint_cos : IsNondegenerateCriticalPoint 𝓘(ℝ, ℝ) cosR 0 := by
  refine Exists.intro jet_cos_mem_S1_two ?_
  show Module.finrank ℝ (LinearMap.range (JetSpace.hessian ⟨_, jet_cos_mem_S1_two⟩ :
    ℝ →ₗ[ℝ] ℝ →L[ℝ] ℝ)) + 0 = min (Module.finrank ℝ ℝ) (Module.finrank ℝ (ℝ →L[ℝ] ℝ))
  rw [finrank_clm_real, Module.finrank_self, min_self, add_zero]
  refine le_antisymm ((LinearMap.finrank_range_le _).trans (Module.finrank_self ℝ).le) ?_
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  intro h0
  have := congrArg (fun φ : ℝ →ₗ[ℝ] ℝ →L[ℝ] ℝ => φ 1 1) h0
  simp only [ContinuousLinearMap.coe_coe, LinearMap.zero_apply] at this
  rw [jetHessian_cos] at this
  simp at this

/-- Non-instance: `0` is a critical point of the zero function but a degenerate one. -/
theorem not_isNondegenerateCriticalPoint_zero : ¬ IsNondegenerateCriticalPoint 𝓘(ℝ, ℝ) zeroR 0 := by
  rintro ⟨h, hmem⟩
  have h0 : JetSpace.hessian ⟨_, h⟩ = 0 := by
    refine ContinuousLinearMap.ext_ring (ContinuousLinearMap.ext_ring ?_)
    show hessian 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) 0 1 1 = 0
    rw [hessian_real, fderiv_fderiv_apply_one]; simp
  change Module.finrank ℝ (LinearMap.range (JetSpace.hessian ⟨_, h⟩ : ℝ →ₗ[ℝ] ℝ →L[ℝ] ℝ)) + 0 =
    min (Module.finrank ℝ ℝ) (Module.finrank ℝ (ℝ →L[ℝ] ℝ)) at hmem
  rw [h0, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot, finrank_clm_real,
    Module.finrank_self] at hmem
  simp at hmem

/-- Degenerate: every point of a `0`-manifold is a nondegenerate critical point of every
function (Morse index `0`). -/
theorem isNondegenerateCriticalPoint_of_dim_zero
    (f : C^∞⟮𝓘(ℝ, Fin 0 → ℝ), Fin 0 → ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : Fin 0 → ℝ) :
    IsNondegenerateCriticalPoint 𝓘(ℝ, Fin 0 → ℝ) f x := by
  refine Exists.intro (corankStratum_one_of_dim_zero one_le_two _) ?_
  show Module.finrank ℝ (LinearMap.range
    (JetSpace.hessian ⟨_, corankStratum_one_of_dim_zero one_le_two _⟩ :
      (Fin 0 → ℝ) →ₗ[ℝ] (Fin 0 → ℝ) →L[ℝ] ℝ)) + 0 =
    min (Module.finrank ℝ (Fin 0 → ℝ)) (Module.finrank ℝ ((Fin 0 → ℝ) →L[ℝ] ℝ))
  rw [LinearMap.range_eq_bot.2 (LinearMap.ext fun v => by
    simp only [Subsingleton.elim v 0, map_zero]), finrank_bot]
  simp

section Stratification

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]

/-- Non-instance: a nonempty manifold has no stratification with no strata. -/
theorem stratification_nonempty_index (𝒮 : Stratification IP P) (p : P) : Nonempty 𝒮.Index := by
  have hp : p ∈ ⋃ i, 𝒮.stratum i := 𝒮.iUnion_eq_univ ▸ mem_univ p
  obtain ⟨i, -⟩ := mem_iUnion.1 hp
  exact ⟨i⟩

/-- Every point lies in exactly one stratum. -/
theorem stratification_existsUnique (𝒮 : Stratification IP P) (p : P) :
    ∃! i, p ∈ 𝒮.stratum i := by
  have hp : p ∈ ⋃ i, 𝒮.stratum i := 𝒮.iUnion_eq_univ ▸ mem_univ p
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hji
  exact Set.disjoint_left.1 (𝒮.pairwise_disjoint hji) hj hi

end Stratification

/-- The one-stratum stratification of `ℝ²`. -/
def trivialStratification : Stratification (𝓡 2) (EuclideanSpace ℝ (Fin 2)) where
  Index := Unit
  stratum _ := ((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) : Set _)
  dim _ := 2
  chartedSpace _ := inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 2))
    (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))))
  isSmoothEmbedding _ := IsSmoothEmbedding.of_opens ⊤
  pairwise_disjoint i j h := absurd (Subsingleton.elim i j) h
  iUnion_eq_univ := by
    refine eq_univ_of_forall fun p => mem_iUnion.2 ⟨(), ?_⟩
    exact mem_univ p

/-- The laws are consistent: `ℝ²` has a stratification (by the single open stratum). -/
theorem nonempty_stratification : Nonempty (Stratification (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :=
  ⟨trivialStratification⟩

/-- Non-instance: the partition of `ℝ` into points is not a stratification. No stratification
of `ℝ` has only subsingleton strata: countably many of them would cover the uncountable `ℝ`. -/
theorem not_forall_subsingleton_stratum (𝒮 : Stratification 𝓘(ℝ, ℝ) ℝ) :
    ¬ ∀ i, (𝒮.stratum i).Subsingleton := by
  intro hs
  have := 𝒮.countable
  exact Cardinal.not_countable_real
    (𝒮.iUnion_eq_univ ▸ countable_iUnion fun i => (hs i).countable)

/-- The embedding `Fin 2 ↪ ℝ`, `0 ↦ a`, `1 ↦ b`, for `a ≠ b`. -/
def pairEmb (a b : ℝ) (h : a ≠ b) : Fin 2 ↪ ℝ :=
  ⟨![a, b], by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩

theorem two_pi_ne : (0 : ℝ) ≠ 2 * Real.pi := (mul_pos two_pos Real.pi_pos).ne

/-- `cos` at `(0, 2π)`: two critical points with the same value `1`, so in `S`. -/
theorem multijet_cos_mem_equalCriticalValueLocus :
    multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 1) cosR (pairEmb 0 (2 * Real.pi) two_pi_ne) ∈
      MultijetSpace.equalCriticalValueLocus 𝓘(ℝ, ℝ) ℝ := by
  refine ⟨Fin.forall_fin_two.2 ⟨(jet_mem_corankStratum_one_iff le_rfl cosR 0).2
    (cos_critical 0 Real.sin_zero), (jet_mem_corankStratum_one_iff le_rfl cosR (2 * Real.pi)).2
    (cos_critical _ Real.sin_two_pi)⟩, ?_⟩
  have hv : Real.cos 0 = Real.cos (2 * Real.pi) := by rw [Real.cos_zero, Real.cos_two_pi]
  exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, hv⟩, Fin.forall_fin_two.2 ⟨hv.symm, rfl⟩⟩

/-- `cos` at `(0, π)`: both critical, but the values `1 ≠ -1` differ, so not in `S`. -/
theorem multijet_cos_not_mem_of_values :
    multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 1) cosR (pairEmb 0 Real.pi Real.pi_ne_zero.symm) ∉
      MultijetSpace.equalCriticalValueLocus 𝓘(ℝ, ℝ) ℝ := by
  rintro ⟨-, hv⟩
  have h01 := hv 0 1
  change Real.cos 0 = Real.cos Real.pi at h01
  rw [Real.cos_zero, Real.cos_pi] at h01
  norm_num at h01

theorem half_pi_ne : Real.pi / 2 ≠ -(Real.pi / 2) := by
  have := Real.pi_pos; intro h; linarith

/-- `cos` at `(π/2, -π/2)`: equal values `0`, but not critical points, so not in `S`. -/
theorem multijet_cos_not_mem_of_regular :
    multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : Fin 2 => 1) cosR (pairEmb _ _ half_pi_ne) ∉
      MultijetSpace.equalCriticalValueLocus 𝓘(ℝ, ℝ) ℝ := by
  rintro ⟨hc, -⟩
  have h0 := (jet_mem_corankStratum_one_iff le_rfl cosR (Real.pi / 2)).1 (hc 0)
  have := congrArg (fun φ : ℝ →L[ℝ] ℝ => φ 1) h0
  change fderiv ℝ Real.cos (Real.pi / 2) 1 = 0 at this
  simp [fderiv_cos] at this

end JetTransversalitySanity

namespace JetTransversalitySanity

namespace ConePrep

/-- The plane `ℝ²`. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The origin stratum `{0} ⊆ ℝ²`. -/
def origin : Set E2 := {0}

/-- The open stratum `ℝ² ∖ {0}`. -/
def puncturedPlane : TopologicalSpace.Opens E2 := ⟨{0}ᶜ, isOpen_compl_singleton⟩

instance uniqueOrigin : Unique origin := inferInstanceAs (Unique ({0} : Set E2))

/-- The chart of the origin onto `ℝ^0`. -/
def originChart : OpenPartialHomeomorph origin (EuclideanSpace ℝ (Fin 0)) :=
  (Homeomorph.homeomorphOfUnique origin (EuclideanSpace ℝ (Fin 0))).toOpenPartialHomeomorph

/-- The origin as a `0`-manifold. -/
instance originChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 0)) origin :=
  originChart.singletonChartedSpace (by simp [originChart])

instance isManifoldOrigin : IsManifold (𝓡 0) ∞ origin :=
  originChart.isManifold_singleton (by simp [originChart])

/-- The inclusion of the origin into `ℝ²` is a smooth embedding. -/
theorem isSmoothEmbedding_origin :
    IsSmoothEmbedding (𝓡 0) (𝓡 2) ∞ (Subtype.val : origin → E2) := by
  refine ⟨⟨E2, inferInstance, inferInstance, fun x => ?_⟩, Topology.IsEmbedding.subtypeVal⟩
  refine IsImmersionAtOfComplement.mk_of_charts
    (ContinuousLinearEquiv.uniqueProd ℝ E2 (EuclideanSpace ℝ (Fin 0)))
    originChart (OpenPartialHomeomorph.refl E2) (by simp [originChart]) (by simp)
    ?_ ?_ (by simp) fun u _ => ?_
  · have := IsManifold.chart_mem_maximalAtlas (I := 𝓡 0) (n := ∞) x
    rwa [originChart.singletonChartedSpace_chartAt_eq] at this
  · exact IsManifold.subset_maximalAtlas (chart_mem_atlas E2 (0 : E2))
  · have h0 : (originChart.symm u : E2) = 0 := Set.mem_singleton_iff.1 (originChart.symm u).2
    simp [Function.comp, h0]

/-- The strata: `false ↦ {0}`, `true ↦ ℝ² ∖ {0}`. -/
def coneStratum : Bool → Set E2
  | false => origin
  | true => (puncturedPlane : Set E2)

/-- The dimensions: `false ↦ 0`, `true ↦ 2`. -/
def coneDim : Bool → ℕ
  | false => 0
  | true => 2

/-- The charts of the strata. -/
@[reducible] def coneChartedSpace :
    ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin (coneDim i))) (coneStratum i)
  | false => originChartedSpace
  | true => inferInstanceAs (ChartedSpace E2 puncturedPlane)

end ConePrep

namespace PointPrep

variable {d : ℕ}

/-- The chart of a point `{a} ⊆ ℝ^d` onto `ℝ^0`. -/
def pointChart (a : EuclideanSpace ℝ (Fin d)) :
    OpenPartialHomeomorph ({a} : Set (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin 0)) :=
  (Homeomorph.homeomorphOfUnique _ _).toOpenPartialHomeomorph

/-- A point `{a} ⊆ ℝ^d` as a `0`-manifold. -/
@[reducible] def pointChartedSpace (a : EuclideanSpace ℝ (Fin d)) :
    ChartedSpace (EuclideanSpace ℝ (Fin 0)) ({a} : Set (EuclideanSpace ℝ (Fin d))) :=
  (pointChart a).singletonChartedSpace (by simp [pointChart])

attribute [local instance] pointChartedSpace

theorem isManifold_point (a : EuclideanSpace ℝ (Fin d)) :
    IsManifold (𝓡 0) ∞ ({a} : Set (EuclideanSpace ℝ (Fin d))) :=
  (pointChart a).isManifold_singleton (by simp [pointChart])

/-- Translation by `-a`, a chart of `ℝ^d` sending `a` to `0`. -/
def translateChart (a : EuclideanSpace ℝ (Fin d)) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  (Homeomorph.addRight (-a)).toOpenPartialHomeomorph

theorem translateChart_mem (a : EuclideanSpace ℝ (Fin d)) :
    translateChart a ∈ IsManifold.maximalAtlas (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d)) := by
  refine StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ ?_
  refine mem_groupoid_of_pregroupoid.2 ⟨?_, ?_⟩
  · exact (contDiff_id.add contDiff_const).contDiffOn
  · exact (contDiff_id.add contDiff_const).contDiffOn

/-- The inclusion of a point `{a}` into `ℝ^d` is a smooth embedding. -/
theorem isSmoothEmbedding_point (a : EuclideanSpace ℝ (Fin d)) :
    IsSmoothEmbedding (𝓡 0) (𝓡 d) ∞
      (Subtype.val : ({a} : Set (EuclideanSpace ℝ (Fin d))) → _) := by
  have := isManifold_point a
  refine ⟨⟨EuclideanSpace ℝ (Fin d), inferInstance, inferInstance, fun x => ?_⟩,
    Topology.IsEmbedding.subtypeVal⟩
  refine IsImmersionAtOfComplement.mk_of_charts
    (ContinuousLinearEquiv.uniqueProd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin 0)))
    (pointChart a) (translateChart a) (by simp [pointChart]) (by simp [translateChart])
    ?_ (translateChart_mem a) (by simp [translateChart]) fun u _ => ?_
  · have := IsManifold.chart_mem_maximalAtlas (I := 𝓡 0) (n := ∞) x
    rwa [(pointChart a).singletonChartedSpace_chartAt_eq] at this
  · have h0 : ((pointChart a).symm u : EuclideanSpace ℝ (Fin d)) = a :=
      Set.mem_singleton_iff.1 ((pointChart a).symm u).2
    simp [Function.comp, h0, translateChart]

end PointPrep

open ConePrep in
/-- The cone stratification `ℝ² = {0} ⊔ (ℝ² ∖ {0})` of the plane: two strata, of dimensions `0`
and `2` (a point and its open complement).
Catalogue: qt-def-generic-map-relative-to-a-stratification. -/
def cone_prepWitness : Stratification (𝓡 2) (EuclideanSpace ℝ (Fin 2)) where
  Index := Bool
  stratum := coneStratum
  dim := coneDim
  chartedSpace := coneChartedSpace
  isSmoothEmbedding
    | false => isSmoothEmbedding_origin
    | true => IsSmoothEmbedding.of_opens (I := 𝓡 2) (n := ∞) puncturedPlane
  pairwise_disjoint i j h := by
    cases i <;> cases j
    · exact absurd rfl h
    · exact disjoint_compl_right
    · exact disjoint_compl_left
    · exact absurd rfl h
  iUnion_eq_univ := by
    refine eq_univ_of_forall fun p => mem_iUnion.2 ?_
    by_cases hp : p = 0
    · exact ⟨false, hp⟩
    · exact ⟨true, hp⟩

/-- The cone stratification has two strata of different dimensions `0` and `2`: it is not the
one-stratum stratification. -/
theorem cone_prepWitness_dim :
    cone_prepWitness.dim false = 0 ∧ cone_prepWitness.dim true = 2 := ⟨rfl, rfl⟩

open PointPrep Filter Topology in
/-- There is a stratification of the line `ℝ¹` having every point `1 / (n + 1)` as a stratum:
(the proof's witness adds `0` and the open complement; the statement asserts only the point
strata). Hence every neighbourhood of `0` meets infinitely many of them (Theorem 1.5 asks only
for a countable collection of submanifolds). -/
theorem exists_stratification_inv_nat_points :
    ∃ 𝒮 : Stratification (𝓡 1) (EuclideanSpace ℝ (Fin 1)), ∀ n : ℕ, ∃ i,
      𝒮.stratum i = {(1 / ((n : ℝ) + 1)) • EuclideanSpace.single 0 1} := by
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  set v : Option ℕ → EuclideanSpace ℝ (Fin 1) := fun j => j.elim 0 fun n => (1 / ((n : ℝ) + 1)) • e
  have hu : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • e) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const e
    rwa [zero_smul] at this
  have hK : IsClosed (range v) := by
    have : range v = insert 0 (range fun n : ℕ => (1 / ((n : ℝ) + 1)) • e) := by
      ext x; simp [v, Option.exists, eq_comm]
    rw [this]; exact hu.isCompact_insert_range.isClosed
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) := ⟨(range v)ᶜ, hK.isOpen_compl⟩
  have he : e ≠ 0 := by simp [e]
  have hv : Function.Injective v := by
    rintro (_ | m) (_ | n) h <;> simp only [v, Option.elim] at h
    · rfl
    · exact absurd h.symm (smul_ne_zero (by positivity) he)
    · exact absurd h (smul_ne_zero (by positivity) he)
    · have h' := smul_left_injective ℝ he h
      simp only [one_div, inv_inj, add_left_inj, Nat.cast_inj] at h'
      rw [h']
  refine ⟨{
    Index := Option (Option ℕ)
    stratum := fun i => i.elim (U : Set _) fun j => {v j}
    dim := fun i => i.elim 1 fun _ => 0
    chartedSpace := fun i => match i with
      | none => inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 1)) U)
      | some j => pointChartedSpace (v j)
    isSmoothEmbedding := fun i => match i with
      | none => IsSmoothEmbedding.of_opens (I := 𝓡 1) (n := ∞) U
      | some j => isSmoothEmbedding_point (v j)
    pairwise_disjoint := ?_
    iUnion_eq_univ := ?_ }, fun n => ⟨some (some n), rfl⟩⟩
  · rintro (_ | i) (_ | j) hij
    · exact absurd rfl hij
    · exact disjoint_singleton_right.2 fun h => h ⟨j, rfl⟩
    · exact disjoint_singleton_left.2 fun h => h ⟨i, rfl⟩
    · exact disjoint_singleton.2 fun h => hij (congrArg some (hv h))
  · refine eq_univ_of_forall fun p => mem_iUnion.2 ?_
    by_cases hp : p ∈ range v
    · obtain ⟨j, rfl⟩ := hp
      exact ⟨some j, rfl⟩
    · exact ⟨none, hp⟩

section MultijetAgreement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- Agreement: `Manifold.multijet` is the source's multi-jet prolongation
`j^k f (x₁, …, x_s) = (j^{k₁} f(x₁), …, j^{k_s} f(x_s))` on `X^(s)`: its `i`-th component is the
`k_i`-jet of `f` at `x_i`, based at `(x_i, f x_i)`.
Catalogue: qt-con-multi-jet-prolongation-of-a-smooth-map. -/
theorem multijet_agreement {s : ℕ} (k : Fin s → ℕ) (f : C^∞⟮I, M; I', N⟯) (x : Fin s ↪ M)
    (i : Fin s) :
    (multijet I I' k f x).1 i = jet I I' (k i) f (x i) ∧
      JetSpace.ends I I' ((multijet I I' k f x).1 i) = (x i, f (x i)) :=
  ⟨rfl, rfl⟩

end MultijetAgreement

/-- Agreement: `GenericMap.SingularityType.morse2D` is the source's 2D Morse singularity type
`S[011],[000]` of maps `Σ × I → ℝ² × I`: four sign variants `(ε₁, ε₂) ∈ {±1}²`, with normal form
`(x₀, ε₁ x₀² + ε₂ x₁², x₂)` (the `I`-coordinate `x₂` and the `ℝ × I`-coordinate `x₀` kept).
Catalogue: qt-def-morse-nondegenerate-singularity. -/
theorem morse2D_agreement :
    Fintype.card GenericMap.SingularityType.morse2D.Index = 4 ∧
      ∀ (ε : ℤˣ × ℤˣ) (x : Fin 3 → ℝ), GenericMap.SingularityType.morse2D.normalForm ε x =
        ![x 0, ((ε.1 : ℤ) : ℝ) * x 0 ^ 2 + ((ε.2 : ℤ) : ℝ) * x 1 ^ 2, x 2] :=
  ⟨by simp [Fintype.card_units_int], fun _ _ => rfl⟩

/-- For every stratification of the line `ℝ`, the inclusion of each stratum, read through the
stratum's own charts on `ℝ^{d_i}`, is a smooth map into `ℝ`. A chart that is only a
homeomorphism (the line charted by `x ↦ x³`) is excluded: there the inclusion is the cube root.
Catalogue: qt-def-generic-map-relative-to-a-stratification. -/
theorem contMDiff_stratum_val_real :
    ∀ (𝒮 : Stratification 𝓘(ℝ, ℝ) ℝ) (i : 𝒮.Index),
      ContMDiff (𝓡 (𝒮.dim i)) 𝓘(ℝ, ℝ) ∞ (Subtype.val : 𝒮.stratum i → ℝ) :=
  fun 𝒮 i => (𝒮.isSmoothEmbedding i).contMDiff

section ChartIndependence

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A real function read in the preferred chart at `x` is its composite with the inverse
of the chart. -/
theorem writtenInExtChartAt_real (f : M → ℝ) (x : M) :
    writtenInExtChartAt I 𝓘(ℝ) x f = f ∘ (extChartAt I x).symm := by
  ext y
  simp [writtenInExtChartAt, chartAt_self_eq]

/-- The Hessian in any local coordinates. Let `x` be an interior point and let `f` be `g ∘ ι`
near `x`, for a map `ι` of class `C²` into a normed space and a function `g` of class `C²` whose
derivative vanishes at `ι x`. Then the Hessian of `f` at `x`, which is read in the preferred chart
at `x`, is the second derivative of `g` at `ι x` transported by the differential of `ι`: at a
critical point the second derivatives in any coordinates give one bilinear form on the tangent
space. -/
theorem hessian_of_eventuallyEq_comp {f : M → ℝ} {ι : M → F} {g : F → ℝ} {x : M}
    (hx : I.IsInteriorPoint x) (hι : ContMDiffAt I 𝓘(ℝ, F) 2 ι x)
    (hg : ContDiffAt ℝ 2 g (ι x)) (h0 : fderiv ℝ g (ι x) = 0)
    (hf : f =ᶠ[𝓝 x] g ∘ ι) (u v : E) :
    hessian I f x u v = fderiv ℝ (fderiv ℝ g) (ι x)
      (mfderiv I 𝓘(ℝ, F) ι x u) (mfderiv I 𝓘(ℝ, F) ι x v) := by
  have hp : range I ∈ 𝓝 (extChartAt I x x) := mem_interior_iff_mem_nhds.1 hx
  have hp' : extChartAt I x x ∈ range I := mem_range_self _
  have hinv : (extChartAt I x).symm (extChartAt I x x) = x := extChartAt_to_inv (I := I) x
  have hF : ContDiffAt ℝ 2 (ι ∘ (extChartAt I x).symm) (extChartAt I x x) := by
    have h := (contMDiffAt_iff.1 hι).2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h
    exact h.contDiffAt hp
  have hg' : ContDiffAt ℝ 2 g ((ι ∘ (extChartAt I x).symm) (extChartAt I x x)) := by
    rw [Function.comp_apply, hinv]
    exact hg
  have h0' : fderiv ℝ g ((ι ∘ (extChartAt I x).symm) (extChartAt I x x)) = 0 := by
    rw [Function.comp_apply, hinv]
    exact h0
  have hw : writtenInExtChartAt I 𝓘(ℝ, F) x ι = ι ∘ (extChartAt I x).symm := by
    ext y
    simp [writtenInExtChartAt, chartAt_self_eq]
  have hD : ∀ u : E, mfderiv I 𝓘(ℝ, F) ι x u =
      fderiv ℝ (ι ∘ (extChartAt I x).symm) (extChartAt I x x) u := by
    intro u
    rw [(hι.mdifferentiableAt (by norm_num)).mfderiv, hw, fderivWithin_of_mem_nhds hp]
    rfl
  have heq : f ∘ (extChartAt I x).symm =ᶠ[𝓝[range I] (extChartAt I x x)]
      g ∘ (ι ∘ (extChartAt I x).symm) := by
    have h1 : Tendsto (extChartAt I x).symm (𝓝[range I] (extChartAt I x x)) (𝓝 x) :=
      (map_extChartAt_symm_nhdsWithin_range (I := I) x).le
    exact h1.eventually hf
  have h2 := (SecondDerivative.fderivWithin_fderivWithin_eq I.uniqueDiffOn hp'
    (hg'.comp _ hF) heq).2
  rw [hessian, writtenInExtChartAt_real, h2, SecondDerivative.fderiv_fderiv_comp hF hg' h0' u v,
    ← hD u, ← hD v]
  simp only [Function.comp_apply, hinv]

/-- The Hessian is symmetric, at an interior point where the function is of class `C²`. -/
theorem hessian_symm {f : M → ℝ} {x : M} (hx : I.IsInteriorPoint x)
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) (u v : E) :
    hessian I f x u v = hessian I f x v u := by
  have hp : range I ∈ 𝓝 (extChartAt I x x) := mem_interior_iff_mem_nhds.1 hx
  have hp' : extChartAt I x x ∈ range I := mem_range_self _
  have hg : ContDiffAt ℝ 2 (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
    have h := (contMDiffAt_iff.1 hf).2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h
    exact h.contDiffAt hp
  have h2 := (SecondDerivative.fderivWithin_fderivWithin_eq I.uniqueDiffOn hp' hg
    (EventuallyEq.refl _ _)).2
  rw [hessian, writtenInExtChartAt_real, h2]
  exact (hg.isSymmSndFDerivAt (by simp)) u v

/-- Independence of the chart. On a manifold of class `C²`, let `x` be an interior point at which
the function `f`, of class `C²`, is critical. Read `f` in the chart at any point `y` whose chart
contains `x`: the second derivative of `f` in that chart, transported to the tangent space at `x`
by the differential of the chart, is the Hessian of `f` at `x`. So at a critical point the Hessian
does not depend on the preferred chart in which it is read. -/
theorem hessian_eq_of_mem_chart_source [IsManifold I 2 M] {f : M → ℝ} {x y : M}
    (hx : I.IsInteriorPoint x) (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x)
    (hcrit : mfderiv I 𝓘(ℝ, ℝ) f x = 0) (hxy : x ∈ (chartAt H y).source) (u v : E) :
    hessian I f x u v = fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I y).symm)) (extChartAt I y x)
      (mfderiv I 𝓘(ℝ, E) (extChartAt I y) x u) (mfderiv I 𝓘(ℝ, E) (extChartAt I y) x v) := by
  have hxy' : x ∈ (extChartAt I y).source := by rwa [extChartAt_source]
  have hinv : (extChartAt I y).symm (extChartAt I y x) = x := (extChartAt I y).left_inv hxy'
  have htgt : (extChartAt I y).target ∈ 𝓝 (extChartAt I y x) :=
    mem_interior_iff_mem_nhds.1 ((ModelWithCorners.isInteriorPoint_iff_of_mem_atlas
      (n := 2) (by norm_num) (chart_mem_atlas H y) hxy).1 hx)
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I 2 (extChartAt I y).symm (extChartAt I y x) :=
    (contMDiffOn_extChartAt_symm y).contMDiffAt htgt
  have hfz : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f ((extChartAt I y).symm (extChartAt I y x)) := by
    rw [hinv]
    exact hf
  have hg : ContDiffAt ℝ 2 (f ∘ (extChartAt I y).symm) (extChartAt I y x) :=
    (hfz.comp _ hsymm).contDiffAt
  have h0 : fderiv ℝ (f ∘ (extChartAt I y).symm) (extChartAt I y x) = 0 := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp _ (hfz.mdifferentiableAt (by norm_num))
      (hsymm.mdifferentiableAt (by norm_num)), hinv, hcrit]
    exact ContinuousLinearMap.zero_comp _
  refine hessian_of_eventuallyEq_comp hx (contMDiffAt_extChartAt' hxy) hg h0 ?_ u v
  filter_upwards [(chartAt H y).open_source.mem_nhds hxy] with x' hx'
  rw [Function.comp_apply, Function.comp_apply,
    (extChartAt I y).left_inv (by rwa [extChartAt_source])]

/-- The differential of the jet `j^k f (x)` is the differential of `f` at `x`. -/
theorem differential_jet {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] {k : ℕ} (hk : 1 ≤ k) (f : C^∞⟮I, M; I', N⟯) (x : M) :
    JetSpace.differential hk (jet I I' k f x) = mfderiv I I' f x :=
  rfl

/-- The Hessian of the critical `2`-jet `j^2 f (x)` is the Hessian of `f` at `x`. -/
theorem jetHessian_jet (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M)
    (h : jet I 𝓘(ℝ, ℝ) 2 f x ∈ JetSpace.corankStratum I M one_le_two 1) :
    JetSpace.hessian ⟨_, h⟩ = hessian I f x :=
  rfl

end ChartIndependence

section Boundary

/-- The coordinate `t ↦ t` of the closed half-line `[0, ∞)`, a smooth function on a manifold with
boundary. -/
def halfLineCoord : C^∞⟮𝓡∂ 1, EuclideanHalfSpace 1; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x => x.1 0, (EuclideanSpace.proj (0 : Fin 1)).contMDiff.comp (𝓡∂ 1).contMDiff⟩

/-- The end point `0` of the closed half-line. -/
def halfLineZero : EuclideanHalfSpace 1 := ⟨0, le_rfl⟩

/-- On the range of the model the coordinate of the half-line, read in the preferred
chart at the end point, is the coordinate of the model space. -/
theorem writtenInExtChartAt_halfLineCoord (z : EuclideanSpace ℝ (Fin 1)) (hz : z ∈ range (𝓡∂ 1)) :
    writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineZero halfLineCoord z = z 0 := by
  obtain ⟨w, rfl⟩ := hz
  have h1 : (extChartAt (𝓡∂ 1) halfLineZero).symm ((𝓡∂ 1) w) = w := by
    simpa [extChartAt, chartAt_self_eq] using (𝓡∂ 1).left_inv w
  show extChartAt 𝓘(ℝ, ℝ) _ (halfLineCoord ((extChartAt (𝓡∂ 1) halfLineZero).symm ((𝓡∂ 1) w))) = _
  rw [h1]
  rfl

/-- At the end point of the closed half-line, a boundary point, the differential of the `1`-jet
of the coordinate is the one-sided derivative: it sends the unit vector to `1`. -/
theorem differential_jet_halfLineCoord :
    JetSpace.differential le_rfl (jet (𝓡∂ 1) 𝓘(ℝ, ℝ) 1 halfLineCoord halfLineZero)
      (EuclideanSpace.single 0 1) = 1 := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.2 ENat.top_ne_zero
  have h : JetSpace.differential le_rfl (jet (𝓡∂ 1) 𝓘(ℝ, ℝ) 1 halfLineCoord halfLineZero) =
      mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord halfLineZero := rfl
  rw [h, (halfLineCoord.contMDiff.mdifferentiableAt hn).mfderiv]
  have hp : extChartAt (𝓡∂ 1) halfLineZero halfLineZero ∈ range (𝓡∂ 1) :=
    extChartAt_target_subset_range halfLineZero (mem_extChartAt_target halfLineZero)
  rw [fderivWithin_congr (f := EuclideanSpace.proj (0 : Fin 1))
    (fun z hz => writtenInExtChartAt_halfLineCoord z hz)
    (writtenInExtChartAt_halfLineCoord _ hp),
    ContinuousLinearMap.fderivWithin _ ((𝓡∂ 1).uniqueDiffOn _ hp)]
  simp

end Boundary

section OneJetsOfTheLine

open JetGenericSanity

/-- On the line the differential of a function vanishes exactly when its derivative does. -/
theorem fderiv_eq_zero_iff_deriv (f : ℝ → ℝ) (x : ℝ) : fderiv ℝ f x = 0 ↔ deriv f x = 0 := by
  constructor
  · intro h
    rw [← fderiv_apply_one_eq_deriv, h]; rfl
  · intro h
    rw [← toSpanSingleton_deriv, h]; simp

/-- In the corank stratification of `J^1(ℝ, ℝ)` the jet of `f` at `x` lies in the stratum `S_0`
exactly when `f' x ≠ 0`, and in the stratum `S_1` exactly when `f' x = 0`. -/
theorem jet_mem_oneJetStratification_iff (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ) :
    (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x ∈ oneJetStratification.stratum (0 : Fin 2) ↔ deriv f x ≠ 0) ∧
      (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x ∈ oneJetStratification.stratum (1 : Fin 2) ↔
        deriv f x = 0) := by
  have h0 : oneJetStratification.stratum (0 : Fin 2) = JetSpace.regularJets :=
    congrFun oneJetStratum_eq 0
  have h1 : oneJetStratification.stratum (1 : Fin 2) = JetSpace.criticalJets :=
    congrFun oneJetStratum_eq 1
  rw [h0, h1]
  exact ⟨JetSpace.jet_mem_regularJets_iff f x, JetSpace.jet_mem_criticalJets_iff f x⟩

/-- The strata of the stratification of `J^1(ℝ, ℝ)` are the corank strata `S_0 = {df ≠ 0}` and
`S_1 = {df = 0}`. -/
theorem oneJetStratification_stratum (r : Fin 2) :
    oneJetStratification.stratum r = JetSpace.corankStratum 𝓘(ℝ, ℝ) ℝ le_rfl r := by
  ext σ
  obtain ⟨f, x, rfl⟩ := JetSpace.exists_jet_eq 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 σ
  fin_cases r
  · change jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x ∈ oneJetStratification.stratum (0 : Fin 2) ↔
      jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x ∈ JetSpace.corankStratum 𝓘(ℝ, ℝ) ℝ le_rfl 0
    rw [(jet_mem_oneJetStratification_iff f x).1, mem_corankStratum_zero_iff,
      show JetSpace.differential le_rfl (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x) = fderiv ℝ f x from
        mfderiv_eq_fderiv, ne_eq, ne_eq, fderiv_eq_zero_iff_deriv]
  · change jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x ∈ oneJetStratification.stratum (1 : Fin 2) ↔
      jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x ∈ JetSpace.corankStratum 𝓘(ℝ, ℝ) ℝ le_rfl 1
    rw [(jet_mem_oneJetStratification_iff f x).2, jet_mem_corankStratum_one_iff,
      fderiv_eq_zero_iff_deriv]

/-- The stratum `S_0` has dimension `3` and the stratum `S_1` has dimension `2`. -/
theorem oneJetStratification_dim :
    oneJetStratification.dim (0 : Fin 2) = 3 ∧ oneJetStratification.dim (1 : Fin 2) = 2 :=
  ⟨rfl, rfl⟩

/-- The stratum `S_0 = {df ≠ 0}` is open in `J^1(ℝ, ℝ)`, and `S_1 = {df = 0}` is closed. -/
theorem isOpen_oneJetStratification_zero :
    IsOpen (oneJetStratification.stratum (0 : Fin 2)) ∧
      IsClosed (oneJetStratification.stratum (1 : Fin 2)) := by
  have h0 : oneJetStratification.stratum (0 : Fin 2) = JetSpace.regularJets :=
    congrFun oneJetStratum_eq 0
  have h1 : oneJetStratification.stratum (1 : Fin 2) = JetSpace.regularJetsᶜ := by
    rw [JetSpace.regularJets_eq_compl, compl_compl]
    exact congrFun oneJetStratum_eq 1
  rw [h0, h1]
  exact ⟨JetSpace.isOpen_regularJets, JetSpace.isOpen_regularJets.isClosed_compl⟩

/-- `J^1(ℝ, ℝ) ≅ ℝ³ = S_0 ⊔ S_1`: a diffeomorphism of the jet space with `ℝ³` takes the jet of
`f` at `x` to `(x, f x, f' x)`, the stratum `S_0` onto the open set `p ≠ 0` and the stratum `S_1`
onto the plane `p = 0`. -/
theorem exists_diffeomorph_oneJetStratification :
    ∃ Φ : Diffeomorph 𝓘(ℝ, JetSpace.Model ℝ ℝ 1) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1) (ℝ × ℝ × ℝ) ∞,
      (∀ (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ),
        Φ (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x) = (x, f x, deriv f x)) ∧
      Φ '' oneJetStratification.stratum (0 : Fin 2) = {w | w.2.2 ≠ 0} ∧
      Φ '' oneJetStratification.stratum (1 : Fin 2) = {w | w.2.2 = 0} := by
  have h0 : oneJetStratification.stratum (0 : Fin 2) = JetSpace.regularJets :=
    congrFun oneJetStratum_eq 0
  have h1 : oneJetStratification.stratum (1 : Fin 2) = JetSpace.criticalJets :=
    congrFun oneJetStratum_eq 1
  rw [h0, h1]
  refine ⟨JetSpace.lineDiffeomorph, JetSpace.lineDiffeomorph_jet, ?_, ?_⟩
  · ext w
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact (JetSpace.mem_regularJets_iff σ).1 hσ
    · intro hw
      refine ⟨JetSpace.lineDiffeomorph.symm w, (JetSpace.mem_regularJets_iff _).2 ?_,
        JetSpace.lineDiffeomorph.apply_symm_apply w⟩
      rw [← JetSpace.lineDiffeomorph_apply, JetSpace.lineDiffeomorph.apply_symm_apply]
      exact hw
  · ext w
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact (JetSpace.mem_criticalJets_iff σ).1 hσ
    · intro hw
      refine ⟨JetSpace.lineDiffeomorph.symm w, (JetSpace.mem_criticalJets_iff _).2 ?_,
        JetSpace.lineDiffeomorph.apply_symm_apply w⟩
      rw [← JetSpace.lineDiffeomorph_apply, JetSpace.lineDiffeomorph.apply_symm_apply]
      exact hw

/-- A point `x` of the line is a nondegenerate critical point of `f` exactly when `f' x = 0` and
`f'' x ≠ 0`. -/
theorem isNondegenerateCriticalPoint_real_iff (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ) :
    IsNondegenerateCriticalPoint 𝓘(ℝ, ℝ) f x ↔ deriv f x = 0 ∧ deriv (deriv f) x ≠ 0 := by
  have key : ∀ h : jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 f x ∈ JetSpace.corankStratum 𝓘(ℝ, ℝ) ℝ one_le_two 1,
      ((JetSpace.hessian ⟨_, h⟩ : ℝ →ₗ[ℝ] ℝ →L[ℝ] ℝ) ∈
        LinearMap.corankLocus ℝ ℝ (ℝ →L[ℝ] ℝ) 0) ↔ deriv (deriv f) x ≠ 0 := by
    intro h
    have hH : JetSpace.hessian ⟨_, h⟩ = fderiv ℝ (fderiv ℝ f) x := hessian_real f x
    change Module.finrank ℝ (LinearMap.range (JetSpace.hessian ⟨_, h⟩ : ℝ →ₗ[ℝ] ℝ →L[ℝ] ℝ)) + 0 =
      min (Module.finrank ℝ ℝ) (Module.finrank ℝ (ℝ →L[ℝ] ℝ)) ↔ _
    rw [finrank_clm_real, Module.finrank_self, min_self, add_zero, hH,
      ← fderiv_fderiv_apply_one]
    have hle : Module.finrank ℝ (LinearMap.range
        (fderiv ℝ (fderiv ℝ f) x : ℝ →ₗ[ℝ] ℝ →L[ℝ] ℝ)) ≤ 1 :=
      (LinearMap.finrank_range_le _).trans (Module.finrank_self ℝ).le
    constructor
    · intro h1 h0
      have hz : (fderiv ℝ (fderiv ℝ f) x : ℝ →ₗ[ℝ] ℝ →L[ℝ] ℝ) = 0 := by
        refine LinearMap.ext_ring (ContinuousLinearMap.ext_ring ?_)
        simpa using h0
      rw [hz, LinearMap.range_zero, finrank_bot] at h1
      exact zero_ne_one h1
    · intro hne
      refine le_antisymm hle ?_
      rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
      intro h0
      exact hne (by
        have := congrArg (fun φ : ℝ →ₗ[ℝ] ℝ →L[ℝ] ℝ => φ 1 1) h0
        simpa using this)
  constructor
  · rintro ⟨h, hmem⟩
    exact ⟨(fderiv_eq_zero_iff_deriv f x).1 ((jet_mem_corankStratum_one_iff _ f x).1 h),
      (key h).1 hmem⟩
  · rintro ⟨h1, h2⟩
    have h : jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 f x ∈ JetSpace.corankStratum 𝓘(ℝ, ℝ) ℝ one_le_two 1 :=
      (jet_mem_corankStratum_one_iff _ f x).2 ((fderiv_eq_zero_iff_deriv f x).2 h1)
    exact ⟨h, (key h).2 h2⟩

/-- A smooth function on the line is generic relative to the corank stratification of
`J^1(ℝ, ℝ)`, its jet prolongation being transverse to both strata, exactly when all its critical
points are nondegenerate: the generic functions are the Morse functions. -/
theorem oneJetStratification_isGeneric_iff_forall_isNondegenerateCriticalPoint
    (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :
    oneJetStratification.IsGeneric f ↔
      ∀ x, deriv f x = 0 → IsNondegenerateCriticalPoint 𝓘(ℝ, ℝ) f x := by
  rw [oneJetStratification_isGeneric_iff]
  refine forall_congr' fun x => ?_
  rw [isNondegenerateCriticalPoint_real_iff]
  exact ⟨fun h h1 => ⟨h1, h h1⟩, fun h h1 => (h h1).2⟩

/-- `cos` is generic relative to the corank stratification of `J^1(ℝ, ℝ)`: at its critical
points `sin x = 0`, and there `cos x ≠ 0`. -/
theorem isGeneric_cos : oneJetStratification.IsGeneric cosR := by
  rw [oneJetStratification_isGeneric_iff]
  change ∀ x, deriv Real.cos x = 0 → deriv (deriv Real.cos) x ≠ 0
  intro x hx
  rw [Real.deriv_cos] at hx
  rw [Real.deriv_cos']
  simp only [deriv.fun_neg', Real.deriv_sin, ne_eq, neg_eq_zero]
  intro hc
  have := Real.sin_sq_add_cos_sq x
  rw [neg_eq_zero.1 hx, hc] at this
  norm_num at this

/-- The zero function is not generic relative to the corank stratification of `J^1(ℝ, ℝ)`: all
its points are degenerate critical points. -/
theorem not_isGeneric_zero : ¬ oneJetStratification.IsGeneric zeroR :=
  fun h => not_isNondegenerateCriticalPoint_zero
    ((oneJetStratification_isGeneric_iff_forall_isNondegenerateCriticalPoint zeroR).1 h 0
      (by change deriv (fun _ : ℝ => (0 : ℝ)) 0 = 0; simp))

end OneJetsOfTheLine

end JetTransversalitySanity

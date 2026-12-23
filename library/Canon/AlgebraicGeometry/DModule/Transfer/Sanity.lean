import Canon.AlgebraicGeometry.DModule.Transfer
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.Algebra.Module.Determinant

open scoped Manifold Topology ContDiff Polynomial
open TopologicalSpace Set Filter

noncomputable section

namespace TransferSanity

section ScaledLine

/-- `ℝ` with the preferred chart `t ↦ σ(x) t` at `x`.
Catalogue: rt-def-relative-density-sheaf. -/
def ScaledLine : Type := ℝ

/-- The topology of `ScaledLine` is that of `ℝ`.
Catalogue: rt-def-relative-density-sheaf. -/
instance : TopologicalSpace ScaledLine := inferInstanceAs (TopologicalSpace ℝ)

/-- The scale `σ(x)` of the chart at `x`. Catalogue: rt-def-relative-density-sheaf. -/
def scale (x : ℝ) : ℝ := if x < 0 then -2 else 1

/-- `σ(x) ≠ 0`. Catalogue: rt-def-relative-density-sheaf. -/
theorem scale_ne_zero (x : ℝ) : scale x ≠ 0 := by
  unfold scale
  split_ifs <;> norm_num

/-- The chart `t ↦ σ(x) t`. Catalogue: rt-def-relative-density-sheaf. -/
def scaledChart (x : ℝ) : OpenPartialHomeomorph ScaledLine ℝ :=
  (Homeomorph.mulLeft₀ (scale x) (scale_ne_zero x)).toOpenPartialHomeomorph

/-- The charted-space structure of `ScaledLine`.
Catalogue: rt-def-relative-density-sheaf. -/
instance : ChartedSpace ℝ ScaledLine where
  atlas := range scaledChart
  chartAt x := scaledChart x
  mem_chart_source _ := trivial
  chart_mem_atlas x := ⟨x, rfl⟩

/-- `ScaledLine` is a real analytic manifold. Catalogue: rt-def-relative-density-sheaf. -/
instance : IsManifold 𝓘(ℝ, ℝ) ω ScaledLine :=
  isManifold_of_contDiffOn _ _ _ (by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    have e : (𝓘(ℝ, ℝ) ∘ ((scaledChart a).symm ≫ₕ scaledChart b) ∘ 𝓘(ℝ, ℝ).symm) =
        fun t => scale b * ((scale a)⁻¹ * t) := rfl
    rw [e]
    exact (contDiff_const.mul (contDiff_const.mul contDiff_id)).contDiffOn)

/-- The Jacobian of the chart change from `x` to `y` is `σ(y) σ(x)⁻¹`.
Catalogue: rt-def-relative-density-sheaf. -/
theorem det_tangentCoordChange_scaled (x y z : ScaledLine) :
    (tangentCoordChange 𝓘(ℝ, ℝ) x y z).det = scale y * (scale x)⁻¹ := by
  have hd : HasDerivAt (fun t : ℝ => scale y * (scale x)⁻¹ * t) (scale y * (scale x)⁻¹)
      (extChartAt 𝓘(ℝ, ℝ) x z) :=
    ((hasDerivAt_id _).const_mul (scale y * (scale x)⁻¹)).congr_deriv (mul_one _)
  have hfun : (extChartAt 𝓘(ℝ, ℝ) y ∘ (extChartAt 𝓘(ℝ, ℝ) x).symm) =
      fun t : ℝ => scale y * (scale x)⁻¹ * t := by
    funext t
    show scale y * ((scale x)⁻¹ * t) = _
    rw [mul_assoc]
  rw [tangentCoordChange_def, hfun, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
    hd.hasFDerivAt.fderiv, ContinuousLinearMap.det_toSpanSingleton]

/-- On `ℝ` with its identity chart every chart change has Jacobian `1`.
Catalogue: rt-def-relative-density-sheaf. -/
theorem det_tangentCoordChange_real (x y z : ℝ) : (tangentCoordChange 𝓘(ℝ, ℝ) x y z).det = 1 := by
  rw [tangentCoordChange_def, extChartAt_model_space_eq_id, extChartAt_model_space_eq_id]
  simp only [PartialEquiv.refl_coe, PartialEquiv.refl_symm, CompTriple.comp_eq,
    modelWithCornersSelf_coe, range_id, id_eq, fderivWithin_univ, fderiv_id, LinearMap.det_ring,
    ContinuousLinearMap.coe_id, LinearMap.id_coe]

/-- The identity map `ScaledLine → ℝ`. Catalogue: rt-def-relative-density-sheaf. -/
def toReal : ScaledLine → ℝ := fun t => t

/-- The relative density of the identity is trivial: the coefficient `1` in every chart is a
section of `ν_{M/M}` on `ScaledLine`, although it is not a density there. Catches `ν_{M/N}` built
without the `f⁻¹ν_N^{⊗-1}` twist (`ν_M`), with `f⁻¹ν_N` in place of its inverse (`ν_M^{⊗2}`),
or without the `ν_M` factor (`ν_M^{⊗-1}`). Catalogue: rt-def-relative-density-sheaf. -/
theorem one_mem_relativeDensity_id :
    (relativeDensityLocalPredicate 𝓘(ℝ, ℝ) ScaledLine 𝓘(ℝ, ℝ) ScaledLine id).pred (U := ⊤)
      (fun _ => (1 : ℂ)) := by
  intro x
  refine ⟨fun _ => 1, analyticAt_const, Eventually.of_forall fun y _ => ?_⟩
  have hne (a b : ScaledLine) : (tangentCoordChange 𝓘(ℝ, ℝ) a b b).det ≠ 0 := by
    rw [det_tangentCoordChange_scaled]
    exact mul_ne_zero (scale_ne_zero _) (inv_ne_zero (scale_ne_zero _))
  simp only [id_eq, one_mul]
  rw [div_self (abs_ne_zero.2 (hne _ _)), Complex.ofReal_one]

/-- For the map `ScaledLine → ℝ` (identity chart on `ℝ`, so `ν_ℝ` is trivialised), the density
`|dt|`, coefficient `1/|σ(y)|` in the chart at `y`, is a section of `ν_{M/ℝ}`. Catches `ν_{M/N}`
without the `ν_M` factor. Catalogue: rt-def-relative-density-sheaf. -/
theorem invAbsScale_mem_relativeDensity_real :
    (relativeDensityLocalPredicate 𝓘(ℝ, ℝ) ScaledLine 𝓘(ℝ, ℝ) ℝ toReal).pred (U := ⊤)
      (fun y => (((|scale y.1|)⁻¹ : ℝ) : ℂ)) := by
  intro x
  refine ⟨fun _ => (((|scale x.1|)⁻¹ : ℝ) : ℂ), analyticAt_const,
    Eventually.of_forall fun y _ => ?_⟩
  dsimp only
  rw [det_tangentCoordChange_scaled, det_tangentCoordChange_real, abs_one, div_one,
    ← Complex.ofReal_mul, abs_mul, abs_inv, ← mul_assoc,
    inv_mul_cancel₀ (abs_ne_zero.2 (scale_ne_zero y)), one_mul]

end ScaledLine

section DiffOp

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- The order filtration is increasing. Catalogue: rt-con-transfer-bimodule-d-x-y-2. -/
theorem diffOpOrderLT_mono (φ : B →ₐ[k] A) : Monotone (Algebra.diffOpOrderLT φ) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero =>
    intro P hP
    rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot] at hP
    rw [hP]
    exact zero_mem _
  | succ n ih =>
    intro P hP
    rw [Algebra.mem_diffOpOrderLT_succ] at hP ⊢
    exact fun b => ih (hP b)

/-- A `k`-derivation of `A` is a differential operator of order `≤ 1` (`[[D, b], c] = 0`).
Catches commutators with the wrong sign pattern (anticommutators).
Catalogue: rt-con-transfer-bimodule-d-x-y-2. -/
theorem derivation_mem_diffOpOrderLT_two (D : Derivation k A A) :
    (D : A →ₗ[k] A) ∈ Algebra.diffOpOrderLT (AlgHom.id k A) 2 := by
  refine (Algebra.mem_diffOpOrderLT_succ _ 1 _).2 fun b =>
    (Algebra.mem_diffOpOrderLT_succ _ 0 _).2 fun c => ?_
  rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
  refine LinearMap.ext fun x => ?_
  simp [Algebra.diffOpCommutator, Derivation.leibniz, smul_eq_mul]; ring

/-- The translation `T f = f(X + 1)` on `k[X]` is not a differential operator: `[T, X] = T`, so
`T` would have order below every bound. Catches a filtration that does not start from `0`, a
commutator rescaled by a constant (which vanishes in characteristic `2`), and `D_X = End_k(A)`.
Catalogue: rt-con-transfer-bimodule-d-x-y-2. -/
theorem taylor_not_mem_diffOp [Nontrivial k] :
    (Polynomial.taylor (1 : k) : k[X] →ₗ[k] k[X]) ∉ Algebra.diffOp k k[X] := by
  intro h
  have h' : (Polynomial.taylor (1 : k) : k[X] →ₗ[k] k[X]) ∈
      Algebra.diffOpAlong (AlgHom.id k k[X]) := h
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ (diffOpOrderLT_mono _).directed_le).1 h'
  have hc : Algebra.diffOpCommutator (AlgHom.id k k[X]) (Polynomial.taylor 1) Polynomial.X =
      Polynomial.taylor 1 := LinearMap.ext fun f => by
    simp [Algebra.diffOpCommutator, Polynomial.taylor_mul, Polynomial.taylor_X]; ring
  have key (n : ℕ) : (Polynomial.taylor (1 : k) : k[X] →ₗ[k] k[X]) ∉
      Algebra.diffOpOrderLT (AlgHom.id k k[X]) n := by
    induction n with
    | zero =>
      intro h0
      rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot] at h0
      have := LinearMap.congr_fun h0 1
      simp [Polynomial.taylor_one] at this
    | succ n ih =>
      intro h1
      rw [Algebra.mem_diffOpOrderLT_succ] at h1
      exact ih (hc ▸ h1 Polynomial.X)
  exact key n hn

/-- Test, `φ = id`: `D_{X→X} = D_X`, with `D_X` acting by left and `D_Xᵐᵒᵖ` by right
multiplication. Catches the two actions swapped or composed on the wrong side.
Catalogue: rt-con-transfer-bimodule-d-x-y-2. -/
theorem diffOpAlong_id_smul (Q R : Algebra.diffOp k A)
    (P : Algebra.diffOpAlong (AlgHom.id k A)) :
    (Q • P : Algebra.diffOpAlong (AlgHom.id k A)).1 = Q.1 * P.1 ∧
      (MulOpposite.op R • P : Algebra.diffOpAlong (AlgHom.id k A)).1 = P.1 * R.1 :=
  ⟨rfl, rfl⟩

/-- Degenerate case `X = Spec k`: every `k`-linear endomorphism of `k` is multiplication by a
scalar, of order `0`, so `D_k = End_k(k)`. Catches a filtration without the order-`0` operators
(`diffOpOrderLT φ 1 = ⊥`). Catalogue: rt-con-transfer-bimodule-d-x-y-2. -/
theorem diffOp_self_eq_top : Algebra.diffOp k k = ⊤ := by
  refine eq_top_iff.2 fun P _ => Submodule.mem_iSup_of_mem 1 fun b => ?_
  rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
  refine LinearMap.ext_ring ?_
  simp only [Algebra.diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq, mul_one,
    LinearMap.zero_apply]
  rw [← smul_eq_mul b (P 1), ← map_smul, smul_eq_mul, mul_one, sub_self]

end DiffOp

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N]

/-- For `f = id`, `𝒟_{M→M} = 𝒟_M` (all differential operators on `𝒜_M(U)`, not only those of
order `0`). Catches `𝒟_{M→N}` collapsed to `𝒜_M ⊗_{f⁻¹𝒜_N} f⁻¹𝒜_N`.
Catalogue: rt-def-d-module-transfer-bimodule. -/
theorem transferBimodule_id (U : Opens M) :
    transferBimodule (I := I) (J := I) contMDiff_id U U (mapsTo_id _) =
      Algebra.diffOpAlong (AlgHom.id ℂ (realAnalyticSubalgebra I M U)) := by
  have e : realAnalyticPullback (I := I) (J := I) contMDiff_id (mapsTo_id (U : Set M)) =
      AlgHom.id ℂ _ := AlgHom.ext fun _ => rfl
  unfold transferBimodule
  rw [e]

/-- The pullback `f^*` (the section `1 ⊗ 1`) lies in `𝒟_{M→N}`: it has order `0` along `f^*`.
Catalogue: rt-def-d-module-transfer-bimodule. -/
theorem pullback_mem_transferBimodule {f : M → N} (hf : ContMDiff I J ω f) (U : Opens M)
    (V : Opens N) (h : MapsTo f U V) :
    (realAnalyticPullback hf h).toLinearMap ∈ transferBimodule hf U V h := by
  refine Submodule.mem_iSup_of_mem 1 ((Algebra.mem_diffOpOrderLT_succ _ 0 _).2 fun b => ?_)
  rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
  refine LinearMap.ext fun a => ?_
  simp [Algebra.diffOpCommutator]

/-- For connected `U`, if `Q ∈ 𝒟_M(U)` acts on `𝒜_M(U)` as multiplication by `a`, then `Q` acts
on `𝒟_{M→N}(U, V)` as `a` does: `Q • P = a • P`. Ties the left `𝒟_M(U)`-action (through
`differentialOperatorToDiffOp`) to the `𝒜_M(U)`-module structure. Catches a left action that
ignores `Q`, one applied through the wrong open set, and an `𝒜_M(U)`-action that is not
composition with multiplication. Catalogue: rt-def-d-module-transfer-bimodule. -/
theorem differentialOperator_smul_eq_smul [I.Boundaryless] {f : M → N} (hf : ContMDiff I J ω f)
    (U : Opens M) (V : Opens N) (h : MapsTo f U V) [Fact (IsConnected (U : Set M))]
    (Q : differentialOperatorSections I M U) (a : realAnalyticSubalgebra I M U)
    (hQ : ∀ g, Q.1.1 ⟨U, le_rfl⟩ g = a * g) (P : transferBimodule hf U V h) :
    Q • P = a • P :=
  Subtype.ext (LinearMap.ext fun b => hQ (P.1 b))

end Transfer

section RealLine

/-- The translation `t ↦ t + 1` of `ℝ` is real analytic.
Catalogue: rt-def-d-module-transfer-bimodule. -/
theorem contMDiff_add_one : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ω fun t : ℝ => t + 1 :=
  (contDiff_id.add contDiff_const).contMDiff

/-- The translation `T a = a(· + 1)` on `𝒜_ℝ(ℝ)`.
Catalogue: rt-def-d-module-transfer-bimodule. -/
def translate : realAnalyticSubalgebra 𝓘(ℝ, ℝ) ℝ ⊤ →ₗ[ℂ] realAnalyticSubalgebra 𝓘(ℝ, ℝ) ℝ ⊤ :=
  (realAnalyticPullback (U := ⊤) (V := ⊤) contMDiff_add_one fun _ _ => trivial).toLinearMap

/-- The coordinate `x` of `ℝ` as a real analytic function.
Catalogue: rt-def-d-module-transfer-bimodule. -/
def coord : realAnalyticSubalgebra 𝓘(ℝ, ℝ) ℝ ⊤ :=
  ⟨fun y => (y.1 : ℂ), (Complex.ofRealCLM.contDiff.contMDiff.comp contMDiff_subtype_val :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ω fun y : (⊤ : Opens ℝ) => (y.1 : ℂ))⟩

/-- In the analytic setting, `f = id` on `ℝ`: the translation `a ↦ a(· + 1)` of `𝒜_ℝ(ℝ)` is not a
section of `𝒟_{ℝ→ℝ}`, since `[T, x] = T` leaves it below every order bound. Catches `𝒟_{M→N}`
taken to be all `ℂ`-linear maps `𝒜_N(V) → 𝒜_M(U)`, and a filtration not starting from `0`.
Catalogue: rt-def-d-module-transfer-bimodule. -/
theorem translate_not_mem_transferBimodule :
    translate ∉
      transferBimodule (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) contMDiff_id ⊤ ⊤ (mapsTo_id _) := by
  intro h
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ (diffOpOrderLT_mono _).directed_le).1 h
  have hc : Algebra.diffOpCommutator (realAnalyticPullback (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ))
      contMDiff_id (mapsTo_id ((⊤ : Opens ℝ) : Set ℝ))) translate coord = translate := by
    refine LinearMap.ext fun a => Subtype.ext (funext fun y => ?_)
    show ((y.1 + 1 : ℝ) : ℂ) * a.1 ⟨y.1 + 1, trivial⟩ - (y.1 : ℂ) * a.1 ⟨y.1 + 1, trivial⟩ =
      a.1 ⟨y.1 + 1, trivial⟩
    push_cast
    ring
  have key (n : ℕ) : translate ∉ Algebra.diffOpOrderLT (realAnalyticPullback (I := 𝓘(ℝ, ℝ))
      (J := 𝓘(ℝ, ℝ)) contMDiff_id (mapsTo_id ((⊤ : Opens ℝ) : Set ℝ))) n := by
    induction n with
    | zero =>
      intro h0
      rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot] at h0
      exact one_ne_zero (α := ℂ) (congrArg (fun s => s.1 ⟨0, trivial⟩) (LinearMap.congr_fun h0 1))
    | succ n ih =>
      intro h1
      rw [Algebra.mem_diffOpOrderLT_succ] at h1
      exact ih (hc ▸ h1 coord)
  exact key n hn

end RealLine

section Spencer

variable {R : Type*} [Ring R]

/-- In two fibre variables with `∂₀ ∂₁ = ∂₁ ∂₀`, the Spencer differential squares to zero.
Catches the differential without the signs `ε(j, T)`. Catalogue: rt-con-spencer-resolution. -/
theorem differential_differential_two (D : Fin 2 → R) (hD : D 0 * D 1 = D 1 * D 0)
    (c : Finset (Fin 2) → R) :
    SpencerComplex.differential D (SpencerComplex.differential D c) = 0 := by
  funext T
  have hT : T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {0, 1} := by revert T; decide
  have e0 : ({0, 1} : Finset (Fin 2)).erase 0 = {1} := by decide
  have e1 : ({0, 1} : Finset (Fin 2)).erase 1 = {0} := by decide
  have s0 : SpencerComplex.sign (0 : Fin 2) {0, 1} = 1 := by decide
  have s1 : SpencerComplex.sign (1 : Fin 2) {0, 1} = -1 := by decide
  have s0' : SpencerComplex.sign (0 : Fin 2) {0} = 1 := by decide
  have s1' : SpencerComplex.sign (1 : Fin 2) {1} = 1 := by decide
  rcases hT with rfl | rfl | rfl | rfl <;>
    simp [SpencerComplex.differential, Finset.sum_insert, e0, e1, s0, s1, s0', s1', ← mul_assoc,
      hD]

/-- The Spencer differential is a map of right `𝒟_M`-modules: `d(c · r) = d(c) · r`. Catches
the vector fields `∂_j` multiplied on the right. Catalogue: rt-con-spencer-resolution. -/
theorem differential_mul_right {l : ℕ} (D : Fin l → R) (c : Finset (Fin l) → R) (r : R)
    (T : Finset (Fin l)) :
    SpencerComplex.differential D (fun S => c S * r) T = SpencerComplex.differential D c T * r := by
  simp [SpencerComplex.differential, Finset.sum_mul, mul_assoc]

/-- With fibre dimension `0` the augmentation `R → R / Σ_j D_j R` is injective (in the intended
instance `𝒟_M(U) → 𝒟_M(U) / 0`). Catalogue: rt-con-spencer-resolution. -/
theorem augmentation_injective_zero (D : Fin 0 → R) :
    Function.Injective (SpencerComplex.augmentation D) := by
  rw [← LinearMap.ker_eq_bot, SpencerComplex.augmentation, Submodule.ker_mkQ, range_eq_empty,
    Submodule.span_empty]

end Spencer

end TransferSanity

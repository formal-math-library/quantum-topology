import Canon.Geometry.Manifold.Analytic.DefiningFunction
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Set Filter Manifold
open scoped Manifold Topology ContDiff
noncomputable section

namespace Manifold.DefiningFunctionSanity

/-- The zero function is a defining function of the whole space. -/
theorem isDefiningFunction_univ (M : Type*) [TopologicalSpace M] :
    IsDefiningFunction (univ : Set M) 0 :=
  ⟨fun _ => le_rfl, by ext; simp, continuous_const⟩

/-- The distance to a nonempty closed subset of a metric space is a defining function for it. -/
theorem isDefiningFunction_infDist {M : Type*} [PseudoMetricSpace M] {A : Set M}
    (hA : IsClosed A) (hne : A.Nonempty) : IsDefiningFunction A fun x => Metric.infDist x A := by
  refine ⟨fun _ => Metric.infDist_nonneg, ?_, Metric.continuous_infDist_pt A⟩
  ext x
  exact (hA.mem_iff_infDist_zero hne).symm

/-- A set with a defining function is closed. -/
theorem isClosed_of_isDefiningFunction {M : Type*} [TopologicalSpace M] {A : Set M} {m : M → ℝ}
    (h : IsDefiningFunction A m) : IsClosed A :=
  h.preimage_zero ▸ isClosed_singleton.preimage h.continuous

/-- The open interval `(0, 1)` has no defining function. The function that is `0` on it and `1` off
it is none: it is not continuous. -/
theorem not_isDefiningFunction_Ioo (m : ℝ → ℝ) : ¬ IsDefiningFunction (Ioo 0 1) m := fun h => by
  have hc := (isClosed_of_isDefiningFunction h).closure_eq
  rw [closure_Ioo zero_ne_one] at hc
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  rw [hc] at h0
  exact lt_irrefl _ h0.1

/-- `id : ℝ → ℝ` is not a defining function of `{0}`: it takes negative values. -/
theorem not_isDefiningFunction_id : ¬ IsDefiningFunction ({0} : Set ℝ) id := fun h => by
  have := h.nonneg (-1)
  norm_num at this

/-- The constant `1` is not a defining function of `{0}`: its zero set is empty. -/
theorem not_isDefiningFunction_one : ¬ IsDefiningFunction ({0} : Set ℝ) 1 := fun h => by
  have : (0 : ℝ) ∈ (1 : ℝ → ℝ) ⁻¹' {0} := by rw [h.preimage_zero]; rfl
  simp at this

/-- The defining functions of a fixed set form a convex set of functions. -/
theorem convex_isDefiningFunction {M : Type*} [TopologicalSpace M] (A : Set M) :
    Convex ℝ {m : M → ℝ | IsDefiningFunction A m} := by
  rintro m₁ ⟨h₁, e₁, c₁⟩ m₂ ⟨h₂, e₂, c₂⟩ a b ha hb hab
  refine ⟨fun x => ?_, ?_, (c₁.const_smul a).add (c₂.const_smul b)⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (h₁ x)) (mul_nonneg hb (h₂ x))
  · ext x
    simp only [mem_preimage, mem_singleton_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have z₁ : m₁ x = 0 ↔ x ∈ A := by rw [← e₁]; exact Iff.rfl
    have z₂ : m₂ x = 0 ↔ x ∈ A := by rw [← e₂]; exact Iff.rfl
    constructor
    · intro hs
      obtain ⟨q₁, q₂⟩ :=
        (add_eq_zero_iff_of_nonneg (mul_nonneg ha (h₁ x)) (mul_nonneg hb (h₂ x))).1 hs
      rcases mul_eq_zero.1 q₁ with ha0 | hm
      · rcases mul_eq_zero.1 q₂ with hb0 | hm
        · linarith
        · exact z₂.1 hm
      · exact z₁.1 hm
    · intro hx
      rw [z₁.2 hx, z₂.2 hx]
      ring

/-- The bump function vanishes on `A₁ = Z(m₁)`. -/
theorem bumpFunction_eq_zero {M : Type*} [TopologicalSpace M] {A₁ : Set M} {m₁ : M → ℝ}
    (m₂ : M → ℝ) (h₁ : IsDefiningFunction A₁ m₁) {x : M} (hx : x ∈ A₁) :
    bumpFunction m₁ m₂ x = 0 := by
  have h0 : m₁ x = 0 := by rw [← h₁.preimage_zero] at hx; exact hx
  simp [bumpFunction, h0]

/-- The bump function is `1` on `A₂ = Z(m₂)` when `A₁, A₂` are disjoint. -/
theorem bumpFunction_eq_one {M : Type*} [TopologicalSpace M] {A₁ A₂ : Set M} {m₁ m₂ : M → ℝ}
    (h₁ : IsDefiningFunction A₁ m₁) (h₂ : IsDefiningFunction A₂ m₂) (hd : Disjoint A₁ A₂)
    {x : M} (hx : x ∈ A₂) : bumpFunction m₁ m₂ x = 1 := by
  have h0 : m₂ x = 0 := by rw [← h₂.preimage_zero] at hx; exact hx
  have hne : m₁ x ≠ 0 := fun h => hd.ne_of_mem (by rw [← h₁.preimage_zero]; exact h) hx rfl
  have hg : m₁ x ^ 2 / (1 + m₁ x ^ 2) ≠ 0 := div_ne_zero (pow_ne_zero 2 hne) (by positivity)
  simp only [bumpFunction, h0]
  rw [show (0 : ℝ) ^ 2 / (1 + 0 ^ 2) = 0 by norm_num]
  simp only [mul_zero, add_zero]
  exact div_self hg

/-- The bump function of two disjoint sets is continuous. -/
theorem continuous_bumpFunction {M : Type*} [TopologicalSpace M] {A₁ A₂ : Set M} {m₁ m₂ : M → ℝ}
    (h₁ : IsDefiningFunction A₁ m₁) (h₂ : IsDefiningFunction A₂ m₂) (hd : Disjoint A₁ A₂) :
    Continuous (bumpFunction m₁ m₂) := by
  have hg : ∀ {m : M → ℝ}, Continuous m → Continuous fun x => m x ^ 2 / (1 + m x ^ 2) := fun hm =>
    (hm.pow 2).div (continuous_const.add (hm.pow 2)) fun x => by positivity
  have h0 : ∀ t : ℝ, 0 ≤ t ^ 2 / (1 + t ^ 2) := fun t => by positivity
  have hz : ∀ t : ℝ, t ^ 2 / (1 + t ^ 2) = 0 → t = 0 := fun t ht => by
    rcases div_eq_zero_iff.1 ht with h | h
    · exact pow_eq_zero_iff two_ne_zero |>.1 h
    · nlinarith [sq_nonneg t]
  refine ((hg h₁.continuous).add ((hg h₁.continuous).mul (hg h₂.continuous))).div
    ((hg h₁.continuous).add (hg h₂.continuous)) fun x hx => ?_
  obtain ⟨e₁, e₂⟩ := (add_eq_zero_iff_of_nonneg (h0 _) (h0 _)).1 hx
  exact hd.ne_of_mem (by rw [← h₁.preimage_zero]; exact hz _ e₁)
    (by rw [← h₂.preimage_zero]; exact hz _ e₂) rfl

/-- The bump function takes values in `[0, 1]`. -/
theorem bumpFunction_mem_Icc {M : Type*} (m₁ m₂ : M → ℝ) (x : M) :
    bumpFunction m₁ m₂ x ∈ Icc (0 : ℝ) 1 := by
  simp only [bumpFunction]
  have key : ∀ t : ℝ, 0 ≤ t ^ 2 / (1 + t ^ 2) ∧ t ^ 2 / (1 + t ^ 2) ≤ 1 := fun t =>
    ⟨by positivity, div_le_one_of_le₀ (by linarith [sq_nonneg t]) (by positivity)⟩
  obtain ⟨a₁, b₁⟩ := key (m₁ x)
  obtain ⟨a₂, -⟩ := key (m₂ x)
  generalize m₁ x ^ 2 / (1 + m₁ x ^ 2) = g₁ at *
  generalize m₂ x ^ 2 / (1 + m₂ x ^ 2) = g₂ at *
  exact ⟨div_nonneg (add_nonneg a₁ (mul_nonneg a₁ a₂)) (add_nonneg a₁ a₂),
    div_le_one_of_le₀ (by nlinarith [mul_le_mul_of_nonneg_right b₁ a₂]) (add_nonneg a₁ a₂)⟩

/-- `(0, 1)` is a fringed set in `ℝ₊`. -/
theorem isFringedSet_zero : IsFringedSet 0 {x | 0 < x 0 ∧ x 0 < 1} := ⟨1, one_pos, rfl⟩

/-- `(1, 2)` is not a fringed set in `ℝ₊`: a fringed interval starts at `0`. -/
theorem not_isFringedSet_Ioo_one_two : ¬ IsFringedSet 0 {x | 1 < x 0 ∧ x 0 < 2} := by
  rintro ⟨r, hr, e⟩
  have hm : 0 < min r 1 := lt_min hr one_pos
  have hmem : (fun _ => min r 1 / 2 : Fin 1 → ℝ) ∈ {x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 < r} := by
    refine ⟨half_pos hm, ?_⟩
    show min r 1 / 2 < r
    linarith [min_le_left r 1]
  rw [← e] at hmem
  have h1 : 1 < min r 1 / 2 := hmem.1
  linarith [min_le_right r 1]

/-- The open unit square `(0, 1)²` is a fringed set in `ℝ₊²`. -/
theorem isFringedSet_square : IsFringedSet 1 (Set.pi univ fun _ => Ioo (0 : ℝ) 1) := by
  refine ⟨fun x hx i => (hx i (mem_univ i)).1, isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo,
    ⟨1, one_pos, ?_⟩, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx (Fin.castSucc 0) (mem_univ _)
    · intro hy
      refine ⟨Fin.snoc y (1 / 2), fun i _ => ?_, Fin.init_snoc _ _⟩
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; norm_num
      | cast j => rw [Fin.snoc_castSucc, Fin.fin_one_eq_zero j]; exact hy
  · intro x hx t ht htx i _
    by_cases hi : i = Fin.last 1
    · subst hi
      rw [Function.update_self]
      exact ⟨ht, htx.trans (hx (Fin.last 1) (mem_univ _)).2⟩
    · rw [Function.update_of_ne hi]
      exact hx i (mem_univ i)

/-- A rectangle not reaching down to `0` in the last coordinate is not fringed. -/
theorem not_isFringedSet_not_downward :
    ¬ IsFringedSet 1 {x : Fin 2 → ℝ | x 0 ∈ Ioo 0 1 ∧ x (Fin.last 1) ∈ Ioo (1 / 2) 1} := by
  rintro ⟨-, -, -, hd⟩
  have h := hd (fun _ => 3 / 4) ⟨by norm_num, by norm_num⟩ (1 / 4) (by norm_num)
    (by norm_num)
  have h2 := h.2
  rw [Function.update_self] at h2
  norm_num at h2

/-- For the one-stratum stratification of a vector space `E`, `Λ_S` is the zero section. -/
theorem conicalLagrangian_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    conicalLagrangian 𝓘(ℝ, E) (fun _ : Unit => (univ : Set E)) = {p | p.2 = 0} := by
  have hc : ∀ x : E, chartTangentCone 𝓘(ℝ, E) (univ : Set E) x = univ := fun x => by
    rw [chartTangentCone, extChartAt_model_space_eq_id]
    simp
  ext p
  constructor
  · rintro ⟨_, _, h⟩
    ext v
    exact h v (by rw [hc]; exact mem_univ v)
  · intro h
    refine ⟨(), mem_univ _, fun v _ => ?_⟩
    rw [mem_ofPred_eq] at h
    rw [h]
    rfl

/-- The stratification of `ℝ` into the point `{0}` and its complement. -/
def pointStrata : Fin 2 → Set ℝ := ![{0}, {0}ᶜ]

/-- On `ℝ` the chart tangent cone is Mathlib's tangent cone. -/
theorem chartTangentCone_real (S : Set ℝ) (x : ℝ) :
    chartTangentCone 𝓘(ℝ, ℝ) S x = tangentConeAt ℝ S x := by
  rw [chartTangentCone, extChartAt_model_space_eq_id]
  simp

/-- For `{0} ⊔ (ℝ ∖ {0})`, the covector `dx` at `x` lies in `Λ_S` exactly when `x = 0` (the
conormal of the point stratum is all of `T*₀ℝ`, that of the open stratum is zero). -/
theorem covector_id_mem_iff (x : ℝ) :
    (⟨x, ContinuousLinearMap.id ℝ ℝ⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ) ∈
      conicalLagrangian 𝓘(ℝ, ℝ) pointStrata ↔ x = 0 := by
  constructor
  · rintro ⟨α, hα, h⟩
    fin_cases α
    · simpa [pointStrata] using hα
    · by_contra hx
      have hcone : (1 : ℝ) ∈ chartTangentCone 𝓘(ℝ, ℝ) ({0}ᶜ : Set ℝ) x := by
        rw [chartTangentCone_real, tangentConeAt_of_mem_nhds (isOpen_compl_singleton.mem_nhds hx)]
        trivial
      exact one_ne_zero (h 1 hcone)
  · rintro rfl
    refine ⟨0, by simp [pointStrata], fun v hv => ?_⟩
    simp only [pointStrata, Matrix.cons_val_zero] at hv
    rw [chartTangentCone_real] at hv
    have hacc : ¬ AccPt (0 : ℝ) (𝓟 {0}) := by
      rw [accPt_iff_nhds]
      intro h
      obtain ⟨y, ⟨_, hy⟩, hne⟩ := h univ univ_mem
      exact hne hy
    have hv0 := tangentConeAt_subset_zero (𝕜 := ℝ) hacc hv
    rw [show v = 0 by simpa using hv0]
    exact map_zero (ContinuousLinearMap.id ℝ ℝ)

/-- A conical Lagrangian grows under refinement: if every stratum of `S'` lies in each stratum of
`S` it meets, and the strata of `S'` cover those of `S`, then `Λ_S ⊆ Λ_{S'}`. -/
theorem conicalLagrangian_mono_of_refines {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M]
    [ChartedSpace H M] {ι κ : Type*} (S : ι → Set M) (S' : κ → Set M)
    (hsub : ∀ β α, (S' β ∩ S α).Nonempty → S' β ⊆ S α) (hcov : ∀ α, S α ⊆ ⋃ β, S' β) :
    conicalLagrangian I S ⊆ conicalLagrangian I S' := by
  rintro p ⟨α, hα, h⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 (hcov α hα)
  refine ⟨β, hβ, fun v hv => h v ?_⟩
  exact tangentConeAt_mono
    (inter_subset_inter_left _ (preimage_mono (hsub β α ⟨p.proj, hβ, hα⟩))) hv

/-- `0` is a `Λ_S`-critical point of `id` for `{0} ⊔ (ℝ ∖ {0})`, although `d id ≠ 0`. -/
theorem isStratifiedCriticalPoint_id_zero :
    IsStratifiedCriticalPoint 𝓘(ℝ, ℝ) (conicalLagrangian 𝓘(ℝ, ℝ) pointStrata) id 0 := by
  refine ⟨mdifferentiableAt_id, ?_⟩
  rw [mfderiv_id]
  exact (covector_id_mem_iff 0).2 rfl

/-- `0` is a `Λ_S`-critical value of `id` for `{0} ⊔ (ℝ ∖ {0})`. -/
theorem isStratifiedCriticalValue_id_zero :
    IsStratifiedCriticalValue 𝓘(ℝ, ℝ) (conicalLagrangian 𝓘(ℝ, ℝ) pointStrata) id 0 :=
  ⟨0, isStratifiedCriticalPoint_id_zero, rfl⟩

/-- For the one-stratum stratification of `ℝ` every real number is a regular value of `id`. -/
theorem isStratifiedRegularValue_id (r : ℝ) :
    IsStratifiedRegularValue 𝓘(ℝ, ℝ)
      (conicalLagrangian 𝓘(ℝ, ℝ) (fun _ : Unit => (univ : Set ℝ))) id r := by
  rintro ⟨x, ⟨-, hx⟩, -⟩
  rw [conicalLagrangian_univ, mem_ofPred_eq, mfderiv_id] at hx
  exact one_ne_zero (congrArg (fun L => (L (1 : ℝ) : ℝ)) hx)

/-- `|x|` has no `Λ_S`-critical point at `0`: it is not differentiable there. -/
theorem not_isStratifiedCriticalPoint_abs :
    ¬ IsStratifiedCriticalPoint 𝓘(ℝ, ℝ)
      (conicalLagrangian 𝓘(ℝ, ℝ) (fun _ : Unit => (univ : Set ℝ))) (fun x => |x|) 0 :=
  fun ⟨h, _⟩ => not_differentiableAt_abs_zero (mdifferentiableAt_iff_differentiableAt.1 h)

/-- The `Λ_S`-critical values of `id` for `{0} ⊔ (ℝ ∖ {0})` are exactly `{0}`. -/
theorem stratifiedCriticalValues_id_pointStrata :
    stratifiedCriticalValues 𝓘(ℝ, ℝ) (conicalLagrangian 𝓘(ℝ, ℝ) pointStrata) id = {0} := by
  ext r
  constructor
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩
    rw [mfderiv_id] at hx
    exact (covector_id_mem_iff x).1 hx
  · rintro rfl
    exact ⟨0, isStratifiedCriticalPoint_id_zero, rfl⟩

/-- A constant function `c` has exactly one critical value, `c`, for the one-stratum
stratification. -/
theorem stratifiedCriticalValues_const (c : ℝ) :
    stratifiedCriticalValues 𝓘(ℝ, ℝ) (conicalLagrangian 𝓘(ℝ, ℝ) (fun _ : Unit => (univ : Set ℝ)))
      (fun _ => c) = {c} := by
  ext r
  constructor
  · rintro ⟨x, -, rfl⟩
    rfl
  · rintro rfl
    refine ⟨0, ⟨mdifferentiableAt_const, ?_⟩, rfl⟩
    rw [conicalLagrangian_univ, mem_ofPred_eq, mfderiv_const]
    rfl

/-- The standard metric on `ℝ` (Mathlib's, smoothness lowered from `ω` to `∞`). -/
def stdMetric :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ (fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x) :=
  { riemannianMetricVectorSpace ℝ with
    contMDiff := (riemannianMetricVectorSpace ℝ).contMDiff.of_le le_top }

/-- The standard metric on `ℝ` is multiplication. -/
theorem stdMetric_inner (x a b : ℝ) : stdMetric.inner x a b = a * b := by
  show inner ℝ a b = a * b
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- The differential of `x ↦ a x + b`. -/
theorem mfderiv_line (a b y w : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => a * x + b) y w : ℝ) = a * w := by
  have h : HasDerivAt (fun x : ℝ => a * x + b) a y := by
    simpa using ((hasDerivAt_id' y).const_mul a).add_const b
  rw [(hasMFDerivAt_iff_hasFDerivAt.2 h.hasFDerivAt).mfderiv]
  show (ContinuousLinearMap.toSpanSingleton ℝ a : ℝ →L[ℝ] ℝ) w = a * w
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]

/-- Membership of `d(a x + b)(w)` in a set of reals is membership of `a w`. -/
theorem mfderiv_line_mem_iff {a b y w : ℝ} {T : Set ℝ} :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => a * x + b) y w ∈ T ↔ a * w ∈ T := by
  rw [mfderiv_line]
  exact Iff.rfl

/-- A nonconstant affine function has no critical point. -/
theorem mfderiv_line_ne_zero {a : ℝ} (ha : a ≠ 0) (b y : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => a * x + b) y ≠ 0 := fun h => by
  have := mfderiv_line a b y 1
  rw [h] at this
  have h0 : (0 : ℝ) = a * 1 := this
  exact ha (by linarith)

/-- On the corner `{s x + 1 > 0, -s x + 1 > 0}`, `(s x, g_std)` is a directed pair: its gradient
`s` enters across `H₀` and leaves across `H₁`. -/
theorem isDirectedPair_line {s : ℝ} (hs : s ≠ 0) :
    IsDirectedPair 𝓘(ℝ, ℝ) (fun x => s * x + 1) (fun x => -s * x + 1) (fun x => s * x + 0)
      stdMetric := by
  refine ⟨fun x _ _ =>
      ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff.contMDiffAt,
    fun _ => s, fun x w => (stdMetric_inner x s w).trans (mfderiv_line s 0 x w).symm,
    ⟨fun p _ hp => absurd hp (mfderiv_line_ne_zero hs 0 p),
      fun p _ q _ hp => absurd hp (mfderiv_line_ne_zero hs 0 p)⟩,
    fun x _ _ => mfderiv_line_mem_iff.2 (mul_self_pos.2 hs),
    fun x _ _ => mfderiv_line_mem_iff.2 ?_⟩
  show -s * s < 0
  nlinarith [mul_self_pos.2 hs]

/-- With the roles of the hypersurfaces unchanged, `(-s x, g_std)` is not directed: its gradient
leaves across `H₀`. -/
theorem not_isDirectedPair_line {s : ℝ} (hs : s ≠ 0) :
    ¬ IsDirectedPair 𝓘(ℝ, ℝ) (fun x => s * x + 1) (fun x => -s * x + 1) (fun x => -s * x + 0)
      stdMetric := by
  rintro ⟨-, v, hv, -, hin, -⟩
  have e : s * (-1 / s) = -1 := by rw [mul_div_assoc', mul_neg_one, neg_div, div_self hs]
  have h₁ : (0 : ℝ) ≤ -s * (-1 / s) + 1 := by rw [neg_mul, e]; norm_num
  have h₀ : s * (-1 / s) + 1 = 0 := by rw [e]; norm_num
  obtain ⟨V, hV⟩ : ∃ V : ℝ, v (-1 / s) = V := ⟨_, rfl⟩
  have hpos := mfderiv_line_mem_iff.1 (hin (-1 / s) h₁ h₀)
  have hlaw :=
    (stdMetric_inner _ _ 1).symm.trans ((hv (-1 / s) 1).trans (mfderiv_line (-s) 0 _ 1))
  rw [hV] at hpos hlaw
  have e2 : s * (V * 1) = s * (-s * 1) := by rw [hlaw]
  rw [mem_Ioi] at hpos
  linarith [mul_self_pos.2 hs]

/-- `x³` is not directed on the corner `(-1, 1)` although its gradient enters at `-1` and leaves
at `1`: its critical point `0` is degenerate. -/
theorem not_isDirectedPair_cube :
    ¬ IsDirectedPair 𝓘(ℝ, ℝ) (fun x => 1 * x + 1) (fun x => -1 * x + 1) (fun x => x ^ 3)
      stdMetric := by
  rintro ⟨-, v, -, ⟨hM, -⟩, -⟩
  have hd : fderiv ℝ (fun x : ℝ => x ^ 3) = fun y => (3 * y ^ 2) • ContinuousLinearMap.id ℝ ℝ := by
    funext y
    rw [(hasDerivAt_pow 3 y).hasFDerivAt.fderiv]
    ext
    simp
  have h0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 3) 0 = 0 := by
    rw [mfderiv_eq_fderiv, hd]
    simp
    rfl
  have hinj := hM 0 ⟨by norm_num, by norm_num⟩ h0
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, id_eq] at hinj
  rw [hd] at hinj
  have hH : HasFDerivAt (fun y : ℝ => (3 * y ^ 2) • ContinuousLinearMap.id ℝ ℝ)
      (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) 0 := by
    have := (((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3).smul_const
      (ContinuousLinearMap.id ℝ ℝ)).hasFDerivAt
    simpa using this
  rw [hH.fderiv] at hinj
  exact one_ne_zero (hinj (show (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) 1 = (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) 0 by simp))

/-- Boundary equations on `ℝ`: `U₀ = {x > -1}`, `U₁ = {x < 1}`. -/
def lineEqs : ZMod (1 + 1) → ℝ → ℝ := fun i x => (if i = 0 then 1 else -1) * x + 1

/-- Functions on `ℝ` (the source's orientation, `fᵢ = log mᵢ → -∞` at `∂Uᵢ`): `f₀ = 0`,
`f₁ = -x`. -/
def linePots : ZMod (1 + 1) → ℝ → ℝ := fun i x => (if i = 0 then 0 else -1) * x + 0

private theorem zmod_two_cases (i : ZMod (1 + 1)) :
    (i = 0 ∧ ¬ i + 1 = 0) ∨ (¬ i = 0 ∧ i + 1 = 0) := by
  revert i; decide

/-- `(U₀, 0), (U₁, -x)` is a transverse collection on `ℝ` (Lemma 4.6.2's orientation): `-x` enters
across `∂U₁ = {1}` and leaves across `∂U₀ = {-1}`; `x` enters across `∂U₀` and leaves across
`∂U₁`. -/
theorem isTransverseCollection_line :
    IsTransverseCollection 𝓘(ℝ, ℝ) (d := 1) lineEqs linePots := by
  refine ⟨fun i x _ => ⟨((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff.contMDiffAt,
      mfderiv_line_ne_zero (a := if i = 0 then 1 else -1) (by split_ifs <;> norm_num) 1 x⟩,
    fun i x h1 h2 => ?_, stdMetric, fun i => ?_⟩
  · exfalso
    simp only [lineEqs] at h1 h2
    rcases zmod_two_cases i with ⟨hi, hi1⟩ | ⟨hi, hi1⟩
    · rw [if_pos hi] at h1
      rw [if_neg hi1] at h2
      linarith
    · rw [if_neg hi] at h1
      rw [if_pos hi1] at h2
      linarith
  · rcases zmod_two_cases i with ⟨hi, hi1⟩ | ⟨hi, hi1⟩
    · have e₁ : lineEqs (i + 1) = fun x => -1 * x + 1 := by
        funext x; simp only [lineEqs]; rw [if_neg hi1]
      have e₀ : lineEqs i = fun x => - -1 * x + 1 := by
        funext x; simp only [lineEqs]; rw [if_pos hi]; ring
      have e₂ : linePots (i + 1) - linePots i = fun x => -1 * x + 0 := by
        funext x; simp only [Pi.sub_apply, linePots]; rw [if_neg hi1, if_pos hi]; ring
      rw [e₁, e₀, e₂]
      exact isDirectedPair_line (by norm_num)
    · have e₁ : lineEqs (i + 1) = fun x => 1 * x + 1 := by
        funext x; simp only [lineEqs]; rw [if_pos hi1]
      have e₀ : lineEqs i = fun x => -1 * x + 1 := by
        funext x; simp only [lineEqs]; rw [if_neg hi]
      have e₂ : linePots (i + 1) - linePots i = fun x => 1 * x + 0 := by
        funext x; simp only [Pi.sub_apply, linePots]; rw [if_pos hi1, if_neg hi]; ring
      rw [e₁, e₀, e₂]
      exact isDirectedPair_line one_ne_zero

/-- The reversed data `(U₀, 0), (U₁, x)` is not a transverse collection for any metric: the
gradient of `f₁ - f₀ = x` leaves `U₁` across `∂U₁ = {1}`, where it must enter. -/
theorem not_isTransverseCollection_line_reversed :
    ¬ IsTransverseCollection 𝓘(ℝ, ℝ) (d := 1) lineEqs (fun i x => -linePots i x) := by
  rintro ⟨-, -, g, hg⟩
  have h0 := hg 0
  have e₁ : lineEqs (0 + 1) = fun x => -1 * x + 1 := by
    funext x; simp only [lineEqs]; rw [if_neg (by decide)]
  have e₀ : lineEqs 0 = fun x => 1 * x + 1 := by
    funext x; simp only [lineEqs, ↓reduceIte]
  have e₂ : (fun x => -linePots (0 + 1) x) - (fun x => -linePots 0 x) = fun x => 1 * x + 0 := by
    funext x; simp only [Pi.sub_apply, linePots]; rw [if_neg (by decide)]
    simp only [↓reduceIte]; ring
  rw [e₁, e₀, e₂] at h0
  obtain ⟨-, v, hv, -, hin, -⟩ := h0
  have hneg := mfderiv_line_mem_iff.1 (hin 1 (by norm_num) (by norm_num))
  have hlaw := (hv 1 1).trans (mfderiv_line 1 0 _ 1)
  obtain ⟨V, hV⟩ : ∃ V : ℝ, v 1 = V := ⟨_, rfl⟩
  have hlin : g.inner 1 (v 1) 1 = V * g.inner 1 1 1 := by
    have : v 1 = V • (1 : TangentSpace 𝓘(ℝ, ℝ) (1 : ℝ)) := by
      rw [hV]; exact (mul_one V).symm
    rw [this, map_smul, smul_apply, smul_eq_mul]
  have hg1 : 0 < g.inner 1 (1 : ℝ) 1 := g.pos _ _ (one_ne_zero (α := ℝ))
  rw [mem_Ioi, hV] at hneg
  have : V * g.inner 1 1 1 < 0 := mul_neg_of_neg_of_pos (by linarith) hg1
  linarith

/-- If `∂U₀ = ∂U₁ = {-1}` the boundaries are not transverse, so the collection is not transverse. -/
theorem not_isTransverseCollection_tangent :
    ¬ IsTransverseCollection 𝓘(ℝ, ℝ) (d := 1) (fun _ x => 1 * x + 1) linePots := by
  rintro ⟨-, hli, -⟩
  exact (hli 0 (-1) (by norm_num) (by norm_num)).injective.ne
    (show (0 : Fin 2) ≠ 1 by decide) rfl

end Manifold.DefiningFunctionSanity

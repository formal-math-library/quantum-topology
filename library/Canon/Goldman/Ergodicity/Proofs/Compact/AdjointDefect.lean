/-
The defect of the adjoint action from the identity, as a function on the group.
-/
import Canon.Lemmas.Goldman.Ergodicity.MassBound.AdjointBall
import Canon.Lemmas.Goldman.Ergodicity.OneParameter
import Canon.Lemmas.Goldman.LieGroup.CycleForm
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The adjoint defect

On a compact connected Lie group with an invariant inner product on its Lie algebra the function
`u ↦ dim - tr (Ad u)` is non-negative, it vanishes exactly on the centre, and it has no small
positive critical value: near the centre its derivative along the one-parameter subgroup through
the point is positive.  So its composites with products of commutators detect the fibres over the
centre without charts on the quotient by the centre.

## Main results

* `Goldman.CompactErgodicity.adjointDefect`: the function.
* `Goldman.CompactErgodicity.adjointDefect_eq_zero_iff`: its zeros are the centre.
* `Goldman.CompactErgodicity.fderiv_adjointDefect_comp`: its derivative along a map.
* `Goldman.CompactErgodicity.exists_adjointSlope_ne_zero`: no small positive critical values.
-/

open Filter Function LieGroup LieGroup.ChartCalculus Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.CompactErgodicity

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]

/-- The trace, as a continuous linear functional. -/
def operatorTrace : (E →L[ℝ] E) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ)

/-- The dimension minus the trace of the adjoint action. -/
def adjointDefect (u : G) : ℝ :=
  Module.finrank ℝ E - operatorTrace E (chartAd 𝓘(ℝ, E) u)

/-- The derivative of the adjoint defect at `u` along the vector `X`. -/
def adjointSlope (u : G) (X : E) : ℝ :=
  operatorTrace E (structureForm 𝓘(ℝ, E) G X ∘L chartAd 𝓘(ℝ, E) u)

variable {E}

omit [FiniteDimensional ℝ E] in
/-- The trace through a basis orthogonal for a positive form. -/
theorem exists_basis_forall_trace_eq [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hsym : ∀ a b, B a b = B b a) (hpos : ∀ a, a ≠ 0 → 0 < B a a) :
    ∃ v : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      ∀ T : E →L[ℝ] E, operatorTrace E T = ∑ i, B (T (v i)) (v i) / B (v i) (v i) := by
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (B := (ContinuousLinearMap.coeLM ℝ ∘ₗ B.toLinearMap : LinearMap.BilinForm ℝ E))
    ⟨fun a b => hsym a b⟩
  refine ⟨v, fun T => ?_⟩
  rw [show operatorTrace E T = LinearMap.trace ℝ E T.toLinearMap from rfl,
    LinearMap.trace_eq_matrix_trace ℝ v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, eq_div_iff (hpos _ (v.ne_zero i)).ne']
  conv_rhs => rw [← v.sum_repr (T (v i))]
  rw [map_sum, sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [map_smul, smul_apply, show B (v j) (v i) = 0 from hv hji, smul_zero]
  · simp

/-- An operator preserving a positive form has trace at most the dimension, with equality only
for the identity. -/
theorem operatorTrace_le_of_isometry (B : E →L[ℝ] E →L[ℝ] ℝ) (hsym : ∀ a b, B a b = B b a)
    (hpos : ∀ a, a ≠ 0 → 0 < B a a) (T : E →L[ℝ] E) (hT : ∀ a b, B (T a) (T b) = B a b) :
    operatorTrace E T ≤ Module.finrank ℝ E ∧
      (operatorTrace E T = Module.finrank ℝ E → T = ContinuousLinearMap.id ℝ E) := by
  obtain ⟨v, hv⟩ := exists_basis_forall_trace_eq B hsym hpos
  set d := fun i => T (v i) - v i
  have key : 2 * ((Module.finrank ℝ E : ℝ) - operatorTrace E T) =
      ∑ i, B (d i) (d i) / B (v i) (v i) := by
    rw [hv, show (Module.finrank ℝ E : ℝ) = ∑ _i : Fin (Module.finrank ℝ E), (1 : ℝ) by simp,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne := (hpos _ (v.ne_zero i)).ne'
    simp only [d, map_sub, sub_apply, hT, hsym (v i) (T (v i))]
    field_simp
    ring
  have h0 : ∀ i, 0 ≤ B (d i) (d i) := fun i => by
    rcases eq_or_ne (d i) 0 with h | h
    · simp [h]
    · exact (hpos _ h).le
  have hterm : ∀ i, 0 ≤ B (d i) (d i) / B (v i) (v i) := fun i =>
    div_nonneg (h0 i) (hpos _ (v.ne_zero i)).le
  refine ⟨by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hterm i], fun h => ?_⟩
  rw [h, sub_self, mul_zero] at key
  refine ContinuousLinearMap.coe_injective (v.ext fun i => sub_eq_zero.1 (by_contra fun hd => ?_))
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm i).1 key.symm i (Finset.mem_univ i)
  rcases div_eq_zero_iff.1 this with h' | h'
  · exact (hpos _ hd).ne' h'
  · exact (hpos _ (v.ne_zero i)).ne' h'

/-- The square of a non-zero skew operator has negative trace. -/
theorem operatorTrace_mul_self_neg (B : E →L[ℝ] E →L[ℝ] ℝ) (hsym : ∀ a b, B a b = B b a)
    (hpos : ∀ a, a ≠ 0 → 0 < B a a) (S : E →L[ℝ] E) (hS : ∀ a b, B (S a) b + B a (S b) = 0)
    (hne : S ≠ 0) : operatorTrace E (S ∘L S) < 0 := by
  obtain ⟨v, hv⟩ := exists_basis_forall_trace_eq B hsym hpos
  have hterm : ∀ i, 0 ≤ B (S (v i)) (S (v i)) / B (v i) (v i) := fun i => by
    rcases eq_or_ne (S (v i)) 0 with h | h
    · simp [h]
    · exact (div_pos (hpos _ h) (hpos _ (v.ne_zero i))).le
  rw [hv, ← neg_pos, ← Finset.sum_neg_distrib]
  obtain ⟨i, hi⟩ : ∃ i, S (v i) ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (ContinuousLinearMap.coe_injective (v.ext fun i => by simpa using h i))
  have hterm' : ∀ i, -(B ((S ∘L S) (v i)) (v i) / B (v i) (v i)) =
      B (S (v i)) (S (v i)) / B (v i) (v i) := fun i => by
    rw [ContinuousLinearMap.comp_apply, eq_neg_of_add_eq_zero_left (hS (S (v i)) (v i)), neg_div,
      neg_neg]
  simp only [hterm']
  exact Finset.sum_pos' (fun i _ => hterm i)
    ⟨i, Finset.mem_univ i, div_pos (hpos _ hi) (hpos _ (v.ne_zero i))⟩

section Smooth

variable [LieGroup 𝓘(ℝ, E) ∞ G] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The adjoint defect is smooth along smooth maps. -/
theorem contDiffAt_adjointDefect_comp {y : P → G} {p : P}
    (hy : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ y p) :
    ContDiffAt ℝ ∞ (fun q => adjointDefect E (y q)) p :=
  contDiffAt_const.sub ((operatorTrace E).contDiff.contDiffAt.comp p
    (contDiffAt_chartAd 𝓘(ℝ, E) hy))

/-- The derivative of the adjoint defect along a map. -/
theorem fderiv_adjointDefect_comp {y : P → G} {p : P}
    (hy : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ y q) (v : P) :
    fderiv ℝ (fun q => adjointDefect E (y q)) p v =
      adjointSlope E (y p) (rightLogDeriv 𝓘(ℝ, E) y p v) := by
  have hd : DifferentiableAt ℝ (fun q => chartAd 𝓘(ℝ, E) (y q)) p :=
    (contDiffAt_chartAd 𝓘(ℝ, E) hy.self_of_nhds).differentiableAt (by simp)
  have hA : fderiv ℝ (fun q => chartAd 𝓘(ℝ, E) (y q)) p v =
      -(structureForm 𝓘(ℝ, E) G (rightLogDeriv 𝓘(ℝ, E) y p v) ∘L chartAd 𝓘(ℝ, E) (y p)) := by
    ext a
    have h := fderiv_chartAd_inv 𝓘(ℝ, E) (hy.mono fun q hq => hq.inv) v a
    simp only [inv_inv] at h
    rw [h, rightLogDeriv_eq_neg 𝓘(ℝ, E) hy.self_of_nhds]
    simp
  rw [show fderiv ℝ (fun q => adjointDefect E (y q)) p = _ from
    (((operatorTrace E).hasFDerivAt.comp p hd.hasFDerivAt).const_sub _).fderiv]
  simp [adjointSlope, hA]

end Smooth

variable [LieGroup 𝓘(ℝ, E) ∞ G]

/-- The defect does not change under the centre of the adjoint action. -/
theorem adjointSlope_mul_of_chartAd_eq_id {z : G}
    (hz : chartAd 𝓘(ℝ, E) z = ContinuousLinearMap.id ℝ E) (u : G) (X : E) :
    adjointSlope E (z * u) X = adjointSlope E u X := by
  rw [adjointSlope, adjointSlope, chartAd_mul, hz, ContinuousLinearMap.id_comp]

variable [CompactSpace G] [T2Space G]

/-- The adjoint defect is continuous. -/
theorem continuous_adjointDefect : Continuous (adjointDefect E : G → ℝ) :=
  continuous_const.sub ((operatorTrace E).continuous.comp continuous_chartAd)

variable (B : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
  (hsym : ∀ a b, B a b = B b a) (hpos : ∀ a, a ≠ 0 → 0 < B a a)

omit [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G] in
include hB hsym hpos in
/-- The adjoint defect is non-negative. -/
theorem adjointDefect_nonneg (u : G) : 0 ≤ adjointDefect E u :=
  sub_nonneg.2 (operatorTrace_le_of_isometry B hsym hpos _ (hB u)).1

include hB hsym hpos in
/-- The zeros of the adjoint defect are the centre. -/
theorem adjointDefect_eq_zero_iff [ConnectedSpace G] {u : G} :
    adjointDefect E u = 0 ↔ u ∈ Subgroup.center G := by
  rw [mem_center_iff_chartAd_eq_id (E := E)]
  refine ⟨fun h => (operatorTrace_le_of_isometry B hsym hpos _ (hB u)).2 (sub_eq_zero.1 h).symm,
    fun h => ?_⟩
  rw [adjointDefect, h, show operatorTrace E (ContinuousLinearMap.id ℝ E) =
    LinearMap.trace ℝ E LinearMap.id from rfl, LinearMap.trace_id, sub_self]

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G] in
/-- A path of operators on a finite-dimensional space is differentiable if its values at each
vector are. -/
theorem hasDerivAt_of_apply [FiniteDimensional ℝ E] {A : ℝ → E →L[ℝ] E} {A' : E →L[ℝ] E} {t : ℝ}
    (h : ∀ w, HasDerivAt (fun s => A s w) (A' w) t) : HasDerivAt A A' t := by
  let b := Module.finBasis ℝ E
  let e : (E →L[ℝ] E) ≃L[ℝ] (Fin (Module.finrank ℝ E) → E) :=
    (LinearMap.toContinuousLinearMap.symm ≪≫ₗ (b.constr ℝ).symm).toContinuousLinearEquiv
  have he : ∀ T i, e T i = T (b i) := fun T i => by simp [e, Module.Basis.constr]
  have h' : HasDerivAt (fun s => e (A s)) (e A') t :=
    hasDerivAt_pi.2 fun i => by simpa only [he] using h (b i)
  simpa [Function.comp_def] using e.symm.hasFDerivAt.comp_hasDerivAt t h'

omit [CompactSpace G] [T2Space G] in
include hB hsym hpos in
/-- Near the identity the square of a non-zero structure operator keeps a negative trace. -/
theorem eventually_operatorTrace_sq_structureForm_neg :
    ∀ᶠ T in 𝓝 (ContinuousLinearMap.id ℝ E), ∀ X : E, structureForm 𝓘(ℝ, E) G X ≠ 0 →
      operatorTrace E (structureForm 𝓘(ℝ, E) G X ∘L structureForm 𝓘(ℝ, E) G X ∘L T) < 0 := by
  set L := structureForm 𝓘(ℝ, E) G
  set K := Set.range L ∩ Metric.sphere 0 1
  have hK : IsCompact K := (isCompact_sphere 0 1).inter_left
    (LinearMap.range L.toLinearMap).closed_of_finiteDimensional
  have hev := hK.eventually_forall_of_forall_eventually
    (x₀ := ContinuousLinearMap.id ℝ E)
    (P := fun T S => operatorTrace E (S ∘L S ∘L T) < 0) fun S hS => ?_
  · refine hev.mono fun T h X hX => ?_
    have hn : 0 < ‖L X‖ := norm_pos_iff.2 hX
    have h1 := h (‖L X‖⁻¹ • L X) ⟨⟨‖L X‖⁻¹ • X, map_smul _ _ _⟩, by
      simp [norm_smul, hn.ne']⟩
    simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, map_smul,
      smul_eq_mul] at h1
    exact not_le.1 fun h2 => h1.not_ge (by positivity)
  · obtain ⟨⟨X, rfl⟩, h1⟩ := hS
    refine ContinuousAt.eventually_lt (Continuous.continuousAt (by fun_prop))
      continuousAt_const ?_
    rw [ContinuousLinearMap.comp_id]
    refine operatorTrace_mul_self_neg B hsym hpos _
      (fun a b => structureForm_invariant 𝓘(ℝ, E) B hB X a b) fun h => ?_
    dsimp only at h
    simp [h] at h1

include hB hsym hpos in
/-- Along a one-parameter subgroup on which that trace stays negative up to time `1`, a positive
defect at time `1` has non-zero slope along the generator. -/
theorem adjointSlope_ne_zero_of_oneParameter [ConnectedSpace G] {X : E} {γ : ℝ → G}
    (h0 : γ 0 = 1)
    (hAd : ∀ w t, HasDerivAt (fun s => chartAd 𝓘(ℝ, E) (γ s) w)
      (-structureForm 𝓘(ℝ, E) G X (chartAd 𝓘(ℝ, E) (γ t) w)) t)
    (hneg : ∀ t ∈ Icc (0 : ℝ) 1, structureForm 𝓘(ℝ, E) G X ≠ 0 → operatorTrace E
      (structureForm 𝓘(ℝ, E) G X ∘L structureForm 𝓘(ℝ, E) G X ∘L chartAd 𝓘(ℝ, E) (γ t)) < 0)
    (h1 : 0 < adjointDefect E (γ 1)) : adjointSlope E (γ 1) X ≠ 0 := by
  set S := structureForm 𝓘(ℝ, E) G X
  have hA : ∀ t, HasDerivAt (fun s => chartAd 𝓘(ℝ, E) (γ s))
      (-(S ∘L chartAd 𝓘(ℝ, E) (γ t))) t := fun t =>
    hasDerivAt_of_apply fun w => by simpa using hAd w t
  set f := fun t => adjointDefect E (γ t)
  set f' := fun t => operatorTrace E (S ∘L chartAd 𝓘(ℝ, E) (γ t))
  have hf : ∀ t, HasDerivAt f (f' t) t := fun t =>
    (((operatorTrace E).hasFDerivAt.comp_hasDerivAt t (hA t)).const_sub _).congr_deriv (by
      simp [f'])
  have hf' : ∀ t, HasDerivAt f' (-operatorTrace E (S ∘L S ∘L chartAd 𝓘(ℝ, E) (γ t))) t :=
    fun t => ((operatorTrace E).hasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.compL ℝ E E E S).hasFDerivAt.comp_hasDerivAt t (hA t))).congr_deriv
        (by simp [ContinuousLinearMap.comp_neg])
  have hf00 : f 0 = 0 := by
    simp only [f, h0]
    exact (adjointDefect_eq_zero_iff B hB hsym hpos).2 (one_mem _)
  have hf'0 : f' 0 = 0 :=
    IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall fun s => by
      rw [hf00]; exact adjointDefect_nonneg B hB hsym hpos (γ s)) (hf 0)
  show f' 1 ≠ 0
  rcases eq_or_ne S 0 with hS | hS
  · refine absurd ?_ h1.ne'
    have hzero : ∀ t, f' t = 0 := fun t => by simp [f', hS]
    have := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt)
      (fun t => by rw [(hf t).deriv, hzero]) 1 0
    exact this.trans hf00
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f' _ zero_lt_one
      (fun t _ => (hf' t).continuousAt.continuousWithinAt) fun t _ => hf' t
    rw [hf'0, sub_zero, sub_zero, div_one] at hslope
    rw [← hslope, neg_ne_zero]
    exact (hneg ξ (Ioo_subset_Icc_self hξ) hS).ne

include hB hsym hpos in
/-- **No small positive critical values**: where the adjoint defect is positive and small, its
slope along some vector is not zero. -/
theorem exists_adjointSlope_ne_zero [ConnectedSpace G] :
    ∃ c > 0, ∀ u : G, 0 < adjointDefect E u → adjointDefect E u < c →
      ∃ X, adjointSlope E u X ≠ 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨N, ι, hι, hinj, -⟩ := exists_injective_unitary_representation E G
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨V, hV, hVslope⟩ : ∃ V ∈ 𝓝 (1 : G), ∀ k ∈ V, 0 < adjointDefect E k →
      ∃ X, adjointSlope E k X ≠ 0 := by
    let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℂ) := .restrictScalars ℚ ℝ _
    have hcl : IsClosed (MonoidHom.mrange ι : Set (Matrix (Fin N) (Fin N) ℂ)) :=
      (isCompact_range hι).isClosed
    have hmi : ∀ y ∈ MonoidHom.mrange ι, ∃ z ∈ MonoidHom.mrange ι, y * z = 1 := by
      rintro _ ⟨g, rfl⟩
      exact ⟨ι g⁻¹, ⟨g⁻¹, rfl⟩, by rw [← map_mul, mul_inv_cancel, map_one]⟩
    obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra hcl
    obtain ⟨log, hmem, hlog1, -, hexp, hdiff⟩ := Gauge.exists_log hcl hmi 𝔤 h𝔤
    have hvec : ∀ k : G, ∃ v : E, repDeriv ι v = log (ι k) := fun k => by
      have : log (ι k) ∈ Set.range (repDeriv (E := E) ι) := by
        rw [range_repDeriv hι hinj]
        exact (h𝔤 _).1 (hmem _)
      exact this
    choose vec hvec using hvec
    -- small vectors keep their one-parameter subgroups near the identity up to time `1`
    set O : Set G := {k | ∀ X, structureForm 𝓘(ℝ, E) G X ≠ 0 → operatorTrace E
      (structureForm 𝓘(ℝ, E) G X ∘L structureForm 𝓘(ℝ, E) G X ∘L chartAd 𝓘(ℝ, E) k) < 0}
    have hO : O ∈ 𝓝 (1 : G) := by
      have h1 : chartAd 𝓘(ℝ, E) (1 : G) = ContinuousLinearMap.id ℝ E :=
        mem_center_iff_chartAd_eq_id (E := E) 1 |>.1 (one_mem _)
      exact (h1 ▸ continuous_chartAd.tendsto (1 : G)).eventually
        (eventually_operatorTrace_sq_structureForm_neg B hB hsym hpos)
    obtain ⟨W, hW, hWO⟩ : ∃ W ∈ 𝓝 (1 : Matrix (Fin N) (Fin N) ℂ), ∀ k, ι k ∈ W → k ∈ O := by
      have h := (hι.isClosedEmbedding hinj).isEmbedding.isInducing.nhds_eq_comap (1 : G)
      rw [h, Filter.mem_comap, map_one] at hO
      obtain ⟨W, hW, hWO⟩ := hO
      exact ⟨W, hW, fun k hk => hWO hk⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
      (NormedSpace.exp_continuous.continuousAt.preimage_mem_nhds
        (x := (0 : Matrix (Fin N) (Fin N) ℂ)) (t := W) (by rwa [NormedSpace.exp_zero]))
    have hlogc : Tendsto (fun k => log (ι k)) (𝓝 1) (𝓝 0) :=
      hlog1 ▸ hdiff.self_of_nhds.continuousAt.tendsto.comp (map_one ι ▸ hι.tendsto 1)
    refine ⟨_, ((map_one ι ▸ hι.tendsto 1).eventually hexp).and
      (hlogc.eventually (Metric.ball_mem_nhds _ hρ)), fun k hk hpos' => ⟨vec k, ?_⟩⟩
    obtain ⟨γ, hγ, -, h0, -, -, hAd⟩ := exists_oneParameter_of_injective hι hinj (vec k)
    have hγ1 : γ 1 = k := hinj (by rw [hγ, one_smul, hvec, hk.1 ⟨k, rfl⟩])
    have hγO : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ O := fun t ht => hWO _ (by
      have hmem : t • log (ι k) ∈ Metric.ball (0 : Matrix (Fin N) (Fin N) ℂ) ρ := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.1 hk.2)
      rw [hγ, hvec]
      exact hball hmem)
    have := adjointSlope_ne_zero_of_oneParameter B hB hsym hpos h0 hAd
      (fun t ht => hγO t ht _) (by rwa [hγ1])
    rwa [hγ1] at this
  -- elsewhere the defect is bounded below
  set A : Set G := {u | ∃ z ∈ Subgroup.center G, z⁻¹ * u ∈ interior V}
  have hA : IsOpen A := by
    rw [show A = ⋃ z ∈ Subgroup.center G, (z⁻¹ * ·) ⁻¹' interior V by ext; simp [A]]
    exact isOpen_biUnion fun z _ => isOpen_interior.preimage (continuous_const_mul _)
  obtain ⟨c, hc, hle⟩ := hA.isClosed_compl.isCompact.exists_forall_le'
    continuous_adjointDefect.continuousOn (a := 0) fun u hu =>
      (adjointDefect_nonneg B hB hsym hpos u).lt_of_ne fun h => hu
        ⟨u, (adjointDefect_eq_zero_iff B hB hsym hpos).1 h.symm, by
          simpa using mem_interior_iff_mem_nhds.2 hV⟩
  refine ⟨c, hc, fun u hu0 huc => ?_⟩
  obtain ⟨z, hz, hzu⟩ : u ∈ A := by_contra fun h => huc.not_ge (hle u h)
  have hzid := (mem_center_iff_chartAd_eq_id (E := E) z).1 hz
  have heq : adjointDefect E (z⁻¹ * u) = adjointDefect E u := by
    conv_rhs => rw [← mul_inv_cancel_left z u, adjointDefect, chartAd_mul, hzid,
      ContinuousLinearMap.id_comp]
    rfl
  obtain ⟨X, hX⟩ := hVslope _ (interior_subset hzu) (heq ▸ hu0)
  refine ⟨X, ?_⟩
  rwa [← mul_inv_cancel_left z u, adjointSlope_mul_of_chartAd_eq_id hzid]

end Goldman.CompactErgodicity

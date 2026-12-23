/-
The Casimir element of the trace form on the special linear Lie algebra.
-/
import Canon.Lemmas.ConformalBlock.Sugawara.DualBasis
import Canon.Lemmas.LieSuper.SlTrace.Simple

/-!
# The Casimir element of `sl N` for the trace form

The trace form of `sl N` is invariant and non-degenerate and the Killing form is `2N` times it,
so the Sugawara construction applies with `h = N`.  Its canonical element is the sum of
`π E i j ⊗ π E j i` for the projection `π` of matrices on traceless ones, which gives the value
of the Casimir on a highest weight vector.

## Main results

* `LieAlgebra.SpecialLinear.sum_lie_lie_dualBasis_trace`: the Casimir is `2N` on `sl N`.
* `LieAlgebra.SpecialLinear.sum_apply_dualBasis_trace`: the canonical element in matrix units.
* `LieAlgebra.SpecialLinear.sum_apply_highestWeight`: its value on a highest weight vector.
-/

open Matrix Module

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace LieAlgebra.SpecialLinear

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [CharZero K]

/-- The projection of a matrix on the traceless matrices along the scalar ones. -/
def slProjection : Matrix (Fin N) (Fin N) K →ₗ[K] sl (Fin N) K where
  toFun X := ⟨X - ((N : K)⁻¹ * X.trace) • 1, by
    change Matrix.trace (X - ((N : K)⁻¹ * X.trace) • 1) = 0
    rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
      mul_right_comm, inv_mul_cancel₀ (NeZero.ne _), one_mul, sub_self]⟩
  map_add' X Y := Subtype.ext <| by
    change _ = (X - ((N : K)⁻¹ * X.trace) • 1) + (Y - ((N : K)⁻¹ * Y.trace) • 1)
    simp only [trace_add, mul_add, add_smul]
    abel
  map_smul' c X := Subtype.ext <| by
    change _ = c • (X - ((N : K)⁻¹ * X.trace) • 1)
    simp only [trace_smul, smul_eq_mul, smul_sub, smul_smul]
    rw [mul_left_comm]

/-- The projection fixes traceless matrices. -/
theorem slProjection_apply_sl (X : sl (Fin N) K) : slProjection (X : Matrix (Fin N) (Fin N) K) = X :=
  Subtype.ext <| by
    change (X : Matrix (Fin N) (Fin N) K) - ((N : K)⁻¹ * Matrix.trace X.1) • 1 = _
    rw [show Matrix.trace X.1 = 0 from X.2]
    simp

/-- The trace form of `sl N` is non-degenerate. -/
theorem traceForm_nondegenerate : (sl (Fin N) K).matrixTraceForm.Nondegenerate :=
  LieSubalgebra.matrixTraceForm_nondegenerate_sl (n := Fin N) (R := K)
    (isUnit_iff_ne_zero.2 (by rw [Fintype.card_fin]; exact NeZero.ne _))

/-- **The Casimir of the trace form acts on `sl N` by `2N`.** -/
theorem sum_lie_lie_dualBasis_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K (sl (Fin N) K)) (y : sl (Fin N) K) :
    ∑ i, ⁅b i, ⁅(sl (Fin N) K).matrixTraceForm.dualBasis traceForm_nondegenerate b i, y⁆⁆ =
      (2 * (N : K)) • y :=
  LinearMap.BilinForm.sum_lie_lie_dualBasis_eq traceForm_nondegenerate
    (LieSubalgebra.matrixTraceForm_lieInvariant _) b
    (LinearMap.ext fun x => LinearMap.ext fun z => by
      rw [SlTrace.killingForm_sl, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
        LieSubalgebra.matrixTraceForm_apply]) y

/-- Pairing a projected matrix unit with a traceless matrix takes the transposed entry. -/
theorem traceForm_slProjection_single (X : sl (Fin N) K) (i j : Fin N) :
    (sl (Fin N) K).matrixTraceForm X (slProjection (Matrix.single i j 1)) =
      (X : Matrix (Fin N) (Fin N) K) j i := by
  rw [LieSubalgebra.matrixTraceForm_apply]
  change Matrix.trace (X.1 * (Matrix.single i j 1 - ((N : K)⁻¹ * _) • 1)) = _
  rw [mul_sub, trace_sub, mul_smul_comm, mul_one, trace_smul, show Matrix.trace X.1 = 0 from X.2,
    smul_zero, sub_zero, Matrix.trace_mul_comm, trace_single_mul, one_smul]

/-- The canonical element of the trace form in projected matrix units. -/
theorem sum_apply_dualBasis_trace {W : Type*} [AddCommGroup W] [Module K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K (sl (Fin N) K))
    (B : sl (Fin N) K →ₗ[K] sl (Fin N) K →ₗ[K] W) :
    ∑ k, B (b k) ((sl (Fin N) K).matrixTraceForm.dualBasis traceForm_nondegenerate b k) =
      ∑ i, ∑ j, B (slProjection (Matrix.single i j 1)) (slProjection (Matrix.single j i 1)) := by
  set b' := (sl (Fin N) K).matrixTraceForm.dualBasis traceForm_nondegenerate b
  set e : Fin N → Fin N → sl (Fin N) K := fun i j => slProjection (Matrix.single i j 1)
  have hexp : ∀ i j, e i j = ∑ k, (b' k : Matrix (Fin N) (Fin N) K) j i • b k := fun i j => by
    conv_lhs => rw [← LinearMap.BilinForm.sum_dualBasis_apply_smul traceForm_nondegenerate b (e i j)]
    simp only [e, b', traceForm_slProjection_single]
  have hb' : ∀ k, ∑ i, ∑ j, (b' k : Matrix (Fin N) (Fin N) K) j i • e j i = b' k := fun k => by
    conv_rhs => rw [← slProjection_apply_sl (b' k)]
    conv_rhs => rw [matrix_eq_sum_single (b' k : Matrix (Fin N) (Fin N) K), map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_smul, smul_single, smul_eq_mul, mul_one]
  symm
  calc ∑ i, ∑ j, B (e i j) (e j i)
      = ∑ i, ∑ j, ∑ k, B (b k) ((b' k : Matrix (Fin N) (Fin N) K) j i • e j i) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [hexp, map_sum, LinearMap.sum_apply]
          simp only [map_smul, LinearMap.smul_apply]
    _ = ∑ k, B (b k) (b' k) := by
        rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => by simp only [← map_sum, hb' k]

/-- **The Casimir on a highest weight vector.**  If the projected matrix units above the diagonal
kill `v` and the diagonal ones act on it by `l i`, the Casimir acts by
`∑ l i ^ 2 + ∑_{i < j} (l i - l j)`. -/
theorem sum_apply_highestWeight {M : Type*} [AddCommGroup M] [Module K M]
    (R : sl (Fin N) K →ₗ[K] Module.End K M)
    (hR : ∀ x y, R x * R y - R y * R x = R ⁅x, y⁆) {v : M} {l : Fin N → K}
    (hup : ∀ i j, i < j → R (slProjection (Matrix.single i j 1)) v = 0)
    (hdiag : ∀ i, R (slProjection (Matrix.single i i 1)) v = l i • v)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K (sl (Fin N) K)) :
    ∑ k, R (b k) (R ((sl (Fin N) K).matrixTraceForm.dualBasis traceForm_nondegenerate b k) v) =
      (∑ i, (l i ^ 2 + ∑ j ∈ Finset.univ.filter (i < ·), (l i - l j))) • v := by
  have h := sum_apply_dualBasis_trace b
    (((LinearMap.mul K (Module.End K M)).compl₁₂ R R).compr₂ (LinearMap.applyₗ v))
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    LinearMap.applyₗ_apply_apply, Module.End.mul_apply] at h
  rw [h, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hterm : ∀ j, R (slProjection (Matrix.single i j 1)) (R (slProjection (Matrix.single j i 1)) v) =
      ((if j = i then l i ^ 2 else 0) + if i < j then l i - l j else 0) • v := fun j => by
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [if_neg hij.ne', if_pos hij, zero_add]
      have hc := LinearMap.congr_fun
        (hR (slProjection (Matrix.single i j 1)) (slProjection (Matrix.single j i 1))) v
      rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hup i j hij,
        map_zero, sub_zero] at hc
      rw [hc, sub_smul, ← hdiag, ← hdiag, ← LinearMap.sub_apply, ← map_sub, ← map_sub]
      congr 2
      have e1 : ((slProjection (Matrix.single i j 1) : sl (Fin N) K) : Matrix (Fin N) (Fin N) K) =
          Matrix.single i j 1 := by simp [slProjection, trace_single_eq_of_ne _ _ _ hij.ne]
      have e2 : ((slProjection (Matrix.single j i 1) : sl (Fin N) K) : Matrix (Fin N) (Fin N) K) =
          Matrix.single j i 1 := by simp [slProjection, trace_single_eq_of_ne _ _ _ hij.ne']
      apply Subtype.ext
      rw [LieSubalgebra.coe_bracket, Ring.lie_def, e1, e2, single_mul_single_same,
        single_mul_single_same, one_mul]
      simp [slProjection]
    · rw [if_pos rfl, if_neg (lt_irrefl _), add_zero, hdiag, map_smul, hdiag, smul_smul, sq]
    · rw [if_neg hji.ne, if_neg hji.not_gt, add_zero, zero_smul, hup j i hji, map_zero]
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_smul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', if_pos (Finset.mem_univ _), Finset.sum_filter]

end LieAlgebra.SpecialLinear

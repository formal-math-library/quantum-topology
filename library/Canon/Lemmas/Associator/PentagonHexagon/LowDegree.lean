import Canon.Lemmas.Associator.PentagonHexagon.Series
import Canon.Lemmas.KashiwaraVergne.Friedrichs

/-!
# The hexagon of a pentagon solution in degrees one and two

The right-hand side of the hexagon relation, as a series `φ(Q, U) e^{cQ} φ(P, Q) e^{cP} φ(U, P)`
in which the two-cycle relation has been used for the inverses, and its first coefficients. If
`φ` has the term `γ [A, B]` in degree two, the hexagon holds in degree two exactly when
`c² = 6 γ`.

## Main results

* `Associator.exists_component_two_eq`: the term of degree two of a pentagon solution.
* `Associator.coeff_two_hexagonSide`: the hexagon side in degree two.
-/

open PowerSeries

namespace Associator

variable {K : Type*} [Field K] {S : Type*} [Ring S] [Algebra K S]
  {Φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}

/-- A group-like series without terms of degree one has a multiple of `AB - BA` in degree
two. -/
theorem exists_component_two_eq [CharZero K] (hG : IsGroupLike Φ)
    (h1 : GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 2)) 1 Φ = 0) :
    ∃ γ : K, GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 2)) 2 Φ =
      γ • (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1 - FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0) := by
  set p := GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 2)) 2 Φ
  set T := FreeAlgebra.ι K (0 : Fin 2) * FreeAlgebra.ι K 1 -
    FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0 with hT
  have hp : p ∈ FreeAlgebra.gradedPart K (Fin 2) 2 := GradedCompletion.component_mem 2 Φ
  have hprim : freeComul K (Fin 2) p = p ⊗ₜ[K] 1 + 1 ⊗ₜ[K] p := by
    have h := hG.comul_component 2
    rw [show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} from rfl,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), hG.component_zero, h1,
      TensorProduct.zero_tmul, zero_add, add_comm] at h
    exact h
  have hd : KV.freeDynkin K (Fin 2) p = (2 : K) • p := by
    simp only [KV.freeDynkin, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hprim, map_add,
      TensorProduct.map_tmul, LinearMap.mul'_apply, KV.freeEuler_one, KV.freeAntipode_one,
      mul_zero, zero_add, one_mul, KV.freeEuler_of_mem_gradedPart hp, Nat.cast_ofNat]
  have hι : ∀ i : Fin 2, KV.freeDynkin K (Fin 2) (FreeAlgebra.ι K i) = FreeAlgebra.ι K i ∧
      KV.freeCounit K (Fin 2) (FreeAlgebra.ι K i) = 0 := fun i => by
    have h := KV.freeDynkin_mul_ι (K := K) (1 : FreeAlgebra K (Fin 2)) i
    have h' := KV.freeCounit_mul_ι (K := K) (1 : FreeAlgebra K (Fin 2)) i
    exact ⟨by simpa [KV.freeDynkin_one, KV.freeCounit_one] using h,
      by simpa [KV.freeCounit_one] using h'⟩
  have key : ∀ q ∈ FreeAlgebra.gradedPart K (Fin 2) 2,
      KV.freeDynkin K (Fin 2) q ∈ Submodule.span K {T} := by
    intro q hq
    rw [FreeAlgebra.gradedPart, pow_two] at hq
    induction hq using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      induction ha using Submodule.span_induction with
      | mem a ha =>
        induction hb using Submodule.span_induction with
        | mem b hb =>
          obtain ⟨i, rfl⟩ := ha
          obtain ⟨j, rfl⟩ := hb
          rw [KV.freeDynkin_mul_ι, (hι i).1, (hι i).2, zero_mul, add_zero]
          fin_cases i <;> fin_cases j
          · simp
          · exact Submodule.mem_span_singleton_self _
          · exact Submodule.mem_span_singleton.2 ⟨-1, by simp [hT]⟩
          · simp
        | zero => simp
        | add u v _ _ hu hv => rw [mul_add, map_add]; exact add_mem hu hv
        | smul r u _ hu => rw [mul_smul_comm, map_smul]; exact Submodule.smul_mem _ r hu
      | zero => simp
      | add u v _ _ hu hv => rw [add_mul, map_add]; exact add_mem hu hv
      | smul r u _ hu => rw [smul_mul_assoc, map_smul]; exact Submodule.smul_mem _ r hu
    | add u _ v _ hu hv => rw [map_add]; exact add_mem hu hv
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (key p hp)
  refine ⟨2⁻¹ * r, ?_⟩
  rw [mul_smul, hr, hd, smul_smul, inv_mul_cancel₀ (two_ne_zero), one_smul]

/-- The value of a series in degree two. -/
theorem coeff_two_eval {γ : K}
    (h2 : GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 2)) 2 Φ =
      γ • (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1 - FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0))
    (a b : S) : coeff 2 (eval Φ a b) = γ • (a * b - b * a) := by
  rw [coeff_eval, h2, map_smul, map_sub, map_mul, map_mul]
  simp

variable [Algebra ℚ K]

/-- The right-hand side of the hexagon relation at `P = t₁₂`, `Q = t₁₃`, `U = t₂₃`, with the
inverse values written by the two-cycle relation. -/
noncomputable def hexagonSide (Φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))) (c : K)
    (P Q U : S) : PowerSeries S :=
  eval Φ Q U * expSeries c Q * eval Φ P Q * expSeries c P * eval Φ U P

/-- An algebra map sends the hexagon side to the hexagon side of the images. -/
theorem map_hexagonSide {T : Type*} [Ring T] [Algebra K T] (f : S →ₐ[K] T) (c : K) (P Q U : S) :
    PowerSeries.map f.toRingHom (hexagonSide Φ c P Q U) =
      hexagonSide Φ c (f P) (f Q) (f U) := by
  simp only [hexagonSide, map_mul, map_eval_pair, KV.map_expSeries]

variable (hG : IsGroupLike Φ)
include hG

/-- The hexagon side has constant term `1`. -/
theorem coeff_zero_hexagonSide (c : K) (P Q U : S) :
    coeff 0 (hexagonSide Φ c P Q U) = 1 := by
  simp only [hexagonSide, coeff_zero_mul', coeff_eval, hG.component_zero, map_one,
    KV.coeff_expSeries]
  simp

/-- The hexagon side in degree one. -/
theorem coeff_one_hexagonSide
    (h1 : GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 2)) 1 Φ = 0) (c : K)
    (P Q U : S) : coeff 1 (hexagonSide Φ c P Q U) = coeff 1 (expSeries c (P + Q)) := by
  have e : ∀ a : S, coeff 0 (expSeries c a) = 1 := fun a => by simp [KV.coeff_expSeries]
  have f : ∀ a b : S, coeff 0 (eval Φ a b) = 1 := fun a b => by
    rw [coeff_eval, hG.component_zero, map_one]
  have f1 : ∀ a b : S, coeff 1 (eval Φ a b) = 0 := fun a b => by rw [coeff_eval, h1, map_zero]
  have e1 : ∀ a : S, coeff 1 (expSeries c a) = c • a := fun a => by simp [KV.coeff_expSeries]
  simp only [hexagonSide, coeff_one_mul', coeff_zero_mul', e, f, f1, e1, mul_one,
    add_zero, zero_add, smul_add]
  exact add_comm _ _

/-- The hexagon side in degree two, at elements with sum `0`. -/
theorem coeff_two_hexagonSide [CharZero K]
    (h1 : GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 2)) 1 Φ = 0) {γ : K}
    (h2 : GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 2)) 2 Φ =
      γ • (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1 - FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0))
    (c : K) (P Q : S) :
    coeff 2 (hexagonSide Φ c P Q (-P - Q)) =
      coeff 2 (expSeries c (P + Q)) + (3 * γ - c ^ 2 / 2) • (P * Q - Q * P) := by
  have e : ∀ a : S, coeff 0 (expSeries c a) = 1 := fun a => by simp [KV.coeff_expSeries]
  have f : ∀ a b : S, coeff 0 (eval Φ a b) = 1 := fun a b => by
    rw [coeff_eval, hG.component_zero, map_one]
  have f1 : ∀ a b : S, coeff 1 (eval Φ a b) = 0 := fun a b => by rw [coeff_eval, h1, map_zero]
  have e1 : ∀ a : S, coeff 1 (expSeries c a) = c • a := fun a => by simp [KV.coeff_expSeries]
  have e2 : ∀ a : S, coeff 2 (expSeries c a) = (c ^ 2 / 2) • (a * a) := fun a => by
    rw [KV.coeff_expSeries, pow_two a]
    congr 1
    norm_num
    ring
  simp only [hexagonSide, coeff_two_mul', coeff_one_mul', coeff_zero_mul', coeff_two_eval h2, e, f,
    f1, e1, e2, mul_one, mul_zero, zero_mul, add_zero, zero_add, smul_mul_smul_comm,
    mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg]
  module

end Associator

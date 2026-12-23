/-
A linear form on the closure of a tensor power that is not continuous.
-/
import Canon.Hadic.Core

/-!
# A discontinuous form on the closure of a subalgebra

Let `B` be the algebra of the polynomials over `k⟦X⟧` whose coefficient of index `i` is a multiple
of `X ^ i`, for every `i`.  The closure of `B` in the completion of the polynomial algebra also
contains infinite sums such as `∑ Xⁱ yⁱ`.  This file gives a non-zero linear form on this closure
which vanishes on `B`.  So a linear form on such a closure is not determined by its values on the
tensors unless it is asked to be continuous.

## Main results

* `ComplementaryLemmas.slopePolynomials`: the algebra `B`.
* `ComplementaryLemmas.exists_discontinuous_form`: the linear form.
-/

open PowerSeries Hadic

namespace ComplementaryLemmas

universe v

variable (k : Type v) [Field k]

/-- The algebra of the polynomials over `k⟦X⟧` whose coefficient of index `i` is a multiple of
`X ^ i`, for every `i`. -/
def slopePolynomials : Subalgebra k⟦X⟧ (Polynomial k⟦X⟧) where
  carrier := {p | ∀ i, (X ^ i : k⟦X⟧) ∣ p.coeff i}
  mul_mem' := fun {p q} hp hq i => by
    rw [Polynomial.coeff_mul]
    refine Finset.dvd_sum fun a ha => ?_
    rw [← Finset.mem_antidiagonal.1 ha, pow_add]
    exact mul_dvd_mul (hp a.1) (hq a.2)
  add_mem' := fun {p q} hp hq i => by
    rw [Polynomial.coeff_add]
    exact dvd_add (hp i) (hq i)
  algebraMap_mem' := fun c i => by
    rw [Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, Polynomial.coeff_C]
    split_ifs with h
    · simp [h]
    · exact dvd_zero _

/-- A linear form on sequences that is `1` on the constant sequence `1` and `0` on the sequences
with finitely many non-zero members. -/
theorem exists_form_sequences : ∃ φ : (ℕ → k) →ₗ[k] k, φ 1 = 1 ∧
    ∀ a : ℕ → k, (∃ N, ∀ i, N ≤ i → a i = 0) → φ a = 0 := by
  let W : Submodule k (ℕ → k) :=
    { carrier := {a | ∃ N, ∀ i, N ≤ i → a i = 0}
      add_mem' := by
        rintro a b ⟨N, hN⟩ ⟨M, hM⟩
        exact ⟨max N M, fun i hi => by
          rw [Pi.add_apply, hN i (by omega), hM i (by omega), add_zero]⟩
      zero_mem' := ⟨0, fun _ _ => rfl⟩
      smul_mem' := by
        rintro c a ⟨N, hN⟩
        exact ⟨N, fun i hi => by rw [Pi.smul_apply, hN i hi, smul_zero]⟩ }
  have h1 : (1 : ℕ → k) ∉ W := fun ⟨N, hN⟩ => one_ne_zero (hN N le_rfl)
  obtain ⟨φ, hφ, hW⟩ := Submodule.exists_le_ker_of_notMem h1
  exact ⟨(φ 1)⁻¹ • φ, by simp [hφ], fun a ha => by
    rw [LinearMap.smul_apply, LinearMap.mem_ker.1 (hW ha), smul_zero]⟩

/-- A linear form over `k` on sequences in `k`, applied to each coefficient of the members of a
sequence of power series. -/
theorem exists_form_sequences_powerSeries (φ : (ℕ → k) →ₗ[k] k) :
    ∃ Φ : (ℕ → k⟦X⟧) →ₗ[k⟦X⟧] k⟦X⟧, ∀ b n, coeff n (Φ b) = φ fun i => coeff n (b i) := by
  let F : (ℕ → k⟦X⟧) → k⟦X⟧ := fun b => PowerSeries.mk fun n => φ fun i => coeff n (b i)
  have hF : ∀ b n, coeff n (F b) = φ fun i => coeff n (b i) := fun b n => coeff_mk _ _
  refine ⟨{ toFun := F, map_add' := fun b b' => ?_, map_smul' := fun c b => ?_ }, hF⟩
  · ext n
    rw [map_add, hF, hF, hF, ← map_add]
    exact congrArg φ (funext fun i => map_add _ _ _)
  · ext n
    rw [RingHom.id_apply, smul_eq_mul, coeff_mul, hF]
    simp only [hF]
    rw [← Finset.sum_congr rfl fun a _ => map_smul φ (coeff a.1 c) fun i => coeff a.2 (b i),
      ← map_sum]
    refine congrArg φ (funext fun i => ?_)
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff_mul]
    rfl

/-- The closure, in the completion of the polynomial algebra, of the span of the images of the
elements of `ComplementaryLemmas.slopePolynomials k`. -/
noncomputable abbrev slopeClosure : Submodule k⟦X⟧ (Hadic.completedPower k (Polynomial k⟦X⟧) 1) :=
  Hadic.closure k (Submodule.span k⟦X⟧ (Set.range fun x : Fin 1 → slopePolynomials k =>
    Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => (x i : Polynomial k⟦X⟧))))

/-- **A discontinuous form.**  On the closure of the tensors of elements of
`ComplementaryLemmas.slopePolynomials k` in the completed tensor power of order `1` there is a non-zero
linear form that vanishes on all the tensors. -/
theorem exists_discontinuous_form : ∃ f : slopeClosure k →ₗ[k⟦X⟧] k⟦X⟧, f ≠ 0 ∧
    ∀ (x : Fin 1 → Hadic.closure k (Subalgebra.toSubmodule (slopePolynomials k)))
      (z : slopeClosure k), (z : Hadic.completedPower k (Polynomial k⟦X⟧) 1) =
        Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => (x i : Polynomial k⟦X⟧)) →
      f z = 0 := by
  obtain ⟨φ, hφ1, hφ0⟩ := exists_form_sequences k
  obtain ⟨Φ, hΦ⟩ := exists_form_sequences_powerSeries k φ
  -- the coefficient of index `i` is a multiple of `X ^ i`
  let c : ℕ → Hadic.completedPower k (Polynomial k⟦X⟧) 1 →ₗ[k⟦X⟧] k⟦X⟧ := fun i =>
    Hadic.completedPowerForm k fun _ : Fin 1 => Polynomial.lcoeff k⟦X⟧ i
  have hc : ∀ i (x : Fin 1 → Polynomial k⟦X⟧),
      c i (Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) = (x 0).coeff i := fun i x => by
    change Hadic.completedPowerForm k _ _ = _
    rw [Hadic.completedPowerForm, completionLinearLift_toCompletion, PiTensorProduct.lift.tprod]
    simp
  have hdvd : ∀ i (z : slopeClosure k), (X ^ i : k⟦X⟧) ∣ c i z := fun i z => by
    obtain ⟨w, hw, y, hy⟩ := z.2 i
    rw [sub_eq_iff_eq_add.1 hy, map_add, map_smul]
    refine dvd_add (dvd_mul_right _ _) ?_
    clear hy
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, rfl⟩ := hw
      rw [hc]
      exact (x 0).2 i
    | zero => rw [map_zero]; exact dvd_zero _
    | add w w' _ _ h h' => rw [map_add]; exact dvd_add h h'
    | smul r w _ h => rw [map_smul]; exact h.mul_left r
  choose a ha using hdvd
  have hau : ∀ i (z : slopeClosure k) b, c i z = X ^ i * b → a i z = b := fun i z b h =>
    mul_left_cancel₀ (pow_ne_zero i X_ne_zero) ((ha i z).symm.trans h)
  let f : slopeClosure k →ₗ[k⟦X⟧] k⟦X⟧ := Φ ∘ₗ
    { toFun := fun z i => a i z
      map_add' := fun z w => funext fun i => hau i (z + w) (a i z + a i w) (by
        rw [Submodule.coe_add, map_add, ha, ha, mul_add])
      map_smul' := fun r z => funext fun i => hau i (r • z) (r * a i z) (by
        rw [Submodule.coe_smul, map_smul, ha, smul_eq_mul, mul_left_comm]) }
  have hf : ∀ z n, coeff n (f z) = φ fun i => coeff n (a i z) := fun z n => hΦ _ n
  refine ⟨f, fun h0 => ?_, fun x z hz => ?_⟩
  · -- the value at the sum of the `X ^ i y ^ i` is `1`
    let t : ℕ → Hadic.completedPower k (Polynomial k⟦X⟧) 1 := fun i => Hadic.toCompletion k _
      (PiTensorProduct.tprod k⟦X⟧ fun _ => Polynomial.monomial i (X ^ i : k⟦X⟧))
    have ht : IsZeroConvergent k t := by
      refine (isZeroConvergent_iff k).2 fun n => ⟨Finset.range n, fun i hi => ?_⟩
      refine exists_eq_smul_of_le k (by simpa using hi : n ≤ i) ⟨Hadic.toCompletion k _
        (PiTensorProduct.tprod k⟦X⟧ fun _ => Polynomial.monomial i (1 : k⟦X⟧)), ?_⟩
      have h := (PiTensorProduct.tprod k⟦X⟧ (s := fun _ : Fin 1 => Polynomial k⟦X⟧)).map_smul_univ
        (fun _ => X ^ i) fun _ => Polynomial.monomial i 1
      simp only [Polynomial.smul_monomial, smul_eq_mul, mul_one, Finset.univ_unique,
        Finset.prod_const, Finset.card_singleton, pow_one] at h
      rw [← map_smul, ← h]
    obtain ⟨z, hz⟩ := ht.exists_hasSum k
    have hzc : z ∈ slopeClosure k := fun n => by
      obtain ⟨F, hF⟩ := hz n
      refine ⟨∑ i ∈ F, t i, Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_,
        hF F (Finset.Subset.refl F)⟩
      refine ⟨fun _ => ⟨Polynomial.monomial i (X ^ i), fun j => ?_⟩, rfl⟩
      rw [Polynomial.coeff_monomial]
      split_ifs with h
      · rw [h]
      · exact dvd_zero _
    have h1 : ∀ i, a i ⟨z, hzc⟩ = 1 := fun i => hau _ _ _ (by
      refine (hz.map k (c i)).unique k ?_
      have h := hasSum_of_eq_zero k (x := fun j => c i (t j)) {i} fun j hj => by
        rw [hc, Polynomial.coeff_monomial, if_neg (by simpa using hj)]
      rwa [Finset.sum_singleton, hc, Polynomial.coeff_monomial, if_pos rfl, ← mul_one (X ^ i)] at h)
    have h2 := hf ⟨z, hzc⟩ 0
    rw [h0, LinearMap.zero_apply, map_zero] at h2
    simp only [h1, coeff_zero_one] at h2
    exact one_ne_zero (hφ1.symm.trans h2.symm)
  · ext n
    rw [hf, map_zero]
    refine hφ0 _ ⟨(x 0 : Polynomial k⟦X⟧).natDegree + 1, fun i hi => ?_⟩
    rw [hau i z 0 (by rw [hz, hc, mul_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hi]), map_zero]

end ComplementaryLemmas

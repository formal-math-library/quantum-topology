import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.ZeroSection

/-!
# The largest quotient with support on the zero section

Let commuting derivations along the coordinates of an affine space act on a module, and let `U` be
the sum of their images. The quotient by the core of `U` is the largest quotient that is supported
on the zero section.

## Main results

* `MvPolynomial.eq_core_of_forall`
-/

noncomputable section

open Finset

namespace MvPolynomial

/-- Let `x` be a derivative modulo `V` in a module over the operators of a line. If the coordinate
takes `x` to `V` and acts nilpotently modulo `V`, then `x` is in `V`. -/
private theorem mem_of_sub_mem {M : Type*} [AddCommGroup M] {V : AddSubgroup M}
    (hV : ∀ (n : ℕ) m, (n + 1) • m ∈ V → m ∈ V) {X δ : M →+ M} (h : ∀ m, δ (X m) = m + X (δ m))
    (hX : ∀ m ∈ V, X m ∈ V) (hδ : ∀ m ∈ V, δ m ∈ V) {x m : M} (hx : X x ∈ V) (hm : x - δ m ∈ V)
    (n : ℕ) (hn : X^[n] m ∈ V) : x ∈ V := by
  induction n with
  | zero => simpa using add_mem hm (hδ m hn)
  | succ n ih =>
    have h₁ : X (δ m) ∈ V := by simpa using sub_mem hx (hX _ hm)
    have h₂ (j : ℕ) : ∀ m, δ (X^[j + 1] m) = (j + 1) • X^[j] m + X^[j + 1] (δ m) := by
      induction j with
      | zero => simpa using h
      | succ j ih =>
        intro m
        rw [Function.iterate_succ_apply, ih, h, iterate_map_add, Function.iterate_succ_apply]
        simp only [Function.iterate_succ_apply]
        module
    have h₃ (j : ℕ) {m : M} (hm : m ∈ V) : X^[j] m ∈ V := by
      induction j generalizing m with
      | zero => exact hm
      | succ j ih => exact ih (hX m hm)
    refine ih (hV n _ ?_)
    have h₄ := sub_mem (hδ _ hn) (h₃ n h₁)
    rwa [h₂, ← Function.iterate_succ_apply, add_sub_cancel_right] at h₄

variable {B M ι : Type*} [CommRing B] [AddCommGroup M] [Module B M] [Module (MvPolynomial ι B) M]
  [IsScalarTower B (MvPolynomial ι B) M]

omit [IsScalarTower B (MvPolynomial ι B) M] in
/-- **The quotient by the core of the derivatives is the largest quotient that is supported on the
zero section.** -/
theorem eq_core_of_forall [Fintype ι] [Algebra ℚ B] {δ : ι → M →+ M}
    (hδ : ∀ i (r : MvPolynomial ι B) m, δ i (r • m) = pderiv i r • m + r • δ i m)
    (hδ' : ∀ i j m, δ i (δ j m) = δ j (δ i m)) {U : Submodule B M}
    (hU : ∀ m ∈ U, ∃ b : ι → M, m = ∑ i, δ i (b i))
    (hU' : ∀ m : M, ∃ n : ℕ, ∀ a ∈ idealOfVars ι B ^ n, a • m ∈ core ι U)
    {K : Submodule (MvPolynomial ι B) M} (hK : K ≤ core ι U) (hKδ : ∀ i, ∀ m ∈ K, δ i m ∈ K)
    (h : ∀ m ∈ core ι U, ∃ n : ℕ, ∀ a ∈ idealOfVars ι B ^ n, a • m ∈ K) : K = core ι U := by
  classical
  -- an element of the core that the coordinates take to `K` is in `K`
  have key (x : M) (hx : x ∈ core ι U) (hxK : ∀ i, (X i : MvPolynomial ι B) • x ∈ K) : x ∈ K := by
    obtain ⟨b, hb⟩ := hU x (core_le hx)
    have hT (T : Finset ι) : (∃ c : ι → M, x - ∑ i ∈ T, δ i (c i) ∈ K) → x ∈ K := by
      induction T using Finset.induction_on with
      | empty => exact fun ⟨c, hc⟩ => by simpa using hc
      | insert i T hi ih =>
        rintro ⟨c, hc⟩
        refine ih ?_
        let V : AddSubgroup M :=
          { carrier := {y | ∃ c : ι → M, y - ∑ i ∈ T, δ i (c i) ∈ K}
            add_mem' := fun ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c + d, by
              have := add_mem hc hd
              simp only [Pi.add_apply, map_add, sum_add_distrib]
              convert this using 1
              abel⟩
            zero_mem' := ⟨0, by simp⟩
            neg_mem' := fun ⟨c, hc⟩ => ⟨-c, by
              have := neg_mem hc
              simp only [Pi.neg_apply, map_neg, sum_neg_distrib]
              convert this using 1
              abel⟩ }
        have hq (n : ℕ) : ∃ q : MvPolynomial ι B, (∀ m : M, q • (n + 1) • m = m) ∧
            ∀ j m, δ j (q • m) = q • δ j m := by
          refine ⟨C (algebraMap ℚ B (n + 1 : ℕ)⁻¹), fun m => ?_, fun j m => by
            rw [hδ, pderiv_C, zero_smul, zero_add]⟩
          rw [← Nat.cast_smul_eq_nsmul (MvPolynomial ι B), smul_smul, ← map_natCast C,
            ← map_natCast (algebraMap ℚ B), ← map_mul, ← map_mul,
            inv_mul_cancel₀ (by positivity), map_one, map_one, one_smul]
        have hi' : (X i : MvPolynomial ι B) ∈ idealOfVars ι B := Ideal.subset_span ⟨i, rfl⟩
        obtain ⟨n, hn⟩ := hU' (c i)
        obtain ⟨l, hl⟩ := h _ (hn (X i ^ n) (Ideal.pow_mem_pow hi' n))
        have hKV (m : M) (hm : m ∈ K) : m ∈ V := ⟨0, by simpa using hm⟩
        have h₂ : x - δ i (c i) ∈ V := ⟨c, by simpa [sum_insert hi, sub_sub] using hc⟩
        have h₃ : (DistribSMul.toAddMonoidHom M (X i : MvPolynomial ι B))^[l + n] (c i) ∈ V := by
          have h₄ := hl (X i ^ l) (Ideal.pow_mem_pow hi' l)
          rw [smul_smul, ← pow_add, ← smul_iterate_apply] at h₄
          exact hKV _ h₄
        refine mem_of_sub_mem (fun n m => ?_) (fun m => ?_) (fun m => ?_) (fun m => ?_)
          (hKV _ (hxK i)) h₂ _ h₃
        · rintro ⟨d, hd⟩
          obtain ⟨q, hq, hq'⟩ := hq n
          refine ⟨fun j => q • d j, ?_⟩
          have := Submodule.smul_mem _ q hd
          rwa [smul_sub, hq, smul_sum, ← sum_congr rfl fun j _ => hq' j (d j)] at this
        · simp [hδ]
        · rintro ⟨d, hd⟩
          refine ⟨fun j => (X i : MvPolynomial ι B) • d j, ?_⟩
          have := Submodule.smul_mem _ (X i) hd
          have hj (j : ι) (hj : j ∈ T) : δ j ((X i : MvPolynomial ι B) • d j) =
              (X i : MvPolynomial ι B) • δ j (d j) := by
            rw [hδ, pderiv_X_of_ne (ne_of_mem_of_not_mem hj hi).symm, zero_smul, zero_add]
          rwa [smul_sub, smul_sum, ← sum_congr rfl hj] at this
        · rintro ⟨d, hd⟩
          refine ⟨fun j => δ i (d j), ?_⟩
          have := hKδ i _ hd
          rwa [map_sub, map_sum, sum_congr rfl fun j _ => hδ' i j (d j)] at this
    exact hT univ ⟨b, by simp [← hb]⟩
  refine le_antisymm hK fun x hx => ?_
  obtain ⟨n, hn⟩ := h x hx
  induction n generalizing x with
  | zero => simpa using hn 1 (by simp)
  | succ n ih =>
    refine key x hx fun i => ih _ (Submodule.smul_mem _ _ hx) fun a ha => ?_
    rw [smul_smul]
    exact hn _ (pow_succ (idealOfVars ι B) n ▸
      Ideal.mul_mem_mul ha (Ideal.subset_span ⟨i, rfl⟩))

end MvPolynomial

end

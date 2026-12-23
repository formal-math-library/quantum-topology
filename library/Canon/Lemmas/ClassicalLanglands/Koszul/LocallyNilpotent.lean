/-
Koszul complexes of locally nilpotent operators with partners.
-/
import Canon.Lemmas.ClassicalLanglands.Koszul.Peel

/-!
# Koszul complexes of locally nilpotent operators

Commuting locally nilpotent operators act like derivatives if they have partners which act like the
variables.  Then their Koszul complex has cohomology in the degree zero only.  This is the theorem
of Kashiwara on modules with support on a linear subspace.

## Main results

* `Koszul.bijective_mul_of_forall_exists_pow_eq_zero`: the product of such an operator and its
  partner is invertible.
* `Koszul.isExactAt_of_forall_exists_pow_eq_zero`: the cohomology.
-/

namespace Koszul

variable {n : ℕ} {A M : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup M] [Module A M]

/-- The product of a locally nilpotent operator and its partner is invertible. -/
theorem bijective_mul_of_forall_exists_pow_eq_zero {f g : Module.End A M}
    (hg : ∀ x, f (g x) = g (f x) + x) (hf : ∀ x, ∃ k, (f ^ k) x = 0) :
    Function.Bijective (f * g) := by
  have h1 (k : ℕ) (x : M) : (f ^ k) ((f * g) x) = g ((f ^ (k + 1)) x) + (k + 1) • (f ^ k) x := by
    induction k with
    | zero => simp [hg]
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_add, hg, map_nsmul, ← Module.End.mul_apply f,
        ← Module.End.mul_apply f, ← pow_succ', ← pow_succ', add_assoc, ← succ_nsmul']
  have h2 (k : ℕ) (x : M) : algebraMap ℚ A (k + 1)⁻¹ • (k + 1) • x = x := by
    rw [← Nat.cast_smul_eq_nsmul A, smul_smul, ← map_natCast (algebraMap ℚ A), ← map_mul,
      Nat.cast_add_one, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero k), map_one, one_smul]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩ <;> obtain ⟨k, hk⟩ := hf x
  · induction k with
    | zero => exact hk
    | succ k ih =>
      have h3 := h1 k x
      rw [hx, hk, map_zero, map_zero, zero_add] at h3
      exact ih ((h2 k _).symm.trans (by rw [← h3, smul_zero]))
  · induction k generalizing x with
    | zero => exact ⟨0, (map_zero _).trans hk.symm⟩
    | succ k ih =>
      obtain ⟨y, hy⟩ := ih ((f * g) x - (k + 1) • x) (by
        rw [map_sub, h1, hk, map_zero, zero_add, map_nsmul, sub_self])
      refine ⟨algebraMap ℚ A (k + 1)⁻¹ • (x - y), ?_⟩
      rw [map_smul, map_sub, hy, sub_sub_cancel, h2]

/-- A sum of multiples of the partners of locally nilpotent operators is zero if the operators
vanish on it. -/
theorem eq_zero_of_sum_eq {f g : Fin n → Module.End A M} {s : Finset (Fin n)}
    (hgg : ∀ i ∈ s, ∀ j ∈ s, Commute (g i) (g j))
    (hg : ∀ i ∈ s, ∀ j ∈ s, ∀ x, f i (g j x) = g j (f i x) + if i = j then x else 0)
    (hf : ∀ i ∈ s, ∀ x, ∃ k, (f i ^ k) x = 0) {x : M} (hx : ∀ i ∈ s, f i x = 0) {y : Fin n → M}
    (hxy : ∑ i ∈ s, g i (y i) = x) : x = 0 := by
  induction s using Finset.induction_on generalizing y with
  | empty => exact hxy.symm
  | insert i s hi ih =>
    have hi' := Finset.mem_insert_self i s
    have hs {j : Fin n} (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    have h1 := bijective_mul_of_forall_exists_pow_eq_zero (f := f i) (g := g i)
      (fun x => by simpa using hg i hi' i hi' x) (hf i hi')
    choose z hz using fun j => h1.2 (f i (y j))
    have h2 (j : Fin n) (hj : j ∈ s) (a : M) : g j (g i a) = g i (g j a) :=
      LinearMap.congr_fun (hgg j (hs hj) i hi') a
    have h3 : g i (y i + ∑ j ∈ s, g j (z j)) + ∑ j ∈ s, g j (y j - g i (z j)) = x := by
      rw [← hxy, Finset.sum_insert hi, map_add, map_sum, add_assoc, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun j hj => by
        rw [map_sub, h2 j hj, add_sub_cancel])
    have h4 : f i (∑ j ∈ s, g j (y j - g i (z j))) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hg i hi' j (hs hj), if_neg (by rintro rfl; exact hi hj), add_zero, map_sub, ← hz,
        Module.End.mul_apply, sub_self, map_zero]
    have h5 : y i + ∑ j ∈ s, g j (z j) = 0 := by
      refine (map_eq_zero_iff _ h1.1).1 ?_
      have h6 := (congrArg (f i) h3).trans (hx i hi')
      rwa [map_add, h4, add_zero] at h6
    rw [h5, map_zero, zero_add] at h3
    exact ih (fun i hi j hj => hgg i (hs hi) j (hs hj)) (fun i hi j hj => hg i (hs hi) j (hs hj))
      (fun i hi => hf i (hs hi)) (fun i hi => hx i (hs hi)) h3

/-- **Commuting locally nilpotent operators with partners** have cohomology in the degree zero only,
and there it vanishes only if the module does. -/
theorem isExactAt_of_forall_exists_pow_eq_zero {f g : Fin n → Module.End A M} {s : Finset (Fin n)}
    (hc : ∀ j ∈ s, ∀ k ∈ s, Commute (f j) (f k))
    (hg : ∀ i ∈ s, ∀ j ∈ s, ∀ x, f i (g j x) = g j (f i x) + if i = j then x else 0)
    (hf : ∀ i ∈ s, ∀ x, ∃ k, (f i ^ k) x = 0) :
    (∀ p ≠ 0, IsExactAt f s p) ∧ (IsExactAt f s 0 → ∀ x : M, x = 0) := by
  induction s using Finset.induction_on generalizing M with
  | empty =>
    refine ⟨fun p hp a ha _ => ⟨0, fun t ht => ?_⟩, fun h x => ?_⟩
    · rw [ha t ht (by rw [Finset.subset_empty.1 ht]; exact hp.symm), map_zero, Pi.zero_apply]
    · obtain ⟨c, hc⟩ := h (fun _ => x)
        (fun t ht h0 => (h0 (by simp [Finset.subset_empty.1 ht])).elim)
        fun t ht => by rw [Finset.subset_empty.1 ht, deriv_apply, Finset.sum_empty]
      exact (hc ∅ subset_rfl).symm.trans (by rw [deriv_apply, Finset.sum_empty])
  | insert i s hi ih =>
    have hi' := Finset.mem_insert_self i s
    have hs {j : Fin n} (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    have hij {j : Fin n} (hj : j ∈ s) : i ≠ j := fun h => hi (h ▸ hj)
    have h1 : Function.Surjective (f i) := .of_comp (bijective_mul_of_forall_exists_pow_eq_zero
      (fun x => by simpa using hg i hi' i hi' x) (hf i hi')).2
    -- The other operators and their partners on the kernel.
    have h2 (u : Fin n → Module.End A M) (hu : ∀ j ∈ s, Commute (f i) (u j)) :
        ∃ u' : Fin n → Module.End A (LinearMap.ker (f i)), ∀ j ∈ s, ∀ x, (u' j x : M) = u j x := by
      have h3 (j : Fin n) : ∃ v : Module.End A (LinearMap.ker (f i)),
          j ∈ s → ∀ x, (v x : M) = u j x := by
        by_cases hj : j ∈ s
        · refine ⟨(u j).restrict fun x hx => ?_, fun _ x => rfl⟩
          rw [LinearMap.mem_ker] at hx ⊢
          exact (LinearMap.congr_fun (hu j hj) x).trans ((congrArg (u j) hx).trans (map_zero _))
        · exact ⟨0, fun h => (hj h).elim⟩
      exact ⟨fun j => (h3 j).choose, fun j => (h3 j).choose_spec⟩
    obtain ⟨f', hf'⟩ := h2 f fun j hj => hc i hi' j (hs hj)
    obtain ⟨g', hg'⟩ := h2 g fun j hj => LinearMap.ext fun x => by
      simpa [hij hj] using hg i hi' j (hs hj) x
    have h3 (k : ℕ) {j : Fin n} (hj : j ∈ s) (x) : ((f' j ^ k) x : M) = (f j ^ k) x := by
      induction k generalizing x with
      | zero => rfl
      | succ k ihk => rw [pow_succ, pow_succ, Module.End.mul_apply, ihk, hf' j hj,
          Module.End.mul_apply]
    have h4 := ih (M := LinearMap.ker (f i)) (f := f') (g := g')
      (fun j hj k hk => LinearMap.ext fun x => Subtype.ext (by
        simpa [hf', hj, hk] using LinearMap.congr_fun (hc j (hs hj) k (hs hk)) (x : M)))
      (fun j hj k hk x => Subtype.ext (by
        have h5 := hg j (hs hj) k (hs hk) (x : M)
        split_ifs at h5 ⊢ <;> simpa [hf', hg', hj, hk] using h5))
      (fun j hj x => (hf j (hs hj) x).imp fun k hk => Subtype.ext ((h3 k hj x).trans hk))
    have h5 (p : ℕ) := isExactAt_insert_iff_of_surjective (f' := f') hi hc h1
      (g := (LinearMap.ker (f i)).subtype) Subtype.val_injective (Submodule.range_subtype _)
      (fun j hj => LinearMap.ext fun x => (hf' j hj x).symm) p
    refine ⟨fun p hp => (h5 p).2 (h4.1 p hp), fun h x => ?_⟩
    obtain ⟨k, hk⟩ := hf i hi' x
    have h6 : Function.Injective (f i) := (injective_iff_map_eq_zero _).2 fun y hy =>
      congrArg Subtype.val (h4.2 ((h5 0).1 h) ⟨y, hy⟩)
    have h7 : Function.Injective (f i ^ k) := Module.End.coe_pow (f i) k ▸ h6.iterate k
    exact h7 (hk.trans (map_zero _).symm)

end Koszul

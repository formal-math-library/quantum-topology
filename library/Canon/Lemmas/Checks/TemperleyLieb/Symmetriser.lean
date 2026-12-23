/-
At the loop value `-2` the Jones–Wenzl idempotents act on tensors as the symmetriser.
-/
import Canon.Lemmas.TemperleyLieb.JonesWenzl
import Canon.Lemmas.TemperleyLieb.Presentation
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Pi

/-!
# The Jones–Wenzl idempotents and symmetric tensors

A clasp projects the `n`-th tensor power of the two-dimensional representation onto its summand of
highest weight.  At the loop value `-2`, where the quantum group is the classical one, this summand
consists of the symmetric tensors.  Here the projection is computed: the Temperley–Lieb algebra on
`n` strands acts on the `n`-th tensor power of a plane, each generator as the difference of a
transposition of neighbours and the identity, and the Jones–Wenzl idempotent acts as the average
of all permutations.

A tensor is given by its coordinates: a function on the words of `n` letters, with two letters.

## Main results

* `Checks.Symmetriser.exists_representation`: the action of the Temperley–Lieb algebra.
* `Checks.Symmetriser.representation_eq`: Jones–Wenzl idempotents act as the symmetriser.
* `Checks.Symmetriser.representation_jonesWenzl`: so do the elements of Wenzl's recursion.
-/

open TemperleyLiebB Equiv

namespace Checks.Symmetriser

universe u

variable {k : Type u} [Field k] {n : ℕ}

/-- The action of a permutation of the factors on the tensors. -/
noncomputable def permute : Perm (Fin n) →* Module.End k ((Fin n → Bool) → k) where
  toFun σ := LinearMap.funLeft k k fun w => w ∘ σ
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The coordinate of the permuted tensor at a word is that of the tensor at the permuted word. -/
theorem permute_apply (σ : Perm (Fin n)) (x : (Fin n → Bool) → k) (w : Fin n → Bool) :
    permute σ x w = x (w ∘ σ) :=
  rfl

/-- A word with equal letters at two places is fixed by the transposition of these places. -/
theorem comp_swap_of_eq {w : Fin n → Bool} {a b : Fin n} (h : w a = w b) : w ∘ swap a b = w := by
  funext p
  rw [Function.comp_apply, swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, h]
  · rw [h2, h]
  · rfl

/-- There are no alternating tensors on three places, the factors being planes. -/
theorem permute_alternating {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (permute (swap a b) * permute (swap b c) * permute (swap a b) -
      permute (swap b c) * permute (swap a b) - permute (swap a b) * permute (swap b c) +
      permute (swap a b) + permute (swap b c) - 1 : Module.End k ((Fin n → Bool) → k)) = 0 := by
  have h1 : swap a b * swap b c * swap a b = swap a c := by
    have h := swap_mul_swap_mul_swap hbc.symm hac.symm
    rwa [swap_comm b a, swap_comm c b] at h
  have h2 : swap b c * swap a b * swap b c = swap a c := by
    rw [swap_comm a c]
    exact swap_mul_swap_mul_swap hab hac
  have h3 : swap a b * swap b c = swap a c * swap a b := by
    rw [← h1, mul_assoc, swap_mul_self, mul_one]
  have h4 : swap b c * swap a b = swap a c * swap b c := by
    rw [← h2, mul_assoc, swap_mul_self, mul_one]
  have key : ∀ (w : Fin n → Bool) (σ τ : Perm (Fin n)), w ∘ σ = w → w ∘ ⇑(σ * τ) = w ∘ τ :=
    fun w σ τ h => by rw [Perm.coe_mul, ← Function.comp_assoc, h]
  rw [← map_mul, ← map_mul, ← map_mul]
  refine LinearMap.ext fun x => funext fun w => ?_
  simp only [LinearMap.sub_apply, LinearMap.add_apply, Pi.sub_apply, Pi.add_apply, permute_apply,
    Module.End.one_apply, LinearMap.zero_apply, Pi.zero_apply]
  -- two of the three letters agree
  have h : w a = w b ∨ w b = w c ∨ w a = w c := by
    cases w a <;> cases w b <;> cases w c <;> simp
  rcases h with h | h | h
  · have e := comp_swap_of_eq h
    rw [mul_assoc, key w _ _ e, key w _ _ e, e]
    ring
  · have e := comp_swap_of_eq h
    rw [h1, ← h2, mul_assoc, key w _ _ e, key w _ _ e, e]
    ring
  · have e := comp_swap_of_eq h
    rw [h1, h3, h4, key w _ _ e, key w _ _ e, e]
    ring

/-- The generator of the Temperley–Lieb algebra with the index `i` acts as the difference of the
transposition of the places `i`, `i + 1` and the identity. -/
noncomputable def generator (k : Type u) [Field k] (n i : ℕ) : Module.End k ((Fin n → Bool) → k) :=
  if h : i + 1 < n then permute (swap ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩) - 1 else 0

/-- For `i + 1 < n` the generator with the index `i` acts as the transposition of the places `i` and
`i + 1` minus the identity. -/
theorem generator_eq (i : ℕ) (h : i + 1 < n) :
    generator k n i = permute (swap ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩) - 1 :=
  dif_pos h

/-- **The Temperley–Lieb algebra with loop value `-2` acts on the tensors.** -/
theorem exists_representation (k : Type u) [Field k] (n : ℕ) :
    ∃ ρ : TL k (-2) n →ₐ[k] Module.End k ((Fin n → Bool) → k), ∀ (i : ℕ) (hi : i + 1 < n),
      ρ (TL.gen k (-2) i hi) = generator k n i := by
  have hsq : ∀ σ : Perm (Fin n), σ * σ = 1 →
      (permute σ * permute σ : Module.End k ((Fin n → Bool) → k)) = 1 := fun σ h => by
    rw [← map_mul, h, map_one]
  refine TL.exists_algHom_of_relations (generator k n) (fun i hi => ?_) (fun i j hi hj hij => ?_)
    fun i j hi hj hij => ?_
  · rw [generator_eq i hi]
    set S := (permute (swap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩) :
      Module.End k ((Fin n → Bool) → k)) with hS
    have h : S * S = 1 := hsq _ (swap_mul_self _ _)
    rw [sub_mul, mul_sub, h, mul_one, one_mul, neg_smul, two_smul]
    abel
  · rw [generator_eq i hi, generator_eq j hj]
    -- the difference of the two sides is an alternating sum over three places
    have braid : ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c →
        ((permute (swap a b) - 1) * (permute (swap b c) - 1) * (permute (swap a b) - 1) :
          Module.End k ((Fin n → Bool) → k)) = permute (swap a b) - 1 := by
      intro a b c hab hbc hac
      have h := permute_alternating (k := k) hab hbc hac
      have h' := hsq (swap a b) (swap_mul_self _ _)
      set S := (permute (swap a b) : Module.End k ((Fin n → Bool) → k))
      set T := (permute (swap b c) : Module.End k ((Fin n → Bool) → k))
      rw [← sub_eq_zero, ← h]
      simp only [sub_mul, mul_sub, mul_one, one_mul, h']
      abel
    have hne : ∀ {p q : ℕ} (hp : p < n) (hq : q < n), p ≠ q → (⟨p, hp⟩ : Fin n) ≠ ⟨q, hq⟩ :=
      fun _ _ h => mt Fin.mk.inj h
    rcases hij with rfl | rfl
    · have h := braid ⟨j + 1 + 1, hi⟩ ⟨j + 1, hj⟩ ⟨j, Nat.lt_of_succ_lt hj⟩ (hne _ _ (by omega))
        (hne _ _ (by omega)) (hne _ _ (by omega))
      rwa [swap_comm (⟨j + 1 + 1, hi⟩ : Fin n), swap_comm (⟨j + 1, hj⟩ : Fin n) ⟨j, _⟩] at h
    · exact braid _ _ _ (hne _ _ (by omega)) (hne _ _ (by omega)) (hne _ _ (by omega))
  · rw [generator_eq i hi, generator_eq j hj]
    have h : Commute (permute (swap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩) :
        Module.End k ((Fin n → Bool) → k))
        (permute (swap ⟨j, Nat.lt_of_succ_lt hj⟩ ⟨j + 1, hj⟩)) := by
      refine (Perm.Disjoint.commute (Perm.disjoint_swap_swap ?_)).map permute
      simp
      omega
    exact ((h.sub_left (Commute.one_left _)).sub_right (Commute.one_right _)).eq

/-- **Jones–Wenzl idempotents act as the symmetriser**, the average of the permutations of the
factors: they project the tensors to the symmetric ones. -/
theorem representation_eq [CharZero k] {ρ : TL k (-2) n →ₐ[k] Module.End k ((Fin n → Bool) → k)}
    (hρ : ∀ (i : ℕ) (hi : i + 1 < n), ρ (TL.gen k (-2) i hi) = generator k n i)
    {f : TL k (-2) n} (hf : IsJonesWenzlIdempotent f) :
    ρ f = (n.factorial : k)⁻¹ • ∑ σ : Perm (Fin n), permute σ := by
  set S : Module.End k ((Fin n → Bool) → k) := ∑ σ : Perm (Fin n), permute σ with hS
  -- the idempotent is fixed by the permutations of the factors
  have h0 : ∀ (i : ℕ) (hi : i + 1 < n),
      permute (swap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩) * ρ f = ρ f := fun i hi => by
    have h := congrArg ρ (hf.2.2 i hi).1
    rwa [map_mul, hρ, generator_eq i hi, map_zero, sub_mul, one_mul, sub_eq_zero] at h
  have h1 : ∀ σ : Perm (Fin n), permute σ * ρ f = ρ f := by
    rcases n with - | n
    · exact fun σ => by rw [Subsingleton.elim σ 1, map_one, one_mul]
    · intro σ
      have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) := by
        rw [Perm.mclosure_swap_castSucc_succ]
        exact Submonoid.mem_top σ
      induction hσ using Submonoid.closure_induction with
      | mem σ hσ =>
        obtain ⟨i, rfl⟩ := hσ
        exact h0 i (Nat.succ_lt_succ i.isLt)
      | one => rw [map_one, one_mul]
      | mul σ τ _ _ hσ hτ => rw [map_mul, mul_assoc, hτ, hσ]
  have h2 : S * ρ f = (n.factorial : k) • ρ f := by
    rw [hS, Finset.sum_mul, Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  -- the sum of the permutations absorbs the algebra
  have hSσ : ∀ σ : Perm (Fin n), S * permute σ = S := fun σ => by
    rw [hS, Finset.sum_mul]
    exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => (map_mul permute τ σ).symm
  have h3 : ∀ x : TL k (-2) n, S * ρ x = TL.eps k (-2) n x • S := by
    intro x
    have hx : x ∈ Algebra.adjoin k {x : TL k (-2) n | ∃ (i : ℕ) (hi : i + 1 < n),
        x = TL.gen k (-2) i hi} := by
      rw [TL.adjoin_gen_eq_top]
      exact Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      rw [hρ, generator_eq i hi, mul_sub, hSσ, mul_one, sub_self, TL.eps_gen, zero_smul]
    | algebraMap r =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
        TL.eps_one, smul_eq_mul, mul_one, mul_smul_comm, mul_one]
    | add x y _ _ hx hy => rw [map_add, mul_add, hx, hy, map_add, add_smul]
    | mul x y _ _ hx hy =>
      rw [map_mul, ← mul_assoc, hx, smul_mul_assoc, hy, TL.eps_mul, mul_smul]
  have h4 := h3 f
  rw [(isInternalClasp_iff_isJonesWenzlIdempotent f).2 hf |>.1, one_smul, h2] at h4
  rw [← h4, inv_smul_smul₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero)]

/-- The elements of Wenzl's recursion act as the symmetriser. -/
theorem representation_jonesWenzl [CharZero k]
    {ρ : TL k (-2) n →ₐ[k] Module.End k ((Fin n → Bool) → k)}
    (hρ : ∀ (i : ℕ) (hi : i + 1 < n), ρ (TL.gen k (-2) i hi) = generator k n i) :
    ρ (jonesWenzl k (-2) n) = (n.factorial : k)⁻¹ • ∑ σ : Perm (Fin n), permute σ := by
  refine representation_eq hρ (isJonesWenzlIdempotent_jonesWenzl fun j _ => ?_)
  -- the values of the Chebyshev polynomials at `-2` are `1, -2, 3, …`
  rw [Polynomial.Chebyshev.S_eval_neg_two]
  refine (((j : ℤ).negOnePow.isUnit.map (Int.castRingHom k)).mul (isUnit_iff_ne_zero.2 ?_))
  rw [Int.cast_natCast]
  exact Nat.cast_add_one_ne_zero j

end Checks.Symmetriser

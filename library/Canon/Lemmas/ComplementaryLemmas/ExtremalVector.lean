import Canon.Lemmas.QuantumGroup.LusztigRep.Examples
import Canon.Lemmas.QuantumGroup.LusztigRep.NaturalEndomorphism
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Canon.Lemmas.QuantumGroup.RestrictedCommutation

/-!
# Divided powers on extremal weight vectors

Let `v` be a vector of weight `x` in a module of `Rep_q(G)`, `⟨x, α_i^∨⟩ = n ≥ 0`, that all the
divided powers `E_i^(r)`, `r ≠ 0`, kill. Then `F_i^(n)` moves `v` to the reflected weight, and
`E_i^(n)` moves it back. The same holds with `E` and `F` exchanged.

## Main results

* `ComplementaryLemmas.ExtremalVector.E_F_apply`, `ComplementaryLemmas.ExtremalVector.F_E_apply`: these formulas.
* `ComplementaryLemmas.ExtremalVector.F_top`, `ComplementaryLemmas.ExtremalVector.E_bottom`: the two extremal
  vectors of the Weyl module of highest weight `d` of `SL₂`.
* `ComplementaryLemmas.ExtremalVector.F_two_single_one`: in characteristic `3` a weight vector that is not
  extremal is killed.
-/

universe u

namespace ComplementaryLemmas.ExtremalVector

open QuantumGroup QuantumGroup.RestrictedUq

section General

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] {q : kˣ}
  (V : LusztigRep G k q) (i : I) {x : Λ} {v : V.V} {n : ℕ}

/-- `E_i^(n) F_i^(n) v = v` for a vector `v` of weight `x`, `⟨x, α_i^∨⟩ = n`, that the divided
powers of `E_i` kill. -/
lemma E_F_apply (hv : v ∈ V.weight x) (hn : G.coroot i x = n)
    (hE : ∀ r : ℕ, r ≠ 0 → V.ρ (E G.latticeDatum k q i r) v = 0) :
    V.ρ (E G.latticeDatum k q i n) (V.ρ (F G.latticeDatum k q i n) v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, E_mul_F, map_sum, LinearMap.sum_apply,
    Finset.sum_eq_single n]
  · rw [Nat.sub_self, F_zero, E_zero, one_mul, mul_one, V.kBinomial_apply i _ n x v hv, hn,
      show (n : ℤ) + (2 * n - n - n) = n by ring, qBinomialInt, if_pos (Int.natCast_nonneg n),
      Int.toNat_natCast, qBinomial_self, one_smul]
  · intro t ht h
    rw [map_mul, Module.End.mul_apply, hE _ (by have := Finset.mem_range.1 ht; omega), map_zero]
  · exact fun h => absurd (Finset.mem_range.2 (by omega)) h

/-- `F_i^(n) E_i^(n) v = v` for a vector `v` of weight `x`, `⟨x, α_i^∨⟩ = -n`, that the divided
powers of `F_i` kill. -/
lemma F_E_apply (hv : v ∈ V.weight x) (hn : G.coroot i x = -n)
    (hF : ∀ r : ℕ, r ≠ 0 → V.ρ (F G.latticeDatum k q i r) v = 0) :
    V.ρ (F G.latticeDatum k q i n) (V.ρ (E G.latticeDatum k q i n) v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, F_mul_E, map_sum, LinearMap.sum_apply,
    Finset.sum_eq_single n]
  · rw [Nat.sub_self, F_zero, E_zero, one_mul, mul_one, map_zsmul, LinearMap.smul_apply,
      V.kBinomial_apply i _ n x v hv, hn, show -(n : ℤ) + (n + n - n - 1) = -1 by ring,
      qBinomialInt, if_neg (by decide), show (-(-1) : ℤ).toNat + n - 1 = n by simp, qBinomial_self]
    rw [mul_one, ← Int.cast_smul_eq_zsmul k, smul_smul]
    push_cast
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  · intro t ht h
    rw [map_zsmul, LinearMap.smul_apply, map_mul, Module.End.mul_apply,
      hF _ (by have := Finset.mem_range.1 ht; omega), map_zero, smul_zero]
  · exact fun h => absurd (Finset.mem_range.2 (by omega)) h

end General

section Weyl

variable (k : Type u) [Field k] (q : kˣ) (d : ℕ)

/-- The Weyl module of highest weight `d` of quantum `SL₂`, with the basis `e₀, …, e_d`. -/
noncomputable abbrev weylModule : LusztigRep ReductiveDatum.sl2 k q :=
  .weyl ReductiveDatum.sl2 k q (d : ℤ) d rfl

variable {k q d}

/-- The vector `e_j` and its multiples have weight `d - 2 j`. -/
lemma single_mem_weight (j : Fin (d + 1)) (c : k) :
    (Pi.single j c : Fin (d + 1) → k) ∈ (weylModule k q d).weight (d - 2 * (j : ℕ)) := by
  have h := ReductiveDatum.sl2.single_mem_weylDegree k (d : ℤ) d j c
  have e : (d : ℤ) - (j : ℕ) • ReductiveDatum.sl2.root default = d - 2 * (j : ℕ) := by
    change (d : ℤ) - (j : ℕ) • (2 : ℤ) = _
    rw [nsmul_eq_mul, mul_comm]
  rwa [e] at h

/-- A multiple of `e_j` that is not zero has no other weight than `d - 2 j`. -/
lemma eq_of_single_mem_weight {j : Fin (d + 1)} {c : k} (hc : c ≠ 0) {x : ℤ}
    (h : (Pi.single j c : Fin (d + 1) → k) ∈ (weylModule k q d).weight x) :
    x = d - 2 * (j : ℕ) := by
  by_contra hx
  refine hc ((Pi.single_eq_same (M := fun _ => k) j c).symm.trans (h j fun h' => hx ?_))
  rw [← h']
  change (d : ℤ) - (j : ℕ) • (2 : ℤ) = _
  rw [nsmul_eq_mul, mul_comm]

/-- `F^(d) e₀ = e_d`. -/
lemma F_top : (weylModule k q d).ρ (F ReductiveDatum.sl2.latticeDatum k q 0 d) (Pi.single 0 1) =
    (Pi.single (Fin.last d) 1 : Fin (d + 1) → k) := by
  funext a
  refine (ReductiveDatum.sl2.weylRep_F_single k q (d : ℤ) d rfl 0 d a 0).trans ?_
  rw [Pi.single_apply, Fin.val_zero, zero_add]
  by_cases h : a = Fin.last d
  · rw [if_pos h, h, Fin.val_last, if_pos rfl, qBinomial_self]
  · exact (if_neg fun h' => h (Fin.ext h')).trans (if_neg h).symm

/-- `E^(d) e_d = e₀`. -/
lemma E_bottom : (weylModule k q d).ρ (E ReductiveDatum.sl2.latticeDatum k q 0 d)
    (Pi.single (Fin.last d) 1) = (Pi.single 0 1 : Fin (d + 1) → k) := by
  funext a
  refine (ReductiveDatum.sl2.weylRep_E_single k q (d : ℤ) d rfl 0 d a (Fin.last d)).trans ?_
  rw [Pi.single_apply, Fin.val_last]
  by_cases h : a = 0
  · rw [if_pos h, h, Fin.val_zero, if_pos (zero_add d), Nat.sub_zero, qBinomial_self]
  · rw [if_neg h, if_neg fun h' => h (Fin.ext (by rw [Fin.val_zero]; omega))]

/-- In characteristic `3`, `F^(2) e₁ = 3 e₃ = 0` in the Weyl module of highest weight `4`. -/
lemma F_two_single_one [CharP k 3] :
    (weylModule k 1 4).ρ (F ReductiveDatum.sl2.latticeDatum k 1 0 2) (Pi.single 1 1) = 0 := by
  funext a
  refine (ReductiveDatum.sl2.weylRep_F_single k 1 (4 : ℕ) 4 rfl 0 2 a 1).trans
    (ite_eq_right_iff.2 fun h => ?_)
  rw [one_pow, qBinomial_one_unit, h, show ((1 : Fin 5) : ℕ) + 2 = 3 from rfl,
    show Nat.choose 3 2 = 3 from rfl, CharP.cast_eq_zero]

end Weyl

end ComplementaryLemmas.ExtremalVector

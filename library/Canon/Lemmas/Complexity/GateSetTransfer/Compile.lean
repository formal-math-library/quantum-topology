import Canon.Lemmas.Complexity.GateSetTransfer.Letters
import Canon.Lemmas.Complexity.GateSetTransfer.PowerSearch
import Canon.Lemmas.UnitaryApprox.InverseFree
import Canon.Lemmas.UnitaryApprox.ApproxComputable
import Canon.Lemmas.UnitaryApprox.ApproxBridge

/-!
# Circuits over a universal gate set computed in polynomial time

Let `G` be a universal gate set whose gates have efficiently computable entries. This file
shows that a special unitary matrix `U` on `k` qubits with entries approximated in polynomial
time is approximated, within `1 / m` in the Frobenius norm, by a circuit over `G` on `k` qubits
whose description is computed in time polynomial in `m`
(`Quantum.exists_polyTime_circuit_of_signed`, from words in the placed gates and their
inverses).

The letters are the placed gates (`Quantum.placedMatrix`) and their inverses. Words in these
signed letters that approximate `U` are given; an inverse of a placed gate `g` is then replaced
by a power `g ^ (m - 1)` with `g ^ m` close to the identity, the exponent being found by the
search of `Canon.Lemmas.Complexity.GateSetTransfer.PowerSearch`, and the word in the placed
gates alone is read as a circuit.
-/

namespace Quantum

open Complexity Complexity.PCode UnitaryApprox

variable {K : ℕ} {G : Fin K → Gate} {k : ℕ}

/-- The entries of the matrix of a placed gate are approximated in polynomial time if the
entries of the gates are efficiently computable. -/
theorem isApproxComputable_placedMatrix
    (hGc : ∀ j a b, IsEfficientlyComputable ((G j).2.1 a b)) (x : Fin K × Fin (k + 1))
    (a b : Fin k → Bool) : IsApproxComputable (placedMatrix G k x a b) := by
  unfold placedMatrix stepMatrix
  split_ifs with h
  · simp only [placeGate, Matrix.of_apply]
    split_ifs
    · exact IsApproxComputable.of_isEfficientlyComputable (hGc _ _ _)
    · exact isApproxComputable_zero
  · rw [Matrix.one_apply]
    split_ifs
    · exact isApproxComputable_one
    · exact isApproxComputable_zero

/-- The entries of the matrices of the placed gates and of their inverses are approximated in
polynomial time if the entries of the gates are efficiently computable. -/
theorem isApproxComputable_signed_placedMatrix
    (hGc : ∀ j a b, IsEfficientlyComputable ((G j).2.1 a b))
    (x : (Fin K × Fin (k + 1)) × Bool) (a b : Fin k → Bool) :
    IsApproxComputable (signed (placedMatrix G k) x a b) := by
  unfold signed
  split_ifs
  · exact isApproxComputable_placedMatrix hGc x.1 a b
  · exact (isApproxComputable_placedMatrix hGc x.1 b a).star

/-- **From signed words to circuits.** Let the gates of `G` have efficiently computable entries,
and let the signed words `comp' m` in the placed gates on `k` qubits and their inverses be
computed in time polynomial in `m` and approximate `U` within `1 / m` in the Frobenius norm.
Then circuits over `G` on `k` qubits, computed in time polynomial in `m`, approximate `U` within
`1 / m`. -/
theorem exists_polyTime_circuit_of_signed
    (hGc : ∀ j a b, IsEfficientlyComputable ((G j).2.1 a b))
    {U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (comp' : ℕ → List ((Fin K × Fin (k + 1)) × Bool))
    (hcomp' : PolyTime fun l : List Unit => comp' l.length)
    (herr : ∀ m, 1 ≤ m → ∑ a, ∑ b, Complex.normSq
      ((((comp' m).map (signed (placedMatrix G k))).prod - U) a b) ≤ 1 / (m : ℝ) ^ 2) :
    ∃ comp : ℕ → List (Fin K × ℕ),
      PolyTime (fun l : List Unit => (comp l.length).map fun s => (s.1, List.replicate s.2 ())) ∧
      ∀ m, 1 ≤ m →
        ∑ a, ∑ b, Complex.normSq ((circuitMatrix G k (comp m) - U) a b) ≤ 1 / (m : ℝ) ^ 2 := by
  classical
  -- numeric approximations of the placed gates
  choose F hF hFp using fun x : Fin K × Fin (k + 1) =>
    IsApproxComputable.exists_numMat (isApproxComputable_placedMatrix (k := k) hGc x)
  obtain ⟨q', hq'⟩ := hcomp'.size_le
  -- the parameters of the search, as polynomials in `m`
  set d : ℕ := Fintype.card (Fin k → Bool) with hd
  obtain ⟨pP, hpP⟩ : ∃ pP : Polynomial ℕ,
      pP = 2 * Polynomial.X * (q'.comp (2 * Polynomial.X) + 1) := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ pB : Polynomial ℕ,
      pB = (Polynomial.C (6 * d) * pP + 1) ^ (2 * d ^ 2) := ⟨_, rfl⟩
  obtain ⟨pp, hpp⟩ : ∃ pp : Polynomial ℕ, pp = 8 * Polynomial.C d * pB * pP := ⟨_, rfl⟩
  have hePm : ∀ m : ℕ, pP.eval m = 2 * m * (q'.eval (2 * m) + 1) := fun m => by
    rw [hpP]
    simp
  have heB : ∀ m : ℕ, pB.eval m = (6 * d * pP.eval m + 1) ^ (2 * d ^ 2) := fun m => by
    rw [hpB]
    simp
  have hep : ∀ m : ℕ, pp.eval m = 8 * d * pB.eval m * pP.eval m := fun m => by
    rw [hpp]
    simp
  -- the exponents found by the search
  obtain ⟨r, hr⟩ : ∃ r : Fin K × Fin (k + 1) → List Unit → List Unit, r = fun x l =>
      search (powTest (F x (pp.eval l.length)) (pP.eval l.length)) (pB.eval l.length) :=
    ⟨_, rfl⟩
  have hrP : ∀ x, PolyTime (r x) := fun x => by
    rw [hr]
    exact polyTime_search_powTest (hF x) pp pP pB
  refine ⟨fun m => placedSteps k (inverseFree (fun x => (r x (List.replicate m ())).length)
    (comp' (m + m))), ?_, ?_⟩
  · -- the description is computed in polynomial time
    have h1 : PolyTime fun l : List Unit => comp' (l ++ l).length :=
      hcomp'.comp (g := fun l : List Unit => l ++ l) (by fun_prop)
    have h2 : PolyTime fun p : List Unit × ((Fin K × Fin (k + 1)) × Bool) =>
        bif p.2.2 then [p.2.1] else (r p.2.1 p.1).tail.map fun _ => p.2.1 := by
      refine PolyTime.finiteCases (c := fun p : List Unit × ((Fin K × Fin (k + 1)) × Bool) => p.2.1)
        (f := fun x p => bif p.2.2 then [x] else (r x p.1).tail.map fun _ => x) (by fun_prop)
        fun x => ?_
      have hx := hrP x
      fun_prop
    have h3 : PolyTime fun l : List Unit => (comp' (l ++ l).length).flatMap fun x =>
        bif x.2 then [x.1] else (r x.1 l).tail.map fun _ => x.1 :=
      PolyTime.flatMap (g := fun (l : List Unit) (x : (Fin K × Fin (k + 1)) × Bool) =>
        bif x.2 then [x.1] else (r x.1 l).tail.map fun _ => x.1) h2 h1
    have h4 : PolyTime fun p : List Unit × (Fin K × Fin (k + 1)) =>
        ((p.2.1, List.replicate p.2.2.val ()) : Fin K × List Unit) :=
      (PolyTime.of_finite fun x : Fin K × Fin (k + 1) =>
        ((x.1, List.replicate x.2.val ()) : Fin K × List Unit)).comp PolyTime.snd'
    have h5 : PolyTime fun l : List Unit => (((comp' (l ++ l).length).flatMap fun x =>
        bif x.2 then [x.1] else (r x.1 l).tail.map fun _ => x.1).reverse.map fun x =>
          ((x.1, List.replicate x.2.val ()) : Fin K × List Unit)) :=
      PolyTime.map (g := fun (_ : List Unit) (x : Fin K × Fin (k + 1)) =>
        ((x.1, List.replicate x.2.val ()) : Fin K × List Unit)) h4 h3.reverse
    refine h5.congr fun l => ?_
    have e1 : inverseFree (fun x => (r x l).length) (comp' (l.length + l.length)) =
        (comp' (l ++ l).length).flatMap fun x =>
          bif x.2 then [x.1] else (r x.1 l).tail.map fun _ => x.1 := by
      rw [List.length_append]
      unfold inverseFree
      refine List.flatMap_congr fun x _ => ?_
      cases x.2
      · simp [List.map_const']
      · simp
    show _ = (placedSteps k (inverseFree (fun x => (r x (List.replicate l.length ())).length)
      (comp' (l.length + l.length)))).map _
    rw [← eq_replicate_length_unit l, placedSteps, List.map_map, e1]
    rfl
  · -- the circuits approximate `U`
    intro m hm
    have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    rw [circuitMatrix_placedSteps]
    -- the size of the signed word
    have hlen : (comp' (m + m)).length ≤ q'.eval (2 * m) := by
      have h := hq' (List.replicate (m + m) ())
      rw [List.length_replicate, size_replicate_unit, ← two_mul] at h
      rw [← two_mul]
      exact (length_le_size _).trans h
    set P : ℕ := pP.eval m with hP
    have hP1 : 1 ≤ P := by
      rw [hP, hePm]
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) hm) (Nat.succ_pos _)
    have hPr : (0 : ℝ) < P := Nat.cast_pos.2 hP1
    -- the exponents
    have hexp : ∀ x : Fin K × Fin (k + 1), 1 ≤ (r x (List.replicate m ())).length ∧
        Real.sqrt (∑ a, ∑ b, Complex.normSq
          ((placedMatrix G k x ^ (r x (List.replicate m ())).length - 1) a b)) ≤ 1 / (P : ℝ) := by
      intro x
      rw [hr]
      simp only [List.length_replicate]
      refine sqrt_sum_normSq_pow_search_sub_one_le (placedMatrix_mem_unitaryGroup G k x) hP1
        (hFp x _).1 (δ := 2⁻¹ ^ pp.eval m) (by positivity) (hFp x _).2 (le_of_eq (heB m).symm) ?_
      have h1 : ((pp.eval m : ℕ) : ℝ) ≤ 2 ^ pp.eval m := by
        exact_mod_cast (Nat.lt_two_pow_self (n := pp.eval m)).le
      have h2 : 8 * ((pB.eval m : ℕ) : ℝ) * (Fintype.card (Fin k → Bool) : ℝ) * (P : ℝ) =
          ((pp.eval m : ℕ) : ℝ) := by
        rw [hep]
        push_cast
        ring
      rw [h2, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact h1
    -- the signed word
    have hw : Real.sqrt (∑ a, ∑ b, Complex.normSq
        ((((comp' (m + m)).map (signed (placedMatrix G k))).prod - U) a b)) ≤
        1 / (2 * (m : ℝ)) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, (herr (m + m) (by omega)).trans (le_of_eq ?_)⟩
      push_cast
      field_simp
      ring
    have key := sqrt_sum_normSq_prod_map_inverseFree_sub_le_add
      (placedMatrix_mem_unitaryGroup G k) (fun x => (hexp x).1) (fun x => (hexp x).2)
      (comp' (m + m)) hw
    have hlast : 1 / (2 * (m : ℝ)) + ((comp' (m + m)).length : ℝ) * (1 / (P : ℝ)) ≤
        1 / (m : ℝ) := by
      have h1 : ((comp' (m + m)).length : ℝ) ≤ (q'.eval (2 * m) : ℕ) := Nat.cast_le.2 hlen
      have h2 : (P : ℝ) = 2 * m * ((q'.eval (2 * m) : ℕ) + 1) := by
        rw [hP, hePm]
        push_cast
        ring
      have h3 : ((comp' (m + m)).length : ℝ) * (1 / (P : ℝ)) ≤ 1 / (2 * (m : ℝ)) := by
        rw [mul_one_div, div_le_div_iff₀ hPr (by positivity), h2]
        nlinarith [Nat.cast_nonneg (α := ℝ) (q'.eval (2 * m))]
      have h4 : 1 / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ)) = 1 / (m : ℝ) := by
        field_simp
        ring
      linarith
    have hfin := (Real.sqrt_le_iff.1 (key.trans hlast)).2
    rwa [one_div_pow] at hfin

end Quantum

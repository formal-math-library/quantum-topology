import Canon.Lemmas.LambdaLattice.Basic
import Canon.Lemmas.LambdaLattice.CommutingSquaresTracial
import Canon.Other.Proofs.Subfactor.LambdaLattice

/-!
# Bridge: standard tracial λ-lattices in the two parts of the library

A tracial λ-lattice that is standard is a standard λ-lattice of the other part of the library, with the same
algebras and trace, the Jones projections renumbered from `0`, and `λ = d⁻²`. Isomorphic
λ-lattices give isomorphic standard λ-lattices.
-/

open scoped ComplexOrder

namespace LambdaLattice

variable {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- A trace-preserving expectation onto `A i j`, in the form of the other part of the library, is the
expectation of the λ-lattice. -/
theorem eq_cond_of_isTraceExpectation (L : LambdaLattice 𝔄) {i j : ℕ} {x y : 𝔄}
    (h : Canon.Subfactor.IsTraceExpectation L.tr (L.alg i j) x y) : y = L.cond i j x :=
  (L.cond_eq_of_tr_mul_eq h.1 fun z hz => by
    rw [L.tr_mul_comm y z, h.2 z hz, L.tr_mul_comm z x]).symm

/-- Markov property from the left: `tr (z * e (n + 1)) = d⁻² * tr z` on `A (n + 1) k`. -/
theorem tr_mul_e_of_mem_succ (L : LambdaLattice 𝔄) (n k : ℕ) {z : 𝔄}
    (hz : z ∈ L.alg (n + 1) k) :
    L.tr (z * L.e (n + 1)) = (L.modulus : ℂ)⁻¹ ^ 2 * L.tr z := by
  have hz' : z ∈ L.alg (n + 1) (max k (n + 2)) :=
    L.alg_mono _ _ _ _ le_rfl (le_max_left _ _) hz
  rw [L.tr_mul_comm, ← L.tr_cond_mul (n + 1) (max k (n + 2)) (L.e (n + 1)) z hz',
    L.cond_e' (n + 1) (max k (n + 2)) (by omega) (le_max_right _ _), smul_mul_assoc, one_mul,
    map_smul, smul_eq_mul]

/-- A standard tracial λ-lattice as a standard λ-lattice of the other part of the library. -/
noncomputable abbrev toOther (L : LambdaLattice 𝔄) (hL : L.IsStandard) :
    Canon.Subfactor.StandardLambdaLattice where
  Alg := 𝔄
  alg := L.alg
  tr := L.tr
  proj n := L.e (n + 1)
  lam := L.modulus⁻¹ ^ 2
  lam_pos := pow_pos (inv_pos.2 L.modulus_pos) 2
  tr_one := L.tr_one
  tr_mul_comm := L.tr_mul_comm
  tr_star_mul_self_pos x hx := by
    obtain ⟨r, hr, h⟩ := L.tr_star_mul_self_pos x hx
    rw [h]
    exact Complex.zero_lt_real.2 hr
  alg_eq_bot := L.alg_eq_bot
  alg_mono := L.alg_mono
  finiteDimensional := L.alg_finite
  exhaustive := L.exists_mem_alg
  commutingSquare i j hij x hx y hy := by
    obtain rfl := L.eq_cond_of_isTraceExpectation hy
    refine ⟨L.alg_mono (i + 1) j i j (Nat.le_succ i) le_rfl (L.cond_mem _ _ _), fun z hz => ?_⟩
    have h : L.cond i j x = L.cond (i + 1) j x := by
      conv_lhs => rw [← L.cond_of_mem hx]
      exact L.cond_cond i j (i + 1) (j + 1) (Nat.le_succ i) hij (Nat.le_succ j) x
    rw [← h, L.tr_mul_comm, L.tr_cond_mul i j x z hz, L.tr_mul_comm]
  proj_mem n := L.e_mem (n + 1) (by omega)
  isStarProjection_proj n := L.e_isStarProjection (n + 1) (by omega)
  proj_commute m n h := L.e_mul_comm (m + 1) (n + 1) (by omega) (by omega)
  proj_mul_proj_succ_mul_proj n := by
    rw [L.e_mul_e_succ_mul_e (n + 1) (by omega)]
    norm_cast
  proj_succ_mul_proj_mul_proj_succ n := by
    rw [L.e_succ_mul_e_mul_e_succ (n + 1) (by omega)]
    norm_cast
  proj_mul_mul_proj_right i n h x hx y hy := by
    rw [L.eq_cond_of_isTraceExpectation hy]
    exact L.e_mul_mul_e i (n + 1) (by omega) x hx
  proj_mul_mul_proj_left n j h x hx y hy := by
    rw [L.eq_cond_of_isTraceExpectation hy]
    exact L.e_mul_mul_e' (n + 1) j (by omega) (by omega) x hx
  tr_mul_proj_right n z hz := by
    rw [L.tr_mul_e (by omega) hz]
    norm_cast
  tr_mul_proj_left n k z hz := by
    rw [L.tr_mul_e_of_mem_succ n k hz]
    norm_cast
  finrank_shift i j := by
    rcases le_or_gt i j with h | h
    · exact (L.finrank_alg_succ i j h).symm
    · rw [L.alg_eq_bot i j h.le, L.alg_eq_bot (i + 1) (j + 1) (by omega)]
  finrank_mul_proj i n h := L.finrank_alg_mul_e i (n + 1) (by omega)
  commute i j k l hjk x hx y hy := by
    rcases le_or_gt i j with hij | hij
    · rcases le_or_gt k l with hkl | hkl
      · exact hL i j k l hjk hij hkl x hx y hy
      · exact (L.mul_comm_of_mem_of_le hkl.le hy x).symm
    · exact L.mul_comm_of_mem_of_le hij.le hx y

/-- Isomorphic tracial λ-lattices give isomorphic standard λ-lattices of the other part of the library. -/
theorem toOther_isIsomorphic {𝔅 : Type} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
    {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅} (hL : L.IsStandard) (hL' : L'.IsStandard)
    (h : L.Isomorphic L') : (L.toOther hL).IsIsomorphic (L'.toOther hL') := by
  obtain ⟨φ, h₁, h₂, h₃⟩ := h
  refine ⟨φ, fun i j => Set.ext fun y => ⟨?_, fun hy => ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩⟩,
    fun n => h₂ (n + 1), h₃⟩
  · rintro ⟨x, hx, rfl⟩
    exact (h₁ i j x).1 hx
  · exact (h₁ i j _).2 (by rw [φ.apply_symm_apply]; exact hy)

end LambdaLattice

import Canon.AlgebraicGeometry.Group.KacMoody.Lattice

/-!
# Commuting root groups

If the Cartan integer of two simple roots is zero, then their root groups commute on every
integrable lattice.  The root groups of `α_i` and `-α_j` always commute, for `i ≠ j`.
-/

open Finsupp

namespace ComplementaryLemmas.IntegrableLattice

variable {I X : Type*} [Finite I] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {D : KacMoodyRootDatum I X} (M : IntegrableLattice D)

/-- `n! e^{(n)} = eⁿ`. -/
theorem factorial_smul_divPow (s : ℤˣ) (i : I) (n : ℕ) :
    n.factorial • M.divPow s i n = (M.divPow s i 1 : Module.End ℤ (M.basis →₀ ℤ)) ^ n := by
  induction n with
  | zero => rw [Nat.factorial_zero, one_smul, M.divPow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ, ← ih, smul_mul_assoc, Module.End.mul_eq_comp, M.divPow_comp, smul_smul,
      Nat.choose_succ_self_right, Nat.factorial_succ, mul_comm]

/-- If the first powers commute, then so do the divided powers. -/
theorem commute_divPow {s t : ℤˣ} {i j : I}
    (h : Commute (M.divPow s i 1 : Module.End ℤ (M.basis →₀ ℤ)) (M.divPow t j 1)) (m n : ℕ) :
    Commute (M.divPow s i m : Module.End ℤ (M.basis →₀ ℤ)) (M.divPow t j n) := by
  have h1 := h.pow_pow m n
  rw [← factorial_smul_divPow, ← factorial_smul_divPow] at h1
  have h2 : (m.factorial * n.factorial) • (M.divPow s i m ∘ₗ M.divPow t j n) =
      (m.factorial * n.factorial) • (M.divPow t j n ∘ₗ M.divPow s i m) := by
    have := h1.eq
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm n.factorial] at this
    exact this
  refine LinearMap.ext fun v ↦ ?_
  exact smul_right_injective _ (mul_ne_zero m.factorial_ne_zero n.factorial_ne_zero)
    (LinearMap.congr_fun h2 v)

/-- If the first powers commute, then so do the root groups. -/
theorem commute_rootEnd {s t : ℤˣ} {i j : I}
    (h : Commute (M.divPow s i 1 : Module.End ℤ (M.basis →₀ ℤ)) (M.divPow t j 1)) (R : Type*)
    [CommRing R] (a b : Multiplicative R) : Commute (M.rootEnd R s i a) (M.rootEnd R t j b) := by
  have hc (m n : ℕ) (v : M.basis →₀ R) : baseChange R (M.divPow s i m)
      (baseChange R (M.divPow t j n) v) =
        baseChange R (M.divPow t j n) (baseChange R (M.divPow s i m) v) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← baseChange_comp, ← baseChange_comp]
    exact congrArg (fun φ ↦ baseChange R φ v) (M.commute_divPow h m n).eq
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨N, hN⟩ := M.exists_forall_divPow_eq_zero s i v
  obtain ⟨N', hN'⟩ := M.exists_forall_divPow_eq_zero t j v
  change M.rootAction R s i a.toAdd (M.rootAction R t j b.toAdd v) =
    M.rootAction R t j b.toAdd (M.rootAction R s i a.toAdd v)
  rw [M.rootAction_apply t j _ hN', M.rootAction_apply s i _ hN, map_sum, map_sum]
  have h1 (n : ℕ) : ∀ m ≥ N, baseChange R (M.divPow s i m) (baseChange R (M.divPow t j n) v) = 0 :=
    fun m hm ↦ by rw [hc, hN m hm, map_zero]
  have h2 (m : ℕ) : ∀ n ≥ N', baseChange R (M.divPow t j n) (baseChange R (M.divPow s i m) v) = 0 :=
    fun n hn ↦ by rw [← hc, hN' n hn, map_zero]
  simp only [map_smul, M.rootAction_apply s i _ (h1 _), M.rootAction_apply t j _ (h2 _),
    Finset.smul_sum, hc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ smul_comm _ _ _

/-- If `a_ij = 0` with `i ≠ j`, then the root groups of `α_i` and `α_j` commute. -/
theorem commute_rootEnd_of_cartan_eq_zero {i j : I} (hij : i ≠ j) (h : D.cartan i j = 0) (s : ℤˣ)
    (R : Type*) [CommRing R] (a b : Multiplicative R) :
    Commute (M.rootEnd R s i a) (M.rootEnd R s j b) := by
  refine M.commute_rootEnd ?_ R a b
  have := M.serre s hij
  rw [h, sub_zero, Int.toNat_one, Finset.Nat.antidiagonal_succ] at this
  simp only [Finset.Nat.antidiagonal_zero, Finset.map_singleton, Finset.sum_cons,
    Finset.sum_singleton, Function.Embedding.prodMap, Function.Embedding.coeFn_mk, Prod.map_apply,
    M.divPow_zero, pow_zero, one_smul, LinearMap.id_comp, LinearMap.comp_id, Nat.succ_eq_add_one,
    zero_add, pow_one, neg_smul, Function.Embedding.refl_apply] at this
  exact (add_neg_eq_zero.1 this).symm

/-- For `i ≠ j` the root groups of `α_i` and `-α_j` commute. -/
theorem commute_rootEnd_neg {i j : I} (hij : i ≠ j) (R : Type*) [CommRing R]
    (a b : Multiplicative R) : Commute (M.rootEnd R 1 i a) (M.rootEnd R (-1) j b) :=
  M.commute_rootEnd (M.bracket_of_ne hij) R a b

end ComplementaryLemmas.IntegrableLattice

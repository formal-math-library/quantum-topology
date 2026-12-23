import Canon.Lemmas.ComplementaryLemmas.ReductiveEnvelope.PowerMatrix
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

/-!
# Weights of maps between tensor powers

A map between tensor powers of the plane is a sum of its components of given weight. If the map is
equivariant for the upper unitriangular matrices, then so are its components; those of negative
weight vanish, and the one of weight zero is equivariant for the lower unitriangular matrices.
-/

open Matrix

namespace ComplementaryLemmas.ReductiveEnvelope

/-- The weight of a basis vector of a tensor power. -/
def weight {m : ℕ} (s : Fin m → Fin 2) : ℤ := ∑ i, if s i = 0 then 1 else -1

/-- The component of weight `j` of a map between tensor powers. -/
def component {R : Type*} [Zero R] {m n : ℕ} (j : ℤ)
    (F : Matrix (Fin n → Fin 2) (Fin m → Fin 2) R) : Matrix (Fin n → Fin 2) (Fin m → Fin 2) R :=
  fun s' s => if weight s' - weight s = j then F s' s else 0

variable {k : Type*} [Field k]

/-- The diagonal matrix with entries `q` and `q⁻¹`. -/
def torus (q : kˣ) : Matrix (Fin 2) (Fin 2) k := !![(q : k), 0; 0, ((q⁻¹ : kˣ) : k)]

/-- A power with a sum as exponent. -/
theorem zpow_sum {G ι : Type*} [CommGroup G] (q : G) (f : ι → ℤ) (s : Finset ι) :
    q ^ (∑ i ∈ s, f i) = ∏ i ∈ s, q ^ f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, zpow_add, ih]

/-- The tensor powers of diagonal matrices. -/
theorem power_torus (q : kˣ) (m : ℕ) :
    power (torus q) m = Matrix.diagonal fun s => ((q ^ weight s : kˣ) : k) := by
  ext s' s
  by_cases h : s' = s
  · subst h
    rw [Matrix.diagonal_apply_eq, power, weight, zpow_sum, Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    generalize s' i = a
    fin_cases a <;> simp [torus]
  · rw [Matrix.diagonal_apply_ne _ h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    revert hi
    generalize s' i = a
    generalize s i = b
    fin_cases a <;> fin_cases b <;> simp [torus]

/-- Conjugation with a diagonal matrix multiplies the component of weight `j` by `q ^ j`. -/
theorem torus_conj_apply (q : kˣ) {m n : ℕ} (F : Matrix (Fin n → Fin 2) (Fin m → Fin 2) k)
    (s' : Fin n → Fin 2) (s : Fin m → Fin 2) :
    (power (torus q) n * F * power (torus q⁻¹) m) s' s =
      ((q ^ (weight s' - weight s) : kˣ) : k) * F s' s := by
  rw [power_torus, power_torus, Matrix.mul_diagonal, Matrix.diagonal_mul, zpow_sub, inv_zpow,
    Units.val_mul]
  ring

/-- Integral powers of the units of a field of characteristic zero are linearly independent. -/
theorem eq_zero_of_sum_zpow [CharZero k] {J : Finset ℤ} {c : ℤ → k}
    (h : ∀ q : kˣ, ∑ j ∈ J, c j * ((q ^ j : kˣ) : k) = 0) : ∀ j ∈ J, c j = 0 := by
  have hinj : Function.Injective fun j : ℤ => (Units.coeHom k).comp (zpowGroupHom (α := kˣ) j) := by
    intro i j hij
    have h2 : (2 : k) ≠ 0 := two_ne_zero
    have h3 := DFunLike.congr_fun hij (Units.mk0 (2 : k) h2)
    simp only [MonoidHom.coe_comp, Function.comp_apply, zpowGroupHom_apply, Units.coeHom_apply,
      Units.val_zpow_eq_zpow_val, Units.val_mk0] at h3
    have h4 : ((2 : ℚ) ^ i) = 2 ^ j := by
      have : (((2 : ℚ) ^ i : ℚ) : k) = (((2 : ℚ) ^ j : ℚ) : k) := by push_cast; exact h3
      exact_mod_cast this
    exact zpow_right_injective₀ (by norm_num) (by norm_num) h4
  have hli := (linearIndependent_monoidHom kˣ k).comp _ hinj
  rw [linearIndependent_iff'] at hli
  refine hli J c ?_
  funext q
  simpa [Finset.sum_apply] using h q

/-- A diagonal matrix and an upper unitriangular one. -/
theorem torus_mul_upper (q : kˣ) (t : k) :
    torus q * upper t = upper ((q : k) * q * t) * torus q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torus, upper, mul_assoc, mul_comm t]

/-- The conjugate with a diagonal matrix of a map that is equivariant for the upper unitriangular
matrices is equivariant for them. -/
theorem commutes_torus_conj {m n : ℕ} {F : Matrix (Fin n → Fin 2) (Fin m → Fin 2) k}
    (h : ∀ t : k, Commutes F (upper t)) (q : kˣ) (t : k) :
    Commutes (power (torus q) n * F * power (torus q⁻¹) m) (upper t) := by
  have h1 : torus q⁻¹ * upper t = upper (((q⁻¹ : kˣ) : k) * (q⁻¹ : kˣ) * t) * torus q⁻¹ :=
    torus_mul_upper q⁻¹ t
  have h2 : torus q * upper (((q⁻¹ : kˣ) : k) * (q⁻¹ : kˣ) * t) = upper t * torus q := by
    rw [torus_mul_upper]
    congr 2
    have : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := Units.mul_inv q
    linear_combination (((q : k) * ((q⁻¹ : kˣ) : k) + 1) * t) * this
  rw [Commutes, Matrix.mul_assoc, ← power_mul, h1, power_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc (power (torus q) n), h, ← Matrix.mul_assoc, ← power_mul, h2, power_mul]
  simp only [Matrix.mul_assoc]

/-- The weights that occur in the maps between two tensor powers. -/
def weights (m n : ℕ) : Finset ℤ :=
  Finset.univ.image fun p : (Fin n → Fin 2) × (Fin m → Fin 2) => weight p.1 - weight p.2

/-- A map is the sum of its components, and conjugation with a diagonal matrix scales them. -/
theorem sum_smul_component (q : kˣ) {m n : ℕ} (F : Matrix (Fin n → Fin 2) (Fin m → Fin 2) k) :
    ∑ j ∈ weights m n, ((q ^ j : kˣ) : k) • component j F =
      power (torus q) n * F * power (torus q⁻¹) m := by
  ext s' s
  rw [torus_conj_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, component, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, if_pos]
  exact Finset.mem_image.2 ⟨(s', s), Finset.mem_univ _, rfl⟩

/-- The components of a map that is equivariant for the upper unitriangular matrices are equivariant
for them. -/
theorem commutes_component [CharZero k] {m n : ℕ} {F : Matrix (Fin n → Fin 2) (Fin m → Fin 2) k}
    (h : ∀ t : k, Commutes F (upper t)) (j : ℤ) (t : k) : Commutes (component j F) (upper t) := by
  by_cases hj : j ∈ weights m n
  · rw [Commutes, ← sub_eq_zero]
    ext s' s
    refine eq_zero_of_sum_zpow (J := weights m n) (c := fun j =>
      (component j F * power (upper t) m - power (upper t) n * component j F) s' s) (fun q => ?_) j
      hj
    have h1 := sub_eq_zero.2 (commutes_torus_conj h q t)
    rw [← sum_smul_component, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib] at h1
    have h2 := congrFun (congrFun h1 s') s
    rw [Matrix.sum_apply] at h2
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h2
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.smul_apply, smul_eq_mul]
    ring
  · have h0 : component j F = 0 := by
      ext s' s
      refine if_neg fun h1 => hj ?_
      exact Finset.mem_image.2 ⟨(s', s), Finset.mem_univ _, h1⟩
    rw [Commutes, h0, Matrix.zero_mul, Matrix.mul_zero]

open Polynomial in
/-- A polynomial in `t` that is, up to a nonnegative power of `t`, a polynomial in `t⁻¹` is
constant, and zero if the power is positive. -/
theorem natDegree_eq_zero_of_eval_inv [Infinite k] {A B : k[X]} {d : ℕ}
    (h : ∀ t : k, t ≠ 0 → t ^ d * A.eval t = B.eval t⁻¹) : A.natDegree = 0 ∧ (d ≠ 0 → A = 0) := by
  have h1 : X ^ (d + B.natDegree) * A = B.reverse := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.finite_singleton (0 : k)).infinite_compl.mono fun t ht => ?_)
    have ht : t ≠ 0 := ht
    let _ : Invertible t⁻¹ := ⟨t, mul_inv_cancel₀ ht, inv_mul_cancel₀ ht⟩
    have h2 : B.reverse.eval t * t⁻¹ ^ B.natDegree = B.eval t⁻¹ :=
      Polynomial.eval₂_reverse_mul_pow (RingHom.id k) t⁻¹ B
    rw [← h t ht] at h2
    have h3 : t⁻¹ ^ B.natDegree * t ^ B.natDegree = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ ht, one_pow]
    change (X ^ (d + B.natDegree) * A).eval t = B.reverse.eval t
    rw [eval_mul, eval_pow, eval_X, pow_add]
    linear_combination (-t ^ B.natDegree) * h2 + B.reverse.eval t * h3
  by_cases hA : A = 0
  · exact ⟨by rw [hA, natDegree_zero], fun _ => hA⟩
  · have h2 := B.reverse_natDegree_le
    rw [← h1, natDegree_X_pow_mul _ hA] at h2
    exact ⟨by omega, fun _ => by omega⟩

open Polynomial in
/-- Values of the polynomial matrix entries of a conjugate. -/
theorem eval_conj (p q : Matrix (Fin 2) (Fin 2) k[X]) (t : k) {m n : ℕ}
    (F : Matrix (Fin n → Fin 2) (Fin m → Fin 2) k) (s' : Fin n → Fin 2) (s : Fin m → Fin 2) :
    ((power p n * F.map C * power q m) s' s).eval t =
      (power (p.map (evalRingHom t)) n * F * power (q.map (evalRingHom t)) m) s' s := by
  have h : (power p n * F.map C * power q m).map (evalRingHom t) =
      power (p.map (evalRingHom t)) n * F * power (q.map (evalRingHom t)) m := by
    rw [Matrix.map_mul, Matrix.map_mul, power_map, power_map, Matrix.map_map]
    congr 2
    ext i j
    simp
  exact congrFun (congrFun h s') s

/-- The matrix that exchanges the basis vectors up to sign. -/
def swap (a : k) : Matrix (Fin 2) (Fin 2) k := !![0, -a; a, 0]

/-- A lower unitriangular matrix as a product of upper ones, a diagonal one and an exchange. -/
theorem lower_eq (q : kˣ) :
    lower (q : k) = upper ((q⁻¹ : kˣ) : k) * swap 1 * torus q * upper ((q⁻¹ : kˣ) : k) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower, upper, swap, torus]

/-- The inverse of the decomposition of a lower unitriangular matrix. -/
theorem lower_neg_eq (q : kˣ) :
    lower (-(q : k)) =
      upper (-((q⁻¹ : kˣ) : k)) * torus q⁻¹ * swap (-1) * upper (-((q⁻¹ : kˣ) : k)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower, upper, swap, torus]

/-- Conjugation with a lower unitriangular matrix of a map of weight `j` that is equivariant for the
upper ones. -/
theorem lower_conj {m n : ℕ} {F : Matrix (Fin n → Fin 2) (Fin m → Fin 2) k} {j : ℤ}
    (hF : component j F = F) (h : ∀ t : k, Commutes F (upper t)) (q : kˣ) :
    power (lower (q : k)) n * F * power (lower (-(q : k))) m = ((q ^ j : kˣ) : k) •
      (power (upper ((q⁻¹ : kˣ) : k)) n * (power (swap (1 : k)) n * F * power (swap (-1 : k)) m) *
        power (upper (-((q⁻¹ : kˣ) : k))) m) := by
  have h1 : power (torus q) n * F * power (torus q⁻¹) m = ((q ^ j : kˣ) : k) • F := by
    ext s' s
    rw [torus_conj_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hj : weight s' - weight s = j
    · rw [hj]
    · have h0 : F s' s = 0 := by rw [← hF]; exact if_neg hj
      rw [h0, mul_zero, mul_zero]
  have h2 : power (upper ((q⁻¹ : kˣ) : k)) n * F * power (upper (-((q⁻¹ : kˣ) : k))) m = F := by
    rw [← h, Matrix.mul_assoc, ← power_mul, upper_mul, add_neg_cancel, upper_zero, power_one,
      Matrix.mul_one]
  calc power (lower (q : k)) n * F * power (lower (-(q : k))) m
      = power (upper ((q⁻¹ : kˣ) : k)) n * (power (swap (1 : k)) n * (power (torus q) n *
          (power (upper ((q⁻¹ : kˣ) : k)) n * F * power (upper (-((q⁻¹ : kˣ) : k))) m) *
          power (torus q⁻¹) m) * power (swap (-1 : k)) m) *
          power (upper (-((q⁻¹ : kˣ) : k))) m := by
        rw [lower_eq, lower_neg_eq]
        simp only [power_mul, Matrix.mul_assoc]
    _ = _ := by
        rw [h2, h1]
        simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- Evaluation of a polynomial upper unitriangular matrix. -/
theorem map_upper {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (t : R) :
    (upper t).map φ = upper (φ t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper]

/-- Evaluation of a polynomial lower unitriangular matrix. -/
theorem map_lower {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (t : R) :
    (lower t).map φ = lower (φ t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower]

open Polynomial in
/-- A map of weight `-d` that is equivariant for the upper unitriangular matrices is invariant under
conjugation with the lower ones, and zero if `d` is positive. -/
theorem lower_conj_eq [Infinite k] {m n d : ℕ} {F : Matrix (Fin n → Fin 2) (Fin m → Fin 2) k}
    (hF : component (-(d : ℤ)) F = F) (h : ∀ t : k, Commutes F (upper t)) :
    (∀ t : k, power (lower t) n * F * power (lower (-t)) m = F) ∧ (d ≠ 0 → F = 0) := by
  have h1 (s' : Fin n → Fin 2) (s : Fin m → Fin 2) (t : k) :
      ((power (lower (X : k[X])) n * F.map C * power (lower (-(X : k[X]))) m) s' s).eval t =
        (power (lower t) n * F * power (lower (-t)) m) s' s := by
    rw [eval_conj, map_lower, map_lower]
    simp
  have h2 (s' : Fin n → Fin 2) (s : Fin m → Fin 2) (t : k) (ht : t ≠ 0) :
      t ^ d * ((power (lower (X : k[X])) n * F.map C * power (lower (-(X : k[X]))) m) s' s).eval t =
        ((power (upper (X : k[X])) n *
          (power (swap (1 : k)) n * F * power (swap (-1 : k)) m).map C *
          power (upper (-(X : k[X]))) m) s' s).eval t⁻¹ := by
    rw [h1, eval_conj, map_upper, map_upper]
    have h3 := congrFun (congrFun (lower_conj hF h (Units.mk0 t ht)) s') s
    rw [Matrix.smul_apply, smul_eq_mul] at h3
    simp only [Units.val_mk0, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val] at h3
    rw [h3, zpow_neg, zpow_natCast, mul_inv_cancel_left₀ (pow_ne_zero d ht)]
    simp
  have h3 (s' : Fin n → Fin 2) (s : Fin m → Fin 2) :
      ((power (lower (X : k[X])) n * F.map C * power (lower (-(X : k[X]))) m) s' s).eval 0 =
        F s' s := by
    rw [h1, neg_zero, lower_zero, power_one, power_one, Matrix.one_mul, Matrix.mul_one]
  refine ⟨fun t => ?_, fun hd => ?_⟩
  · ext s' s
    rw [← h1, ← h3 s' s, Polynomial.eq_C_of_natDegree_eq_zero
      (natDegree_eq_zero_of_eval_inv (h2 s' s)).1, eval_C, eval_C]
  · ext s' s
    rw [← h3 s' s, (natDegree_eq_zero_of_eval_inv (h2 s' s)).2 hd, eval_zero, Matrix.zero_apply]

/-- The components of a component. -/
theorem component_component {R : Type*} [Zero R] {m n : ℕ} (j : ℤ)
    (F : Matrix (Fin n → Fin 2) (Fin m → Fin 2) R) :
    component j (component j F) = component j F := by
  ext s' s
  by_cases h : weight s' - weight s = j
  · exact if_pos h
  · exact (if_neg h).trans (if_neg h).symm

/-- A map that is equivariant for the upper unitriangular matrices does not lower weights. -/
theorem eq_zero_of_weight_lt [CharZero k] {m n : ℕ} {F : Matrix (Fin n → Fin 2) (Fin m → Fin 2) k}
    (h : ∀ t : k, Commutes F (upper t)) {s' : Fin n → Fin 2} {s : Fin m → Fin 2}
    (hs : weight s' < weight s) : F s' s = 0 := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hs.le)
  have h1 : component (-(d : ℤ)) F = 0 :=
    (lower_conj_eq (component_component _ F) (commutes_component h _)).2 (by omega)
  have h2 := congrFun (congrFun h1 s') s
  exact (if_pos (by omega)).symm.trans h2

/-- The component of weight zero of a map that is equivariant for the upper unitriangular matrices
is equivariant for the lower ones. -/
theorem commutes_lower_component [CharZero k] {m n : ℕ}
    {F : Matrix (Fin n → Fin 2) (Fin m → Fin 2) k} (h : ∀ t : k, Commutes F (upper t)) (t : k) :
    Commutes (component 0 F) (lower t) := by
  have h1 := (lower_conj_eq (d := 0) (component_component _ F) (commutes_component h _)).1 t
  rw [Nat.cast_zero, neg_zero] at h1
  rw [Commutes]
  nth_rw 1 [← h1]
  rw [Matrix.mul_assoc, ← power_mul, lower_mul, neg_add_cancel, lower_zero, power_one,
    Matrix.mul_one]

end ComplementaryLemmas.ReductiveEnvelope

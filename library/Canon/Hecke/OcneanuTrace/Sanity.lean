import Canon.Hecke.OcneanuTrace
import Canon.Hecke.IsOcneanuTrace.Sanity

/-!
# Tests for the Ocneanu trace

The family `ocneanuTrace a b z` is an Ocneanu trace with parameter `z` and every Ocneanu trace
with this parameter equals it, so the choice in its definition is harmless.  The tests give its
values on scalars, on every generator and on the first words, among them the two values that
the source computes for the trefoil and the figure-eight knot; the reduction to elements with at
most one occurrence of the last generator, which computes it; the Markov property in its
one-sided forms, for the inverse of the last generator too, and the rescaling of the source under
which both change the value by the same factor; the characters as special cases; and the relation
with Markov traces on the inductive limit.
-/

namespace HeckeAlgebraB.OcneanuTraceSanity

section General

variable {R : Type*} [CommRing R]

/-- The family `ocneanuTrace a b z` is an Ocneanu trace with parameter `z`. -/
theorem isOcneanuTrace (a b z : R) : IsOcneanuTrace a b z (ocneanuTrace a b z) :=
  Classical.choose_spec (exists_isOcneanuTrace a b z)

/-- Every Ocneanu trace with parameter `z` is the family `ocneanuTrace a b z`: nothing depends
on the choice made in the definition. -/
theorem eq_ocneanuTrace {a b z : R} {tr : ∀ n : ℕ, HeckeAlgebraB R a b n →ₗ[R] R}
    (h : IsOcneanuTrace a b z tr) : tr = ocneanuTrace a b z :=
  h.eq (isOcneanuTrace a b z)

/-- A family is an Ocneanu trace with parameter `z` exactly when it is `ocneanuTrace a b z`. -/
theorem isOcneanuTrace_iff {a b z : R} {tr : ∀ n : ℕ, HeckeAlgebraB R a b n →ₗ[R] R} :
    IsOcneanuTrace a b z tr ↔ tr = ocneanuTrace a b z :=
  ⟨eq_ocneanuTrace, fun h => h ▸ isOcneanuTrace a b z⟩

/-- The value at `1` is `1`. -/
theorem apply_one (a b z : R) (n : ℕ) : ocneanuTrace a b z n 1 = 1 :=
  (isOcneanuTrace a b z).map_one n

/-- The value at a scalar is the scalar. -/
theorem apply_algebraMap (a b z : R) (n : ℕ) (r : R) :
    ocneanuTrace a b z n (algebraMap R (HeckeAlgebraB R a b n) r) = r :=
  (isOcneanuTrace a b z).apply_algebraMap n r

/-- The value on every generator is the parameter `z`. -/
theorem apply_T (a b z : R) (n : ℕ) (i : Fin (n - 1)) : ocneanuTrace a b z n (T a b i) = z := by
  have hin : i.val + 2 ≤ n := by have := i.isLt; omega
  have e : incl a b hin (T a b (n := i.val + 2) (Fin.last i.val)) = T a b i := by
    rw [incl_T]
    exact congrArg (T a b) (Fin.ext rfl)
  rw [← e, (isOcneanuTrace a b z).apply_incl, (isOcneanuTrace a b z).apply_T]

/-- The value on the square of a generator is `a * z + b`. -/
theorem apply_T_mul_self (a b z : R) (n : ℕ) (i : Fin (n - 1)) :
    ocneanuTrace a b z n (T a b i * T a b i) = a * z + b := by
  rw [T_mul_self, map_add, map_smul, apply_T, apply_algebraMap, smul_eq_mul]

/-- On three strands the value on the product of the two generators is `z * z`. -/
theorem apply_T_mul_T (a b z : R) :
    ocneanuTrace a b z 3 (T a b (n := 3) 0 * T a b (n := 3) 1) = z * z :=
  IsOcneanuTraceSanity.apply_T_mul_T (isOcneanuTrace a b z)

/-- The Ocneanu trace is a trace. -/
theorem apply_mul_comm (a b z : R) (n : ℕ) (x y : HeckeAlgebraB R a b n) :
    ocneanuTrace a b z n (x * y) = ocneanuTrace a b z n (y * x) :=
  (isOcneanuTrace a b z).map_mul_comm n x y

/-- The Ocneanu trace does not depend on the stage of the tower at which an element is read. -/
theorem apply_incl (a b z : R) {m n : ℕ} (h : m ≤ n) (x : HeckeAlgebraB R a b m) :
    ocneanuTrace a b z n (incl a b h x) = ocneanuTrace a b z m x :=
  (isOcneanuTrace a b z).apply_incl h x

/-- The Markov property: for `u`, `v` from the algebra on `n + 1` strands and `g` the last
generator on `n + 2` strands, the value at `u * g * v` is `z` times the value at `u * v`. -/
theorem apply_mul_T_mul (a b z : R) (n : ℕ) (u v : HeckeAlgebraB R a b (n + 1)) :
    ocneanuTrace a b z (n + 2) (incl a b (Nat.le_succ (n + 1)) u *
      T a b (n := n + 2) (Fin.last n) * incl a b (Nat.le_succ (n + 1)) v) =
        z * ocneanuTrace a b z (n + 1) (u * v) :=
  (isOcneanuTrace a b z).markov n u v

/-- The one-sided Markov property: the value at `x * g` is `z` times the value at `x`. -/
theorem apply_mul_T (a b z : R) (n : ℕ) (x : HeckeAlgebraB R a b (n + 1)) :
    ocneanuTrace a b z (n + 2) (incl a b (Nat.le_succ (n + 1)) x *
      T a b (n := n + 2) (Fin.last n)) = z * ocneanuTrace a b z (n + 1) x :=
  (isOcneanuTrace a b z).markov_right n x

/-- The reduction by which the source computes the trace: the algebra on `n + 2` strands is
spanned by the elements `u` and `u * g * v`, with `u`, `v` from the algebra on `n + 1` strands and
`g` the last generator, so a linear map with the values `tr u` and `z * tr (u * v)` on these
elements is the Ocneanu trace on `n + 2` strands. -/
theorem eq_ocneanuTrace_of_apply (a b z : R) (n : ℕ) (φ : HeckeAlgebraB R a b (n + 2) →ₗ[R] R)
    (h1 : ∀ u : HeckeAlgebraB R a b (n + 1),
      φ (incl a b (Nat.le_succ (n + 1)) u) = ocneanuTrace a b z (n + 1) u)
    (h2 : ∀ u v : HeckeAlgebraB R a b (n + 1),
      φ (incl a b (Nat.le_succ (n + 1)) u * T a b (n := n + 2) (Fin.last n) *
        incl a b (Nat.le_succ (n + 1)) v) = z * ocneanuTrace a b z (n + 1) (u * v)) :
    φ = ocneanuTrace a b z (n + 2) :=
  IsOcneanuTraceSanity.eq_of_apply_incl_of_apply_mul_T_mul (isOcneanuTrace a b z) n φ h1 h2

/-- For `b = 1` the inverse of the last generator `g` is `g - a`, and the value at `x * g⁻¹` is
`z - a` times the value at `x`. -/
theorem apply_mul_T_inv (a z : R) (n : ℕ) (x : HeckeAlgebraB R a 1 (n + 1)) :
    T a 1 (n := n + 2) (Fin.last n) * (T a 1 (n := n + 2) (Fin.last n) - a • 1) = 1 ∧
      ocneanuTrace a 1 z (n + 2) (incl a 1 (Nat.le_succ (n + 1)) x *
        (T a 1 (n := n + 2) (Fin.last n) - a • 1)) = (z - a) * ocneanuTrace a 1 z (n + 1) x := by
  constructor
  · rw [mul_sub, T_mul_self, mul_smul_comm, mul_one, map_one, add_sub_cancel_left]
  · rw [mul_sub, map_sub, apply_mul_T, mul_smul_comm, mul_one, map_smul, apply_incl, smul_eq_mul]
    ring

/-- The parameter can be read off from the family: different parameters give different
families. -/
theorem injective (a b : R) {z z' : R} (h : ocneanuTrace a b z = ocneanuTrace a b z') : z = z' := by
  have e := congrArg (fun f : ∀ n : ℕ, HeckeAlgebraB R a b n →ₗ[R] R => f 2 (T a b (n := 2) 0)) h
  simpa only [apply_T] using e

/-- For a root `r` of `r * r = a * r + b` the Ocneanu trace with parameter `r` is the
one-dimensional representation that sends every generator to `r`. -/
theorem eq_character (a b r : R) (hr : r * r = a * r + b) (n : ℕ) :
    ocneanuTrace a b r n = (character a b r hr n).toLinearMap :=
  (congrFun (eq_ocneanuTrace (IsOcneanuTraceSanity.character_isOcneanuTrace r hr)) n).symm

/-- If `z` is not a root of `z * z = a * z + b` the Ocneanu trace is not multiplicative. -/
theorem not_multiplicative (a b z : R) (hz : z * z ≠ a * z + b) :
    ocneanuTrace a b z 2 (T a b (n := 2) 0 * T a b (n := 2) 0) ≠
      ocneanuTrace a b z 2 (T a b (n := 2) 0) * ocneanuTrace a b z 2 (T a b (n := 2) 0) := by
  rw [apply_T_mul_self, apply_T]
  exact fun h => hz h.symm

end General

section Values

/-- The value that the source computes for the right-handed trefoil: in the normalisation
`x ^ 2 = (t - 1) x + t`, the value at the cube of the generator on two strands is
`(t ^ 2 - t + 1) z + t (t - 1)`. -/
theorem apply_trefoil {R : Type*} [CommRing R] (t z : R) :
    ocneanuTrace (t - 1) t z 2 (T (t - 1) t (n := 2) 0 ^ 3) = (t ^ 2 - t + 1) * z + t * (t - 1) :=
  IsOcneanuTraceSanity.apply_T_pow_three t z (isOcneanuTrace (t - 1) t z)

/-- The value that the source computes for the figure-eight knot, the closure of
`σ₁ σ₂⁻¹ σ₁ σ₂⁻¹`: in the normalisation `x ^ 2 = (t - 1) x + t` over a field, with
`y = t⁻¹ x₂ + (t⁻¹ - 1)` the inverse of the second generator, the value at `x₁ y x₁ y` is
`(3 - t⁻¹ - t) t⁻¹ z ^ 2 + (3 - t⁻¹ - t) (t⁻¹ - 1) z - (2 - t⁻¹ - t)`. -/
theorem apply_figure_eight {k : Type*} [Field k] (t z : k) (ht : t ≠ 0) :
    ocneanuTrace (t - 1) t z 3
        (T (t - 1) t (n := 3) 0 * (t⁻¹ • T (t - 1) t (n := 3) 1 + (t⁻¹ - 1) • 1) *
          T (t - 1) t (n := 3) 0 * (t⁻¹ • T (t - 1) t (n := 3) 1 + (t⁻¹ - 1) • 1)) =
      (3 - t⁻¹ - t) * t⁻¹ * z ^ 2 + (3 - t⁻¹ - t) * (t⁻¹ - 1) * z - (2 - t⁻¹ - t) :=
  IsOcneanuTraceSanity.apply_figure_eight t z ht (isOcneanuTrace (t - 1) t z)

/-- In the normalisation `x ^ 2 = (t - 1) x + t` over a field, with `t ≠ 0`, the element
`t⁻¹ x + (t⁻¹ - 1)` is the inverse of the generator `x` on both sides. -/
theorem T_mul_inverse {k : Type*} [Field k] (t : k) (ht : t ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    T (t - 1) t i * (t⁻¹ • T (t - 1) t i + (t⁻¹ - 1) • (1 : HeckeAlgebraB k (t - 1) t n)) = 1 ∧
      (t⁻¹ • T (t - 1) t i + (t⁻¹ - 1) • (1 : HeckeAlgebraB k (t - 1) t n)) * T (t - 1) t i = 1 := by
  have h := IsOcneanuTraceSanity.T_mul_inverse t ht i
  have hc : (t⁻¹ • T (t - 1) t i + (t⁻¹ - 1) • (1 : HeckeAlgebraB k (t - 1) t n)) * T (t - 1) t i =
      T (t - 1) t i * (t⁻¹ • T (t - 1) t i + (t⁻¹ - 1) • (1 : HeckeAlgebraB k (t - 1) t n)) := by
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one]
  exact ⟨h, hc.trans h⟩

/-- The value on the inverse of a generator, in the normalisation `x ^ 2 = (t - 1) x + t`: the
value at `t⁻¹ x + (t⁻¹ - 1)` is `t⁻¹ z + t⁻¹ - 1`. -/
theorem apply_T_inverse {k : Type*} [Field k] (t z : k) (n : ℕ) (i : Fin (n - 1)) :
    ocneanuTrace (t - 1) t z n (t⁻¹ • T (t - 1) t i + (t⁻¹ - 1) • 1) = t⁻¹ * z + t⁻¹ - 1 := by
  rw [map_add, map_smul, map_smul, apply_T, apply_one, smul_eq_mul, smul_eq_mul]
  ring

/-- Adding a strand with a negative crossing: in the normalisation `x ^ 2 = (t - 1) x + t`, for
`w` from the algebra on `n + 1` strands and `y = t⁻¹ x + (t⁻¹ - 1)` the inverse of the last
generator on `n + 2` strands, the value at `w * y` is `t⁻¹ z + t⁻¹ - 1` times the value at `w`. -/
theorem apply_mul_T_inverse {k : Type*} [Field k] (t z : k) (n : ℕ)
    (w : HeckeAlgebraB k (t - 1) t (n + 1)) :
    ocneanuTrace (t - 1) t z (n + 2) (incl (t - 1) t (Nat.le_succ (n + 1)) w *
        (t⁻¹ • T (t - 1) t (n := n + 2) (Fin.last n) + (t⁻¹ - 1) • 1)) =
      (t⁻¹ * z + t⁻¹ - 1) * ocneanuTrace (t - 1) t z (n + 1) w :=
  IsOcneanuTraceSanity.markov_right_inverse t z (isOcneanuTrace (t - 1) t z) n w

/-- The rescaling of the source: for the parameter `z = -(1 - t) / (1 - κ t)` and a square root
`s` of `κ`, the values at `w * (s x)` and at `w * (s⁻¹ x⁻¹)`, with `x` the last generator on
`n + 2` strands and `w` from the algebra on `n + 1` strands, are both `-s (1 - t) / (1 - κ t)`
times the value at `w`. -/
theorem apply_mul_T_rescaled {k : Type*} [Field k] (t κ s : k) (ht : t ≠ 0)
    (hκ : 1 - κ * t ≠ 0) (hs : s * s = κ) (hs0 : s ≠ 0) (n : ℕ)
    (w : HeckeAlgebraB k (t - 1) t (n + 1)) :
    ocneanuTrace (t - 1) t (-(1 - t) / (1 - κ * t)) (n + 2)
          (incl (t - 1) t (Nat.le_succ (n + 1)) w * s • T (t - 1) t (n := n + 2) (Fin.last n)) =
        -s * (1 - t) / (1 - κ * t) *
          ocneanuTrace (t - 1) t (-(1 - t) / (1 - κ * t)) (n + 1) w ∧
      ocneanuTrace (t - 1) t (-(1 - t) / (1 - κ * t)) (n + 2)
          (incl (t - 1) t (Nat.le_succ (n + 1)) w *
            s⁻¹ • (t⁻¹ • T (t - 1) t (n := n + 2) (Fin.last n) + (t⁻¹ - 1) • 1)) =
        -s * (1 - t) / (1 - κ * t) *
          ocneanuTrace (t - 1) t (-(1 - t) / (1 - κ * t)) (n + 1) w :=
  IsOcneanuTraceSanity.markov_right_rescaled t κ s ht hκ hs hs0 (isOcneanuTrace _ _ _) n w

/-- The Ocneanu trace takes the same value on conjugate elements: conjugation by a unit does not
change it. -/
theorem apply_conj_unit {R : Type*} [CommRing R] (a b z : R) (n : ℕ) (u : (HeckeAlgebraB R a b n)ˣ)
    (x : HeckeAlgebraB R a b n) :
    ocneanuTrace a b z n (u * x * (u⁻¹ : (HeckeAlgebraB R a b n)ˣ)) = ocneanuTrace a b z n x := by
  rw [apply_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

/-- In the normalisation `x ^ 2 = (t - 1) x + t` over a field, with `t ≠ 0`, conjugation by a
generator does not change the value: the trace is constant on the conjugacy classes of the
images of braids. -/
theorem apply_conj_T {k : Type*} [Field k] (t z : k) (ht : t ≠ 0) (n : ℕ) (i : Fin (n - 1))
    (x : HeckeAlgebraB k (t - 1) t n) :
    ocneanuTrace (t - 1) t z n
        (T (t - 1) t i * x * (t⁻¹ • T (t - 1) t i + (t⁻¹ - 1) • 1)) =
      ocneanuTrace (t - 1) t z n x := by
  rw [apply_mul_comm, ← mul_assoc, (T_mul_inverse t ht i).2, one_mul]

/-- Over the complex numbers, with `t = 2` and `z = 3`, the value for the trefoil is `11`. -/
theorem apply_trefoil_complex :
    ocneanuTrace ((2 : ℂ) - 1) 2 3 2 (T ((2 : ℂ) - 1) 2 (n := 2) 0 ^ 3) = 11 := by
  rw [apply_trefoil]
  norm_num

end Values

section Markov

variable {k : Type*} [Field k]

/-- The relation with Markov traces on the inductive limit, for the algebras with
`g ^ 2 = (q - 1) g + q` and `1 + q ≠ 0`: a linear functional on the limit is a Markov trace with
the value `η` on the first idempotent generator, stated with the idempotents
`(q - g) / (1 + q)`, exactly when it restricts on every stage of the tower to the Ocneanu trace
with parameter `z = q - η (1 + q)`. -/
theorem isMarkovTrace_iff (q η : k) (hq : 1 + q ≠ 0) (Tr : Limit k (q - 1) q →ₗ[k] k) :
    IsMarkovTrace q Tr ∧ Tr (toLimit (q - 1) q 2 (idem q 0)) = η ↔
      ∀ (n : ℕ) (x : HeckeAlgebraB k (q - 1) q n),
        Tr (toLimit (q - 1) q n x) = ocneanuTrace (q - 1) q (q - η * (1 + q)) n x := by
  rw [IsOcneanuTraceSanity.isMarkovTrace_iff q η hq Tr, isOcneanuTrace_iff]
  constructor
  · intro h n x
    rw [← h]
    rfl
  · intro h
    funext n
    exact LinearMap.ext fun x => h n x

/-- The Ocneanu trace with parameter `z = q - η (1 + q)` induces a Markov trace on the inductive
limit, with the value `η` on the first idempotent generator. -/
theorem exists_isMarkovTrace (q η : k) (hq : 1 + q ≠ 0) :
    ∃ Tr : Limit k (q - 1) q →ₗ[k] k,
      (IsMarkovTrace q Tr ∧ Tr (toLimit (q - 1) q 2 (idem q 0)) = η) ∧
        ∀ (n : ℕ) (x : HeckeAlgebraB k (q - 1) q n),
          Tr (toLimit (q - 1) q n x) = ocneanuTrace (q - 1) q (q - η * (1 + q)) n x := by
  refine ⟨Limit.liftLinear (q - 1) q (ocneanuTrace (q - 1) q (q - η * (1 + q)))
    (isOcneanuTrace _ _ _).map_incl, ?_, fun n x => rfl⟩
  rw [isMarkovTrace_iff q η hq]
  exact fun n x => rfl

end Markov

end HeckeAlgebraB.OcneanuTraceSanity

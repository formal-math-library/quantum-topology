import Canon.Hecke.IsOcneanuTrace
import Canon.Hecke.MarkovTrace
import Canon.Hecke.BraidHom
import Canon.Lemmas.Hecke.Tower
import Canon.Lemmas.Hecke.LimitLift
import Canon.Lemmas.Hecke.OcneanuTrace
import Canon.Lemmas.Hecke.MarkovFamily
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for Ocneanu traces on the Hecke tower

Existence and uniqueness for all parameters; the values on the first words in the generators,
among them the two values that the source computes for the trefoil and the figure-eight knot;
the reduction to elements with at most one occurrence of the last generator, which computes the
trace; the one-sided forms of the Markov property, for the inverse of the last generator too, and
the rescaling of the source under which both change the value by the same factor; invariance on the
conjugacy classes of braids; the description as one functional on the inductive limit; the
characters as examples; non-examples; and the relation with Markov traces on the limit in terms
of the idempotent generators.
-/

namespace HeckeAlgebraB.IsOcneanuTraceSanity

section General

variable {R : Type*} [CommRing R] {a b z : R} {tr : ∀ n : ℕ, HeckeAlgebraB R a b n →ₗ[R] R}

/-- For all parameters there is an Ocneanu trace. -/
theorem exists_trace (a b z : R) : ∃ tr : ∀ n : ℕ, HeckeAlgebraB R a b n →ₗ[R] R,
    IsOcneanuTrace a b z tr := by
  obtain ⟨tr, h1, hi, ht, hm⟩ := exists_ocneanu_family a b z
  exact ⟨tr, ⟨h1, hi, ht, hm⟩⟩

/-- Two Ocneanu traces with the same parameters are equal. -/
theorem unique {tr' : ∀ n : ℕ, HeckeAlgebraB R a b n →ₗ[R] R} (h : IsOcneanuTrace a b z tr)
    (h' : IsOcneanuTrace a b z tr') : tr = tr' :=
  ocneanu_family_unique a b z tr tr' h.map_one h'.map_one h.map_incl h'.map_incl h.markov h'.markov

/-- The one-sided Markov property, the last generator on the right: `tr (x * g) = z * tr x`. -/
theorem markov_right (h : IsOcneanuTrace a b z tr) (n : ℕ) (x : HeckeAlgebraB R a b (n + 1)) :
    tr (n + 2) (incl a b (Nat.le_succ (n + 1)) x * T a b (n := n + 2) (Fin.last n)) =
      z * tr (n + 1) x := by
  have := h.markov n x 1
  rwa [map_one, mul_one, mul_one] at this

/-- The one-sided Markov property, the last generator on the left: `tr (g * x) = z * tr x`. -/
theorem markov_left (h : IsOcneanuTrace a b z tr) (n : ℕ) (x : HeckeAlgebraB R a b (n + 1)) :
    tr (n + 2) (T a b (n := n + 2) (Fin.last n) * incl a b (Nat.le_succ (n + 1)) x) =
      z * tr (n + 1) x := by
  have := h.markov n 1 x
  rwa [map_one, one_mul, one_mul] at this

/-- The reduction by which the source computes the trace: every element of the algebra on
`n + 2` strands is a sum of elements `u` and `u * g * v`, with `u`, `v` from the algebra on
`n + 1` strands and `g` the last generator, which occurs at most once.  So a linear map on the
algebra on `n + 2` strands with the values `tr u` and `z * tr (u * v)` on these elements is the
trace there. -/
theorem eq_of_apply_incl_of_apply_mul_T_mul (h : IsOcneanuTrace a b z tr) (n : ℕ)
    (φ : HeckeAlgebraB R a b (n + 2) →ₗ[R] R)
    (h1 : ∀ u : HeckeAlgebraB R a b (n + 1), φ (incl a b (Nat.le_succ (n + 1)) u) = tr (n + 1) u)
    (h2 : ∀ u v : HeckeAlgebraB R a b (n + 1),
      φ (incl a b (Nat.le_succ (n + 1)) u * T a b (n := n + 2) (Fin.last n) *
        incl a b (Nat.le_succ (n + 1)) v) = z * tr (n + 1) (u * v)) :
    φ = tr (n + 2) := by
  ext x
  induction x using Induced.induction_up with
  | hup u => exact (h1 u).trans (h.map_incl (n + 1) u).symm
  | hmid u v =>
    rw [Induced.gen_of_lt (Nat.lt_succ_self n)]
    exact (h2 u v).trans (h.markov n u v).symm
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]

/-- The value on the last generator is the parameter `z`. -/
theorem apply_T (h : IsOcneanuTrace a b z tr) (n : ℕ) :
    tr (n + 2) (T a b (n := n + 2) (Fin.last n)) = z := by
  have := markov_right h n 1
  rwa [map_one, one_mul, h.map_one, mul_one] at this

/-- The value on the square of the last generator is `a * z + b`. -/
theorem apply_T_mul_self (h : IsOcneanuTrace a b z tr) (n : ℕ) :
    tr (n + 2) (T a b (n := n + 2) (Fin.last n) * T a b (n := n + 2) (Fin.last n)) =
      a * z + b := by
  rw [T_mul_self, map_add, map_smul, apply_T h, Algebra.algebraMap_eq_smul_one, map_smul, h.map_one,
    smul_eq_mul, smul_eq_mul, mul_one]

/-- On three strands the value on the product of the two generators is `z * z`. -/
theorem apply_T_mul_T (h : IsOcneanuTrace a b z tr) :
    tr 3 (T a b (n := 3) 0 * T a b (n := 3) 1) = z * z := by
  have h0 : tr 2 (T a b (n := 2) 0) = z := apply_T h 0
  have h1 := markov_right h 1 (T a b (n := 2) 0)
  rw [incl_T] at h1
  exact h1.trans (congrArg (z * ·) h0)

/-- The values do not depend on the stage of the tower at which an element is read: the family
is compatible with every map of the tower. -/
theorem apply_incl (h : IsOcneanuTrace a b z tr) {m n : ℕ} (hmn : m ≤ n)
    (x : HeckeAlgebraB R a b m) : tr n (incl a b hmn x) = tr m x :=
  compatible_of_succ a b tr h.map_incl hmn x

/-- For invertible `b`, an Ocneanu trace composed with the homomorphism from the braid group to
the Hecke algebra is constant on the conjugacy classes of the braid group: this is what the
trace property gives for braids. -/
theorem apply_braidHom_eq_of_isConj [Invertible b] (h : IsOcneanuTrace a b z tr) {n : ℕ}
    {β β' : Braid.BraidGroup n} (hc : IsConj β β') :
    tr n (braidHom a b n β) = tr n (braidHom a b n β') := by
  obtain ⟨α, rfl⟩ := isConj_iff.mp hc
  rw [map_mul, h.map_mul_comm, ← map_mul, inv_mul_cancel_left]

/-- A normalised, compatible family of traces with the one-sided Markov property
`tr (x * g) = z * tr x` is an Ocneanu trace. -/
theorem of_markov_right (h1 : ∀ n, tr n 1 = 1)
    (hi : ∀ n (x : HeckeAlgebraB R a b n), tr (n + 1) (incl a b (Nat.le_succ n) x) = tr n x)
    (ht : ∀ n (x y : HeckeAlgebraB R a b n), tr n (x * y) = tr n (y * x))
    (hm : ∀ n (x : HeckeAlgebraB R a b (n + 1)),
      tr (n + 2) (incl a b (Nat.le_succ (n + 1)) x * T a b (n := n + 2) (Fin.last n)) =
        z * tr (n + 1) x) : IsOcneanuTrace a b z tr := by
  refine ⟨h1, hi, ht, fun n u v => ?_⟩
  rw [ht, ← mul_assoc, ← map_mul, hm, ht]

/-- An Ocneanu trace is the same as a normalised, compatible family of traces with the
one-sided Markov property `tr (x * g) = z * tr x`, the form in which the property is often
stated. -/
theorem iff_markov_right : IsOcneanuTrace a b z tr ↔ (∀ n, tr n 1 = 1) ∧
    (∀ n (x : HeckeAlgebraB R a b n), tr (n + 1) (incl a b (Nat.le_succ n) x) = tr n x) ∧
    (∀ n (x y : HeckeAlgebraB R a b n), tr n (x * y) = tr n (y * x)) ∧
    ∀ n (x : HeckeAlgebraB R a b (n + 1)),
      tr (n + 2) (incl a b (Nat.le_succ (n + 1)) x * T a b (n := n + 2) (Fin.last n)) =
        z * tr (n + 1) x :=
  ⟨fun h => ⟨h.map_one, h.map_incl, h.map_mul_comm, markov_right h⟩,
    fun h => of_markov_right h.1 h.2.1 h.2.2.1 h.2.2.2⟩

/-- The parameter of an Ocneanu trace is determined by the family. -/
theorem parameter_unique {z' : R} (h : IsOcneanuTrace a b z tr) (h' : IsOcneanuTrace a b z' tr) :
    z = z' :=
  (apply_T h 0).symm.trans (apply_T h' 0)

/-- The zero family is not an Ocneanu trace. -/
theorem not_zero [Nontrivial R] (a b z : R) :
    ¬ IsOcneanuTrace a b z (fun n => (0 : HeckeAlgebraB R a b n →ₗ[R] R)) := fun h =>
  zero_ne_one (h.map_one 0)

/-- A root `r` of `r * r = a * r + b` gives an example: the one-dimensional representations
that send every generator to `r` form the Ocneanu trace with parameter `r`. -/
theorem character_isOcneanuTrace (r : R) (hr : r * r = a * r + b) :
    IsOcneanuTrace a b r (fun n => (character a b r hr n).toLinearMap) := by
  refine ⟨fun n => map_one (character a b r hr n), fun n x => familyLift_incl a b _ _ _ _ _ x,
    fun n x y => ?_, fun n u v => ?_⟩
  · simp only [AlgHom.toLinearMap_apply, map_mul, mul_comm]
  · simp only [AlgHom.toLinearMap_apply, map_mul, character_T]
    rw [show character a b r hr (n + 2) (incl a b (Nat.le_succ (n + 1)) u) =
        character a b r hr (n + 1) u from familyLift_incl a b _ _ _ _ _ u,
      show character a b r hr (n + 2) (incl a b (Nat.le_succ (n + 1)) v) =
        character a b r hr (n + 1) v from familyLift_incl a b _ _ _ _ _ v]
    ring

/-- The characters of a root `r` are not an Ocneanu trace for another parameter. -/
theorem character_not_isOcneanuTrace (r z : R) (hr : r * r = a * r + b) (hz : z ≠ r) :
    ¬ IsOcneanuTrace a b z (fun n => (character a b r hr n).toLinearMap) := fun h =>
  hz (parameter_unique h (character_isOcneanuTrace r hr))

/-- The trace property is a consequence of the other three properties of an Ocneanu trace,
since these already determine the family: a normalised, compatible family with the Markov
property is an Ocneanu trace. -/
theorem of_markov (h1 : ∀ n, tr n 1 = 1)
    (hi : ∀ n (x : HeckeAlgebraB R a b n), tr (n + 1) (incl a b (Nat.le_succ n) x) = tr n x)
    (hm : ∀ n (u v : HeckeAlgebraB R a b (n + 1)),
      tr (n + 2) (incl a b (Nat.le_succ (n + 1)) u * T a b (n := n + 2) (Fin.last n) *
        incl a b (Nat.le_succ (n + 1)) v) = z * tr (n + 1) (u * v)) :
    IsOcneanuTrace a b z tr := by
  have e : tr = Induced.family z :=
    ocneanu_family_unique a b z tr (Induced.family z) h1 (Induced.family_one z) hi
      (Induced.family_incl z) hm (Induced.family_mid z)
  refine ⟨h1, hi, fun n x y => ?_, hm⟩
  rw [e]
  exact Induced.family_comm z n x y

/-- An Ocneanu trace is one linear functional on the inductive limit of the tower: exactly one
functional on the limit restricts to the given family. -/
theorem existsUnique_limit (h : IsOcneanuTrace a b z tr) :
    ∃! Tr : Limit R a b →ₗ[R] R, ∀ n x, Tr (toLimit a b n x) = tr n x := by
  refine ⟨Limit.liftLinear a b tr h.map_incl, fun n x => rfl,
    fun Tr' hTr' => LinearMap.ext fun y => ?_⟩
  obtain ⟨n, x, rfl⟩ := exists_toLimit_eq a b y
  rw [hTr']
  rfl

/-- The form of the source, a trace function on the union of the tower: a linear functional
`Tr` on the inductive limit restricts to an Ocneanu trace with parameter `z` exactly when
`Tr 1 = 1`, `Tr (x * y) = Tr (y * x)`, and `Tr (u * g * v) = z * Tr (u * v)` for `u`, `v` from the
algebra on `n + 1` strands and `g` the last generator of the algebra on `n + 2` strands. -/
theorem iff_limit (Tr : Limit R a b →ₗ[R] R) :
    IsOcneanuTrace a b z (fun n => Tr ∘ₗ (toLimit a b n).toLinearMap) ↔
      Tr 1 = 1 ∧ (∀ x y, Tr (x * y) = Tr (y * x)) ∧
        ∀ n (u v : HeckeAlgebraB R a b (n + 1)),
          Tr (toLimit a b (n + 1) u * toLimit a b (n + 2) (T a b (n := n + 2) (Fin.last n)) *
            toLimit a b (n + 1) v) = z * Tr (toLimit a b (n + 1) (u * v)) := by
  constructor
  · intro h
    refine ⟨?_, fun x y => ?_, fun n u v => ?_⟩
    · have := h.map_one 0
      simpa using this
    · obtain ⟨n, x', y', rfl, rfl⟩ := exists_toLimit_eq₂ a b x y
      have := h.map_mul_comm n x' y'
      simpa using this
    · have := h.markov n u v
      simpa [toLimit_incl] using this
  · rintro ⟨h1, ht, hm⟩
    refine ⟨fun n => ?_, fun n x => ?_, fun n x y => ?_, fun n u v => ?_⟩
    · simpa using h1
    · simp [toLimit_incl]
    · simpa using ht _ _
    · simpa [toLimit_incl] using hm n u v

end General

section Values

variable {R : Type*} [CommRing R]

/-- The value that the source computes for the right-handed trefoil, the closure of the cube of
the generator on two strands: in the normalisation `x ^ 2 = (t - 1) x + t`, the value at `x ^ 3`
is `(t ^ 2 - t + 1) z + t (t - 1)`. -/
theorem apply_T_pow_three (t z : R) {tr : ∀ n : ℕ, HeckeAlgebraB R (t - 1) t n →ₗ[R] R}
    (h : IsOcneanuTrace (t - 1) t z tr) :
    tr 2 (T (t - 1) t (n := 2) 0 ^ 3) = (t ^ 2 - t + 1) * z + t * (t - 1) := by
  have hT : tr 2 (T (t - 1) t (n := 2) 0) = z := apply_T h 0
  have hsq := T_mul_self (t - 1) t (n := 2) 0
  rw [pow_succ, pow_two, hsq, Algebra.algebraMap_eq_smul_one, add_mul, smul_mul_assoc,
    smul_mul_assoc, one_mul, hsq, Algebra.algebraMap_eq_smul_one]
  simp only [map_add, map_smul, hT, h.map_one, smul_eq_mul]
  ring

/-- In the normalisation `x ^ 2 = (t - 1) x + t` over a field, with `t ≠ 0`, the element
`t⁻¹ x + (t⁻¹ - 1)` is the inverse of the generator `x`, as the source notes. -/
theorem T_mul_inverse {k : Type*} [Field k] (t : k) (ht : t ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    T (t - 1) t i * (t⁻¹ • T (t - 1) t i + (t⁻¹ - 1) • (1 : HeckeAlgebraB k (t - 1) t n)) = 1 := by
  rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, T_mul_self, Algebra.algebraMap_eq_smul_one,
    smul_add, smul_smul, smul_smul, add_assoc, add_comm _ ((t⁻¹ - 1) • _), ← add_assoc, ← add_smul,
    inv_mul_cancel₀ ht, one_smul]
  have : t⁻¹ * (t - 1) + (t⁻¹ - 1) = 0 := by field_simp; ring
  rw [this, zero_smul, zero_add]

/-- The value on the inverse of a generator, which the source uses to rescale the generators: in
the normalisation `x ^ 2 = (t - 1) x + t` the value at `t⁻¹ x + (t⁻¹ - 1)` is
`t⁻¹ z + t⁻¹ - 1`. -/
theorem apply_T_inverse {k : Type*} [Field k] (t z : k)
    {tr : ∀ n : ℕ, HeckeAlgebraB k (t - 1) t n →ₗ[k] k} (h : IsOcneanuTrace (t - 1) t z tr) (n : ℕ) :
    tr (n + 2) (t⁻¹ • T (t - 1) t (n := n + 2) (Fin.last n) + (t⁻¹ - 1) • 1) =
      t⁻¹ * z + t⁻¹ - 1 := by
  rw [map_add, map_smul, map_smul, apply_T h, h.map_one, smul_eq_mul, smul_eq_mul]
  ring

/-- Adding a strand with a negative crossing, as the source computes it: in the normalisation
`x ^ 2 = (t - 1) x + t`, for `w` from the algebra on `n + 1` strands and
`y = t⁻¹ x + (t⁻¹ - 1)` the inverse of the last generator `x` on `n + 2` strands, the value at
`w * y` is `t⁻¹ z + t⁻¹ - 1` times the value at `w`. -/
theorem markov_right_inverse {k : Type*} [Field k] (t z : k)
    {tr : ∀ n : ℕ, HeckeAlgebraB k (t - 1) t n →ₗ[k] k} (h : IsOcneanuTrace (t - 1) t z tr) (n : ℕ)
    (w : HeckeAlgebraB k (t - 1) t (n + 1)) :
    tr (n + 2) (incl (t - 1) t (Nat.le_succ (n + 1)) w *
        (t⁻¹ • T (t - 1) t (n := n + 2) (Fin.last n) + (t⁻¹ - 1) • 1)) =
      (t⁻¹ * z + t⁻¹ - 1) * tr (n + 1) w := by
  rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, map_add, map_smul, map_smul,
    markov_right h, h.map_incl, smul_eq_mul, smul_eq_mul]
  ring

/-- The rescaling of the source: let `κ` be such that `z = -(1 - t) / (1 - κ t)`, and let `s` be
a square root of `κ`.  For `w` from the algebra on `n + 1` strands, `x` the last generator on
`n + 2` strands and `y = t⁻¹ x + (t⁻¹ - 1)` its inverse, the values at `w * (s x)` and at
`w * (s⁻¹ y)` are both `-s (1 - t) / (1 - κ t)` times the value at `w`: after the rescaling, the
two ways of adding a strand change the value by the same factor. -/
theorem markov_right_rescaled {k : Type*} [Field k] (t κ s : k) (ht : t ≠ 0)
    (hκ : 1 - κ * t ≠ 0) (hs : s * s = κ) (hs0 : s ≠ 0)
    {tr : ∀ n : ℕ, HeckeAlgebraB k (t - 1) t n →ₗ[k] k}
    (h : IsOcneanuTrace (t - 1) t (-(1 - t) / (1 - κ * t)) tr) (n : ℕ)
    (w : HeckeAlgebraB k (t - 1) t (n + 1)) :
    tr (n + 2) (incl (t - 1) t (Nat.le_succ (n + 1)) w *
          s • T (t - 1) t (n := n + 2) (Fin.last n)) =
        -s * (1 - t) / (1 - κ * t) * tr (n + 1) w ∧
      tr (n + 2) (incl (t - 1) t (Nat.le_succ (n + 1)) w *
          s⁻¹ • (t⁻¹ • T (t - 1) t (n := n + 2) (Fin.last n) + (t⁻¹ - 1) • 1)) =
        -s * (1 - t) / (1 - κ * t) * tr (n + 1) w := by
  constructor
  · rw [mul_smul_comm, map_smul, markov_right h, smul_eq_mul]
    ring
  · have key : s⁻¹ * (t⁻¹ * (-(1 - t) / (1 - κ * t)) + t⁻¹ - 1) = -s * (1 - t) / (1 - κ * t) := by
      have hκ' : 1 - t * κ ≠ 0 := by rwa [mul_comm]
      rw [mul_comm κ t]
      field_simp
      linear_combination (1 - t) * t * hs
    rw [mul_smul_comm, map_smul, markov_right_inverse t _ h, smul_eq_mul, ← mul_assoc, key]

/-- The value that the source computes for the figure-eight knot, the closure of the braid
`σ₁ σ₂⁻¹ σ₁ σ₂⁻¹` on three strands: in the normalisation `x ^ 2 = (t - 1) x + t`, with
`y = t⁻¹ x₂ + (t⁻¹ - 1)` the inverse of the second generator, the value at `x₁ y x₁ y` is
`(3 - t⁻¹ - t) t⁻¹ z ^ 2 + (3 - t⁻¹ - t) (t⁻¹ - 1) z - (2 - t⁻¹ - t)`. -/
theorem apply_figure_eight {k : Type*} [Field k] (t z : k) (ht : t ≠ 0)
    {tr : ∀ n : ℕ, HeckeAlgebraB k (t - 1) t n →ₗ[k] k} (h : IsOcneanuTrace (t - 1) t z tr) :
    tr 3 (T (t - 1) t (n := 3) 0 * (t⁻¹ • T (t - 1) t (n := 3) 1 + (t⁻¹ - 1) • 1) *
        T (t - 1) t (n := 3) 0 * (t⁻¹ • T (t - 1) t (n := 3) 1 + (t⁻¹ - 1) • 1)) =
      (3 - t⁻¹ - t) * t⁻¹ * z ^ 2 + (3 - t⁻¹ - t) * (t⁻¹ - 1) * z - (2 - t⁻¹ - t) := by
  have hx : incl (t - 1) t (Nat.le_succ 2) (T (t - 1) t (n := 2) 0) = T (t - 1) t (n := 3) 0 :=
    incl_T (t - 1) t (Nat.le_succ 2) 0
  have h2 : tr 2 (T (t - 1) t (n := 2) 0 * T (t - 1) t (n := 2) 0) = (t - 1) * z + t :=
    apply_T_mul_self h 0
  have h3 : tr 2 (T (t - 1) t (n := 2) 0 * T (t - 1) t (n := 2) 0 * T (t - 1) t (n := 2) 0) =
      (t ^ 2 - t + 1) * z + t * (t - 1) := by
    rw [← apply_T_pow_three t z h, pow_succ, pow_two]
  have m4 : tr 3 (T (t - 1) t (n := 3) 0 * T (t - 1) t (n := 3) 0) = (t - 1) * z + t := by
    rw [← hx, ← map_mul, h.map_incl, h2]
  have m3 : tr 3 (T (t - 1) t (n := 3) 0 * T (t - 1) t (n := 3) 0 * T (t - 1) t (n := 3) 1) =
      z * ((t - 1) * z + t) := by
    rw [← hx, ← map_mul, ← h2]
    exact markov_right h 1 _
  have m2 : tr 3 (T (t - 1) t (n := 3) 0 * T (t - 1) t (n := 3) 1 * T (t - 1) t (n := 3) 0) =
      z * ((t - 1) * z + t) := by
    rw [← hx, ← h2]
    exact h.markov 1 _ _
  have m1 : tr 3 (T (t - 1) t (n := 3) 0 * T (t - 1) t (n := 3) 1 * T (t - 1) t (n := 3) 0 *
      T (t - 1) t (n := 3) 1) = z * ((t ^ 2 - t + 1) * z + t * (t - 1)) := by
    have hb : T (t - 1) t (n := 3) 0 * T (t - 1) t (n := 3) 1 * T (t - 1) t (n := 3) 0 =
        T (t - 1) t (n := 3) 1 * T (t - 1) t (n := 3) 0 * T (t - 1) t (n := 3) 1 :=
      T_braid (t - 1) t 0 1 rfl
    rw [mul_assoc (T (t - 1) t (n := 3) 0 * T (t - 1) t (n := 3) 1), mul_assoc, ← mul_assoc
      (T (t - 1) t (n := 3) 1), ← hb, ← mul_assoc, ← mul_assoc, ← hx, ← map_mul, ← h3]
    exact h.markov 1 _ _
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, map_add, map_smul,
    smul_eq_mul, m1, m2, m3, m4]
  field_simp
  ring

/-- Over the complex numbers and in the normalisation `x ^ 2 = (t - 1) x + t` of the source,
there is an Ocneanu trace for every `t` and every parameter `z`. -/
theorem exists_trace_complex (t z : ℂ) :
    ∃ tr : ∀ n : ℕ, HeckeAlgebraB ℂ (t - 1) t n →ₗ[ℂ] ℂ, IsOcneanuTrace (t - 1) t z tr :=
  exists_trace (t - 1) t z

end Values

section Markov

variable {k : Type*} [Field k]

/-- Ocneanu traces and Markov traces on the inductive limit are the same thing in two
normalisations: for the algebras with `g ^ 2 = (q - 1) g + q` and `1 + q ≠ 0`, a linear
functional on the limit is a Markov trace with the value `η` on the first idempotent generator,
the Markov property being stated with the idempotents `(q - g) / (1 + q)`, exactly when it
restricts to an Ocneanu trace with parameter `z = q - η (1 + q)`. -/
theorem isMarkovTrace_iff (q η : k) (hq : 1 + q ≠ 0) (Tr : Limit k (q - 1) q →ₗ[k] k) :
    IsMarkovTrace q Tr ∧ Tr (toLimit (q - 1) q 2 (idem q 0)) = η ↔
      IsOcneanuTrace (q - 1) q (q - η * (1 + q))
        (fun n => Tr ∘ₗ (toLimit (q - 1) q n).toLinearMap) := by
  have key : ∀ (n : ℕ) (X : Limit k (q - 1) q),
      Tr (X * toLimit (q - 1) q (n + 2) (idem q (Fin.last n))) =
        (1 + q)⁻¹ * (q * Tr X -
          Tr (X * toLimit (q - 1) q (n + 2) (T (q - 1) q (n := n + 2) (Fin.last n)))) := by
    intro n X
    rw [idem, map_smul, map_sub, map_smul, map_one, mul_smul_comm, mul_sub, mul_smul_comm,
      mul_one, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul]
  rw [isMarkovTrace_and_apply_idem_iff, iff_limit]
  constructor
  · rintro ⟨h1, ht, hm⟩
    refine ⟨h1, ht, fun n u v => ?_⟩
    have e := hm n (v * u)
    rw [key] at e
    have e' := (inv_mul_eq_iff_eq_mul₀ hq).mp e
    have e1 : Tr (toLimit (q - 1) q (n + 1) u *
        toLimit (q - 1) q (n + 2) (T (q - 1) q (n := n + 2) (Fin.last n)) *
          toLimit (q - 1) q (n + 1) v) = Tr (toLimit (q - 1) q (n + 1) (v * u) *
            toLimit (q - 1) q (n + 2) (T (q - 1) q (n := n + 2) (Fin.last n))) := by
      rw [ht, ← mul_assoc, ← map_mul]
    have e2 : Tr (toLimit (q - 1) q (n + 1) (u * v)) = Tr (toLimit (q - 1) q (n + 1) (v * u)) := by
      rw [map_mul, ht, ← map_mul]
    rw [e1, e2]
    linear_combination -e'
  · rintro ⟨h1, ht, hm⟩
    refine ⟨h1, ht, fun n x => ?_⟩
    have e := hm n x 1
    rw [map_one, mul_one, mul_one] at e
    rw [key, e]
    field_simp
    ring

end Markov

end HeckeAlgebraB.IsOcneanuTraceSanity

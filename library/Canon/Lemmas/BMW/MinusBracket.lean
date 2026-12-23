import Canon.Lemmas.BMW.MinusTower
import Canon.Lemmas.TemperleyLieb.MarkovProperty
import Mathlib.Tactic.Ring

/-!
# The Markov trace of the Kauffman bracket on the Birman–Wenzl–Murakami algebras

For `λ = -q³`, `z = q⁻¹ - q` and a loop value `d` with `q² + q⁻² + d = 0`, the
Birman–Wenzl–Murakami algebra maps to the Temperley–Lieb algebra with loop value `d`: the
crossing `g i` goes to `q + q⁻¹ e_i` and `e i` to `e_i`.  The Markov trace of the Temperley–Lieb
algebras, divided by `d ^ n`, then gives a family of traces on the Birman–Wenzl–Murakami
algebras with the values `-q³ / d` and `1 / d` on the generators and a product rule along the
tower: the trace which computes the Kauffman bracket.

## Main results

* `BWMAlgebra.Relations.of_temperleyLieb`: elements `E i` with the Temperley–Lieb relations for
  the loop value `d = -a² - b²`, where `a b = 1`, and the units `a + b E i`, satisfy the
  relations of the Birman–Wenzl–Murakami algebra for `λ = -a³`, `δ = d` and `z = b - a`.
* `BWMAlgebra.bracketTrace`: the family of traces, with its values `bracketTrace_one`,
  `bracketTrace_g`, `bracketTrace_e` and its rules `bracketTrace_mul_comm`,
  `bracketTrace_mul_mul`.
-/

namespace BWMAlgebra

section abstract

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {n : ℕ}

/-- Elements `E i` of an algebra with the Temperley–Lieb relations for the loop value `d`, and
units `G i = a + b E i` with inverses `b + a E i`, where `a b = 1` and `a² + b² + d = 0`, satisfy
the relations of the Birman–Wenzl–Murakami algebra for `λ = -a³`, `δ = d` and `z = b - a`. -/
theorem Relations.of_temperleyLieb (lam : Rˣ) (d a b : R) (hab : a * b = 1)
    (hS : a ^ 2 + b ^ 2 + d = 0) (hlam : (lam : R) = -a ^ 3)
    (hlam' : ((lam⁻¹ : Rˣ) : R) = -b ^ 3) (E : Fin (n - 1) → A)
    (hEE : ∀ i, E i * E i = d • E i)
    (hEEE : ∀ i j : Fin (n - 1), Nat.dist i.val j.val = 1 → E i * E j * E i = E i)
    (hcomm : ∀ i j : Fin (n - 1), 2 ≤ Nat.dist i.val j.val → E i * E j = E j * E i)
    (G : Fin (n - 1) → Aˣ) (hG : ∀ i, (G i : A) = a • (1 : A) + b • E i)
    (hGinv : ∀ i, (((G i)⁻¹ : Aˣ) : A) = b • (1 : A) + a • E i) :
    Relations lam d (b - a) G E where
  e_mul_e := hEE
  braid i j h := by
    have hd : Nat.dist i.val j.val = 1 := by unfold Nat.dist; omega
    have hd' : Nat.dist j.val i.val = 1 := by unfold Nat.dist; omega
    simp only [hG, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_smul, hEEE i j hd, hEEE j i hd', hEE i, hEE j]
    linear_combination (norm := module) (b * hS) • (E i - E j) + (b * d * hab) • (E i - E j)
  g_comm i j h := by
    have hd : 2 ≤ Nat.dist i.val j.val := by unfold Nat.dist; omega
    simp only [hG, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_smul, hcomm i j hd]
    module
  g_e_comm i j h := by
    simp only [hG, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      hcomm i j h]
  e_comm i j h := hcomm i j (by unfold Nat.dist; omega)
  e_e_e := hEEE
  g_g_e i j h := by
    simp only [hG, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_smul, hEEE i j h, hEE i]
    linear_combination (norm := module) hab • (E j * E i) + hS • E i + (d * hab) • E i
  e_g_g i j h := by
    simp only [hG, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, smul_add,
      smul_smul, hEEE i j h, hEE i]
    linear_combination (norm := module) hab • (E i * E j) + hS • E i + (d * hab) • E i
  skein i := by
    rw [hG, hGinv]
    module
  g_mul_e i := by
    simp only [hG, hlam', add_mul, smul_mul_assoc, one_mul, hEE i, smul_smul]
    linear_combination (norm := module) (b * hS) • E i - (a * hab) • E i
  e_mul_g i := by
    simp only [hG, hlam', mul_add, mul_smul_comm, mul_one, hEE i, smul_smul]
    linear_combination (norm := module) (b * hS) • E i - (a * hab) • E i
  e_g_e i j h := by
    simp only [hG, hlam, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul,
      hEEE i j h, hEE i]
    linear_combination (norm := module) (a * hS) • E i - (b * hab) • E i

end abstract

end BWMAlgebra

namespace TemperleyLiebB

universe u

variable {k : Type u} [CommRing k] {δ : k}

/-- The closure of a generator of the Temperley–Lieb algebra on `n` strands has `n - 1` loops:
its Markov trace is `δ ^ (n - 1)`. -/
theorem markovTrace_gen (i : ℕ) {n : ℕ} (h : i + 1 < n) :
    markovTrace k δ n (TL.gen k δ i h) = δ ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases h' : i + 1 < m
    · rw [← TL.addStrand_gen i h', markovTrace_addStrand, ih h', ← pow_succ']
      congr 1
      omega
    · obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
      obtain rfl : i = p := by omega
      have h1 := markovTrace_addStrand_mul_gen (k := k) (δ := δ) i 1
      rw [TL.addStrand_one, one_mul, markovTrace_one] at h1
      exact h1

end TemperleyLiebB

namespace BWMAlgebra

section bracket

open TemperleyLiebB

universe u

variable {K : Type u} [Field K] (q : Kˣ)

/-- For `r = -q³` the number `(r - r⁻¹) / (q - q⁻¹) + 1` is `-q² - q⁻²`, when `q - q⁻¹` is not
zero. -/
theorem sq_add_inv_sq_add_loop (hq : (q : K) - (q : K)⁻¹ ≠ 0) :
    (q : K) ^ 2 + (q : K)⁻¹ ^ 2 +
      ((((-q ^ 3 : Kˣ) : K) - ((-q ^ 3 : Kˣ) : K)⁻¹) / ((q : K) - (q : K)⁻¹) + 1) = 0 := by
  have hqp : (q : K) * (q : K)⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero q)
  have hnum : -(q : K) ^ 3 - (-(q : K) ^ 3)⁻¹ =
      (-(q : K) ^ 2 - 1 - (q : K)⁻¹ ^ 2) * ((q : K) - (q : K)⁻¹) := by
    rw [inv_neg, inv_pow]
    linear_combination ((q : K)⁻¹ - (q : K)) * hqp
  rw [Units.val_neg, Units.val_pow_eq_pow_val, hnum, mul_div_cancel_right₀ _ hq]
  ring

/-- The unit `-q³`, as an element of the field. -/
theorem val_neg_cube : ((-q ^ 3 : Kˣ) : K) = -(q : K) ^ 3 := by
  rw [Units.val_neg, Units.val_pow_eq_pow_val]

/-- The inverse of the unit `-q³`, as an element of the field. -/
theorem val_inv_neg_cube : (((-q ^ 3 : Kˣ)⁻¹ : Kˣ) : K) = -(q : K)⁻¹ ^ 3 := by
  rw [Units.val_inv_eq_inv_val, val_neg_cube, inv_neg, inv_pow]

variable (d : K) (hS : (q : K) ^ 2 + (q : K)⁻¹ ^ 2 + d = 0)

include hS in
/-- If `q² + q⁻² + d = 0` then `q d + q⁻¹ = -q³`. -/
theorem mul_loop_add_inv : (q : K) * d + (q : K)⁻¹ = ((-q ^ 3 : Kˣ) : K) := by
  have hqp : (q : K) * (q : K)⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero q)
  rw [val_neg_cube]
  linear_combination (q : K) * hS - (q : K)⁻¹ * hqp

/-- The unit `q + q⁻¹ e_i` of the Temperley–Lieb algebra with loop value `d = -q² - q⁻²`; its
inverse is `q⁻¹ + q e_i`. -/
noncomputable def bracketG (n : ℕ) (i : Fin (n - 1)) : (TL K d n)ˣ where
  val := (q : K) • (1 : TL K d n) + (q : K)⁻¹ • TL.gen K d i.val (by have := i.isLt; omega)
  inv := (q : K)⁻¹ • (1 : TL K d n) + (q : K) • TL.gen K d i.val (by have := i.isLt; omega)
  val_inv := by
    have hqp : (q : K) * (q : K)⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero q)
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_smul, TL.gen_mul_self]
    linear_combination (norm := module)
      hqp • ((1 : TL K d n) + d • TL.gen K d i.val (by have := i.isLt; omega)) +
      hS • TL.gen K d i.val (by have := i.isLt; omega)
  inv_val := by
    have hpq : (q : K)⁻¹ * (q : K) = 1 := inv_mul_cancel₀ (Units.ne_zero q)
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_smul, TL.gen_mul_self]
    linear_combination (norm := module)
      hpq • ((1 : TL K d n) + d • TL.gen K d i.val (by have := i.isLt; omega)) +
      hS • TL.gen K d i.val (by have := i.isLt; omega)

/-- The units `q + q⁻¹ e_i` and the generators `e_i` of the Temperley–Lieb algebra with loop
value `d = -q² - q⁻²` satisfy the relations of the Birman–Wenzl–Murakami algebra for `λ = -q³`,
`δ = d` and `z = q⁻¹ - q`. -/
theorem relations_bracket (n : ℕ) :
    Relations (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) (bracketG q d hS n)
      (fun i : Fin (n - 1) => TL.gen K d i.val (by have := i.isLt; omega)) := by
  refine Relations.of_temperleyLieb (-q ^ 3 : Kˣ) d (q : K) (q : K)⁻¹
    (mul_inv_cancel₀ (Units.ne_zero q)) hS (val_neg_cube q) (val_inv_neg_cube q) _
    (fun i => TL.gen_mul_self _ _) (fun i j h => ?_) (fun i j h => ?_)
    (bracketG q d hS n) (fun i => rfl) (fun i => rfl)
  · exact TL.gen_mul_gen_mul_gen _ _ _ _ (by unfold Nat.dist at h; omega)
  · rcases Nat.lt_or_ge i.val j.val with hij | hij
    · exact TL.gen_mul_gen_comm i.val j.val (by have := j.isLt; omega)
        (by unfold Nat.dist at h; omega)
    · exact (TL.gen_mul_gen_comm j.val i.val (by have := i.isLt; omega)
        (by unfold Nat.dist at h; omega)).symm

/-- The map from the Birman–Wenzl–Murakami algebra for `λ = -q³`, `δ = d`, `z = q⁻¹ - q` to the
Temperley–Lieb algebra with loop value `d = -q² - q⁻²` which sends the crossing `g i` to
`q + q⁻¹ e_i` and `e i` to `e_i`. -/
noncomputable def toTL (n : ℕ) :
    BWMAlgebra K (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) n →ₐ[K] TL K d n :=
  lift (relations_bracket q d hS n)

/-- The map to the Temperley–Lieb algebra sends `g i` to `q + q⁻¹ e_i`. -/
theorem toTL_g (n : ℕ) (i : Fin (n - 1)) :
    toTL q d hS n (g (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) i :
      BWMAlgebra K (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) n) =
      (q : K) • (1 : TL K d n) + (q : K)⁻¹ • TL.gen K d i.val (by have := i.isLt; omega) :=
  lift_g _ i

/-- The map to the Temperley–Lieb algebra sends `e i` to the generator `e_i`. -/
theorem toTL_e (n : ℕ) (i : Fin (n - 1)) :
    toTL q d hS n (e (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) i) =
      TL.gen K d i.val (by have := i.isLt; omega) :=
  lift_e _ i

/-- The map to the Temperley–Lieb algebra sends the last crossing to `q + q⁻¹ e_n`. -/
theorem toTL_g_last (n : ℕ) :
    toTL q d hS (n + 2) (g (n := n + 2) (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) (Fin.last n) :
      BWMAlgebra K (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) (n + 2)) =
      (q : K) • (1 : TL K d (n + 2)) + (q : K)⁻¹ • TL.gen K d n (Nat.lt_succ_self (n + 1)) :=
  toTL_g q d hS (n + 2) (Fin.last n)

/-- The map to the Temperley–Lieb algebra sends the last cup over a cap to the last
generator. -/
theorem toTL_e_last (n : ℕ) :
    toTL q d hS (n + 2) (e (n := n + 2) (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) (Fin.last n)) =
      TL.gen K d n (Nat.lt_succ_self (n + 1)) :=
  toTL_e q d hS (n + 2) (Fin.last n)

/-- The maps to the Temperley–Lieb algebras are compatible with the towers: the standard map
of the Birman–Wenzl–Murakami algebras corresponds to adding a strand. -/
theorem toTL_incl (n : ℕ) (x : BWMAlgebra K (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) n) :
    toTL q d hS (n + 1) (incl (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) (Nat.le_succ n) x) =
      TL.addStrand K d n (toTL q d hS n x) := by
  have h : (toTL q d hS (n + 1)).comp (incl (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) (Nat.le_succ n)) =
      (TL.addStrandHom K d n).comp (toTL q d hS n) := by
    refine algHom_ext (fun i => ?_) fun i => ?_
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, incl_g, toTL_g, toTL_g, TL.addStrandHom_apply,
        map_add, map_smul, map_smul, TL.addStrand_one, TL.addStrand_gen]
      rfl
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, incl_e, toTL_e, toTL_e, TL.addStrandHom_apply,
        TL.addStrand_gen]
      rfl
  exact DFunLike.congr_fun h x

/-- The trace of the Kauffman bracket on the Birman–Wenzl–Murakami algebra on `n` strands, for
`λ = -q³`, `δ = d`, `z = q⁻¹ - q` with `q² + q⁻² + d = 0`: the Markov trace of the
Temperley–Lieb algebra with loop value `d`, divided by `d ^ n`, after the map which sends `g i`
to `q + q⁻¹ e_i`. -/
noncomputable def bracketTrace (n : ℕ) :
    BWMAlgebra K (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) n →ₗ[K] K :=
  (d⁻¹ ^ n) • (markovTrace K d n ∘ₗ (toTL q d hS n).toLinearMap)

/-- The value of the trace of the Kauffman bracket. -/
theorem bracketTrace_apply (n : ℕ) (x : BWMAlgebra K (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) n) :
    bracketTrace q d hS n x = d⁻¹ ^ n * markovTrace K d n (toTL q d hS n x) :=
  rfl

/-- The Temperley–Lieb trace of a product of two elements with one more strand. -/
theorem markovTrace_addStrand_mul_addStrand (n : ℕ) (a b : TL K d (n + 1)) :
    markovTrace K d (n + 2) (TL.addStrand K d (n + 1) a * TL.addStrand K d (n + 1) b) =
      d * markovTrace K d (n + 1) (a * b) := by
  rw [← TL.addStrand_mul, markovTrace_addStrand]

/-- The Markov property of the Temperley–Lieb trace with elements on both sides of the last
generator. -/
theorem markovTrace_addStrand_mul_gen_mul_addStrand (n : ℕ) (a b : TL K d (n + 1)) :
    markovTrace K d (n + 2) (TL.addStrand K d (n + 1) a *
        TL.gen K d n (Nat.lt_succ_self (n + 1)) * TL.addStrand K d (n + 1) b) =
      markovTrace K d (n + 1) (a * b) := by
  rw [markovTrace_mul_comm, ← mul_assoc, ← TL.addStrand_mul, markovTrace_addStrand_mul_gen,
    markovTrace_mul_comm]

/-- The normalised trace of `q + q⁻¹ e` on `m + 2` strands. -/
theorem inv_pow_mul_add (c r : K) (hd : d ≠ 0) (hr : c * d + c⁻¹ = r) (m : ℕ) :
    d⁻¹ ^ (m + 2) * (c * d ^ (m + 2) + c⁻¹ * d ^ (m + 1)) = r / d := by
  have h1 : d⁻¹ ^ (m + 2) * d ^ (m + 2) = 1 := by rw [← mul_pow, inv_mul_cancel₀ hd, one_pow]
  have h2 : d⁻¹ ^ (m + 2) * d ^ (m + 1) = d⁻¹ := by
    rw [pow_succ' d⁻¹ (m + 1), mul_assoc, ← mul_pow, inv_mul_cancel₀ hd, one_pow, mul_one]
  rw [← hr, eq_div_iff hd]
  linear_combination (c * d) * h1 + (c⁻¹ * d) * h2 + c⁻¹ * inv_mul_cancel₀ hd

/-- The normalised trace of `A (q + q⁻¹ e) B` on `n + 2` strands, in terms of the trace `X` of
`A B` on `n + 1` strands. -/
theorem inv_pow_mul_add_mul (c r X : K) (hr : c * d + c⁻¹ = r) (n : ℕ) :
    d⁻¹ ^ (n + 2) * (c * (d * X) + c⁻¹ * X) = d⁻¹ ^ (n + 1) * X * (r / d) := by
  rw [← hr, pow_succ, div_eq_mul_inv]
  ring

/-- The trace of the Kauffman bracket is a trace. -/
theorem bracketTrace_mul_comm (n : ℕ) (a b : BWMAlgebra K (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) n) :
    bracketTrace q d hS n (a * b) = bracketTrace q d hS n (b * a) := by
  rw [bracketTrace_apply, bracketTrace_apply, map_mul (toTL q d hS n),
    map_mul (toTL q d hS n), markovTrace_mul_comm]

/-- The trace of the Kauffman bracket has the value `1` at `1`, when `d` is not zero. -/
theorem bracketTrace_one (hd : d ≠ 0) (n : ℕ) : bracketTrace q d hS n 1 = 1 := by
  rw [bracketTrace_apply, map_one (toTL q d hS n), markovTrace_one, ← mul_pow,
    inv_mul_cancel₀ hd, one_pow]

/-- The trace of the Kauffman bracket has the value `-q³ / d` at every crossing. -/
theorem bracketTrace_g (hd : d ≠ 0) (n : ℕ) (i : Fin (n - 1)) :
    bracketTrace q d hS n (g (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) i :
      BWMAlgebra K (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) n) = ((-q ^ 3 : Kˣ) : K) / d := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by have := i.isLt; omega⟩
  rw [bracketTrace_apply, toTL_g, map_add, map_smul, map_smul, markovTrace_one,
    markovTrace_gen, smul_eq_mul, smul_eq_mul]
  exact inv_pow_mul_add d _ _ hd (mul_loop_add_inv q d hS) m

/-- The trace of the Kauffman bracket has the value `1 / d` at every cup over a cap. -/
theorem bracketTrace_e (hd : d ≠ 0) (n : ℕ) (i : Fin (n - 1)) :
    bracketTrace q d hS n (e (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) i) = 1 / d := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by have := i.isLt; omega⟩
  rw [bracketTrace_apply, toTL_e, markovTrace_gen, one_div]
  show d⁻¹ ^ (m + 1 + 1) * d ^ (m + 1) = d⁻¹
  rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ hd, one_pow, mul_one]

/-- The product rule of the trace of the Kauffman bracket along the tower:
`tr (A χ B) = tr (A B) * tr χ` for `A`, `B` on `n + 1` strands and `χ` the last crossing, the
last cup over a cap, or `1`, on `n + 2` strands. -/
theorem bracketTrace_mul_mul (hd : d ≠ 0) (n : ℕ)
    (A B : BWMAlgebra K (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) (n + 1))
    (χ : BWMAlgebra K (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) (n + 2))
    (hχ : χ = (g (n := n + 2) (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) (Fin.last n) :
        BWMAlgebra K (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) (n + 2)) ∨
      χ = e (n := n + 2) (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) (Fin.last n) ∨ χ = 1) :
    bracketTrace q d hS (n + 2) (incl (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) (Nat.le_succ (n + 1)) A *
        χ * incl (-q ^ 3 : Kˣ) d ((q : K)⁻¹ - q) (Nat.le_succ (n + 1)) B) =
      bracketTrace q d hS (n + 1) (A * B) * bracketTrace q d hS (n + 2) χ := by
  have hAB : bracketTrace q d hS (n + 1) (A * B) = d⁻¹ ^ (n + 1) *
      markovTrace K d (n + 1) (toTL q d hS (n + 1) A * toTL q d hS (n + 1) B) := by
    rw [bracketTrace_apply, map_mul (toTL q d hS (n + 1))]
  have h1 := markovTrace_addStrand_mul_addStrand d n (toTL q d hS (n + 1) A)
    (toTL q d hS (n + 1) B)
  have h2 := markovTrace_addStrand_mul_gen_mul_addStrand d n (toTL q d hS (n + 1) A)
    (toTL q d hS (n + 1) B)
  rcases hχ with rfl | rfl | rfl
  · rw [bracketTrace_g q d hS hd, hAB, bracketTrace_apply, map_mul (toTL q d hS (n + 2)),
      map_mul (toTL q d hS (n + 2)), toTL_incl, toTL_incl, toTL_g_last, mul_add, add_mul,
      mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_one, map_add,
      map_smul, map_smul, h1, h2, smul_eq_mul, smul_eq_mul]
    exact inv_pow_mul_add_mul d _ _ _ (mul_loop_add_inv q d hS) n
  · rw [bracketTrace_e q d hS hd, hAB, bracketTrace_apply, map_mul (toTL q d hS (n + 2)),
      map_mul (toTL q d hS (n + 2)), toTL_incl, toTL_incl, toTL_e_last, h2, pow_succ, one_div]
    ring
  · rw [bracketTrace_one q d hS hd, hAB, mul_one, bracketTrace_apply, mul_one,
      map_mul (toTL q d hS (n + 2)), toTL_incl, toTL_incl, h1, pow_succ]
    linear_combination (d⁻¹ ^ (n + 1) *
      markovTrace K d (n + 1) (toTL q d hS (n + 1) A * toTL q d hS (n + 1) B)) *
        inv_mul_cancel₀ hd

end bracket

end BWMAlgebra

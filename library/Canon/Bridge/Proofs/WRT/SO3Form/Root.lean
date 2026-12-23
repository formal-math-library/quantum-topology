/-
The root of unity at which the form of the theory is positive.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.IntegralPaths
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PathVectors
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The root of the positive theory

For `r = 2 m + 1` there is a primitive `2 r`-th root `A` with loop value
`δ = -A ^ 2 - A ^ (-2) = 2 cos (π / r)`.  At such a loop value the Chebyshev values below the order
are positive, the quantum integers are real, and the scalar of a path of forks followed by its
merges is positive.

## Main results

* `WRT.exists_root_cos`: the root;
* `WRT.eval_chebyshevS_two_cos_pos`: the positive values;
* `WRT.exists_mergePath_mul_forkPath_pos`: the positive scalar of a path.
-/

noncomputable section

open Finset Polynomial Canon

namespace WRT

variable {m : ℕ}

/-- A primitive `2 r`-th root with loop value `2 cos (π / r)`, `r = 2 m + 1`. -/
theorem exists_root_cos (hm : 1 ≤ m) : ∃ A : ℂˣ,
    IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)) ∧
      -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2) =
        ((2 * Real.cos (Real.pi / (2 * m + 1)) : ℝ) : ℂ) := by
  obtain ⟨k, hk, hodd⟩ : ∃ k, (k = m ∨ k = m + 1) ∧ Odd k := by
    rcases Nat.even_or_odd m with h | h
    exacts [⟨m + 1, .inr rfl, h.add_one⟩, ⟨m, .inl rfl, h⟩]
  have hco : Nat.Coprime k (2 * (2 * m + 1)) := by
    refine Nat.Coprime.mul_right (Nat.coprime_two_right.2 hodd) ?_
    rcases hk with rfl | rfl
    · exact Nat.coprime_mul_right_add_right k 1 2 |>.2 (Nat.coprime_one_right _)
    · rw [Nat.coprime_comm, show 2 * m + 1 = m + (m + 1) by ring, Nat.coprime_add_self_left]
      exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
  set θ : ℝ := 2 * Real.pi * k / (2 * (2 * m + 1)) with hθ
  have hr : (2 * (2 * m + 1) : ℝ) ≠ 0 := by positivity
  let A : ℂˣ := Units.mk0 (Complex.exp (θ * Complex.I)) (Complex.exp_ne_zero _)
  have hA : (A : ℂ) = Complex.exp (θ * Complex.I) := rfl
  refine ⟨A, ?_, ?_⟩
  · have h := Complex.isPrimitiveRoot_exp_of_coprime k (2 * (2 * m + 1)) (by omega) hco
    convert h using 1
    rw [hA, hθ]
    congr 1
    push_cast
    ring
  · rw [Units.val_inv_eq_inv_val, hA, inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    rw [show ((2 : ℕ) : ℂ) * (θ * Complex.I) = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos]
    have hc : Real.cos (2 * θ) = -Real.cos (Real.pi / (2 * m + 1)) := by
      rcases hk with rfl | rfl
      · rw [← Real.cos_pi_sub, hθ]
        congr 1
        field_simp
        ring
      · rw [← Real.cos_add_pi, hθ]
        congr 1
        push_cast
        field_simp
        ring
    rw [hc]
    push_cast
    ring

/-- The Chebyshev values at `2 cos (π / r)` below the order are positive. -/
theorem eval_chebyshevS_two_cos_pos {n : ℕ} (hn : n + 1 < 2 * m + 1) :
    0 < (Chebyshev.S ℝ (n : ℤ)).eval (2 * Real.cos (Real.pi / (2 * m + 1))) := by
  have hr : (0 : ℝ) < 2 * m + 1 := by positivity
  have hm : (1 : ℝ) < 2 * m + 1 := by exact_mod_cast (by omega : 1 < 2 * m + 1)
  have hs : ∀ x : ℝ, 0 < x → x < 2 * m + 1 →
      0 < Real.sin (x * (Real.pi / (2 * m + 1))) := fun x h1 h2 => by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [mul_div_assoc', div_lt_iff₀ hr]
    nlinarith [Real.pi_pos]
  have h := Polynomial.Chebyshev.S_two_mul_real_cos (θ := Real.pi / (2 * m + 1)) (n : ℤ)
  have h2 := hs ((n : ℤ) + 1) (by positivity) (by exact_mod_cast hn)
  rw [← h] at h2
  exact pos_of_mul_pos_left h2 (by simpa using (hs 1 one_pos hm).le)

section Path

variable {A : ℂˣ} {δ : ℂ}
  (hδA : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2))
  (hδc : δ = ((2 * Real.cos (Real.pi / (2 * m + 1)) : ℝ) : ℂ))
include hδA hδc

omit hδA in
/-- The Chebyshev values at the loop value are the real ones. -/
theorem eval_chebyshevS_eq_ofReal (n : ℤ) : (Chebyshev.S ℂ n).eval δ =
    (((Chebyshev.S ℝ n).eval (2 * Real.cos (Real.pi / (2 * m + 1))) : ℝ) : ℂ) := by
  rw [hδc, ← Polynomial.Chebyshev.map_S (algebraMap ℝ ℂ), eval_map_algebraMap, ← Complex.coe_algebraMap,
    aeval_algebraMap_apply_eq_algebraMap_eval]

/-- The quantum integers at the root are signed Chebyshev values. -/
theorem qInt_succ_eq (n : ℕ) : qInt (A ^ 2) ((n + 1 : ℕ) : ℤ) = (-1) ^ n *
    (((Chebyshev.S ℝ (n : ℤ)).eval (2 * Real.cos (Real.pi / (2 * m + 1))) : ℝ) : ℂ) := by
  have h := chebyshevS_eval_neg_eq_qInt (A ^ 2) n
  rw [show -(((A ^ 2 : ℂˣ) : ℂ) + (((A ^ 2)⁻¹ : ℂˣ) : ℂ)) = δ by rw [hδA]; simp [inv_pow],
    eval_chebyshevS_eq_ofReal hδc] at h
  rw [h, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨n, rfl⟩, one_mul]

/-- The quantum integers below the order do not vanish. -/
theorem qInt_ne_zero_of_lt {d : ℕ} (h0 : 0 < d) (hd : d < 2 * m + 1) :
    qInt (A ^ 2) (d : ℤ) ≠ 0 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_one.2 h0
  rw [qInt_succ_eq hδA hδc]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (Complex.ofReal_ne_zero.2 (eval_chebyshevS_two_cos_pos (by omega)).ne')

/-- The quantum integers below the order and their inverses are real. -/
theorem qInt_mem_real {d : ℕ} :
    qInt (A ^ 2) (d : ℤ) ∈ Complex.ofRealHom.range ∧
      (qInt (A ^ 2) (d : ℤ))⁻¹ ∈ Complex.ofRealHom.range := by
  rcases d with - | e
  · simp [qInt, qNat]
  · rw [qInt_succ_eq hδA hδc]
    constructor
    · exact ⟨(-1) ^ e * (Chebyshev.S ℝ (e : ℤ)).eval (2 * Real.cos (Real.pi / (2 * m + 1))),
        by simp⟩
    · exact ⟨((-1) ^ e * (Chebyshev.S ℝ (e : ℤ)).eval (2 * Real.cos (Real.pi / (2 * m + 1))))⁻¹,
        by simp⟩

omit hδA in
/-- The loop value is real. -/
theorem loop_mem_real : δ ∈ Complex.ofRealHom.range := ⟨_, hδc.symm⟩

omit hδA hδc in
/-- The values of loops round strands are real at a root of unity. -/
theorem loopEigen_mem_real {N : ℕ} (hN : N ≠ 0) (hord : IsPrimitiveRoot (A : ℂ) N) (c : ℕ) :
    Skein.Encircling.loopEigen A c ∈ Complex.ofRealHom.range := by
  refine Complex.conj_eq_iff_real.1 ?_ |>.imp fun _ h => h.symm
  rw [Skein.Encircling.loopEigen, map_sub, map_neg, map_pow, map_pow, Units.val_inv_eq_inv_val,
    map_inv₀, ← Complex.inv_eq_conj (hord.norm'_eq_one hN), inv_inv]
  ring

/-- The quantum factorials at the root alternate in sign like the triangular numbers. -/
theorem exists_qFactorial_eq {n : ℕ} (hn : n ≤ 2 * m) :
    ∃ P : ℝ, 0 < P ∧ qFactorial (A ^ 2) n = (-1) ^ (n.choose 2) * (P : ℂ) := by
  induction n with
  | zero => exact ⟨1, one_pos, by simp [qFactorial]⟩
  | succ n ih =>
    obtain ⟨P, hP, e⟩ := ih (by omega)
    refine ⟨P * (Chebyshev.S ℝ (n : ℤ)).eval (2 * Real.cos (Real.pi / (2 * m + 1))),
      mul_pos hP (eval_chebyshevS_two_cos_pos (by omega)), ?_⟩
    rw [qFactorial, Finset.prod_range_succ, ← qFactorial, e, qInt_succ_eq hδA hδc,
      Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast
    ring

/-- The scalar of one vertex is positive. -/
theorem exists_vertexScalar_pos {x y z : ℕ} (h : x + y + z + 1 ≤ 2 * m) :
    ∃ u : ℝ, 0 < u ∧ ((-1 : ℂ) ^ y * (qFactorial (A ^ 2) x * qFactorial (A ^ 2) y *
      qFactorial (A ^ 2) z * qFactorial (A ^ 2) (x + y + z + 1)) /
        (qFactorial (A ^ 2) (x + y) * qFactorial (A ^ 2) (y + z) *
          qFactorial (A ^ 2) (x + z + 1))) = (u : ℂ) := by
  have hf := fun n (hn : n ≤ 2 * m) => exists_qFactorial_eq hδA hδc hn
  obtain ⟨a, ha, ea⟩ := hf x (by omega)
  obtain ⟨b, hb, eb⟩ := hf y (by omega)
  obtain ⟨c, hc, ec⟩ := hf z (by omega)
  obtain ⟨d, hd, ed⟩ := hf (x + y + z + 1) h
  obtain ⟨a', ha', ea'⟩ := hf (x + y) (by omega)
  obtain ⟨b', hb', eb'⟩ := hf (y + z) (by omega)
  obtain ⟨c', hc', ec'⟩ := hf (x + z + 1) (by omega)
  refine ⟨a * b * c * d / (a' * b' * c'), by positivity, ?_⟩
  have hadd : ∀ p q : ℕ, (p + q).choose 2 = p.choose 2 + q.choose 2 + p * q := fun p q => by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [← add_assoc, Nat.choose_succ_succ', Nat.choose_one_right, ih, Nat.choose_succ_succ',
        Nat.choose_one_right]
      ring
  have he : Even ((y + x.choose 2 + y.choose 2 + z.choose 2 + (x + y + z + 1).choose 2) +
      ((x + y).choose 2 + (y + z).choose 2 + (x + z + 1).choose 2)) :=
    ⟨2 * x.choose 2 + 2 * y.choose 2 + 2 * z.choose 2 + x * y + y * z + x * z + x + y + z, by
      simp only [hadd, show Nat.choose 1 2 = 0 from rfl]; ring⟩
  have hs := neg_one_pow_congr (R := ℂ) (Nat.even_add.1 he)
  simp only [pow_add] at hs
  rw [ea, eb, ec, ed, ea', eb', ec']
  calc _ = ((-1) ^ y * (-1) ^ x.choose 2 * (-1) ^ y.choose 2 * (-1) ^ z.choose 2 *
          (-1) ^ (x + y + z + 1).choose 2 * ((a : ℂ) * b * c * d)) /
        ((-1) ^ (x + y).choose 2 * (-1) ^ (y + z).choose 2 * (-1) ^ (x + z + 1).choose 2 *
          ((a' : ℂ) * b' * c')) := by congr 1 <;> ring
    _ = _ := by
      rw [hs, mul_div_mul_left _ _ (by simp)]
      push_cast
      rfl

/-- A path of forks followed by its own merges is a positive multiple of the idempotent. -/
theorem exists_mergePath_mul_forkPath_pos {N : ℕ} {b c : ℕ → ℕ} (hm : 1 ≤ m) (h0 : c 0 = 0)
    (hc : ∀ t < N, TL.truncatedCG (2 * m - 1) (c t) (b t) (c (t + 1)) = 1) :
    ∃ u : ℝ, 0 < u ∧
      (TL.stableStrands δ).mergePath (A ^ 2) b c N * (TL.stableStrands δ).forkPath (A ^ 2) b c N =
        (u : ℂ) • (TL.stableStrands δ).projection (A ^ 2) (c N) := by
  have hq : ∀ d : ℕ, 0 < d → d < 2 * m + 1 → qInt (A ^ 2) (d : ℤ) ≠ 0 := fun d =>
    qInt_ne_zero_of_lt hδA hδc
  have hδq : δ = -qInt (A ^ 2) 2 := hδA.trans (Canon.BHMVPlanar.neg_qInt_sq_two A)
  induction N with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    rw [h0, StrandShift.projection_zero]
    simp [StrandShift.mergePath, StrandShift.forkPath]
  | succ N ih =>
    obtain ⟨u, hu, e⟩ := ih fun t ht => hc t (by omega)
    obtain ⟨x, y, z, ha, hb, hd, hl⟩ := TL.exists_vertex (hc N (by omega))
    obtain ⟨v, hv, ev⟩ := exists_vertexScalar_pos hδA hδc (x := x) (y := y) (z := z) (by omega)
    refine ⟨u * v, mul_pos hu hv, ?_⟩
    rw [StrandShift.mergePath, StrandShift.forkPath, StrandShift.forkOf_eq (A ^ 2) _ ha hb hd,
      StrandShift.mergeOf_eq (A ^ 2) _ ha hb hd, mul_assoc, ← mul_assoc _ _ (StrandShift.fork ..),
      e, smul_mul_assoc, mul_smul_comm,
      (TL.stableStrands δ).projection_mul_fork hδq hq ha (by omega),
      (TL.stableStrands δ).merge_mul_fork hδq hq (by omega) (by omega) (by omega), smul_smul, ev,
      hd]
    push_cast
    rfl

end Path

end WRT

end

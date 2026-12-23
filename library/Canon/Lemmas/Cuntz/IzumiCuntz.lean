import Canon.Lemmas.Cuntz.IzumiTables

/-!
# Izumi's endomorphism for `ℤ/3`: the substitution preserves Cuntz families

For a Cuntz family `v` indexed by the letters (`v none = s`, `v (some g) = t g`) in a complex
star-algebra, the images `Haagerup.rhoFam v` of the generators under Izumi's substitution `ρ`
again form a Cuntz family (`Haagerup.isCuntzFamily_rhoFam`), so that `ρ` defines an endomorphism
of the Cuntz algebra.

The proof computes `ρ(x)⋆ ρ(y) = ∑ j, (s_j⋆ ρ(x))⋆ (s_j⋆ ρ(y))` from the tables of
`Canon/Lemmas/Cuntz/IzumiTables.lean`, and the completeness `∑ i, ρ(s_i) ρ(s_i)⋆ = 1` from
`s_j⋆ (∑ i, ρ(s_i) ρ(s_i)⋆) s_k = δ_{jk}`. Both reduce to identities between the scalars
`c = 1/(d-1)`, `w = i √(d-1)`, `l = d^(-1/2)`, which satisfy `3c² + c = 1`, `w² = -(3c+1)` and
`l² = 1/d = 3c - 1`; the structure constants are `1 - c`, `-c` and `(c ± w)/2`
(`Haagerup.exists_izumi_scalars`).

## Main statements

* `Cuntz.IsCuntzFamily.sum_mul_star_eq_one_of`: a criterion for completeness of a second family.
* `Haagerup.exists_izumi_scalars`: the scalars and their relations.
* `Haagerup.star_izumiA`: the structure constants are hermitian, `conj A(h, k) = A(k, h)`.
* `Haagerup.rhoFam_t_mul_t`: the table `ρ(t_g) t_n = δ_{n,-g} d^(-1/2) s + ∑ h, A(h, n+g) t_{h-g} t_{h+n}`.
* `Haagerup.isCuntzFamily_rhoFam`: `ρ(s)`, `ρ(t_g)` form a Cuntz family.

## Implementation notes

The identities are checked case by case for the elements of `ZMod 3`. Each check runs the same
three simplifications: the first writes out the sums over `ZMod 3` and over the letters, computes
in `ZMod 3` and pushes stars to the letters; the second multiplies out and applies the Cuntz
relations of the family; the third writes the coefficients in terms of the scalars `c`, `w`, `l`
of `exists_izumi_scalars`. Then `match_scalars` compares coefficients and `grind` proves the
resulting polynomial identities from the three relations.
-/

set_option linter.unusedSimpArgs false

namespace Cuntz

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {B : Type*} [Ring B] [StarRing B]
  {v : ι → B}

/-- The Cuntz relation in front of a product. -/
theorem IsCuntzFamily.star_mul_mul (hv : IsCuntzFamily v) (i j : ι) (x : B) :
    star (v i) * (v j * x) = if i = j then x else 0 := by
  rw [← mul_assoc, hv.star_mul]
  split_ifs <;> simp

/-- Inserting the resolution of the identity of a Cuntz family. -/
theorem IsCuntzFamily.star_mul_eq_sum (hv : IsCuntzFamily v) (x y : B) :
    star x * y = ∑ l, star (star (v l) * x) * (star (v l) * y) := by
  simp only [StarMul.star_mul, star_star, mul_assoc]
  simp only [← mul_assoc _ (star (v _)) y, ← Finset.mul_sum, ← Finset.sum_mul, hv.sum_mul_star,
    one_mul]

/-- A family `u` with `∑ i, (v j)⋆ u i (u i)⋆ v k = δ_{jk}` for a Cuntz family `v` satisfies
`∑ i, u i (u i)⋆ = 1`. -/
theorem IsCuntzFamily.sum_mul_star_eq_one_of (hv : IsCuntzFamily v) (u : κ → B)
    (h : ∀ j k, ∑ i, star (v j) * u i * star (star (v k) * u i) = if j = k then 1 else 0) :
    ∑ i, u i * star (u i) = 1 := by
  have key : ∀ j k, star (v j) * (∑ i, u i * star (u i)) * v k = if j = k then 1 else 0 := by
    intro j k
    rw [← h j k, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [StarMul.star_mul, star_star, mul_assoc]
  calc ∑ i, u i * star (u i)
      = (∑ j, v j * star (v j)) * (∑ i, u i * star (u i)) * (∑ k, v k * star (v k)) := by
        rw [hv.sum_mul_star, one_mul, mul_one]
    _ = ∑ j, ∑ k, v j * (star (v j) * (∑ i, u i * star (u i)) * v k) * star (v k) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [mul_assoc]
    _ = ∑ j, v j * star (v j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [key, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, if_true]
    _ = 1 := hv.sum_mul_star

end Cuntz

namespace Haagerup

open Cuntz

/-- A sum over `ZMod 3` written out. -/
theorem sum_zmod3 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ k : ZMod 3, f k = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

/-- The elements of `ZMod 3`. -/
theorem zmod3_cases (g : ZMod 3) : g = 0 ∨ g = 1 ∨ g = 2 := by
  revert g
  decide

/-- The sums, differences and opposites of the numerals of `ZMod 3`, as rewriting rules. -/
theorem zmod3_arith : ((1 : ZMod 3) + 1 = 2 ∧ (1 : ZMod 3) + 2 = 0 ∧ (2 : ZMod 3) + 1 = 0 ∧
    (2 : ZMod 3) + 2 = 1) ∧ ((0 : ZMod 3) - 1 = 2 ∧ (0 : ZMod 3) - 2 = 1 ∧ (1 : ZMod 3) - 2 = 2 ∧
    (2 : ZMod 3) - 1 = 1) ∧ (-(1 : ZMod 3) = 2 ∧ -(2 : ZMod 3) = 1) := by
  decide

/-- The scalars of Izumi's formulas as three complex numbers `c = 1/(d-1)`, `w = i √(d-1)`,
`l = 1/√d` with their algebraic relations, their conjugates, and the structure constants in
terms of them. -/
theorem exists_izumi_scalars : ∃ c w l : ℂ, 3 * c ^ 2 + c - 1 = 0 ∧ w ^ 2 = -(3 * c + 1) ∧
    l ^ 2 = 3 * c - 1 ∧ ((d⁻¹ : ℝ) : ℂ) = 3 * c - 1 ∧ (((Real.sqrt d)⁻¹ : ℝ) : ℂ) = l ∧
    ((d - 1 : ℝ) : ℂ) = 3 * c + 1 ∧ ((Real.sqrt d : ℝ) : ℂ) * l = 1 ∧
    (starRingEnd ℂ c = c ∧ starRingEnd ℂ w = -w ∧ starRingEnd ℂ l = l) ∧
    ∀ h k : ZMod 3, izumiA h k =
      if h = 0 ∧ k = 0 then 1 - c else if h = 0 ∨ k = 0 ∨ h = k then -c
      else if h = 1 then (c + w) / 2 else (c - w) / 2 := by
  have hd := d_sq
  have h3 := three_lt_d
  have hd1 : d - 1 ≠ 0 := by linarith
  have hd0 : d ≠ 0 := by linarith
  have hcR : 3 * ((d - 1)⁻¹) ^ 2 + (d - 1)⁻¹ - 1 = 0 := by
    field_simp
    nlinarith
  have hdinv : d⁻¹ = 3 * (d - 1)⁻¹ - 1 := by
    field_simp
    nlinarith
  have hd1' : d - 1 = 3 * (d - 1)⁻¹ + 1 := by
    field_simp
    nlinarith
  have hd1C : ((d - 1 : ℝ) : ℂ) = 3 * (((d - 1)⁻¹ : ℝ) : ℂ) + 1 := by exact_mod_cast hd1'
  refine ⟨((d - 1)⁻¹ : ℝ), Complex.I * (Real.sqrt (d - 1) : ℝ), ((Real.sqrt d)⁻¹ : ℝ),
    ?_, ?_, ?_, ?_, rfl, hd1C, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact_mod_cast hcR
  · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith), hd1C]
    ring
  · rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by linarith), hdinv]
    push_cast
    ring
  · rw [hdinv]
    push_cast
    ring
  · rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 (by linarith))]
    simp
  · exact Complex.conj_ofReal _
  · rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  · exact Complex.conj_ofReal _
  · intro h k
    unfold izumiA
    push_cast
    rfl


/-- The structure constants are hermitian. -/
theorem star_izumiA (h k : ZMod 3) : star (izumiA h k) = izumiA k h := by
  obtain ⟨c, w, l, -, -, -, -, -, -, -, ⟨hc, hw, -⟩, hA⟩ := exists_izumi_scalars
  rcases zmod3_cases h with rfl | rfl | rfl <;> rcases zmod3_cases k with rfl | rfl | rfl
  all_goals
    simp +decide only [hA, Complex.star_def, map_sub, map_add, map_neg, map_one, hc, hw, map_div₀,
      map_ofNat, sub_neg_eq_add, reduceIte]
  all_goals rfl

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] {v : Letter → B}

/-- `ρ(t_g) t_n = δ_{n,-g} d^(-1/2) s + ∑ h, A(h, n+g) t_{h-g} t_{h+n}`. -/
theorem rhoFam_t_mul_t (hv : IsCuntzFamily v) (g n : ZMod 3) :
    rhoFam v (some g) * v (some n) =
      (if n = -g then (((Real.sqrt d)⁻¹ : ℝ) : ℂ) • v none else 0) +
        ∑ h : ZMod 3, izumiA h (n + g) • (v (some (h - g)) * v (some (h + n))) := by
  rcases zmod3_cases g with rfl | rfl | rfl <;> rcases zmod3_cases n with rfl | rfl | rfl
  all_goals
    simp only [rhoFam]
    try simp +decide only [sum_zmod3, Fintype.sum_option, reduceIte, zmod3_arith, zero_add,
      add_zero, sub_zero, sub_self, neg_zero, star_add, star_mul, star_smul, star_star, star_izumiA,
      Complex.star_def, Complex.conj_ofReal, star_zero, star_one, Option.some.injEq, reduceCtorEq]
    try simp +decide only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_assoc, hv.star_mul_mul, hv.star_mul, Option.some.injEq, reduceCtorEq, reduceIte,
      smul_zero, zero_add, add_zero, one_mul, mul_one, mul_zero, zero_mul]

omit [Algebra ℂ B] in
/-- The resolution of the identity of a Cuntz family indexed by the letters, written out. -/
theorem one_eq_sum_letter (hv : IsCuntzFamily v) :
    (1 : B) = v none * star (v none) + (v (some 0) * star (v (some 0)) +
      v (some 1) * star (v (some 1)) + v (some 2) * star (v (some 2))) := by
  rw [← hv.sum_mul_star, Fintype.sum_option, sum_zmod3]

variable [StarModule ℂ B]

/-- `ρ(s)⋆ ρ(s) = 1`. -/
theorem star_rhoFam_s_mul_rhoFam_s (hv : IsCuntzFamily v) :
    star (rhoFam v none) * rhoFam v none = 1 := by
  obtain ⟨c, w, l, hc, hw, hl, hd, hsq, -, -, -, hA⟩ := exists_izumi_scalars
  rw [hv.star_mul_eq_sum]
  simp only [star_s_mul_rhoFam_s hv, star_t_mul_rhoFam_s hv, Fintype.sum_option]
  try simp +decide only [sum_zmod3, Fintype.sum_option, reduceIte, zmod3_arith, zero_add,
    add_zero, sub_zero, sub_self, neg_zero, star_add, star_mul, star_smul, star_star, star_izumiA,
    Complex.star_def, Complex.conj_ofReal, star_zero, star_one, Option.some.injEq, reduceCtorEq]
  try simp +decide only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_assoc, hv.star_mul_mul, hv.star_mul, Option.some.injEq, reduceCtorEq, reduceIte,
    smul_zero, zero_add, add_zero, one_mul, mul_one, mul_zero, zero_mul]
  try simp +decide only [hA, hd, hsq, reduceIte]
  match_scalars
  grind

/-- `ρ(s)⋆ ρ(t_g) = 0`. -/
theorem star_rhoFam_s_mul_rhoFam_t (hv : IsCuntzFamily v) (g : ZMod 3) :
    star (rhoFam v none) * rhoFam v (some g) = 0 := by
  obtain ⟨c, w, l, hc, hw, hl, hd, hsq, -, -, -, hA⟩ := exists_izumi_scalars
  rw [hv.star_mul_eq_sum]
  simp only [star_s_mul_rhoFam_s hv, star_t_mul_rhoFam_s hv, star_s_mul_rhoFam_t hv,
    star_t_mul_rhoFam_t hv, Fintype.sum_option]
  rcases zmod3_cases g with rfl | rfl | rfl
  all_goals
    try simp +decide only [sum_zmod3, Fintype.sum_option, reduceIte, zmod3_arith, zero_add,
      add_zero, sub_zero, sub_self, neg_zero, star_add, star_mul, star_smul, star_star, star_izumiA,
      Complex.star_def, Complex.conj_ofReal, star_zero, star_one, Option.some.injEq, reduceCtorEq]
    try simp +decide only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_assoc, hv.star_mul_mul, hv.star_mul, Option.some.injEq, reduceCtorEq, reduceIte,
      smul_zero, zero_add, add_zero, one_mul, mul_one, mul_zero, zero_mul]
    try simp +decide only [hA, hd, hsq, reduceIte]
    match_scalars
    grind

/-- `ρ(t_g)⋆ ρ(t_h) = δ_{gh}`. -/
theorem star_rhoFam_t_mul_rhoFam_t (hv : IsCuntzFamily v) (g h : ZMod 3) :
    star (rhoFam v (some g)) * rhoFam v (some h) = if g = h then 1 else 0 := by
  obtain ⟨c, w, l, hc, hw, hl, hd, hsq, -, -, -, hA⟩ := exists_izumi_scalars
  rw [hv.star_mul_eq_sum]
  simp only [star_s_mul_rhoFam_t hv, star_t_mul_rhoFam_t hv, Fintype.sum_option]
  rcases zmod3_cases g with rfl | rfl | rfl <;> rcases zmod3_cases h with rfl | rfl | rfl
  all_goals
    try simp +decide only [sum_zmod3, Fintype.sum_option, reduceIte, zmod3_arith, zero_add,
      add_zero, sub_zero, sub_self, neg_zero, star_add, star_mul, star_smul, star_star, star_izumiA,
      Complex.star_def, Complex.conj_ofReal, star_zero, star_one, Option.some.injEq, reduceCtorEq]
    try simp +decide only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_assoc, hv.star_mul_mul, hv.star_mul, Option.some.injEq, reduceCtorEq, reduceIte,
      smul_zero, zero_add, add_zero, one_mul, mul_one, mul_zero, zero_mul]
    try simp +decide only [hA, hd, hsq, reduceIte]
    first
    | rw [one_eq_sum_letter hv]
    | skip
    match_scalars <;> grind

/-- `t_a⋆ (∑ i, ρ(s_i) ρ(s_i)⋆) t_b = δ_{ab}`. -/
theorem sum_star_t_mul_rhoFam (hv : IsCuntzFamily v) (a b : ZMod 3) :
    ∑ i, star (v (some a)) * rhoFam v i * star (star (v (some b)) * rhoFam v i) =
      if a = b then 1 else 0 := by
  obtain ⟨c, w, l, hc, hw, hl, hd, hsq, -, -, -, hA⟩ := exists_izumi_scalars
  simp only [star_t_mul_rhoFam_s hv, star_t_mul_rhoFam_t hv, Fintype.sum_option]
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl
  all_goals
    try simp +decide only [sum_zmod3, Fintype.sum_option, reduceIte, zmod3_arith, zero_add,
      add_zero, sub_zero, sub_self, neg_zero, star_add, star_mul, star_smul, star_star, star_izumiA,
      Complex.star_def, Complex.conj_ofReal, star_zero, star_one, Option.some.injEq, reduceCtorEq]
    try simp +decide only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_assoc, hv.star_mul_mul, hv.star_mul, Option.some.injEq, reduceCtorEq, reduceIte,
      smul_zero, zero_add, add_zero, one_mul, mul_one, mul_zero, zero_mul]
    try simp +decide only [hA, hd, hsq, reduceIte]
    first
    | rw [one_eq_sum_letter hv]
    | skip
    match_scalars <;> grind

/-- `s⋆ (∑ i, ρ(s_i) ρ(s_i)⋆) t_b = 0`. -/
theorem sum_star_s_mul_rhoFam (hv : IsCuntzFamily v) (b : ZMod 3) :
    ∑ i, star (v none) * rhoFam v i * star (star (v (some b)) * rhoFam v i) = 0 := by
  obtain ⟨c, w, l, hc, hw, hl, hd, hsq, -, -, -, hA⟩ := exists_izumi_scalars
  simp only [star_s_mul_rhoFam_s hv, star_t_mul_rhoFam_s hv, star_s_mul_rhoFam_t hv,
    star_t_mul_rhoFam_t hv, Fintype.sum_option]
  rcases zmod3_cases b with rfl | rfl | rfl
  all_goals
    try simp +decide only [sum_zmod3, Fintype.sum_option, reduceIte, zmod3_arith, zero_add,
      add_zero, sub_zero, sub_self, neg_zero, star_add, star_mul, star_smul, star_star, star_izumiA,
      Complex.star_def, Complex.conj_ofReal, star_zero, star_one, Option.some.injEq, reduceCtorEq]
    try simp +decide only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_assoc, hv.star_mul_mul, hv.star_mul, Option.some.injEq, reduceCtorEq, reduceIte,
      smul_zero, zero_add, add_zero, one_mul, mul_one, mul_zero, zero_mul]
    try simp +decide only [hA, hd, hsq, reduceIte]
    match_scalars
    grind

/-- Izumi's substitution `ρ` sends a Cuntz family to a Cuntz family. -/
theorem isCuntzFamily_rhoFam (hv : IsCuntzFamily v) : IsCuntzFamily (rhoFam v) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | g) (_ | h)
    · simpa using star_rhoFam_s_mul_rhoFam_s hv
    · simpa using star_rhoFam_s_mul_rhoFam_t hv h
    · have := congrArg star (star_rhoFam_s_mul_rhoFam_t hv g)
      simpa using this
    · simpa using star_rhoFam_t_mul_rhoFam_t hv g h
  · refine hv.sum_mul_star_eq_one_of _ ?_
    rintro (_ | a) (_ | b)
    · obtain ⟨c, w, l, hc, hw, hl, hd, hsq, -, -, -, hA⟩ := exists_izumi_scalars
      simp only [star_s_mul_rhoFam_s hv, star_s_mul_rhoFam_t hv, Fintype.sum_option]
      try simp +decide only [sum_zmod3, Fintype.sum_option, reduceIte, zmod3_arith, zero_add,
        add_zero, sub_zero, sub_self, neg_zero, star_add, star_mul, star_smul, star_star, star_izumiA,
        Complex.star_def, Complex.conj_ofReal, star_zero, star_one, Option.some.injEq, reduceCtorEq]
      try simp +decide only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
        mul_assoc, hv.star_mul_mul, hv.star_mul, Option.some.injEq, reduceCtorEq, reduceIte,
        smul_zero, zero_add, add_zero, one_mul, mul_one, mul_zero, zero_mul]
      try simp +decide only [hA, hd, hsq, reduceIte]
      match_scalars
      grind
    · simpa using sum_star_s_mul_rhoFam hv b
    · have := congrArg star (sum_star_s_mul_rhoFam hv a)
      simpa [mul_assoc] using this
    · simpa using sum_star_t_mul_rhoFam hv a b

end Haagerup

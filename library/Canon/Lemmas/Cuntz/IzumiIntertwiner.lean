import Canon.Lemmas.Cuntz.IzumiAlpha
import Canon.Lemmas.Cuntz.IzumiCuntz

/-!
# Izumi's endomorphism for `ℤ/3`: the intertwiners `s`, `t_g` and the Q-system identity

For a Cuntz family `v` indexed by the letters (`v none = s`, `v (some g) = t g`) in a complex
star-algebra, with `ρ` Izumi's substitution (`Haagerup.rhoFam`) and `ρ²` the substitution applied
to the family `ρ(s)`, `ρ(t_g)`, this file proves on the generators `x = s, t_g`

* `ρ²(x) s = s x` (`Haagerup.rhoFam_rhoFam_mul_s`): `s` intertwines the identity and `ρ²`;
* `ρ²(x) t_g = t_g α_g(ρ(x))` (`Haagerup.rhoFam_rhoFam_mul_t`): `t_g` intertwines `α_g ρ` and
  `ρ²`; here `α_g(ρ(x))` is the substitution `ρ` applied to the family `α_g(s)`, `α_g(t_h)`;
* `√d ρ(s) + (d - 1) ρ(t_0) t_0 = √d s + (d - 1) t_0 t_0` (`Haagerup.rhoFam_qSystem`).

## Implementation notes

Since `ρ(s)`, `ρ(t_g)` form a Cuntz family (`Haagerup.isCuntzFamily_rhoFam`), two elements are
equal as soon as their products with the adjoints `ρ(s)⋆`, `ρ(t_a)⋆` on the left are
(`Cuntz.IsCuntzFamily.eq_of_star_mul_eq`). The products `ρ(s_j)⋆ ρ²(s_i)` are the tables of
`Canon/Lemmas/Cuntz/IzumiTables.lean` for the family `ρ(s)`, `ρ(t_g)`; the products
`ρ(s_j)⋆ s_k` are adjoints of the tables for `v`, and `ρ(t_g) s_k` is again in the tables. What
remains is an identity between words in `v`, which is checked case by case as in
`Canon/Lemmas/Cuntz/IzumiCuntz.lean`: normal form, comparison of coefficients, and `grind` for
the polynomial identities between the scalars. The intertwiner `t_g` is reduced to `t_0` by
applying the case `g = 0` to the family `α_{-g}(s)`, `α_{-g}(t_h)` and using `α_g ρ = ρ α_{-g}`
(`Haagerup.alphaFam_rhoFam`).
-/

set_option linter.unusedSimpArgs false

namespace Cuntz

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Type*} [Ring B] [StarRing B] {u : ι → B}

/-- Two elements are equal as soon as their products with the adjoints of a Cuntz family are. -/
theorem IsCuntzFamily.eq_of_star_mul_eq (hu : IsCuntzFamily u) {x y : B}
    (h : ∀ j, star (u j) * x = star (u j) * y) : x = y := by
  calc x = (∑ j, u j * star (u j)) * x := by rw [hu.sum_mul_star, one_mul]
    _ = ∑ j, u j * (star (u j) * x) := by simp only [Finset.sum_mul, mul_assoc]
    _ = ∑ j, u j * (star (u j) * y) := by simp only [h]
    _ = (∑ j, u j * star (u j)) * y := by simp only [Finset.sum_mul, mul_assoc]
    _ = y := by rw [hu.sum_mul_star, one_mul]

end Cuntz

namespace Haagerup

open Cuntz

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] {v : Letter → B}

/-- The Q-system identity `√d ρ(s) + (d - 1) ρ(t_0) t_0 = √d s + (d - 1) t_0 t_0`. -/
theorem rhoFam_qSystem (hv : IsCuntzFamily v) :
    ((Real.sqrt d : ℝ) : ℂ) • rhoFam v none +
        ((d - 1 : ℝ) : ℂ) • (rhoFam v (some 0) * v (some 0)) =
      ((Real.sqrt d : ℝ) : ℂ) • v none + ((d - 1 : ℝ) : ℂ) • (v (some 0) * v (some 0)) := by
  obtain ⟨c, w, l, hc, hw, hl, hd, hsq, hd1, hsql, -, hA⟩ := exists_izumi_scalars
  rw [rhoFam_t_mul_t hv 0 0]
  simp only [rhoFam]
  try simp +decide only [sum_zmod3, Fintype.sum_option, reduceIte, zmod3_arith, zero_add,
    add_zero, sub_zero, sub_self, neg_zero, star_add, star_mul, star_smul, star_star, star_izumiA,
    Complex.star_def, Complex.conj_ofReal, star_zero, star_one, Option.some.injEq, reduceCtorEq]
  try simp +decide only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_assoc, hv.star_mul_mul, hv.star_mul, Option.some.injEq, reduceCtorEq, reduceIte,
    smul_zero, zero_add, add_zero, one_mul, mul_one, mul_zero, zero_mul]
  try simp +decide only [hA, hd, hsq, hd1, reduceIte]
  generalize ((Real.sqrt d : ℝ) : ℂ) = r at hsql ⊢
  match_scalars <;> grind

/-- `ρ(t_g) s x = t_{-g} s x`. -/
theorem rhoFam_t_mul_s_mul (hv : IsCuntzFamily v) (g : ZMod 3) (x : B) :
    rhoFam v (some g) * (v none * x) = v (some (-g)) * (v none * x) := by
  rw [← mul_assoc, rhoFam_t_mul_s hv, mul_assoc]

/-- `ρ(t_g) t_n x = δ_{n,-g} d^(-1/2) s x + ∑ h, A(h, n+g) t_{h-g} t_{h+n} x`. -/
theorem rhoFam_t_mul_t_mul (hv : IsCuntzFamily v) (g n : ZMod 3) (x : B) :
    rhoFam v (some g) * (v (some n) * x) =
      (if n = -g then (((Real.sqrt d)⁻¹ : ℝ) : ℂ) • (v none * x) else 0) +
        ∑ h : ZMod 3, izumiA h (n + g) • (v (some (h - g)) * (v (some (h + n)) * x)) := by
  rw [← mul_assoc, rhoFam_t_mul_t hv, add_mul, Finset.sum_mul]
  congr 1
  · split_ifs <;> simp
  · refine Finset.sum_congr rfl fun h _ => ?_
    rw [smul_mul_assoc, mul_assoc]

variable [StarModule ℂ B]

/-- `ρ(s)⋆ s = 1 / d`. -/
theorem star_rhoFam_s_mul_s (hv : IsCuntzFamily v) :
    star (rhoFam v none) * v none = ((d⁻¹ : ℝ) : ℂ) • 1 := by
  have h := congrArg star (star_s_mul_rhoFam_s hv)
  simpa using h

/-- `ρ(s)⋆ t_a = d^(-1/2) t_a⋆`. -/
theorem star_rhoFam_s_mul_t (hv : IsCuntzFamily v) (a : ZMod 3) :
    star (rhoFam v none) * v (some a) = (((Real.sqrt d)⁻¹ : ℝ) : ℂ) • star (v (some a)) := by
  have h := congrArg star (star_t_mul_rhoFam_s hv a)
  simpa using h

/-- `ρ(t_g)⋆ s = d^(-1/2) t_{-g}`. -/
theorem star_rhoFam_t_mul_s (hv : IsCuntzFamily v) (g : ZMod 3) :
    star (rhoFam v (some g)) * v none = (((Real.sqrt d)⁻¹ : ℝ) : ℂ) • v (some (-g)) := by
  have h := congrArg star (star_s_mul_rhoFam_t hv g)
  simpa using h

/-- `ρ(t_g)⋆ t_a = δ_{a,-g} s s⋆ + ∑ k, A(k, a+g) t_{k-g} t_{a+k}⋆`. -/
theorem star_rhoFam_t_mul_t (hv : IsCuntzFamily v) (g a : ZMod 3) :
    star (rhoFam v (some g)) * v (some a) =
      (if a = -g then v none * star (v none) else 0) +
        ∑ k : ZMod 3, izumiA k (a + g) • (v (some (k - g)) * star (v (some (a + k)))) := by
  have h := congrArg star (star_t_mul_rhoFam_t hv a g)
  rw [star_mul, star_star] at h
  rw [h, star_add, star_sum]
  congr 1
  · split_ifs <;> simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_smul, star_mul, star_star, star_izumiA]

/-- `ρ²(s) t_0 = t_0 ρ(s)`. -/
theorem rhoFam_rhoFam_s_mul_t_zero (hv : IsCuntzFamily v) :
    rhoFam (rhoFam v) none * v (some 0) = v (some 0) * rhoFam v none := by
  obtain ⟨c, w, l, hc, hw, hl, hd, hsq, -, -, -, hA⟩ := exists_izumi_scalars
  have hR := isCuntzFamily_rhoFam hv
  refine hR.eq_of_star_mul_eq ?_
  rintro (_ | m)
  · simp only [← mul_assoc, star_s_mul_rhoFam_s hR, star_rhoFam_s_mul_t hv]
    simp only [smul_mul_assoc, one_mul, smul_smul, star_t_mul_rhoFam_s hv, hd, hsq]
    match_scalars
    grind
  · simp only [← mul_assoc, star_t_mul_rhoFam_s hR, star_rhoFam_t_mul_t hv]
    simp only [smul_mul_assoc, rhoFam_t_mul_t hv]
    rcases zmod3_cases m with rfl | rfl | rfl
    all_goals
      try simp +decide only [sum_zmod3, Fintype.sum_option, reduceIte, zmod3_arith, zero_add,
        add_zero, sub_zero, sub_self, neg_zero, star_add, star_mul, star_smul, star_star, star_izumiA,
        Complex.star_def, Complex.conj_ofReal, star_zero, star_one, Option.some.injEq, reduceCtorEq]
      try simp +decide only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
        mul_assoc, hv.star_mul_mul, hv.star_mul, Option.some.injEq, reduceCtorEq, reduceIte,
        smul_zero, zero_add, add_zero, one_mul, mul_one, mul_zero, zero_mul,
        star_s_mul_rhoFam_s hv, star_t_mul_rhoFam_s hv]
      try simp +decide only [hA, hd, hsq, reduceIte, smul_smul, mul_smul_comm]
      match_scalars <;> grind

omit [StarModule ℂ B] in
/-- The formula for `ρ(s)`. -/
theorem rhoFam_none (v : Letter → B) :
    rhoFam v none = ((d⁻¹ : ℝ) : ℂ) • v none +
      (((Real.sqrt d)⁻¹ : ℝ) : ℂ) • ∑ g : ZMod 3, v (some g) * v (some g) :=
  rfl

/-- `ρ²(s) s = s s`. -/
theorem rhoFam_rhoFam_s_mul_s (hv : IsCuntzFamily v) :
    rhoFam (rhoFam v) none * v none = v none * v none := by
  have hR := isCuntzFamily_rhoFam hv
  refine hR.eq_of_star_mul_eq ?_
  rintro (_ | m)
  · simp only [← mul_assoc, star_s_mul_rhoFam_s hR, star_rhoFam_s_mul_s hv]
  · simp only [← mul_assoc, star_t_mul_rhoFam_s hR, star_rhoFam_t_mul_s hv]
    simp only [smul_mul_assoc, rhoFam_t_mul_s hv]

/-- `ρ²(t_g) s = s t_g`. -/
theorem rhoFam_rhoFam_t_mul_s (hv : IsCuntzFamily v) (g : ZMod 3) :
    rhoFam (rhoFam v) (some g) * v none = v none * v (some g) := by
  obtain ⟨c, w, l, hc, hw, hl, hd, hsq, -, -, -, hA⟩ := exists_izumi_scalars
  have hR := isCuntzFamily_rhoFam hv
  refine hR.eq_of_star_mul_eq ?_
  rintro (_ | a)
  · simp only [← mul_assoc, star_s_mul_rhoFam_t hR, star_rhoFam_s_mul_s hv]
    simp only [smul_mul_assoc, star_rhoFam_t_mul_s hv, neg_neg, smul_smul, one_mul, hd, hsq]
    match_scalars
    grind
  · simp only [← mul_assoc, star_t_mul_rhoFam_t hR, star_rhoFam_t_mul_s hv]
    rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases g with rfl | rfl | rfl
    all_goals
      simp +decide only [sum_zmod3, reduceIte, zmod3_arith, zero_add, add_zero, sub_zero, sub_self,
        neg_zero, Option.some.injEq, reduceCtorEq, mul_add, add_mul, smul_add, smul_mul_assoc,
        mul_smul_comm, smul_smul, mul_assoc, smul_zero, one_mul, mul_one, mul_zero, zero_mul,
        star_rhoFam_s_mul_s hv, star_rhoFam_t_mul_s hv]
      simp +decide only [sum_zmod3, reduceIte, zmod3_arith, zero_add, add_zero, sub_zero, sub_self,
        neg_zero, Option.some.injEq, reduceCtorEq, mul_add, add_mul, smul_add, smul_mul_assoc,
        mul_smul_comm, smul_smul, mul_assoc, smul_zero, one_mul, mul_one, mul_zero, zero_mul,
        rhoFam_none, rhoFam_t_mul_s hv, rhoFam_t_mul_t hv]
      simp +decide only [hA, hd, hsq, reduceIte]
      match_scalars <;> grind

/-- `ρ²(x) s = s x` on the generators. -/
theorem rhoFam_rhoFam_mul_s (hv : IsCuntzFamily v) (i : Letter) :
    rhoFam (rhoFam v) i * v none = v none * v i := by
  rcases i with _ | g
  · exact rhoFam_rhoFam_s_mul_s hv
  · exact rhoFam_rhoFam_t_mul_s hv g

/-- `ρ(s)⋆ ρ²(t_g) t_0 = ρ(s)⋆ t_0 ρ(t_g)`. -/
theorem star_rhoFam_s_mul_rhoFam_rhoFam_t_mul_t_zero (hv : IsCuntzFamily v) (g : ZMod 3) :
    star (rhoFam v none) * (rhoFam (rhoFam v) (some g) * v (some 0)) =
      star (rhoFam v none) * (v (some 0) * rhoFam v (some g)) := by
  obtain ⟨c, w, l, hc, hw, hl, hd, hsq, -, -, -, hA⟩ := exists_izumi_scalars
  have hR := isCuntzFamily_rhoFam hv
  simp only [← mul_assoc, star_s_mul_rhoFam_t hR, star_rhoFam_s_mul_t hv]
  simp only [smul_mul_assoc, star_rhoFam_t_mul_t hv, star_t_mul_rhoFam_t hv]
  rcases zmod3_cases g with rfl | rfl | rfl
  all_goals
    (try simp +decide only [sum_zmod3, Fintype.sum_option, reduceIte, zmod3_arith, zero_add,
      add_zero, sub_zero, sub_self, neg_zero, star_add, star_mul, star_smul, star_star,
      star_izumiA, Complex.star_def, Complex.conj_ofReal, star_zero, star_one, Option.some.injEq,
      reduceCtorEq])
    (try simp +decide only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_assoc, hv.star_mul_mul, hv.star_mul, Option.some.injEq, reduceCtorEq, reduceIte,
      smul_zero, zero_add, add_zero, one_mul, mul_one, mul_zero, zero_mul])
    (try simp +decide only [hA, hd, hsq, reduceIte]) <;>
    match_scalars <;> grind

/-- `ρ(t_a)⋆ ρ²(t_g) t_0 = ρ(t_a)⋆ t_0 ρ(t_g)`. -/
theorem star_rhoFam_t_mul_rhoFam_rhoFam_t_mul_t_zero (hv : IsCuntzFamily v) (a g : ZMod 3) :
    star (rhoFam v (some a)) * (rhoFam (rhoFam v) (some g) * v (some 0)) =
      star (rhoFam v (some a)) * (v (some 0) * rhoFam v (some g)) := by
  obtain ⟨c, w, l, hc, hw, hl, hd, hsq, -, -, -, hA⟩ := exists_izumi_scalars
  have hR := isCuntzFamily_rhoFam hv
  simp only [← mul_assoc, star_t_mul_rhoFam_t hR, star_rhoFam_t_mul_t hv]
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases g with rfl | rfl | rfl
  all_goals
    simp +decide only [sum_zmod3, reduceIte, zmod3_arith, zero_add, add_zero, sub_zero, sub_self,
      neg_zero, Option.some.injEq, reduceCtorEq, mul_add, add_mul, smul_add, smul_mul_assoc,
      mul_smul_comm, smul_smul, mul_assoc, smul_zero, one_mul, mul_one, mul_zero, zero_mul,
      star_rhoFam_s_mul_t hv, star_rhoFam_t_mul_t hv, star_s_mul_rhoFam_t hv,
      star_t_mul_rhoFam_t hv]
    simp +decide only [sum_zmod3, reduceIte, zmod3_arith, zero_add, add_zero, sub_zero, sub_self,
      neg_zero, Option.some.injEq, reduceCtorEq, mul_add, add_mul, smul_add, smul_mul_assoc,
      mul_smul_comm, smul_smul, mul_assoc, smul_zero, one_mul, mul_one, mul_zero, zero_mul,
      rhoFam_none, rhoFam_t_mul_s_mul hv, rhoFam_t_mul_t_mul hv]
    simp +decide only [hA, hd, hsq, reduceIte]
    match_scalars <;> grind

/-- `ρ²(t_g) t_0 = t_0 ρ(t_g)`. -/
theorem rhoFam_rhoFam_t_mul_t_zero (hv : IsCuntzFamily v) (g : ZMod 3) :
    rhoFam (rhoFam v) (some g) * v (some 0) = v (some 0) * rhoFam v (some g) := by
  refine (isCuntzFamily_rhoFam hv).eq_of_star_mul_eq ?_
  rintro (_ | a)
  · exact star_rhoFam_s_mul_rhoFam_rhoFam_t_mul_t_zero hv g
  · exact star_rhoFam_t_mul_rhoFam_rhoFam_t_mul_t_zero hv a g

/-- `t_0` intertwines `ρ` and `ρ²` on the generators: `ρ²(x) t_0 = t_0 ρ(x)`. -/
theorem rhoFam_rhoFam_mul_t_zero (hv : IsCuntzFamily v) (i : Letter) :
    rhoFam (rhoFam v) i * v (some 0) = v (some 0) * rhoFam v i := by
  rcases i with _ | g
  · exact rhoFam_rhoFam_s_mul_t_zero hv
  · exact rhoFam_rhoFam_t_mul_t_zero hv g

/-- `ρ²(x) t_g = t_g α_g(ρ(x))` on the generators. -/
theorem rhoFam_rhoFam_mul_t (hv : IsCuntzFamily v) (g : ZMod 3) (i : Letter) :
    rhoFam (rhoFam v) i * v (some g) = v (some g) * rhoFam (alphaFam g v) i := by
  have h := rhoFam_rhoFam_mul_t_zero (isCuntzFamily_alphaFam (-g) hv)
  have e1 : rhoFam (alphaFam (-g) v) = alphaFam g (rhoFam v) := (alphaFam_rhoFam g v).symm
  have e2 : rhoFam (alphaFam g (rhoFam v)) = alphaFam (-g) (rhoFam (rhoFam v)) := by
    rw [alphaFam_rhoFam (-g) (rhoFam v), neg_neg]
  have e3 : rhoFam (alphaFam g v) = alphaFam (-g) (rhoFam v) := by
    rw [alphaFam_rhoFam (-g) v, neg_neg]
  have hg : (0 : ZMod 3) - -g = g := by ring
  rw [e3]
  rcases i with _ | x
  · have h' := h none
    rw [e1, e2] at h'
    simpa [hg] using h'
  · have h' := h (some (x - g))
    rw [e1, e2] at h'
    have e4 : x - g - -g = x := by ring
    have e5 : x - g - g = x - -g := by
      have h3 : (3 : ZMod 3) = 0 := by decide
      linear_combination (-g) * h3
    simpa [hg, e4, e5] using h'

end Haagerup

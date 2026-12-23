import Canon.AlgebraicGeometry.Perfectoid.AffinoidTilting
import Canon.RingTheory.Perfectoid.Field
import Mathlib.NumberTheory.Ostrowski
import Mathlib.NumberTheory.Padics.Complex

universe u

namespace AbsoluteValue

section LogValueGroup

variable {K : Type u} [Field K] (v : AbsoluteValue K ℝ) (p : ℕ)

/-- Characterisation (base `|p|`): if `0 < |p|` and `|p| ≠ 1` then `1 ∈ log Γ`, namely
`1 = log_{|p|} |p|`.
Catalogue: nt-not-the-element-p-r. -/
theorem one_mem_logValueGroup (h0 : 0 < v (p : K)) (h1 : v (p : K) ≠ 1) :
    (1 : ℝ) ∈ v.logValueGroup p := by
  refine ⟨(p : K), v.pos_iff.1 h0, ?_⟩
  exact Real.logb_self_eq_one_iff.2 ⟨h0.ne', h1, by linarith⟩

/-- Degenerate case: if `|p| = 0` (characteristic `p`) or `|p| = 1` (`p` a unit for `|·|`), the
logarithm to the base `|p|` identifies nothing and `log Γ = 0`.
Catalogue: nt-not-the-element-p-r. -/
theorem logValueGroup_eq_bot_of_map_natCast (h : v (p : K) = 0 ∨ v (p : K) = 1) :
    v.logValueGroup p = ⊥ := by
  ext r
  rw [AddSubgroup.mem_bot]
  constructor
  · rintro ⟨x, -, rfl⟩
    rcases h with h | h
    · rw [h, Real.logb_zero_left]
    · rw [h, Real.logb_one_left]
  · rintro rfl
    exact zero_mem _

/-- Characterisation (perfectoid fields): if `|·|` makes `K` a perfectoid field of residue
characteristic `p` and `p ≠ 0` in `K` (characteristic `0`), then `log Γ` is not discrete: it has
elements in `(0, ε)` for every `ε > 0`.
Catalogue: nt-not-the-element-p-r. -/
theorem exists_mem_logValueGroup_pos_lt [TopologicalSpace K] (hv : v.DefinesPerfectoidField p)
    (hp : (p : K) ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ r ∈ v.logValueGroup p, 0 < r ∧ r < ε := by
  set b := v (p : K) with hb
  have b0 : 0 < b := v.pos_iff.2 hp
  have b1 : b < 1 := hv.lt_one
  have hE : 1 < b ^ (-ε) := Real.one_lt_rpow_of_pos_of_lt_one_of_neg b0 b1 (by linarith)
  obtain ⟨x, hx1, hxE⟩ := hv.exists_between_one _ hE
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [v.map_zero] at hx1
    linarith
  refine ⟨Real.logb b (v x⁻¹), ⟨x⁻¹, inv_ne_zero hx0, rfl⟩, ?_, ?_⟩
  · rw [map_inv₀, Real.logb_inv, neg_pos]
    exact Real.logb_neg_of_base_lt_one b0 b1 hx1
  · rw [map_inv₀, Real.logb_inv, neg_lt]
    have key := (Real.logb_lt_logb_iff_of_base_lt_one b0 b1 (Real.rpow_pos_of_pos b0 (-ε))
      (by linarith)).2 hxE
    rwa [Real.logb_rpow b0 b1.ne] at key

end LogValueGroup

section Padic

open Rat.AbsoluteValue

/-- For the `p`-adic absolute value on `ℚ`, `Γ = p^ℤ` and `log Γ = ℤ`
(`log_{1/p} p^{-n} = n`).
Catalogue: nt-not-the-element-p-r. -/
theorem mem_logValueGroup_padic (p : ℕ) [hp : Fact p.Prime] (r : ℝ) :
    r ∈ (padic p).logValueGroup p ↔ ∃ n : ℤ, (n : ℝ) = r := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpp : padic p (p : ℚ) = (p : ℝ)⁻¹ := by
    rw [padic_eq_padicNorm, padicNorm.padicNorm_p_of_prime, Rat.cast_inv, Rat.cast_natCast]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨padicValRat p x, ?_⟩
    rw [hpp, padic_eq_padicNorm, padicNorm.eq_zpow_of_nonzero hx, Rat.cast_zpow, Rat.cast_natCast,
      Real.logb_inv_base, ← Real.rpow_intCast, Real.logb_rpow (by linarith) hpR.ne', Int.cast_neg,
      neg_neg]
  · rintro ⟨n, rfl⟩
    have h1 : (1 : ℝ) ∈ (padic p).logValueGroup p := by
      refine one_mem_logValueGroup _ _ ?_ ?_ <;> rw [hpp]
      · positivity
      · exact (inv_lt_one_of_one_lt₀ hpR).ne
    simpa using zsmul_mem h1 n

end Padic

section RpowChoice

variable {K : Type u} [Field K] {v : AbsoluteValue K ℝ} {p : ℕ}

/-- Characterisation (normalisation and sign): when `0 < |p| ≠ 1`, every choice has `|p^1| = |p|`
(not `|p|⁻¹`).
Catalogue: nt-not-the-element-p-r. -/
theorem RpowChoice.map_rpow_one (c : v.RpowChoice p) (h0 : 0 < v (p : K)) (h1 : v (p : K) ≠ 1) :
    v (c ⟨1, one_mem_logValueGroup v p h0 h1⟩) = v (p : K) := by
  rw [RpowChoice.coe_apply, c.map_rpow, Real.rpow_one]

/-- Characterisation (existence): over a perfectoid field of characteristic `0` a choice of the
elements `p^r` exists; in particular the definition imposes no multiplicativity
`p^{r+s} = p^r p^s`, which the source does not ask for.
Catalogue: nt-not-the-element-p-r. -/
theorem RpowChoice.nonempty [TopologicalSpace K] (hv : v.DefinesPerfectoidField p)
    (hp : (p : K) ≠ 0) : Nonempty (v.RpowChoice p) := by
  have b0 : 0 < v (p : K) := v.pos_iff.2 hp
  have b1 : v (p : K) ≠ 1 := hv.lt_one.ne
  choose x hx hxr using fun r : v.logValueGroup p => r.2
  refine ⟨⟨x, fun r => ?_⟩⟩
  rw [← hxr r, Real.rpow_logb b0 b1 (v.pos_iff.2 (hx r))]

end RpowChoice

section PadicComplexTwo

/-- The `2`-adic absolute value `|·| = ‖·‖` of `ℂ₂`, the completed algebraic closure of `ℚ₂` (a
perfectoid field of characteristic `0` and residue characteristic `2`).
Catalogue: nt-not-the-element-p-r. -/
noncomputable def padicComplexTwoAbs : AbsoluteValue ℂ_[2] ℝ := NormedField.toAbsoluteValue ℂ_[2]

/-- `|x| = ‖x‖` on `ℂ₂`.
Catalogue: nt-not-the-element-p-r. -/
theorem padicComplexTwoAbs_apply (x : ℂ_[2]) : padicComplexTwoAbs x = ‖x‖ := rfl

/-- `|p| = 1/p` in `ℂ_p`.
Catalogue: nt-not-the-element-p-r. -/
theorem norm_natCast_padicComplex (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [show (p : ℂ_[p]) = ((p : ℚ_[p]) : ℂ_[p]) by simp, PadicComplex.norm_extends', Padic.norm_p]

/-- `|2| = 1/2` in `ℂ₂`: the source's case `0 < |p| < 1`.
Catalogue: nt-not-the-element-p-r. -/
theorem padicComplexTwoAbs_two : padicComplexTwoAbs ((2 : ℕ) : ℂ_[2]) = 2⁻¹ := by
  rw [padicComplexTwoAbs_apply, norm_natCast_padicComplex 2]
  norm_num

/-- The source's choice of the elements `p^r ∈ K` for `K = ℂ₂`, `p = 2`: for each `r ∈ log Γ` an
element `2^r ∈ ℂ₂` with `|2^r| = |2|^r = 2^{-r}`. The source fixes the elements without further
constraint; here `2^r` is an `x ≠ 0` with `log_{|2|} |x| = r`, given by the definition of `log Γ`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, p. 22, prose.
Catalogue: nt-not-the-element-p-r. -/
noncomputable def rpowChoiceTwo : padicComplexTwoAbs.RpowChoice 2 where
  rpow r := Classical.choose r.2
  map_rpow r := by
    obtain ⟨hx, hxr⟩ := Classical.choose_spec r.2
    have b0 : 0 < padicComplexTwoAbs ((2 : ℕ) : ℂ_[2]) := by
      rw [padicComplexTwoAbs_two]; norm_num
    have b1 : padicComplexTwoAbs ((2 : ℕ) : ℂ_[2]) ≠ 1 := by
      rw [padicComplexTwoAbs_two]; norm_num
    conv_rhs => rw [← hxr]
    rw [Real.rpow_logb b0 b1 (padicComplexTwoAbs.pos_iff.2 hx)]

/-- Non-degeneracy of `rpowChoiceTwo`: every chosen `2^r` is nonzero.
Catalogue: nt-not-the-element-p-r. -/
theorem rpowChoiceTwo_ne_zero (r : padicComplexTwoAbs.logValueGroup 2) :
    rpowChoiceTwo r ≠ 0 := by
  intro h
  have := rpowChoiceTwo.map_rpow r
  rw [RpowChoice.coe_apply] at h
  rw [h, map_zero, padicComplexTwoAbs_two] at this
  exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2⁻¹) _).ne this

/-- Non-degeneracy of `rpowChoiceTwo`: `log Γ` of `ℂ₂` is not `0` (it contains `1`), so the
choice is not the junk case `|p| ∈ {0, 1}`.
Catalogue: nt-not-the-element-p-r. -/
theorem one_mem_logValueGroup_padicComplexTwo : (1 : ℝ) ∈ padicComplexTwoAbs.logValueGroup 2 :=
  one_mem_logValueGroup _ _ (by rw [padicComplexTwoAbs_two]; norm_num)
    (by rw [padicComplexTwoAbs_two]; norm_num)

end PadicComplexTwo

end AbsoluteValue


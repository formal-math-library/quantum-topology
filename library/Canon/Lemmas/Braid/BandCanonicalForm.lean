import Canon.Lemmas.Braid.DualThree
import Canon.Lemmas.Braid.ExponentSum

/-!
# The left-canonical form of a braid for the band generators

Facts on the left-canonical form of Birman, Ko and Lee that do not depend on how a form is
singled out: every braid has one, on at least two strands it has only one, and on at most one
strand it has no factors. They are followed by the forms of a few braids on three strands.

## Main results

* `Braid.exists_isLeftCanonicalForm_band`: every braid has a left-canonical form.
* `Braid.isLeftCanonicalForm_band_unique`: on `n ≥ 2` strands two forms of a braid agree.
* `Braid.choose_isLeftCanonicalForm_band_eq`, `Braid.dite_choose_isLeftCanonicalForm_band_eq`:
  so a form picked by choice is the given one.
* `Braid.DualThree.isLeftCanonicalForm_σ_zero_sq_mul_σ_one` and its neighbours: forms of
  braids on three strands.
* `Braid.DualThree.dualGarside_inv_conj_σ_one`: the conjugate of `σ 1` by the inverse of `δ`.
-/

namespace Braid

open Garside Garside.Summit BraidGroup

variable {n : ℕ}

/-- Every braid has a left-canonical form for the band generators and the element `δ`. On at
most one strand the braid group is trivial and the form has no factors. -/
theorem exists_isLeftCanonicalForm_band (W : BraidGroup n) :
    ∃ p : ℤ × List (BraidGroup n),
      IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W p.1 p.2 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have := subsingleton_of_le_one (n := n) (by omega)
    exact ⟨(0, []), by simp, List.IsChain.nil, Subsingleton.elim _ _⟩
  · exact ((dualSummitHyp n hn).existsUnique_isLeftCanonicalForm W).exists

/-- On at least two strands a braid has only one left-canonical form for the band generators
and the element `δ`. -/
theorem isLeftCanonicalForm_band_unique (hn : 2 ≤ n) {W : BraidGroup n} {u v : ℤ}
    {l m : List (BraidGroup n)}
    (h₁ : IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W u l)
    (h₂ : IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W v m) : u = v ∧ l = m :=
  Prod.mk.inj (((dualSummitHyp n hn).existsUnique_isLeftCanonicalForm W).unique
    (y₁ := (u, l)) (y₂ := (v, m)) h₁ h₂)

/-- On at most one strand a left-canonical form has no factors, the braid group being
trivial. -/
theorem eq_nil_of_isLeftCanonicalForm_band (hn : n ≤ 1) {W : BraidGroup n} {u : ℤ}
    {l : List (BraidGroup n)}
    (h : IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W u l) : l = [] := by
  have := subsingleton_of_le_one hn
  cases l with
  | nil => rfl
  | cons A l => exact absurd (Subsingleton.elim A 1) (h.1 A List.mem_cons_self).2.1

/-- On at least two strands a left-canonical form picked by choice is the given one. -/
theorem choose_isLeftCanonicalForm_band_eq (hn : 2 ≤ n) {W : BraidGroup n} {u : ℤ}
    {l : List (BraidGroup n)}
    (h : IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W u l)
    (hex : ∃ p : ℤ × List (BraidGroup n),
      IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W p.1 p.2) :
    hex.choose = (u, l) := by
  obtain ⟨h1, h2⟩ := isLeftCanonicalForm_band_unique hn hex.choose_spec h
  exact Prod.ext h1 h2

open Classical in
/-- On at least two strands, a definition by cases that takes a left-canonical form picked by
choice when the braid has one, and a default value otherwise, takes the given form. -/
theorem dite_choose_isLeftCanonicalForm_band_eq (hn : 2 ≤ n) {W : BraidGroup n} {u : ℤ}
    {l : List (BraidGroup n)}
    (h : IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W u l)
    (d : ℤ × List (BraidGroup n)) :
    (if hex : ∃ p : ℤ × List (BraidGroup n),
        IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W p.1 p.2 then hex.choose
      else d) = (u, l) := by
  rw [dif_pos ⟨(u, l), h⟩]
  exact choose_isLeftCanonicalForm_band_eq hn h _

/-- A power of the conjugation by `g` is the conjugation by the power of `g`. -/
theorem mulAut_conj_zpow_apply {G : Type*} [Group G] (g x : G) (k : ℤ) :
    (MulAut.conj g ^ k) x = g ^ k * x * (g ^ k)⁻¹ := by
  rw [← map_zpow, MulAut.conj_apply]

namespace DualThree

/-- The left-canonical form of `σ 0 * σ 1` on three strands has the two factors `σ 0` and
`σ 1`, since their product is not `δ = σ 1 * σ 0`. -/
theorem isLeftCanonicalForm_σ_zero_mul_σ_one :
    IsLeftCanonicalForm (bandGenerators 3) (dualGarside 3) ((σ 0 : BraidGroup 3) * σ 1) 0
      [σ 0, σ 1] := by
  have := isLeftCanonicalForm_of_chain 0 (l := [(σ 0 : BraidGroup 3), σ 1])
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact σ_mem_bandGenerators 0
      · exact σ_mem_bandGenerators 1)
    (List.IsChain.cons_cons (by rw [dualGarside_three]; exact σ_zero_mul_σ_one_ne)
      (List.IsChain.singleton _))
  simpa using this

/-- The left-canonical form of `σ 0 * σ 0 * σ 1` on three strands has the three factors `σ 0`,
`σ 0` and `σ 1`. -/
theorem isLeftCanonicalForm_σ_zero_sq_mul_σ_one :
    IsLeftCanonicalForm (bandGenerators 3) (dualGarside 3)
      ((σ 0 : BraidGroup 3) * σ 0 * σ 1) 0 [σ 0, σ 0, σ 1] := by
  have := isLeftCanonicalForm_of_chain 0 (l := [(σ 0 : BraidGroup 3), σ 0, σ 1])
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact σ_mem_bandGenerators 0
      · exact σ_mem_bandGenerators 0
      · exact σ_mem_bandGenerators 1)
    (List.IsChain.cons_cons
      (by rw [dualGarside_three]; exact fun h => σ_zero_ne_σ_one (mul_right_cancel h))
      (List.IsChain.cons_cons (by rw [dualGarside_three]; exact σ_zero_mul_σ_one_ne)
        (List.IsChain.singleton _)))
  simpa [mul_assoc] using this

/-- The left-canonical form of `δ ^ u * x` on three strands, for a band generator `x`, is
`δ ^ u` times the single factor `x`. -/
theorem isLeftCanonicalForm_dualGarside_zpow_mul (u : ℤ) {x : BraidGroup 3}
    (hx : x ∈ bandGenerators 3) :
    IsLeftCanonicalForm (bandGenerators 3) (dualGarside 3) (dualGarside 3 ^ u * x) u [x] := by
  have := isLeftCanonicalForm_of_chain u (l := [x])
    (fun y hy => by
      rw [List.mem_singleton.1 hy]
      exact hx)
    (List.IsChain.singleton _)
  simpa using this

/-- A band generator on three strands is its own left-canonical form, with exponent `0`. -/
theorem isLeftCanonicalForm_of_mem {x : BraidGroup 3} (hx : x ∈ bandGenerators 3) :
    IsLeftCanonicalForm (bandGenerators 3) (dualGarside 3) x 0 [x] := by
  simpa using isLeftCanonicalForm_dualGarside_zpow_mul 0 hx

/-- The band generator of the strands `2` and `0` belongs to the set of band generators. -/
theorem band_two_zero_mem : band (2 : Fin 3) 0 ∈ bandGenerators 3 :=
  ⟨2, 0, by decide, rfl⟩

/-- The conjugate of `σ 1` by the inverse of `δ` on three strands is the band generator of the
strands `2` and `0`. -/
theorem dualGarside_inv_conj_σ_one :
    (dualGarside 3)⁻¹ * (σ 1 : BraidGroup 3) * dualGarside 3 = band (2 : Fin 3) 0 := by
  have hb : (σ 0 : BraidGroup 3) * σ 1 * σ 0 = σ 1 * σ 0 * σ 1 :=
    σ_braid (i := (0 : Fin (3 - 1))) (j := (1 : Fin (3 - 1))) rfl
  rw [dualGarside_three, band_two_zero]
  calc (σ 1 * σ 0 : BraidGroup 3)⁻¹ * σ 1 * (σ 1 * σ 0)
      = (σ 0)⁻¹ * (σ 1 * σ 0 * σ 1) * (σ 1)⁻¹ := by group
    _ = (σ 0)⁻¹ * (σ 0 * σ 1 * σ 0) * (σ 1)⁻¹ := by rw [hb]
    _ = σ 1 * σ 0 * (σ 1)⁻¹ := by group

end DualThree

end Braid

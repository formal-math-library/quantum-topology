import Canon.Algebra.Group.Abelian.PowerMap
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Subring.Units
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Coprime.Lemmas

namespace PowerMapSanity

/-- On `ℤ/6ℤ` the `2`-multiplication map has image
`2ℤ₆ = {0, 2, 4}` and kernel `ℤ₆{2} = {0, 3}`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 6.38.
Catalogue: nt-def-multiplication-by-m-map. -/
theorem zsmulAddGroupHom_two_zmod_six (x : ZMod 6) :
    (x ∈ (zsmulAddGroupHom 2 : ZMod 6 →+ ZMod 6).range ↔ x = 0 ∨ x = 2 ∨ x = 4) ∧
      (x ∈ (zsmulAddGroupHom 2 : ZMod 6 →+ ZMod 6).ker ↔ x = 0 ∨ x = 3) := by
  simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, zsmulAddGroupHom_apply, two_zsmul]
  revert x
  decide

/-- The group `ℚ*` of nonzero rationals is the
internal direct product of `{±1}` and the subgroup of positive rationals.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §6.4, unnumbered
(prose after Theorem 6.25).
Catalogue: nt-def-internal-direct-product. -/
theorem rat_units_isInternalDirectProduct :
    (Subgroup.zpowers (-1 : ℚˣ)).IsInternalDirectProduct (Units.posSubgroup ℚ) ⊤ := by
  refine ⟨eq_bot_iff.2 fun u hu => ?_, eq_top_iff.2 fun u _ => ?_⟩
  · rw [Subgroup.mem_inf, Subgroup.mem_zpowers_iff, Units.mem_posSubgroup] at hu
    obtain ⟨⟨k, rfl⟩, hpos⟩ := hu
    rw [Subgroup.mem_bot]
    rcases Int.even_or_odd k with hk | hk
    · exact hk.neg_one_zpow
    · rw [hk.neg_one_zpow] at hpos
      norm_num at hpos
  · rcases lt_or_gt_of_ne (Units.ne_zero u) with h | h
    · refine Subgroup.mem_sup.2 ⟨-1, Subgroup.mem_zpowers _, -u, ?_, by rw [neg_one_mul, neg_neg]⟩
      rw [Units.mem_posSubgroup, Units.val_neg]
      exact neg_pos.2 h
    · exact Subgroup.mem_sup.2 ⟨1, one_mem _, u, h, one_mul u⟩

/-- Agreement for `nt-def-internal-direct-product`: the whole group is the internal direct product
of `H₁` and `H₂` exactly when `H₁` and `H₂` are complements in the lattice of subgroups.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §6.4, unnumbered
(prose after Theorem 6.25).
Catalogue: nt-def-internal-direct-product. -/
theorem isInternalDirectProduct_top_iff {G : Type*} [CommGroup G] (H₁ H₂ : Subgroup G) :
    H₁.IsInternalDirectProduct H₂ ⊤ ↔ IsCompl H₁ H₂ := by
  unfold Subgroup.IsInternalDirectProduct
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]

/-- Non-instance for `nt-def-internal-direct-product`: `ℤ = 2ℤ + 3ℤ`, but `ℤ` is not the internal
direct sum of `2ℤ` and `3ℤ`, since `6 ∈ 2ℤ ∩ 3ℤ`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §6.4, unnumbered
(prose after Theorem 6.25).
Catalogue: nt-def-internal-direct-product. -/
theorem not_isInternalDirectSum_two_three :
    (AddSubgroup.zmultiples (2 : ℤ) ⊔ AddSubgroup.zmultiples 3 = ⊤) ∧
      ¬(AddSubgroup.zmultiples (2 : ℤ)).IsInternalDirectSum (AddSubgroup.zmultiples 3) ⊤ := by
  refine ⟨eq_top_iff.2 fun x _ => AddSubgroup.mem_sup.2
    ⟨-(2 * x), Int.mem_zmultiples_iff.2 ⟨-x, by ring⟩, 3 * x, Int.mem_zmultiples_iff.2 ⟨x, rfl⟩,
      by ring⟩, ?_⟩
  rintro ⟨h, -⟩
  have h6 : (6 : ℤ) ∈ AddSubgroup.zmultiples (2 : ℤ) ⊓ AddSubgroup.zmultiples 3 :=
    AddSubgroup.mem_inf.2 ⟨Int.mem_zmultiples_iff.2 ⟨3, rfl⟩, Int.mem_zmultiples_iff.2 ⟨2, rfl⟩⟩
  rw [h, AddSubgroup.mem_bot] at h6
  norm_num at h6

/-- Degenerate case of `nt-def-internal-direct-product`: in `ℤ`, the zero subgroup is the internal
direct sum of the zero subgroup with itself (the target is `H₁ + H₂`, not the ambient group).
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §6.4, unnumbered
(prose after Theorem 6.25).
Catalogue: nt-def-internal-direct-product. -/
theorem isInternalDirectSum_bot_bot : (⊥ : AddSubgroup ℤ).IsInternalDirectSum ⊥ ⊥ :=
  ⟨by simp, by simp⟩

/-- `4 ≡ 2²` is a quadratic residue modulo `7` and `3` is
not.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Ch. 12 intro,
unnumbered (restated from §2.8).
Catalogue: nt-def-quadratic-residue. -/
theorem isQuadraticResidue_mod_seven :
    ZMod.IsQuadraticResidue 7 4 ∧ ¬ZMod.IsQuadraticResidue 7 3 := by
  simp only [ZMod.IsQuadraticResidue, Int.cast_ofNat]
  refine ⟨⟨IsUnit.of_mul_eq_one 2 (by decide), 2, by decide⟩, fun h => ?_⟩
  have h2 := h.2
  revert h2
  unfold IsSquare
  decide

/-- Agreement for `nt-def-quadratic-residue`: the imported `ZMod.IsQuadraticResidue n a` is
Shoup's condition `gcd(a, n) = 1` and `a ≡ b² (mod n)` for some integer `b`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Ch. 12 intro,
unnumbered (restated from §2.8).
Catalogue: nt-def-quadratic-residue. -/
theorem isQuadraticResidue_iff_gcd (n : ℕ) (a : ℤ) :
    ZMod.IsQuadraticResidue n a ↔ Int.gcd a n = 1 ∧ ∃ b : ℤ, a ≡ b ^ 2 [ZMOD n] := by
  unfold ZMod.IsQuadraticResidue
  rw [ZMod.coe_int_isUnit_iff_isCoprime, isCoprime_comm, Int.isCoprime_iff_gcd_eq_one]
  refine and_congr Iff.rfl ⟨fun ⟨r, hr⟩ => ?_, fun ⟨b, hb⟩ => ⟨b, ?_⟩⟩
  · obtain ⟨b, rfl⟩ := ZMod.intCast_surjective r
    exact ⟨b, (ZMod.intCast_eq_intCast_iff _ _ _).1 (by rw [hr, Int.cast_pow, sq])⟩
  · rw [(ZMod.intCast_eq_intCast_iff _ _ _).2 hb, Int.cast_pow, sq]

/-- `1` and `−1` are square roots of `1` modulo `n`, for
every `n` (in particular every odd `n`).
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §2.8, unnumbered
(prose, same sentence as the definition of quadratic residue).
Catalogue: nt-def-square-root-modulo-n. -/
theorem isSquareRoot_one (n : ℕ) : ZMod.IsSquareRoot n 1 1 ∧ ZMod.IsSquareRoot n 1 (-1) := by
  have h1 : ZMod.IsQuadraticResidue n 1 := ⟨by simp, by simp⟩
  exact ⟨⟨h1, by unfold Int.ModEq; norm_num⟩, ⟨h1, by unfold Int.ModEq; norm_num⟩⟩

/-- `nt-def-square-root-modulo-n` on a concrete modulus: `3` and `4` are square roots of `2`
modulo `7` (`9 ≡ 16 ≡ 2`), and `2` is not (`4 ≢ 2`).
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §2.8, unnumbered
(prose, same sentence as the definition of quadratic residue).
Catalogue: nt-def-square-root-modulo-n. -/
theorem isSquareRoot_two_mod_seven :
    ZMod.IsSquareRoot 7 2 3 ∧ ZMod.IsSquareRoot 7 2 4 ∧ ¬ZMod.IsSquareRoot 7 2 2 := by
  have h2 : ZMod.IsQuadraticResidue 7 2 := by
    simp only [ZMod.IsQuadraticResidue, Int.cast_ofNat]
    exact ⟨IsUnit.of_mul_eq_one 4 (by decide), 3, by decide⟩
  exact ⟨⟨h2, by decide⟩, ⟨h2, by decide⟩, fun h => absurd h.2 (by decide)⟩

/-- Non-instance for `nt-def-square-root-modulo-n`: `0 ≡ 0²` modulo `5`, but `0` is not a square
root of `0` modulo `5`, since `0` is not a quadratic residue (it is not prime to `5`).
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §2.8, unnumbered
(prose, same sentence as the definition of quadratic residue).
Catalogue: nt-def-square-root-modulo-n. -/
theorem not_isSquareRoot_zero_mod_five : ¬ZMod.IsSquareRoot 5 0 0 := by
  rintro ⟨⟨hu, -⟩, -⟩
  rw [Int.cast_zero, isUnit_zero_iff] at hu
  exact absurd hu (by decide)

/-- Characterisation of `nt-def-square-root-modulo-n` in `ℤ/nℤ`: `b` is a square root of `a`
modulo `n` exactly when the class of `b` is a unit of `ℤ/nℤ` whose square is the class of `a`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §2.8, unnumbered
(prose, same sentence as the definition of quadratic residue).
Catalogue: nt-def-square-root-modulo-n. -/
theorem isSquareRoot_iff (n : ℕ) (a b : ℤ) :
    ZMod.IsSquareRoot n a b ↔ IsUnit (b : ZMod n) ∧ (b : ZMod n) ^ 2 = a := by
  unfold ZMod.IsSquareRoot ZMod.IsQuadraticResidue
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow]
  constructor
  · rintro ⟨⟨hu, -⟩, h⟩
    rw [h, isUnit_pow_iff two_ne_zero] at hu
    exact ⟨hu, h.symm⟩
  · rintro ⟨hu, h⟩
    rw [← h]
    exact ⟨⟨hu.pow 2, b, sq _⟩, rfl⟩

end PowerMapSanity

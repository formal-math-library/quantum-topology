import Canon.Lemmas.AlgebraicTopology.ProjectiveSpace
import Canon.Lemmas.AlgebraicTopology.SteenrodSquare

/-!
# Steenrod squares of real projective spaces

On the real projective space `AlgebraicTopology.RealProjectiveSpace n`, the label cochains of
degree `1`, `2` and `3` are cocycles modulo 2, relative to a point or to the empty set, whose
classes are the powers `x`, `x²`, `x³` of the generator of the first cohomology, and the label
cochain of a degree `k` from `1` to `n` is not a coboundary.  The cup-`i` squares of the label
cochains give the values of the Steenrod squares `AlgebraicTopology.steenrodSq` on these
classes, in accordance with `Sqⁱ xᵏ = (k choose i) xᵏ⁺ⁱ`:

* `exists_steenrodSq_one_ne_zero`: `Sq¹ x = x² ≠ 0` for `n ≥ 2`;
* `exists_ne_zero_steenrodSq_one_eq_zero`: `x² ≠ 0` and `Sq¹ x² = 0` for `n ≥ 2`;
* `exists_steenrodSq_two_ne_zero`: `Sq² x² = x⁴ ≠ 0` for `n ≥ 4`;
* `exists_steenrodSq_one_three_ne_zero`: `Sq¹ x³ = x⁴ ≠ 0` for `n ≥ 4`;
* `exists_steenrodSq_two_three_ne_zero`: `Sq² x³ = x⁵ ≠ 0` for `n ≥ 5`;
* `exists_steenrodSq_one_one_eq_zero_and_two_one_ne_zero`: `Sq¹ Sq¹ x = 0` and
  `Sq² Sq¹ x = x⁴ ≠ 0` for `n ≥ 4`;
* `exists_steenrodSq_one_cupProduct`: the instance
  `Sq¹ (x ⌣ x²) = Sq¹ x ⌣ x² + x ⌣ Sq¹ x² = x⁴ ≠ 0` of the Cartan formula, for `n ≥ 4`.
-/

namespace AlgebraicTopology

namespace RealProjectiveSpace

variable {n : ℕ}

/-- On the real projective space of dimension `n ≥ 2`, relative to a point or to the empty set,
the Steenrod square `Sq¹` does not vanish on the first cohomology: `Sq¹ x = x² ≠ 0`. -/
theorem exists_steenrodSq_one_ne_zero (hn : 2 ≤ n) {S : Set (RealProjectiveSpace n)}
    (hS : S.Subsingleton) :
    ∃ c : relativeCohomology (ZMod 2) (RealProjectiveSpace n) (ZMod 2) S 1,
      steenrodSq 1 S (rfl : 1 + 1 = 2) c ≠ 0 := by
  refine ⟨Submodule.Quotient.mk ⟨_,
    (isQuotientCoveringMap_mk n).labelCochain_one_mem_relativeCocycles
      (signLabel n) signLabel_smul_sub hS⟩, ?_⟩
  rw [steenrodSq_mk, Ne, relativeCohomology.mk_eq_zero_iff]
  change cochainCupI 0 1 1 2 _ _ ∉ _
  rw [(isQuotientCoveringMap_mk n).cochainCupI_zero_labelCochain_one (signLabel n)
    signLabel_smul_sub]
  exact labelCochain_notMem_relativeCoboundaries hn S

/-- On the real projective space of dimension `n ≥ 2`, relative to a point or to the empty set,
there is a nonzero class of degree `2` on which the Steenrod square `Sq¹` vanishes: `x² ≠ 0` and
`Sq¹ x² = 0`. -/
theorem exists_ne_zero_steenrodSq_one_eq_zero (hn : 2 ≤ n) {S : Set (RealProjectiveSpace n)}
    (hS : S.Subsingleton) :
    ∃ c : relativeCohomology (ZMod 2) (RealProjectiveSpace n) (ZMod 2) S 2,
      c ≠ 0 ∧ steenrodSq 1 S (rfl : 2 + 1 = 3) c = 0 := by
  refine ⟨Submodule.Quotient.mk ⟨_,
    (isQuotientCoveringMap_mk n).labelCochain_two_mem_relativeCocycles
      (signLabel n) signLabel_smul_sub hS⟩, ?_, ?_⟩
  · rw [Ne, relativeCohomology.mk_eq_zero_iff]
    exact labelCochain_notMem_relativeCoboundaries hn S
  · rw [steenrodSq_mk, relativeCohomology.mk_eq_zero_iff]
    change cochainCupI 1 2 2 3 _ _ ∈ _
    rw [(isQuotientCoveringMap_mk n).cochainCupI_one_labelCochain_two (signLabel n)
      signLabel_smul_sub]
    exact Submodule.zero_mem _

/-- On the real projective space of dimension `n ≥ 4`, relative to a point or to the empty set,
the Steenrod square `Sq²` does not vanish on the second cohomology: `Sq² x² = x⁴ ≠ 0`. -/
theorem exists_steenrodSq_two_ne_zero (hn : 4 ≤ n) {S : Set (RealProjectiveSpace n)}
    (hS : S.Subsingleton) :
    ∃ c : relativeCohomology (ZMod 2) (RealProjectiveSpace n) (ZMod 2) S 2,
      steenrodSq 2 S (rfl : 2 + 2 = 4) c ≠ 0 := by
  refine ⟨Submodule.Quotient.mk ⟨_,
    (isQuotientCoveringMap_mk n).labelCochain_two_mem_relativeCocycles
      (signLabel n) signLabel_smul_sub hS⟩, ?_⟩
  rw [steenrodSq_mk, Ne, relativeCohomology.mk_eq_zero_iff]
  change cochainCupI 0 2 2 4 _ _ ∉ _
  rw [(isQuotientCoveringMap_mk n).cochainCupI_zero_labelCochain_two (signLabel n)
    signLabel_smul_sub]
  exact labelCochain_notMem_relativeCoboundaries hn S

/-- On the real projective space of dimension `n ≥ 4`, relative to a point or to the empty set,
the Steenrod square `Sq¹` does not vanish on the third cohomology: `Sq¹ x³ = x⁴ ≠ 0`. -/
theorem exists_steenrodSq_one_three_ne_zero (hn : 4 ≤ n) {S : Set (RealProjectiveSpace n)}
    (hS : S.Subsingleton) :
    ∃ c : relativeCohomology (ZMod 2) (RealProjectiveSpace n) (ZMod 2) S 3,
      steenrodSq 1 S (rfl : 3 + 1 = 4) c ≠ 0 := by
  refine ⟨Submodule.Quotient.mk ⟨_,
    (isQuotientCoveringMap_mk n).labelCochain_three_mem_relativeCocycles
      (signLabel n) signLabel_smul_sub hS⟩, ?_⟩
  rw [steenrodSq_mk, Ne, relativeCohomology.mk_eq_zero_iff]
  change cochainCupI 2 3 3 4 _ _ ∉ _
  rw [(isQuotientCoveringMap_mk n).cochainCupI_two_labelCochain_three (signLabel n)
    signLabel_smul_sub]
  exact labelCochain_notMem_relativeCoboundaries hn S

/-- On the real projective space of dimension `n ≥ 5`, relative to a point or to the empty set,
the Steenrod square `Sq²` does not vanish on the third cohomology: `Sq² x³ = x⁵ ≠ 0`. -/
theorem exists_steenrodSq_two_three_ne_zero (hn : 5 ≤ n) {S : Set (RealProjectiveSpace n)}
    (hS : S.Subsingleton) :
    ∃ c : relativeCohomology (ZMod 2) (RealProjectiveSpace n) (ZMod 2) S 3,
      steenrodSq 2 S (rfl : 3 + 2 = 5) c ≠ 0 := by
  refine ⟨Submodule.Quotient.mk ⟨_,
    (isQuotientCoveringMap_mk n).labelCochain_three_mem_relativeCocycles
      (signLabel n) signLabel_smul_sub hS⟩, ?_⟩
  rw [steenrodSq_mk, Ne, relativeCohomology.mk_eq_zero_iff]
  change cochainCupI 1 3 3 5 _ _ ∉ _
  rw [(isQuotientCoveringMap_mk n).cochainCupI_one_labelCochain_three (signLabel n)
    signLabel_smul_sub]
  exact labelCochain_notMem_relativeCoboundaries hn S

/-- On the real projective space of dimension `n ≥ 4`, relative to a point or to the empty set,
there is a class `x` of degree `1` with `Sq¹ Sq¹ x = 0` and `Sq² Sq¹ x ≠ 0`: `Sq¹ x = x²`,
`Sq¹ x² = 0` and `Sq² x² = x⁴ ≠ 0`. -/
theorem exists_steenrodSq_one_one_eq_zero_and_two_one_ne_zero (hn : 4 ≤ n)
    {S : Set (RealProjectiveSpace n)} (hS : S.Subsingleton) :
    ∃ c : relativeCohomology (ZMod 2) (RealProjectiveSpace n) (ZMod 2) S 1,
      steenrodSq 1 S (rfl : 2 + 1 = 3) (steenrodSq 1 S (rfl : 1 + 1 = 2) c) = 0 ∧
        steenrodSq 2 S (rfl : 2 + 2 = 4) (steenrodSq 1 S (rfl : 1 + 1 = 2) c) ≠ 0 := by
  have h12 : steenrodSq 1 S (rfl : 1 + 1 = 2) (Submodule.Quotient.mk ⟨_,
      (isQuotientCoveringMap_mk n).labelCochain_one_mem_relativeCocycles
        (signLabel n) signLabel_smul_sub hS⟩) =
      Submodule.Quotient.mk ⟨_,
        (isQuotientCoveringMap_mk n).labelCochain_two_mem_relativeCocycles
          (signLabel n) signLabel_smul_sub hS⟩ := by
    rw [steenrodSq_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext
      ((isQuotientCoveringMap_mk n).cochainCupI_zero_labelCochain_one (signLabel n)
        signLabel_smul_sub))
  refine ⟨Submodule.Quotient.mk ⟨_,
    (isQuotientCoveringMap_mk n).labelCochain_one_mem_relativeCocycles
      (signLabel n) signLabel_smul_sub hS⟩, ?_, ?_⟩
  · rw [h12, steenrodSq_mk, relativeCohomology.mk_eq_zero_iff]
    change cochainCupI 1 2 2 3 _ _ ∈ _
    rw [(isQuotientCoveringMap_mk n).cochainCupI_one_labelCochain_two (signLabel n)
      signLabel_smul_sub]
    exact Submodule.zero_mem _
  · rw [h12, steenrodSq_mk, Ne, relativeCohomology.mk_eq_zero_iff]
    change cochainCupI 0 2 2 4 _ _ ∉ _
    rw [(isQuotientCoveringMap_mk n).cochainCupI_zero_labelCochain_two (signLabel n)
      signLabel_smul_sub]
    exact labelCochain_notMem_relativeCoboundaries hn S

/-- **An instance of the Cartan formula.**  On the real projective space of dimension `n ≥ 4`,
relative to a point or to the empty set, there are classes `x`, `y` and `z` of the degrees `1`,
`2` and `3`, the powers of the generator, such that in the cohomology of the space `z` is the
cup product of `x` and `y`, and `Sq¹ z = Sq¹ x ⌣ y + x ⌣ Sq¹ y`, where `Sq¹ z ≠ 0`: both sides
are the fourth power of the generator. -/
theorem exists_steenrodSq_one_cupProduct (hn : 4 ≤ n) {S : Set (RealProjectiveSpace n)}
    (hS : S.Subsingleton) :
    ∃ (x : relativeCohomology (ZMod 2) (RealProjectiveSpace n) (ZMod 2) S 1)
      (y : relativeCohomology (ZMod 2) (RealProjectiveSpace n) (ZMod 2) S 2)
      (z : relativeCohomology (ZMod 2) (RealProjectiveSpace n) (ZMod 2) S 3),
      relativeCohomology.forget (ZMod 2) (RealProjectiveSpace n) (ZMod 2) S 3 z =
          cupProductB (LinearMap.mul (ZMod 2) (ZMod 2))
            (relativeCohomology.forget (ZMod 2) (RealProjectiveSpace n) (ZMod 2) S 1 x)
            (relativeCohomology.forget (ZMod 2) (RealProjectiveSpace n) (ZMod 2) S 2 y) ∧
        relativeCohomology.forget (ZMod 2) (RealProjectiveSpace n) (ZMod 2) S 4
            (steenrodSq 1 S (rfl : 3 + 1 = 4) z) =
          cupProductB (LinearMap.mul (ZMod 2) (ZMod 2))
              (relativeCohomology.forget (ZMod 2) (RealProjectiveSpace n) (ZMod 2) S 2
                (steenrodSq 1 S (rfl : 1 + 1 = 2) x))
              (relativeCohomology.forget (ZMod 2) (RealProjectiveSpace n) (ZMod 2) S 2 y) +
            cupProductB (LinearMap.mul (ZMod 2) (ZMod 2))
              (relativeCohomology.forget (ZMod 2) (RealProjectiveSpace n) (ZMod 2) S 1 x)
              (relativeCohomology.forget (ZMod 2) (RealProjectiveSpace n) (ZMod 2) S 3
                (steenrodSq 1 S (rfl : 2 + 1 = 3) y)) ∧
        steenrodSq 1 S (rfl : 3 + 1 = 4) z ≠ 0 := by
  have h12 : steenrodSq 1 S (rfl : 1 + 1 = 2) (Submodule.Quotient.mk ⟨_,
      (isQuotientCoveringMap_mk n).labelCochain_one_mem_relativeCocycles
        (signLabel n) signLabel_smul_sub hS⟩) =
      Submodule.Quotient.mk ⟨_,
        (isQuotientCoveringMap_mk n).labelCochain_two_mem_relativeCocycles
          (signLabel n) signLabel_smul_sub hS⟩ := by
    rw [steenrodSq_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext
      ((isQuotientCoveringMap_mk n).cochainCupI_zero_labelCochain_one (signLabel n)
        signLabel_smul_sub))
  have h23 : steenrodSq 1 S (rfl : 2 + 1 = 3) (Submodule.Quotient.mk ⟨_,
      (isQuotientCoveringMap_mk n).labelCochain_two_mem_relativeCocycles
        (signLabel n) signLabel_smul_sub hS⟩) = 0 := by
    rw [steenrodSq_mk, relativeCohomology.mk_eq_zero_iff]
    change cochainCupI 1 2 2 3 _ _ ∈ _
    rw [(isQuotientCoveringMap_mk n).cochainCupI_one_labelCochain_two (signLabel n)
      signLabel_smul_sub]
    exact Submodule.zero_mem _
  refine ⟨Submodule.Quotient.mk ⟨_,
    (isQuotientCoveringMap_mk n).labelCochain_one_mem_relativeCocycles
      (signLabel n) signLabel_smul_sub hS⟩, Submodule.Quotient.mk ⟨_,
    (isQuotientCoveringMap_mk n).labelCochain_two_mem_relativeCocycles
      (signLabel n) signLabel_smul_sub hS⟩, Submodule.Quotient.mk ⟨_,
    (isQuotientCoveringMap_mk n).labelCochain_three_mem_relativeCocycles
      (signLabel n) signLabel_smul_sub hS⟩, ?_, ?_, ?_⟩
  · refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    change _ = cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 1 2 _ _
    rw [← cochainCupI_zero_eq_cochainCup]
    exact ((isQuotientCoveringMap_mk n).cochainCupI_zero_labelCochain_one_two (signLabel n)
      signLabel_smul_sub).symm
  · rw [h12, h23, map_zero, map_zero, add_zero, steenrodSq_mk]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    change cochainCupI 2 3 3 4 _ _ = cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 _ _
    rw [← cochainCupI_zero_eq_cochainCup,
      (isQuotientCoveringMap_mk n).cochainCupI_two_labelCochain_three (signLabel n)
        signLabel_smul_sub]
    exact ((isQuotientCoveringMap_mk n).cochainCupI_zero_labelCochain_two (signLabel n)
      signLabel_smul_sub).symm
  · rw [steenrodSq_mk, Ne, relativeCohomology.mk_eq_zero_iff]
    change cochainCupI 2 3 3 4 _ _ ∉ _
    rw [(isQuotientCoveringMap_mk n).cochainCupI_two_labelCochain_three (signLabel n)
      signLabel_smul_sub]
    exact labelCochain_notMem_relativeCoboundaries hn S

end RealProjectiveSpace

end AlgebraicTopology

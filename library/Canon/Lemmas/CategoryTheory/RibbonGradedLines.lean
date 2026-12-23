import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Canon.Lemmas.CategoryTheory.BraidedGradedLines

/-!
# Ribbon structures on graded lines

Three small ribbon categories over `ℂ`, on the graded lines of
`Canon.Lemmas.CategoryTheory.BraidedGradedLines`:

* `RibbonLines.quadratic`: `ℤ`-graded lines with the braiding `2 ^ (a c)` and the twist
  `2 ^ (a a)`, where every line has dimension `1`;
* `RibbonLines.superTrivial`: super lines with the trivial twist, where the odd line has
  dimension `-1`;
* `RibbonLines.superParity`: super lines with the twist `-1` on the odd line, where it has
  dimension `1`.

None of them is a global instance.
-/

noncomputable section

namespace CategoryTheory.RibbonLines

open MonoidalCategory RibbonBalancedSanity RibbonCategory

/-- The twist `2 ^ (a a)` on `ℤ`-graded lines with the braiding `2 ^ (a c)`. -/
@[instance_reducible] def quadratic : RibbonCategory (Ln ℤ) where
  twist := twZ (fun x => (2 : ℂ) ^ (x * x)) (fun _ => zpow_ne_zero _ h2)
  twist_naturality f := hom_ext (by
    rcases deg_cases f with h | h
    · subst h; exact mul_comm _ _
    · simp [h])
  twist_tensor X Y := hom_ext (by
    show (2 : ℂ) ^ ((X.as + Y.as) * (X.as + Y.as)) = 2 ^ (X.as * Y.as) *
      (2 ^ (Y.as * X.as) * (2 ^ (X.as * X.as) * 2 ^ (Y.as * Y.as)))
    simp only [← zpow_add₀ h2]
    congr 1
    ring)
  twist_rightDual X := hom_ext (by
    rw [v_rightAdjointMate]
    show (2 : ℂ) ^ (-X.as * -X.as) = 2 ^ (X.as * X.as)
    rw [neg_mul_neg])

/-- The trivial twist on super lines. -/
@[instance_reducible] def superTrivial : RibbonCategory (Ln (ZMod 2)) where
  twist X := Iso.refl X
  twist_naturality f := by simp
  twist_tensor X Y := hom_ext (by
    show (1 : ℂ) = (sz X.as Y.as : ℂ) * ((sz Y.as X.as : ℂ) * (1 * 1))
    rw [mul_one, mul_one, ← Int.cast_mul, sz_symm, Int.cast_one])
  twist_rightDual X := by simp [rightAdjointMate_id]

/-- The super sign of a degree with itself is multiplicative up to the double braiding. -/
theorem sz_self_add : ∀ x y : ZMod 2,
    sz (x + y) (x + y) = sz x y * (sz y x * (sz x x * sz y y)) := by decide

/-- The super sign of a degree with itself is unchanged by negation. -/
theorem sz_neg_neg : ∀ x : ZMod 2, sz (-x) (-x) = sz x x := by decide

/-- The twist of a super line by the sign of its degree. -/
def parityIso (X : Ln (ZMod 2)) : X ≅ X :=
  ⟨ofEq rfl (sz X.as X.as : ℂ), ofEq rfl (sz X.as X.as : ℂ)⁻¹,
    hom_ext (mul_inv_cancel₀ (Int.cast_ne_zero.2 (sz_ne_zero _ _))),
    hom_ext (inv_mul_cancel₀ (Int.cast_ne_zero.2 (sz_ne_zero _ _)))⟩

/-- The parity twist on super lines. -/
@[instance_reducible] def superParity : RibbonCategory (Ln (ZMod 2)) where
  twist := parityIso
  twist_naturality f := hom_ext (by
    rcases deg_cases f with h | h
    · subst h; exact mul_comm _ _
    · simp [h])
  twist_tensor X Y := hom_ext (by
    show (sz (X.as + Y.as) (X.as + Y.as) : ℂ) =
      (sz X.as Y.as : ℂ) * ((sz Y.as X.as : ℂ) * ((sz X.as X.as : ℂ) * (sz Y.as Y.as : ℂ)))
    rw [sz_self_add, Int.cast_mul, Int.cast_mul, Int.cast_mul])
  twist_rightDual X := hom_ext (by
    rw [v_rightAdjointMate]
    show (sz (-X.as) (-X.as) : ℂ) = (sz X.as X.as : ℂ)
    rw [sz_neg_neg])

/-- The scalar of an endomorphism of the unit of graded lines is its scalar as a morphism. -/
theorem scalar_eq_v {G : Type} [AddCommGroup G] (f : 𝟙_ (Ln G) ⟶ 𝟙_ (Ln G)) :
    IsAbsolutelySimple.scalar ℂ f = v f := by
  have h := congrArg v (Classical.choose_spec
    (IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (X := 𝟙_ (Ln G)) f))
  rw [Algebra.algebraMap_eq_smul_one] at h
  exact (mul_one _).symm.trans h

section Quadratic

attribute [local instance] quadratic

/-- The twist of the line of degree `a` is `2 ^ (a a)`. -/
theorem v_twist_quadratic (X : Ln ℤ) :
    v (BalancedCategory.twist X).hom = (2 : ℂ) ^ (X.as * X.as) := rfl

/-- For the quadratic twist the canonical pivotal map has scalar `1`. -/
theorem v_canonicalPivotal_quadratic (X : Ln ℤ) : v (canonicalPivotal X) = 1 := by
  simp only [canonicalPivotal, v_comp, v_whiskerLeft, v_whiskerRight, v_rightUnitor_inv,
    v_leftUnitor_hom, v_associator_inv, v_coev_right, v_ev_right, v_braidingZ, v_twist_quadratic,
    rightDual_as, one_mul, mul_one]
  rw [← zpow_add₀ h2, mul_neg, add_neg_cancel, zpow_zero]

/-- For the quadratic twist every line has quantum dimension `1`. -/
theorem qdim_quadratic (X : Ln ℤ) : qdim ℂ X = 1 := by
  rw [qdim, scalar_eq_v, ← v_canonicalPivotal_quadratic X]
  simp only [dim, v_comp, v_whiskerRight, v_coev_right, v_ev_right, one_mul, mul_one]

end Quadratic

section Trivial

attribute [local instance] superTrivial

/-- For the trivial twist on super lines the canonical pivotal map is the sign `sz a (-a)`. -/
theorem v_canonicalPivotal_superTrivial (X : Ln (ZMod 2)) :
    v (canonicalPivotal X) = (sz X.as (-X.as) : ℂ) := by
  have ht : v (BalancedCategory.twist X).hom = 1 := rfl
  simp only [canonicalPivotal, v_comp, v_whiskerLeft, v_whiskerRight, v_rightUnitor_inv,
    v_leftUnitor_hom, v_associator_inv, v_coev_right, v_ev_right, v_braidingS, ht,
    rightDual_as, one_mul, mul_one]

/-- For the trivial twist on super lines the dimension of a line is the sign `sz a (-a)`. -/
theorem qdim_superTrivial (X : Ln (ZMod 2)) : qdim ℂ X = (sz X.as (-X.as) : ℂ) := by
  rw [qdim, scalar_eq_v, ← v_canonicalPivotal_superTrivial X]
  simp only [dim, v_comp, v_whiskerRight, v_coev_right, v_ev_right, one_mul, mul_one]

end Trivial

section Parity

attribute [local instance] superParity

/-- The parity twist of the line of degree `a` is the sign `sz a a`. -/
theorem v_twist_superParity (X : Ln (ZMod 2)) :
    v (BalancedCategory.twist X).hom = (sz X.as X.as : ℂ) := rfl

/-- For the parity twist every super line has quantum dimension `1`. -/
theorem qdim_superParity (X : Ln (ZMod 2)) : qdim ℂ X = 1 := by
  have h : ∀ x : ZMod 2, sz x x * sz x (-x) = 1 := by decide
  rw [qdim, scalar_eq_v]
  simp only [dim, canonicalPivotal, v_comp, v_whiskerLeft, v_whiskerRight, v_rightUnitor_inv,
    v_leftUnitor_hom, v_associator_inv, v_coev_right, v_ev_right, v_braidingS,
    v_twist_superParity, rightDual_as, one_mul, mul_one]
  rw [← Int.cast_mul, h, Int.cast_one]

end Parity

end CategoryTheory.RibbonLines

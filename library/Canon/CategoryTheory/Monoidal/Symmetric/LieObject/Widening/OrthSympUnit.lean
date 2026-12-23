import Canon.CategoryTheory.Monoidal.Symmetric.LieObject
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

open CategoryTheory MonoidalCategory Limits

namespace OrthSympWidening

/-- The ring `F₂ × F₂`: commutative, of characteristic `2`, not a field. -/
abbrev R : Type := ZMod 2 × ZMod 2

/-- The unit object of `ModuleCat R` is its own right dual; the identity as a form `𝟙 ≅ 𝟙ᘁ`. -/
abbrev B : 𝟙_ (ModuleCat.{0} R) ≅ (𝟙_ (ModuleCat.{0} R))ᘁ := Iso.refl _

/-- The symmetry of the unit object with itself is the identity. -/
theorem braiding_unit :
    (β_ (𝟙_ (ModuleCat.{0} R)) (𝟙_ (ModuleCat.{0} R))).hom = 𝟙 _ := by
  rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]

/-- Every morphism of `R`-modules is its own negative: `f + f = 0`, as `2 = 0` in `R`. -/
theorem add_self_eq_zero {X Y : ModuleCat.{0} R} (f : X ⟶ Y) : f + f = 0 := by
  ext x
  simp only [ModuleCat.hom_add, ModuleCat.hom_zero, LinearMap.add_apply, LinearMap.zero_apply]
  rw [← two_smul R (f.hom x)]
  have h : (2 : R) = 0 := by decide
  rw [h, zero_smul]

/-- The identity form on the unit is symmetric: the hypothesis of `orthogonalLieAlgebra`. -/
theorem form_symm :
    (β_ (𝟙_ (ModuleCat.{0} R)) (𝟙_ (ModuleCat.{0} R))).hom ≫ B.hom ▷ 𝟙_ (ModuleCat.{0} R) ≫
      ε_ (𝟙_ (ModuleCat.{0} R)) (𝟙_ (ModuleCat.{0} R))ᘁ =
      B.hom ▷ 𝟙_ (ModuleCat.{0} R) ≫ ε_ (𝟙_ (ModuleCat.{0} R)) (𝟙_ (ModuleCat.{0} R))ᘁ := by
  rw [braiding_unit, Category.id_comp]

/-- The identity form on the unit is also skew, `2 = 0` in `R`: the hypothesis of
`symplecticLieAlgebra`. -/
theorem form_skew :
    (β_ (𝟙_ (ModuleCat.{0} R)) (𝟙_ (ModuleCat.{0} R))).hom ≫ B.hom ▷ 𝟙_ (ModuleCat.{0} R) ≫
      ε_ (𝟙_ (ModuleCat.{0} R)) (𝟙_ (ModuleCat.{0} R))ᘁ =
      -(B.hom ▷ 𝟙_ (ModuleCat.{0} R) ≫ ε_ (𝟙_ (ModuleCat.{0} R)) (𝟙_ (ModuleCat.{0} R))ᘁ) := by
  rw [braiding_unit, Category.id_comp]
  exact eq_neg_of_add_eq_zero_left (add_self_eq_zero _)

/-- The module's orthogonal Lie algebra of the unit of `ModuleCat R` with the identity form is
all of `gl(𝟙)`: `𝟙 + c = 2 · 𝟙 = 0` on `𝟙 ⊗ 𝟙`. -/
theorem orthogonalLieAlgebra_unit :
    orthogonalLieAlgebra (𝟙_ (ModuleCat.{0} R)) B form_symm = ⊤ := by
  unfold orthogonalLieAlgebra
  have h : 𝟙_ (ModuleCat.{0} R) ◁ B.inv ≫
      (𝟙 (𝟙_ (ModuleCat.{0} R) ⊗ 𝟙_ (ModuleCat.{0} R)) +
        (β_ (𝟙_ (ModuleCat.{0} R)) (𝟙_ (ModuleCat.{0} R))).hom) = 0 := by
    rw [braiding_unit, add_self_eq_zero, comp_zero]
  simp only [h, kernelSubobject_zero]

/-- The module's symplectic Lie algebra of the unit of `ModuleCat R` with the identity form is
all of `gl(𝟙)`: `𝟙 - c = 0` on `𝟙 ⊗ 𝟙`. -/
theorem symplecticLieAlgebra_unit :
    symplecticLieAlgebra (𝟙_ (ModuleCat.{0} R)) B form_skew = ⊤ := by
  unfold symplecticLieAlgebra
  have h : 𝟙_ (ModuleCat.{0} R) ◁ B.inv ≫
      (𝟙 (𝟙_ (ModuleCat.{0} R) ⊗ 𝟙_ (ModuleCat.{0} R)) -
        (β_ (𝟙_ (ModuleCat.{0} R)) (𝟙_ (ModuleCat.{0} R))).hom) = 0 := by
    rw [braiding_unit, sub_self, comp_zero]
  simp only [h, kernelSubobject_zero]

/-- The source's standing assumption fails over `R = F₂ × F₂`: in a tensor category over a
field every non-zero endomorphism of the unit object is invertible, while in `ModuleCat R` the
endomorphism `(1, 0) · 𝟙` of the unit `R` is non-zero and not an isomorphism (it kills
`(0, 1)`). -/
theorem unit_endomorphism_not_invertible :
    ¬ ∀ f : 𝟙_ (ModuleCat.{0} R) ⟶ 𝟙_ (ModuleCat.{0} R), f ≠ 0 → IsIso f := by
  intro h
  have hne : ((1, 0) : R) • 𝟙 (𝟙_ (ModuleCat.{0} R)) ≠ 0 := by
    intro e
    have := congrArg (fun f : 𝟙_ (ModuleCat.{0} R) ⟶ 𝟙_ (ModuleCat.{0} R) =>
      f.hom ((1, 1) : R)) e
    change ((1, 0) : R) * (1, 1) = 0 at this
    exact absurd this (by decide)
  have hi := h _ hne
  have hinj := (ModuleCat.mono_iff_injective (((1, 0) : R) • 𝟙 (𝟙_ (ModuleCat.{0} R)))).1
    inferInstance
  have e : ((0, 1) : R) = 0 := hinj (by
    change ((1, 0) : R) * (0, 1) = ((1, 0) : R) * 0
    decide)
  exact absurd e (by decide)

end OrthSympWidening

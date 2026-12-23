import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.FreeComparison
import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.FreeFactsBare

noncomputable section

universe v₁ u₁

open CategoryTheory MonoidalCategory CategoryTheory.MonObj

namespace CategoryTheory.CentralCommAlgebra

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (𝔸 : CentralCommAlgebra D)

/-- The inverse half-braiding of a tensor product (`HalfBraiding.monoidal`). -/
theorem β_inv_tensor (X Y : D) : (𝔸.obj.2.β (X ⊗ Y)).inv = (α_ X Y 𝔸.obj.1).hom ≫
    X ◁ (𝔸.obj.2.β Y).inv ≫ (α_ X 𝔸.obj.1 Y).inv ≫ (𝔸.obj.2.β X).inv ▷ Y ≫
      (α_ 𝔸.obj.1 X Y).hom :=
  Iso.inv_ext (by
    simp only [HalfBraiding.monoidal, Category.assoc, Iso.inv_hom_id_assoc,
      whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc,
      Iso.inv_hom_id])

/-- The inverse half-braiding and the product of `A` (`μ` is central). -/
theorem β_inv_mul (U : D) : U ◁ μ[𝔸.obj.1] ≫ (𝔸.obj.2.β U).inv = (α_ U 𝔸.obj.1 𝔸.obj.1).inv ≫
    (𝔸.obj.2.β U).inv ▷ 𝔸.obj.1 ≫ (α_ 𝔸.obj.1 U 𝔸.obj.1).hom ≫ 𝔸.obj.1 ◁ (𝔸.obj.2.β U).inv ≫
      (α_ 𝔸.obj.1 𝔸.obj.1 U).inv ≫ μ[𝔸.obj.1] ▷ U := by
  rw [Iso.comp_inv_eq]
  simp only [Category.assoc]
  rw [𝔸.mul_central]
  simp only [Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc,
    inv_hom_whiskerRight_assoc]

/-- The inverse half-braiding and the unit of `A` (`η` is central). -/
theorem β_inv_one (U : D) : U ◁ η[𝔸.obj.1] ≫ (𝔸.obj.2.β U).inv =
    (ρ_ U).hom ≫ (λ_ U).inv ≫ η[𝔸.obj.1] ▷ U := by
  rw [Iso.comp_inv_eq]
  simp only [Category.assoc]
  rw [𝔸.one_central]
  simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

/-- The inverse half-braiding with the unit object. -/
theorem β_inv_unit : (𝔸.obj.2.β (𝟙_ D)).inv = (λ_ 𝔸.obj.1).hom ≫ (ρ_ 𝔸.obj.1).inv := by
  have h : (𝔸.obj.2.β (𝟙_ D)).hom = (ρ_ 𝔸.obj.1).hom ≫ (λ_ 𝔸.obj.1).inv := by
    have h0 := congrArg Center.Hom.f (braiding_tensorUnit_right 𝔸.obj)
    simp only [Center.comp_f, Center.rightUnitor_hom_f, Center.leftUnitor_inv_f] at h0
    exact h0
  exact Iso.inv_ext (by rw [h]; simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id])

/-- PROVED: the five identities of the free relative tensor product. -/
theorem freeFacts : 𝔸.FreeFacts :=
  { nu_natural_right := fun X _ _ h =>
      FreeFactsBare.nuB'_natural_right (A := 𝔸.obj.1) (b := fun U => (𝔸.obj.2.β U).inv)
        (htens := 𝔸.β_inv_tensor) (hcomm := 𝔸.mul_comm) (hmul := 𝔸.β_inv_mul) X.obj _ _ h.hom
    nu_assoc := fun X₁ X₂ X₃ =>
      FreeFactsBare.nuB'_assoc (A := 𝔸.obj.1) (b := fun U => (𝔸.obj.2.β U).inv)
        (htens := 𝔸.β_inv_tensor) (hcomm := 𝔸.mul_comm) (hmul := 𝔸.β_inv_mul)
        X₁.obj X₂.obj X₃.obj
    nu_leftUnit := fun X =>
      FreeFactsBare.nuB'_leftUnit (A := 𝔸.obj.1) (b := fun U => (𝔸.obj.2.β U).inv)
        𝔸.β_inv_tensor 𝔸.mul_comm 𝔸.β_inv_unit X.obj
    nu_rightUnit := fun X =>
      FreeFactsBare.nuB'_rightUnit (A := 𝔸.obj.1) (b := fun U => (𝔸.obj.2.β U).inv)
        𝔸.β_inv_tensor 𝔸.mul_comm 𝔸.β_inv_one X.obj
    smul_nu := fun X Y =>
      FreeFactsBare.smul_nuB' (A := 𝔸.obj.1) (b := fun U => (𝔸.obj.2.β U).inv)
        𝔸.β_inv_tensor 𝔸.mul_comm X.obj Y.obj }

end CategoryTheory.CentralCommAlgebra

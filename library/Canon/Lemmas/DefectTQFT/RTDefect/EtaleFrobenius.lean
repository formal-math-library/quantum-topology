import Canon.Lemmas.DefectTQFT.RTDefect.TensorFrobenius
import Canon.Lemmas.DefectTQFT.Walls.FrobeniusOfForm
import Canon.Lemmas.TensorCat.CondensationDim.AlgebraDim

/-!
# The Δ-separable symmetric structure of a connected étale algebra

A connected étale algebra of a ribbon fusion category on which the twist is trivial carries a
Frobenius structure with the same algebra that is Δ-separable symmetric; its counit takes the
value `dim A` on the unit.

* `DefectTQFT.exists_deltaSeparableSymmetric_of_isCondensable`.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj ComonObj

namespace DefectTQFT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [TensorCat.IsFusion k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {A : C} [MonObj A]

/-- For the form of a connected étale algebra one zigzag identity with a copairing gives the
other. -/
theorem zigzag_right_of_isCondensable (hA : TensorCat.IsCondensable k A) {e : A ⟶ 𝟙_ C}
    (he : η[A] ≫ e = 𝟙 (𝟙_ C)) {c : 𝟙_ C ⟶ A ⊗ A}
    (h : (λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ e) ≫ (ρ_ A).hom = 𝟙 A) :
    (ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ (μ[A] ≫ e) ▷ A ≫ (λ_ A).hom = 𝟙 A := by
  rw [← sub_eq_zero]
  refine hA.eq_zero_of_comp_mul_comp he ?_
  rw [show ∀ f g : A ⟶ A, (f - g) ▷ A = f ▷ A - g ▷ A from fun f g =>
    (MonoidalCategory.tensorRight A).map_sub (f := f) (g := g), Preadditive.sub_comp,
    sub_eq_zero,
    MonoidalCategory.id_whiskerRight, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ A ◁ c ▷ A ⊗≫ ((μ[A] ≫ e) ▷ (A ⊗ A) ≫ 𝟙_ C ◁ (μ[A] ≫ e)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ ((λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ e) ≫ (ρ_ A).hom) ⊗≫
          (μ[A] ≫ e) := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [h]; monoidal

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A connected étale algebra of a ribbon fusion category with trivial twist has a Δ-separable
symmetric Frobenius structure with the same algebra, with `η ≫ ε = dim A`. -/
theorem exists_deltaSeparableSymmetric_of_isCondensable (hθ : TensorCat.IsRibbon θ)
    (hA : TensorCat.IsCondensable k A) (hθA : θ.hom.app A = 𝟙 A) :
    ∃ F : FrobeniusObj A, F.toMonObj = ‹MonObj A› ∧
      (letI := F
       letI := TensorCat.twistPivotal θ hθ.1
       TensorCat.IsDeltaSeparableSymmetric A ∧
        η[A] ≫ ε[A] = TensorCat.ribbonScalarDim k θ A • 𝟙 (𝟙_ C)) := by
  have := hA.1
  obtain ⟨e, he⟩ := hA.exists_counit
  obtain ⟨κ, d, hd, hκ, -, hzig⟩ := hA.exists_copairing he
  rw [hA.ribbonScalarDim_eq hθA he hκ hzig]
  have hl : (λ_ A).inv ≫ κ ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ e) ≫ (ρ_ A).hom = 𝟙 A := by
    rw [reassoc_of% hzig, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id]
  have hr := zigzag_right_of_isCondensable hA he hl
  have h : Walls.FormCopairing A (d • e) (d⁻¹ • κ) :=
    { zigzag_right := by
        simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
          Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hd, one_smul]
        exact hr
      zigzag_left := by
        simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
          Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hd, one_smul]
        exact hl }
  let F : FrobeniusObj A := h.frobenius
  refine ⟨F, rfl, (isDeltaSeparableSymmetric_iff hθ A).2 ⟨?_, ?_⟩, ?_⟩
  · change ((λ_ A).inv ≫ (d⁻¹ • κ) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ≫ μ[A] = 𝟙 A
    simp only [Category.assoc, ← MonObj.mul_assoc, ← comp_whiskerRight_assoc, Linear.smul_comp, hκ,
      smul_smul, inv_mul_cancel₀ hd, one_smul]
    rw [MonObj.one_mul, Iso.inv_hom_id]
  · change (β_ A A).hom ≫ θ.hom.app A ▷ A ≫ μ[A] ≫ (d • e) = μ[A] ≫ (d • e)
    rw [hθA]
    erw [id_whiskerRight, Category.id_comp]
    rw [IsCommMonObj.mul_comm_assoc]
  · change η[A] ≫ (d • e) = d • 𝟙 (𝟙_ C)
    rw [Linear.comp_smul, he]

end DefectTQFT

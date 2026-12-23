/-
The window element of a form on an algebra, and rescaling by it.
-/
import Canon.Lemmas.DefectTQFT.Walls.FrobeniusOfForm
import Canon.Lemmas.DefectTQFT.Walls.SymmetricForm
import Canon.TensorCat.SeparableAlgebra

/-!
# The window of a symmetric form

For an algebra with a form and its copairing `c` the window `c ≫ μ` is central.  If it has a
central inverse, the form can be rescaled so that the window becomes the unit, and the Frobenius
algebra is then Δ-separable.  For a separable algebra with a symmetric form in a spherical
category the form vanishes on every central element that kills the window.

* `DefectTQFT.Walls.FormCopairing.window_central`.
* `DefectTQFT.Walls.exists_deltaSeparableSymmetric_of_form`.
* `DefectTQFT.Walls.FormCopairing.comp_form_eq_zero_of_window`.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj ComonObj PivotalCategoryB

namespace DefectTQFT.Walls

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- Multiplication on the left by an element. -/
abbrev leftMul (z : 𝟙_ C ⟶ A) : A ⟶ A := (λ_ A).inv ≫ z ▷ A ≫ μ[A]

/-- Multiplication on the right by an element. -/
abbrev rightMul (z : 𝟙_ C ⟶ A) : A ⟶ A := (ρ_ A).inv ≫ A ◁ z ≫ μ[A]

/-- An element is central when multiplying by it on either side is the same. -/
def IsCentralElement (z : 𝟙_ C ⟶ A) : Prop := leftMul z = rightMul z

/-- A product followed by a left multiplication. -/
theorem mul_comp_leftMul (z : 𝟙_ C ⟶ A) : μ[A] ≫ leftMul z = leftMul z ▷ A ≫ μ[A] := by
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ μ[A] ≫ z ▷ A) ⊗≫ μ[A] := by monoidal
    _ = 𝟙 _ ⊗≫ z ▷ (A ⊗ A) ⊗≫ ((α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A]) := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [← MonObj.mul_assoc]; monoidal

/-- A product followed by a right multiplication. -/
theorem mul_comp_rightMul (z : 𝟙_ C ⟶ A) : μ[A] ≫ rightMul z = A ◁ rightMul z ≫ μ[A] := by
  calc _ = 𝟙 _ ⊗≫ (μ[A] ▷ 𝟙_ C ≫ A ◁ z) ⊗≫ μ[A] := by monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ A) ◁ z ⊗≫ (μ[A] ▷ A ≫ μ[A]) := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [MonObj.mul_assoc]; monoidal

/-- The unit followed by a left multiplication is the element. -/
theorem one_comp_leftMul (z : 𝟙_ C ⟶ A) : η[A] ≫ leftMul z = z := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, MonObj.mul_one,
    rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]

/-- Multiplication by the unit is the identity. -/
theorem leftMul_one : leftMul η[A] = 𝟙 A := by
  rw [leftMul, MonObj.one_mul, Iso.inv_hom_id]

/-- Multiplying an element by an element on either side. -/
theorem comp_leftMul_eq_comp_rightMul (a z : 𝟙_ C ⟶ A) :
    a ≫ leftMul z = z ≫ rightMul a := by
  rw [leftUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc, unitors_inv_equal,
    whisker_exchange_assoc]

/-- A left and a right multiplication commute. -/
theorem leftMul_comp_rightMul (a z : 𝟙_ C ⟶ A) :
    leftMul a ≫ rightMul z = rightMul z ≫ leftMul a := by
  calc _ = (λ_ A).inv ≫ a ▷ A ≫ μ[A] ≫ rightMul z := by simp only [leftMul, Category.assoc]
    _ = ((λ_ A).inv ≫ a ▷ A) ≫ A ◁ rightMul z ≫ μ[A] := by
      rw [mul_comp_rightMul, Category.assoc]
    _ = _ := by
      rw [Category.assoc, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

/-- Two left multiplications compose to a left multiplication. -/
theorem leftMul_comp_leftMul (a z : 𝟙_ C ⟶ A) :
    leftMul a ≫ leftMul z = leftMul (a ≫ leftMul z) := by
  simp only [leftMul, comp_whiskerRight, Category.assoc]
  have h := mul_comp_leftMul (A := A) z
  simp only [leftMul, comp_whiskerRight, Category.assoc] at h
  rw [h]

variable {e : A ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ A ⊗ A}

/-- The comultiplication followed by the product multiplies by the window. -/
theorem comulLeft_comp_mul : comulLeft A c ≫ μ[A] = leftMul (c ≫ μ[A]) := by
  simp only [comulLeft, leftMul, Category.assoc, comp_whiskerRight]
  rw [MonObj.mul_assoc]

/-- The window of a form is central. -/
theorem FormCopairing.window_central (h : FormCopairing A e c) :
    IsCentralElement (c ≫ μ[A]) := by
  rw [IsCentralElement, ← comulLeft_comp_mul, h.central]
  simp only [comulRight, rightMul, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]

/-- A central element can be moved onto either factor of a product. -/
theorem IsCentralElement.mul_comp {z : 𝟙_ C ⟶ A} (hz : IsCentralElement z) :
    μ[A] ≫ leftMul z = A ◁ leftMul z ≫ μ[A] := by
  rw [hz, mul_comp_rightMul]

/-- A form rescaled by an invertible central element keeps a copairing. -/
theorem FormCopairing.rescale (h : FormCopairing A e c) {z z' : 𝟙_ C ⟶ A}
    (hzz' : leftMul z ≫ leftMul z' = 𝟙 A)
    (hz'z : leftMul z' ≫ leftMul z = 𝟙 A) :
    FormCopairing A (leftMul z ≫ e) (c ≫ A ◁ leftMul z') where
  zigzag_right := by
    have hb : μ[A] ≫ leftMul z ≫ e = leftMul z ▷ A ≫ μ[A] ≫ e := by
      rw [← Category.assoc, mul_comp_leftMul, Category.assoc]
    rw [hb]
    calc _ = 𝟙 _ ⊗≫ A ◁ c ⊗≫ ((A ⊗ A) ◁ leftMul z' ≫ (leftMul z ▷ A ≫ μ[A] ≫ e) ▷ A) ⊗≫
          𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ c ≫ leftMul z ▷ (A ⊗ A)) ⊗≫ (μ[A] ≫ e) ▷ A ⊗≫ leftMul z' := by
        rw [whisker_exchange]; monoidal
      _ = leftMul z ≫
          ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ (μ[A] ≫ e) ▷ A ≫ (λ_ A).hom) ≫ leftMul z' := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 A := by rw [h.zigzag_right, Category.id_comp, hzz']
  zigzag_left := by
    have hb : μ[A] ≫ leftMul z ≫ e = leftMul z ▷ A ≫ μ[A] ≫ e := by
      rw [← Category.assoc, mul_comp_leftMul, Category.assoc]
    rw [hb]
    calc _ = 𝟙 _ ⊗≫ c ▷ A ⊗≫ A ◁ ((leftMul z' ≫ leftMul z) ▷ A) ⊗≫
          A ◁ (μ[A] ≫ e) ⊗≫ 𝟙 _ := by monoidal
      _ = (λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ e) ≫ (ρ_ A).hom := by
        rw [hz'z]; monoidal
      _ = 𝟙 A := h.zigzag_left

/-- The window after rescaling. -/
theorem window_rescale {z' : 𝟙_ C ⟶ A} (hz' : IsCentralElement z') :
    (c ≫ A ◁ leftMul z') ≫ μ[A] = (c ≫ μ[A]) ≫ leftMul z' := by
  rw [Category.assoc, Category.assoc, hz'.mul_comp]

/-- A separable algebra has a central element of `A ⊗ A` with product the unit. -/
theorem exists_separabilityElement (hA : TensorCat.IsSeparableAlgebra A) :
    ∃ σ : 𝟙_ C ⟶ A ⊗ A, σ ≫ μ[A] = η[A] ∧ comulLeft A σ = comulRight A σ := by
  obtain ⟨s, h1, hl, hr⟩ := hA
  refine ⟨η[A] ≫ s, by rw [Category.assoc, h1, Category.comp_id], ?_⟩
  have e1 : comulLeft A (η[A] ≫ s) = s := by
    simp only [comulLeft, comp_whiskerRight, Category.assoc]
    rw [hr, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]
  have e2 : comulRight A (η[A] ≫ s) = s := by
    simp only [comulRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [hl, MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]
  rw [e1, e2]

/-- Every element of `A ⊗ A` is the copairing of a form with an endomorphism on the first leg;
for a central element the endomorphism is a right multiplication. -/
theorem FormCopairing.exists_rightMul_comp (h : FormCopairing A e c) {σ : 𝟙_ C ⟶ A ⊗ A}
    (hσ : comulLeft A σ = comulRight A σ) :
    ∃ z : 𝟙_ C ⟶ A, c ≫ rightMul z ▷ A = σ := by
  let φ : A ⟶ A := comulLeft A σ ≫ A ◁ e ≫ (ρ_ A).hom
  have hmod : μ[A] ≫ φ = A ◁ φ ≫ μ[A] := by
    calc μ[A] ≫ φ
        = 𝟙 _ ⊗≫ (𝟙_ C ◁ μ[A] ≫ σ ▷ A) ⊗≫ A ◁ (μ[A] ≫ e) ⊗≫ 𝟙 _ := by
          simp only [φ, comulLeft]; monoidal
      _ = 𝟙 _ ⊗≫ σ ▷ (A ⊗ A) ⊗≫ A ◁ ((α_ A A A).inv ≫ μ[A] ▷ A ≫ μ[A] ≫ e) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, MonObj.mul_assoc_assoc, Iso.inv_hom_id_assoc]; monoidal
      _ = 𝟙 _ ⊗≫ comulLeft A σ ▷ A ⊗≫ A ◁ (μ[A] ≫ e) ⊗≫ 𝟙 _ := by
          simp only [comulLeft]; monoidal
      _ = 𝟙 _ ⊗≫ A ◁ σ ▷ A ⊗≫ (μ[A] ▷ (A ⊗ A) ≫ A ◁ (μ[A] ≫ e)) ⊗≫ 𝟙 _ := by
          rw [hσ]; simp only [comulRight]; monoidal
      _ = 𝟙 _ ⊗≫ A ◁ σ ▷ A ⊗≫ (A ⊗ A) ◁ (μ[A] ≫ e) ⊗≫ μ[A] := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by simp only [φ, comulLeft]; monoidal
  have hφ : φ = rightMul (η[A] ≫ φ) := by
    simp only [rightMul, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← hmod, MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]
  refine ⟨η[A] ≫ φ, ?_⟩
  rw [← hφ]
  calc c ≫ φ ▷ A
      = 𝟙 _ ⊗≫ (𝟙_ C ◁ c ≫ σ ▷ (A ⊗ A)) ⊗≫ A ◁ ((μ[A] ≫ e) ▷ A) ⊗≫ 𝟙 _ := by
        simp only [φ, comulLeft]; monoidal
    _ = σ ≫ A ◁ ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ (μ[A] ≫ e) ▷ A ≫ (λ_ A).hom) := by
        rw [whisker_exchange]; monoidal
    _ = σ := by rw [h.zigzag_right, MonoidalCategory.whiskerLeft_id, Category.comp_id]

section Spherical

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- For a separable algebra with a symmetric form in a spherical category, the form vanishes on a
central element whose product with the window is zero. -/
theorem FormCopairing.comp_form_eq_zero_of_window [IsSpherical C] [Preadditive C]
    [MonoidalPreadditive C] (h : FormCopairing A e c) (hsym : FormSymmetric (μ[A] ≫ e))
    (hsep : TensorCat.IsSeparableAlgebra A) {a : 𝟙_ C ⟶ A} (ha : IsCentralElement a)
    (hq : (c ≫ μ[A]) ≫ leftMul a = 0) : a ≫ e = 0 := by
  obtain ⟨σ, hσ1, hσ2⟩ := exists_separabilityElement hsep
  obtain ⟨z, hz⟩ := h.exists_rightMul_comp hσ2
  have key : a ≫ e = c ≫ (rightMul z ≫ leftMul a) ▷ A ≫ μ[A] ≫ e := by
    rw [comp_whiskerRight_assoc, ← Category.assoc c, hz, ← Category.assoc ((leftMul a) ▷ A),
      ← mul_comp_leftMul, Category.assoc, ← Category.assoc σ, hσ1, ← Category.assoc,
      one_comp_leftMul]
  rw [key, hsym.trace_swap h.zigzag_right h.zigzag_left, ← leftMul_comp_rightMul,
    MonoidalCategory.whiskerLeft_comp_assoc, ← Category.assoc (A ◁ rightMul z), ← mul_comp_rightMul,
    Category.assoc, ← Category.assoc (A ◁ leftMul a), ← ha.mul_comp, Category.assoc,
    ← Category.assoc c, ← Category.assoc (c ≫ μ[A]), hq, Limits.zero_comp]

/-- An algebra with a symmetric form whose window has a central inverse carries a Δ-separable
symmetric Frobenius structure with the same algebra. -/
theorem exists_deltaSeparableSymmetric_of_form (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [TensorCat.IsFusion k C] [IsSpherical C] (h : FormCopairing A e c)
    (hsym : FormSymmetric (μ[A] ≫ e)) {z : 𝟙_ C ⟶ A} (hz : IsCentralElement z)
    (hqz : (c ≫ μ[A]) ≫ leftMul z = η[A]) :
    ∃ F : FrobeniusObj A, F.toMonObj = ‹MonObj A› ∧
      @TensorCat.IsDeltaSeparableSymmetric _ _ _ _ _ A F := by
  have hq := h.window_central
  have h1 : leftMul (c ≫ μ[A]) ≫ leftMul z = 𝟙 A := by
    rw [leftMul_comp_leftMul, hqz, leftMul_one]
  have h2 : leftMul z ≫ leftMul (c ≫ μ[A]) = 𝟙 A := by
    rw [leftMul_comp_leftMul]
    conv_lhs => arg 1; rw [comp_leftMul_eq_comp_rightMul]
    rw [← hz, hqz, leftMul_one]
  have h' := h.rescale h1 h2
  let F := h'.frobenius
  refine ⟨F, rfl, ⟨?_, ?_⟩⟩
  · exact comulLeft_comp_mul.trans
      (by rw [window_rescale hz, hqz, leftMul_one])
  · change formMapRight (μ[A] ≫ leftMul (c ≫ μ[A]) ≫ e) =
      formMapPivotal (μ[A] ≫ leftMul (c ≫ μ[A]) ≫ e)
    refine FormSymmetric.of_closed k fun g => ?_
    conv_lhs => rw [← Category.assoc (μ[A]), hq.mul_comp, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hsym.closed]
    rw [← Category.assoc (μ[A]), mul_comp_leftMul, Category.assoc, comp_whiskerRight_assoc]

end Spherical

end DefectTQFT.Walls

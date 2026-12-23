/-
The weights of a special orbifold datum as automorphisms, and the weightless vertex.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Contraction
import Canon.Lemmas.DefectTQFT.Orbifold.CanonicalStructure

/-!
# Weights on the three regions beside a line

The weight `ψ` acts on `T` through its three regions by three commuting automorphisms, each a
map of multimodules.  The vertex `α` with one `ψ` on each of its two middle regions is inverse
to the same version of `ᾱ`, up to the contraction, and the eight laws of a datum lose their
weights for these two.

* `DefectTQFT.SpecialOrbifoldDatum.leftWeight`, `sheetWeight`: the three automorphisms.
* `DefectTQFT.SpecialOrbifoldDatum.vertex`, `vertexBar`: the weighted vertices.
* `DefectTQFT.SpecialOrbifoldDatum.vertex_vertexBar`, `vertexBar_vertex`: they are inverse.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

omit [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- The two factors of `A ⊗ A` multiply in order to the identity. -/
theorem factorFst_factorSnd_mul (A : C) [MonObj A] :
    ((ρ_ A).inv ≫ A ◁ η[A] ⊗ₘ (λ_ A).inv ≫ η[A] ▷ A) ≫ μ[A ⊗ A] = 𝟙 (A ⊗ A) := by
  rw [MonObj.tensorObj.mul_def, ← id_tensorHom, ← tensorHom_id, ← tensorHom_comp_tensorHom, Category.assoc,
    tensorμ_natural_assoc, tensorHom_comp_tensorHom, id_tensorHom, tensorHom_id, MonObj.one_mul,
    MonObj.mul_one, tensorμ]
  simp only [braiding_tensorUnit_left]
  monoidal

omit [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- The two factors of `A ⊗ A` multiply in the other order to the braiding. -/
theorem factorSnd_factorFst_mul (A : C) [MonObj A] :
    ((λ_ A).inv ≫ η[A] ▷ A ⊗ₘ (ρ_ A).inv ≫ A ◁ η[A]) ≫ μ[A ⊗ A] = (β_ A A).hom := by
  rw [MonObj.tensorObj.mul_def, ← id_tensorHom, ← tensorHom_id, ← tensorHom_comp_tensorHom, Category.assoc,
    tensorμ_natural_assoc, tensorHom_comp_tensorHom, id_tensorHom, tensorHom_id, MonObj.one_mul,
    MonObj.mul_one, tensorμ]
  monoidal

namespace SpecialOrbifoldDatum

variable (D : SpecialOrbifoldDatum k θ)

/-- The unit acts through each sheet as the identity. -/
theorem actAt_one (i : Fin 2) : D.T ◁ η[D.A] ≫ D.actAt i = (ρ_ D.T).hom := by
  have h := D.bimodule.actRight_one
  rw [MonObj.tensorObj.one_def] at h
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals
    simp only [actAt, actFst, actSnd, actFactorFst, actFactorSnd, Matrix.cons_val_zero,
      Matrix.cons_val_one, ← MonoidalCategory.whiskerLeft_comp_assoc]
    refine Eq.trans ?_ h
    congr 2
    simp only [MonoidalCategory.tensorHom_def]
  · rw [rightUnitor_inv_naturality_assoc]; monoidal
  · rw [leftUnitor_inv_naturality_assoc, whisker_exchange]

/-- Each sheet is an action. -/
theorem actAt_mul (i : Fin 2) : D.T ◁ μ[D.A] ≫ D.actAt i =
    (α_ D.T D.A D.A).inv ≫ D.actAt i ▷ D.A ≫ D.actAt i := by
  have hι : IsMonHom η[D.A] := ⟨by simp [MonObj.one_def], by
    simp [MonObj.mul_def, MonoidalCategory.tensorHom_def, unitors_equal]⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have h := IsMonHom.mul_hom ((ρ_ D.A).inv ≫ D.A ◁ η[D.A])
    simp only [actAt, actFst, actFactorFst, Matrix.cons_val_zero,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    rw [h, MonoidalCategory.whiskerLeft_comp_assoc, D.bimodule.actRight_mul]
    simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.tensorHom_def]
    rw [← whisker_exchange_assoc]
    monoidal
  · have h := IsMonHom.mul_hom ((λ_ D.A).inv ≫ η[D.A] ▷ D.A)
    simp only [actAt, actSnd, actFactorSnd, Matrix.cons_val_one, Matrix.cons_val_zero,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    rw [h, MonoidalCategory.whiskerLeft_comp_assoc, D.bimodule.actRight_mul]
    simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.tensorHom_def]
    rw [← whisker_exchange_assoc]
    monoidal

/-- The left action commutes with each sheet. -/
theorem actLeft_actAt (i : Fin 2) : D.bimodule.actLeft ▷ D.A ≫ D.actAt i =
    (α_ D.A D.T D.A).hom ≫ D.A ◁ D.actAt i ≫ D.bimodule.actLeft := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals
    simp only [actAt, actFst, actSnd, actFactorFst, actFactorSnd, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [← whisker_exchange_assoc, D.bimodule.actLeft_actRight]
    monoidal

/-- The second sheet after the first is the first after the second, across a braiding. -/
theorem actSnd_actFst : D.actAt 1 ▷ D.A ≫ D.actAt 0 =
    (α_ D.T D.A D.A).hom ≫ D.T ◁ (β_ D.A D.A).hom ≫ (α_ D.T D.A D.A).inv ≫
      D.actAt 0 ▷ D.A ≫ D.actAt 1 := by
  have h : ∀ a b : D.A ⟶ D.A ⊗ D.A,
      (D.T ◁ a ≫ D.bimodule.actRight) ▷ D.A ≫ D.T ◁ b ≫ D.bimodule.actRight =
        (α_ D.T D.A D.A).hom ≫ D.T ◁ ((a ⊗ₘ b) ≫ μ[D.A ⊗ D.A]) ≫ D.bimodule.actRight := by
    intro a b
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [D.bimodule.actRight_mul, comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc,
      MonoidalCategory.tensorHom_def]
    monoidal
  simp only [actAt, actFst, actSnd, actFactorFst, actFactorSnd, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [h, h, factorFst_factorSnd_mul, factorSnd_factorFst_mul]
  simp

/-- The weight on the region left of `T`. -/
def leftWeight : D.T ≅ D.T where
  hom := actLeftBy D.bimodule.actLeft D.psi.hom
  inv := actLeftBy D.bimodule.actLeft D.psi.inv
  hom_inv_id := by
    rw [actLeftBy_comp D.bimodule.mul_actLeft _ psi_inv_mul_right, Iso.hom_inv_id,
      actLeftBy_id D.bimodule.one_actLeft]
  inv_hom_id := by
    rw [actLeftBy_comp D.bimodule.mul_actLeft _ D.psi_mul_right, Iso.inv_hom_id,
      actLeftBy_id D.bimodule.one_actLeft]

/-- The weight on the region of the sheet `i`. -/
def sheetWeight (i : Fin 2) : D.T ≅ D.T where
  hom := actRightBy (D.actAt i) D.psi.hom
  inv := actRightBy (D.actAt i) D.psi.inv
  hom_inv_id := by
    rw [actRightBy_comp (D.actAt_mul i) _ psi_inv_mul_left, Iso.hom_inv_id,
      actRightBy_id (D.actAt_one i)]
  inv_hom_id := by
    rw [actRightBy_comp (D.actAt_mul i) _ D.psi_mul_left, Iso.inv_hom_id,
      actRightBy_id (D.actAt_one i)]

/-- The weight on the left region is linear for the left action. -/
theorem actLeft_leftWeight :
    D.A ◁ D.leftWeight.hom ≫ D.bimodule.actLeft = D.bimodule.actLeft ≫ D.leftWeight.hom :=
  whiskerLeft_actLeftBy D.bimodule.mul_actLeft D.psi_mul_left D.psi_mul_right

/-- The weight on the left region is linear for each sheet. -/
theorem actAt_leftWeight (i : Fin 2) :
    D.leftWeight.hom ▷ D.A ≫ D.actAt i = D.actAt i ≫ D.leftWeight.hom := by
  change actLeftBy _ _ ▷ D.A ≫ D.actAt i = D.actAt i ≫ actLeftBy _ _
  simp only [actLeftBy]
  generalize η[D.A] ≫ D.psi.hom = e
  simp only [comp_whiskerRight, Category.assoc]
  rw [D.actLeft_actAt, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  monoidal

/-- The weight on a sheet is linear for the left action. -/
theorem actLeft_sheetWeight (i : Fin 2) :
    D.A ◁ (D.sheetWeight i).hom ≫ D.bimodule.actLeft =
      D.bimodule.actLeft ≫ (D.sheetWeight i).hom := by
  change D.A ◁ actRightBy _ _ ≫ _ = _ ≫ actRightBy _ _
  simp only [actRightBy]
  generalize η[D.A] ≫ D.psi.hom = e
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, D.actLeft_actAt]
  monoidal

/-- The weight on a sheet is linear for both sheets. -/
theorem actAt_sheetWeight (i j : Fin 2) :
    (D.sheetWeight i).hom ▷ D.A ≫ D.actAt j = D.actAt j ≫ (D.sheetWeight i).hom := by
  have hij : i = j ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by omega
  obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hij
  · exact whiskerRight_actRightBy (D.actAt_mul i) D.psi_mul_left D.psi_mul_right
  · change actRightBy _ _ ▷ D.A ≫ _ = _ ≫ actRightBy _ _
    simp only [actRightBy]
    generalize η[D.A] ≫ D.psi.hom = e
    simp only [comp_whiskerRight, Category.assoc]
    rw [D.actSnd_actFst, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
    calc
      _ = 𝟙 (D.T ⊗ D.A) ⊗≫ D.T ◁ (e ▷ D.A ≫ (β_ D.A D.A).hom) ⊗≫
          D.actAt 0 ▷ D.A ≫ D.actAt 1 := by monoidal
      _ = _ := by
        rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]; monoidal
  · change actRightBy _ _ ▷ D.A ≫ _ = _ ≫ actRightBy _ _
    simp only [actRightBy]
    generalize η[D.A] ≫ D.psi.hom = e
    have h : D.actAt 0 ▷ D.A ≫ D.actAt 1 = (α_ D.T D.A D.A).hom ≫ D.T ◁ (β_ D.A D.A).inv ≫
        (α_ D.T D.A D.A).inv ≫ D.actAt 1 ▷ D.A ≫ D.actAt 0 := by
      rw [D.actSnd_actFst]; simp
    simp only [comp_whiskerRight, Category.assoc]
    rw [h, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
    calc
      _ = 𝟙 (D.T ⊗ D.A) ⊗≫ D.T ◁ (e ▷ D.A ≫ (β_ D.A D.A).inv) ⊗≫
          D.actAt 1 ▷ D.A ≫ D.actAt 0 := by monoidal
      _ = _ := by
        rw [BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right]; monoidal

/-- The weights on the left region and on a sheet commute. -/
theorem leftWeight_sheetWeight (i : Fin 2) :
    D.leftWeight.hom ≫ (D.sheetWeight i).hom = (D.sheetWeight i).hom ≫ D.leftWeight.hom :=
  (actRightBy_naturality (D.actAt_leftWeight i) _).symm

/-- The vertex `α` with a weight on each of its middle regions. -/
def vertex : D.T ⊗ D.T ⟶ D.T ⊗ D.T :=
  (D.sheetWeight 1).hom ▷ D.T ≫ D.alpha ≫ (D.sheetWeight 0).hom ▷ D.T

/-- The vertex `ᾱ` with a weight on each of its middle regions. -/
def vertexBar : D.T ⊗ D.T ⟶ D.T ⊗ D.T :=
  (D.sheetWeight 0).hom ▷ D.T ≫ D.alphaBar ≫ (D.sheetWeight 1).hom ▷ D.T

/-- After the contraction at a sheet its two actions agree. -/
theorem contraction_actAt_balanced (i : Fin 2) {N : C} {l : D.A ⊗ N ⟶ N}
    (mul_l : μ[D.A] ▷ N ≫ l = (α_ D.A D.A N).hom ≫ D.A ◁ l ≫ l) :
    D.actAt i ▷ N ≫ contraction (D.actAt i) l =
      (α_ D.T D.A N).hom ≫ D.T ◁ l ≫ contraction (D.actAt i) l :=
  contraction_balanced (D.actAt_mul i) mul_l

/-- A weight moves across a morphism that absorbs the contraction at a sheet. -/
theorem sheetWeight_comp (i : Fin 2) {Z : C} {h : D.T ⊗ D.T ⟶ Z}
    (hh : contraction (D.actAt i) D.bimodule.actLeft ≫ h = h) :
    (D.sheetWeight i).hom ▷ D.T ≫ h = D.T ◁ D.leftWeight.hom ≫ h := by
  refine actRightBy_whiskerRight_comp ?_ _
  rw [← hh, reassoc_of% (D.contraction_actAt_balanced i D.bimodule.mul_actLeft)]

/-- A module map of the first factor commutes with the contraction at a sheet. -/
theorem whiskerRight_comp_contraction {M N : C} {r : M ⊗ D.A ⟶ M} {l : D.A ⊗ N ⟶ N}
    {f : M ⟶ M} (hf : f ▷ D.A ≫ r = r ≫ f) :
    f ▷ N ≫ contraction r l = contraction r l ≫ f ▷ N := by
  have h := whiskerRight_contraction (L := 𝟙_ C) (r := r) (r' := r)
    (f := (λ_ M).hom ≫ f) (by rw [comp_whiskerRight_assoc, hf]; simp) l
  rw [← cancel_epi ((α_ (𝟙_ C) M N).inv ≫ (λ_ M).hom ▷ N)]
  simp only [comp_whiskerRight, Category.assoc] at h ⊢
  rw [← h]
  monoidal

/-- A module map of the second factor commutes with the contraction. -/
theorem whiskerLeft_comp_contraction {M N : C} {r : M ⊗ D.A ⟶ M} {l : D.A ⊗ N ⟶ N}
    {f : N ⟶ N} (hf : D.A ◁ f ≫ l = l ≫ f) :
    M ◁ f ≫ contraction r l = contraction r l ≫ M ◁ f := by
  have h := whiskerLeft_contraction (L := 𝟙_ C) r (l := l) (l' := l)
    (f := (ρ_ N).hom ≫ f) (by rw [MonoidalCategory.whiskerLeft_comp_assoc, hf]; simp)
  rw [← cancel_epi ((α_ M N (𝟙_ C)).hom ≫ M ◁ (ρ_ N).hom)]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at h ⊢
  rw [← h]
  monoidal

/-- The weighted vertex absorbs the contraction of its input. -/
theorem contraction_vertex :
    contraction (D.actAt 1) D.bimodule.actLeft ≫ D.vertex = D.vertex := by
  have e : contraction (D.actAt 1) D.bimodule.actLeft ≫ D.alpha = D.alpha := D.contraction_alpha
  rw [vertex, ← reassoc_of% whiskerRight_comp_contraction D (D.actAt_sheetWeight 1 1),
    reassoc_of% e]

/-- The weighted vertex absorbs the contraction of its output. -/
theorem vertex_contraction :
    D.vertex ≫ contraction (D.actAt 0) D.bimodule.actLeft = D.vertex := by
  simp only [vertex, Category.assoc]
  have e : D.alpha ≫ contraction (D.actAt 0) D.bimodule.actLeft = D.alpha := D.alpha_contraction
  rw [whiskerRight_comp_contraction D (D.actAt_sheetWeight 0 0), reassoc_of% e]

/-- The weighted vertices are inverse on the contraction of the second sheet. -/
theorem vertex_vertexBar :
    D.vertex ≫ D.vertexBar = contraction (D.actAt 1) D.bimodule.actLeft := by
  have h1 : (D.sheetWeight 0).hom ▷ D.T ≫ D.alphaBar = D.T ◁ D.leftWeight.hom ≫ D.alphaBar :=
    D.sheetWeight_comp 0 D.contraction_alphaBar
  have h2 : (D.sheetWeight 0).hom ▷ D.T ≫ (D.sheetWeight 0).hom ▷ D.T ≫ D.alphaBar =
      D.T ◁ (D.leftWeight.hom ≫ D.leftWeight.hom) ≫ D.alphaBar := by
    rw [h1, MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_exchange_assoc, h1]
  have hc : contraction (D.actAt 1) D.bimodule.actLeft ≫
      contraction (D.actAt 1) D.bimodule.actLeft = contraction (D.actAt 1) D.bimodule.actLeft :=
    contraction_comp D.comul_mul (D.actAt_one 1) (D.actAt_mul 1)
      (D.contraction_actAt_balanced 1 D.bimodule.mul_actLeft)
  have e : D.alpha ≫ D.T ◁ (D.leftWeight.hom ≫ D.leftWeight.hom) ≫ D.alphaBar =
      contraction (D.actAt 1) D.bimodule.actLeft ≫
        D.T ◁ (D.leftWeight.inv ≫ D.leftWeight.inv) := D.alpha_alphaBar
  have h3 : (D.sheetWeight 1).hom ▷ D.T ≫ contraction (D.actAt 1) D.bimodule.actLeft =
      D.T ◁ D.leftWeight.hom ≫ contraction (D.actAt 1) D.bimodule.actLeft :=
    D.sheetWeight_comp 1 hc
  simp only [vertex, vertexBar, Category.assoc]
  rw [reassoc_of% h2, reassoc_of% e, MonoidalCategory.whiskerLeft_comp_assoc,
    whisker_exchange, whisker_exchange_assoc,
    ← reassoc_of% whiskerRight_comp_contraction D (D.actAt_sheetWeight 1 1)]
  rw [reassoc_of% h3, ← whisker_exchange_assoc, reassoc_of% h3, reassoc_of%
    whiskerLeft_comp_contraction D D.actLeft_leftWeight, reassoc_of%
    whiskerLeft_comp_contraction D D.actLeft_leftWeight]
  simp only [← MonoidalCategory.whiskerLeft_comp]
  simp

/-- The weighted vertices are inverse on the contraction of the first sheet. -/
theorem vertexBar_vertex :
    D.vertexBar ≫ D.vertex = contraction (D.actAt 0) D.bimodule.actLeft := by
  have h1 : (D.sheetWeight 1).hom ▷ D.T ≫ D.alpha = D.T ◁ D.leftWeight.hom ≫ D.alpha :=
    D.sheetWeight_comp 1 D.contraction_alpha
  have h2 : (D.sheetWeight 1).hom ▷ D.T ≫ (D.sheetWeight 1).hom ▷ D.T ≫ D.alpha =
      D.T ◁ (D.leftWeight.hom ≫ D.leftWeight.hom) ≫ D.alpha := by
    rw [h1, MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_exchange_assoc, h1]
  have hc : contraction (D.actAt 0) D.bimodule.actLeft ≫
      contraction (D.actAt 0) D.bimodule.actLeft = contraction (D.actAt 0) D.bimodule.actLeft :=
    contraction_comp D.comul_mul (D.actAt_one 0) (D.actAt_mul 0)
      (D.contraction_actAt_balanced 0 D.bimodule.mul_actLeft)
  have e : D.alphaBar ≫ D.T ◁ (D.leftWeight.hom ≫ D.leftWeight.hom) ≫ D.alpha =
      contraction (D.actAt 0) D.bimodule.actLeft ≫
        D.T ◁ (D.leftWeight.inv ≫ D.leftWeight.inv) := D.alphaBar_alpha
  have h3 : (D.sheetWeight 0).hom ▷ D.T ≫ contraction (D.actAt 0) D.bimodule.actLeft =
      D.T ◁ D.leftWeight.hom ≫ contraction (D.actAt 0) D.bimodule.actLeft :=
    D.sheetWeight_comp 0 hc
  simp only [vertex, vertexBar, Category.assoc]
  rw [reassoc_of% h2, reassoc_of% e, MonoidalCategory.whiskerLeft_comp_assoc,
    whisker_exchange, whisker_exchange_assoc,
    ← reassoc_of% whiskerRight_comp_contraction D (D.actAt_sheetWeight 0 0)]
  rw [reassoc_of% h3, ← whisker_exchange_assoc, reassoc_of% h3, reassoc_of%
    whiskerLeft_comp_contraction D D.actLeft_leftWeight, reassoc_of%
    whiskerLeft_comp_contraction D D.actLeft_leftWeight]
  simp only [← MonoidalCategory.whiskerLeft_comp]
  simp

/-- The left weight passes the vertex on the first line. -/
theorem alpha_leftWeight :
    D.leftWeight.hom ▷ D.T ≫ D.alpha = D.alpha ≫ D.leftWeight.hom ▷ D.T := by
  have h := actLeftBy_naturality D.alpha_left.symm D.psi.hom
  rwa [actLeftBy_actFirstLeft] at h

/-- The weight of the first sheet passes the vertex onto the second line. -/
theorem alpha_sheetWeight_first :
    (D.sheetWeight 0).hom ▷ D.T ≫ D.alpha = D.alpha ≫ D.T ◁ (D.sheetWeight 0).hom := by
  have h := actRightBy_naturality D.alpha_right_first.symm D.psi.hom
  rwa [actRightBy_actFirstRight, actRightBy_actSecondRight] at h

/-- The weight of the middle sheet passes the vertex from the first sheet to the second. -/
theorem alpha_sheetWeight_second :
    D.T ◁ (D.sheetWeight 0).hom ≫ D.alpha = D.alpha ≫ D.T ◁ (D.sheetWeight 1).hom := by
  have h := actRightBy_naturality D.alpha_right_second.symm D.psi.hom
  rwa [actRightBy_actSecondRight, actRightBy_actSecondRight] at h

/-- The weight of the last sheet passes the vertex onto the first line. -/
theorem alpha_sheetWeight_third :
    D.T ◁ (D.sheetWeight 1).hom ≫ D.alpha = D.alpha ≫ (D.sheetWeight 1).hom ▷ D.T := by
  have h := actRightBy_naturality D.alpha_right_third.symm D.psi.hom
  rwa [actRightBy_actFirstRight, actRightBy_actSecondRight] at h

end SpecialOrbifoldDatum

end DefectTQFT

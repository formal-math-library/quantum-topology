import Canon.AlgebraicTopology.DoldKan.GammaLax.Defs

open CategoryTheory Limits HomologicalComplex AlgebraicTopology Simplicial MonoidalCategory
  MonoidalPreadditive

noncomputable section

namespace DGNerve.AW

/-- Vertex `k` of `⦋n⦌`. -/
abbrev v (n : ℕ) (k : Fin (n + 1)) : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const ⦋0⦌ ⦋n⦌ k

/-- `(-f) ⊗ g = -(f ⊗ g)`. -/
theorem neg_tensorHom {W X Y Z : A} (f : W ⟶ X) (g : Y ⟶ Z) : (-f) ⊗ₘ g = -(f ⊗ₘ g) := by
  rw [eq_neg_iff_add_eq_zero, ← add_tensor, neg_add_cancel, zero_tensor]

/-- `f ⊗ (-g) = -(f ⊗ g)`. -/
theorem tensorHom_neg {W X Y Z : A} (f : W ⟶ X) (g : Y ⟶ Z) : f ⊗ₘ (-g) = -(f ⊗ₘ g) := by
  rw [eq_neg_iff_add_eq_zero, ← tensor_add, neg_add_cancel, tensor_zero]

/-- Front `{0}` of `⦋2⦌`. -/
theorem sub_2_0_0 (h : 0 + 0 ≤ 2) : SimplexCategory.subinterval 0 0 h = v 2 0 := by
  ext i; fin_cases i; rfl

/-- Front `{0,1}` of `⦋2⦌`. -/
theorem sub_2_0_1 (h : 0 + 1 ≤ 2) :
    SimplexCategory.subinterval 0 1 h = SimplexCategory.δ (2 : Fin 3) := by
  ext i; fin_cases i <;> rfl

/-- `⦋2⦌` itself. -/
theorem sub_2_0_2 (h : 0 + 2 ≤ 2) : SimplexCategory.subinterval 0 2 h = 𝟙 ⦋2⦌ := by
  ext i; fin_cases i <;> rfl

/-- Back `{1,2}` of `⦋2⦌`. -/
theorem sub_2_1_1 (h : 1 + 1 ≤ 2) :
    SimplexCategory.subinterval 1 1 h = SimplexCategory.δ (0 : Fin 3) := by
  ext i; fin_cases i <;> rfl

/-- Back `{2}` of `⦋2⦌`. -/
theorem sub_2_2_0 (h : 2 + 0 ≤ 2) : SimplexCategory.subinterval 2 0 h = v 2 2 := by
  ext i; fin_cases i; rfl

/-- Front `{0}` of `⦋1⦌`. -/
theorem sub_1_0_0 (h : 0 + 0 ≤ 1) :
    SimplexCategory.subinterval 0 0 h = SimplexCategory.δ (1 : Fin 2) := by
  ext i; fin_cases i; rfl

/-- `⦋1⦌` itself. -/
theorem sub_1_0_1 (h : 0 + 1 ≤ 1) : SimplexCategory.subinterval 0 1 h = 𝟙 ⦋1⦌ := by
  ext i; fin_cases i <;> rfl

/-- Back `{1}` of `⦋1⦌`. -/
theorem sub_1_1_0 (h : 1 + 0 ≤ 1) :
    SimplexCategory.subinterval 1 0 h = SimplexCategory.δ (0 : Fin 2) := by
  ext i; fin_cases i; rfl

/-- Vertices of `⦋2⦌` as composites of two faces. -/
theorem δδ_v :
    SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) = v 2 1 ∧
    SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) = v 2 0 ∧
    SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) = v 2 0 ∧
    SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) = v 2 2 ∧
    SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) = v 2 2 ∧
    SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) = v 2 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i; rfl)

/-- `d : C_1 → C_0` is `δ₀ - δ₁`. -/
theorem d10 (Z : SimplicialObject A) :
    ((alternatingFaceMapComplex A).obj Z).d 1 0 = Z.δ 0 - Z.δ 1 := by
  refine (AlternatingFaceMapComplex.obj_d_eq Z 0).trans ?_
  rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero,
    pow_one, one_smul, neg_smul, one_smul, sub_eq_add_neg]

/-- `d : C_2 → C_1` is `δ₀ - δ₁ + δ₂`. -/
theorem d21 (Z : SimplicialObject A) :
    ((alternatingFaceMapComplex A).obj Z).d 2 1 = Z.δ 0 - Z.δ 1 + Z.δ 2 := by
  refine (AlternatingFaceMapComplex.obj_d_eq Z 1).trans ?_
  rw [Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two, pow_zero, pow_one, one_smul, neg_smul, one_smul, neg_one_sq, one_smul,
    sub_eq_add_neg]

/-- `F(a, b)` of `curriedTensor` is `a ⊗ b`. -/
theorem F_tensor {X₁ X₂ Y₁ Y₂ : A} (a : X₁ ⟶ X₂) (b : Y₁ ⟶ Y₂) :
    ((curriedTensor A).map a).app Y₁ ≫ ((curriedTensor A).obj X₂).map b = a ⊗ₘ b := by
  rw [curriedTensor_map_app, curriedTensor_obj_map, tensorHom_def]

/-- `F(a, id)` of `curriedTensor` is `a ⊗ 𝟙`. -/
theorem F_left {X₁ X₂ : A} (a : X₁ ⟶ X₂) (Y₁ : A) :
    ((curriedTensor A).map a).app Y₁ = a ⊗ₘ 𝟙 Y₁ := by
  rw [curriedTensor_map_app, tensorHom_id]

/-- `F(id, b)` of `curriedTensor` is `𝟙 ⊗ b`. -/
theorem F_right (X₁ : A) {Y₁ Y₂ : A} (b : Y₁ ⟶ Y₂) :
    ((curriedTensor A).obj X₁).map b = 𝟙 X₁ ⊗ₘ b := by
  rw [curriedTensor_obj_map, id_tensorHom]

/-- The identity of `C_n(Z)` is the identity of `Z_n`. -/
theorem idC (Z : SimplicialObject A) (n : ℕ) :
    𝟙 (((alternatingFaceMapComplex A).obj Z).X n) = 𝟙 (Z _⦋n⦌) :=
  rfl

variable (X Y : SimplicialObject A)

/-- The faces of the diagonal are the tensors of the faces. -/
theorem diag_δ {n : ℕ} (j : Fin (n + 2)) : (diag X Y).δ j = X.δ j ⊗ₘ Y.δ j :=
  F_tensor _ _

/-- The summand inclusion of `C_*(X) ⊗ C_*(Y)`. -/
abbrev ιT (a b n : ℕ) (h : a + b = n) :=
  ιMapBifunctor ((alternatingFaceMapComplex A).obj X) ((alternatingFaceMapComplex A).obj Y)
    (curriedTensor A) (ComplexShape.down ℕ) a b n h

/-- `d₁` out of `(0, 2)` is zero. -/
theorem d₁_0_2 : mapBifunctor.d₁ ((alternatingFaceMapComplex A).obj X)
    ((alternatingFaceMapComplex A).obj Y) (curriedTensor A) (ComplexShape.down ℕ) 0 2 1 = 0 :=
  mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ (by
    rw [ChainComplex.next_nat_zero]; exact fun h ↦ absurd h (by decide))

/-- `d₂` out of `(2, 0)` is zero. -/
theorem d₂_2_0 : mapBifunctor.d₂ ((alternatingFaceMapComplex A).obj X)
    ((alternatingFaceMapComplex A).obj Y) (curriedTensor A) (ComplexShape.down ℕ) 2 0 1 = 0 :=
  mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ (by
    rw [ChainComplex.next_nat_zero]; exact fun h ↦ absurd h (by decide))

/-- `d₁` out of `(1, 1)`: `d ⊗ 1` into `(0, 1)`, no sign. -/
theorem d₁_1_1 : mapBifunctor.d₁ ((alternatingFaceMapComplex A).obj X)
    ((alternatingFaceMapComplex A).obj Y) (curriedTensor A) (ComplexShape.down ℕ) 1 1 1 =
      ((X.δ 0 - X.δ 1) ⊗ₘ 𝟙 _) ≫ ιT X Y 0 1 1 rfl := by
  rw [mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl) 1 1 rfl, d10,
    F_left]
  exact one_smul _ _

/-- `d₁` out of `(2, 0)`: `d ⊗ 1` into `(1, 0)`, no sign. -/
theorem d₁_2_0 : mapBifunctor.d₁ ((alternatingFaceMapComplex A).obj X)
    ((alternatingFaceMapComplex A).obj Y) (curriedTensor A) (ComplexShape.down ℕ) 2 0 1 =
      ((X.δ 0 - X.δ 1 + X.δ 2) ⊗ₘ 𝟙 _) ≫ ιT X Y 1 0 1 rfl := by
  rw [mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.down ℕ).Rel 2 1 from rfl) 0 1 rfl, d21,
    F_left]
  exact one_smul _ _

/-- `d₂` out of `(0, 2)`: `1 ⊗ d` into `(0, 1)`, sign `(-1)^0`. -/
theorem d₂_0_2 : mapBifunctor.d₂ ((alternatingFaceMapComplex A).obj X)
    ((alternatingFaceMapComplex A).obj Y) (curriedTensor A) (ComplexShape.down ℕ) 0 2 1 =
      (𝟙 _ ⊗ₘ (Y.δ 0 - Y.δ 1 + Y.δ 2)) ≫ ιT X Y 0 1 1 rfl := by
  rw [mapBifunctor.d₂_eq _ _ _ _ 0 (show (ComplexShape.down ℕ).Rel 2 1 from rfl) 1 rfl, d21,
    F_right]
  exact one_smul _ _

/-- `d₂` out of `(1, 1)`: `1 ⊗ d` into `(1, 0)`, sign `(-1)^1` (the Koszul sign). -/
theorem d₂_1_1 : mapBifunctor.d₂ ((alternatingFaceMapComplex A).obj X)
    ((alternatingFaceMapComplex A).obj Y) (curriedTensor A) (ComplexShape.down ℕ) 1 1 1 =
      -((𝟙 _ ⊗ₘ (Y.δ 0 - Y.δ 1)) ≫ ιT X Y 1 0 1 rfl) := by
  rw [mapBifunctor.d₂_eq _ _ _ _ 1 (show (ComplexShape.down ℕ).Rel 1 0 from rfl) 1 rfl, d10,
    F_right]
  change ((-1 : ℤˣ) ^ 1) • _ = _
  rw [pow_one, Units.neg_smul, one_smul]

/-- Canon's `AW` commutes with the differentials in degree `2 → 1`. -/
theorem awComm_one :
    SimplicialObject.alexanderWhitneyApp (curriedTensor A) X Y (1 + 1) ≫
        (tensorC X Y).d (1 + 1) 1 =
      ((alternatingFaceMapComplex A).obj (diag X Y)).d (1 + 1) 1 ≫
        SimplicialObject.alexanderWhitneyApp (curriedTensor A) X Y 1 := by
  rw [SimplicialObject.alexanderWhitneyApp, SimplicialObject.alexanderWhitneyApp,
    Fin.sum_univ_three, Fin.sum_univ_two]
  change (_ + _ + _) ≫ (mapBifunctor.D₁ _ _ _ _ 2 1 + mapBifunctor.D₂ _ _ _ _ 2 1) = _
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, mapBifunctor.ι_D₁,
    mapBifunctor.ι_D₂]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceSub]
  rw [d₁_0_2, d₁_1_1, d₁_2_0, d₂_0_2, d₂_1_1, d₂_2_0, d21, sub_2_0_0, sub_2_0_1, sub_2_0_2,
    sub_2_1_1, sub_2_2_0, sub_1_0_0, sub_1_0_1, sub_1_1_0, diag_δ, diag_δ, diag_δ]
  simp only [Limits.comp_zero, add_zero, zero_add, F_left, F_right, sub_eq_add_neg,
    add_tensor, tensor_add, neg_tensorHom, tensorHom_neg, Preadditive.add_comp,
    Preadditive.comp_add, Preadditive.neg_comp, Preadditive.comp_neg,
    tensorHom_comp_tensorHom_assoc, idC, Category.id_comp, Category.comp_id, SimplicialObject.δ,
    ← Functor.map_comp, ← op_comp, δδ_v]
  abel

end DGNerve.AW

end

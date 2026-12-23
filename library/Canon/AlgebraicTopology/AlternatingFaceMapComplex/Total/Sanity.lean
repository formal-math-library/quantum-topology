import Canon.AlgebraicTopology.AlternatingFaceMapComplex.Total

universe v u

open CategoryTheory Limits Opposite AlgebraicTopology Simplicial

namespace AlternatingFaceMapComplexTotalSanity

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Maps into `Tot^Π(D)_n` are determined by their components in the factors `D_{p,q}` with
`π(p, q) = n`: the degree-`n` term is the product, not the sum. -/
theorem totalProd_hom_ext {I₁ I₂ I₁₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
    (K : HomologicalComplex₂ C c₁ c₂) (c₁₂ : ComplexShape I₁₂) [TotalComplexShape c₁ c₂ c₁₂]
    [DecidableEq I₁₂] [K.HasTotalProd c₁₂] {A : C} {n : I₁₂}
    (f g : A ⟶ (K.totalProd c₁₂).X n)
    (h : ∀ (i₁ : I₁) (i₂ : I₂) (hi : ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂) = n),
      f ≫ K.πTotalProd c₁₂ i₁ i₂ n hi = g ≫ K.πTotalProd c₁₂ i₁ i₂ n hi) : f = g := by
  apply Quiver.Hom.op_inj
  apply HomologicalComplex₂.total.hom_ext
  intro i₁ i₂ hi
  exact Quiver.Hom.unop_inj (h i₁ i₂ hi)

/-- For a first-quadrant double chain complex, the component `D_{1,0}` of the differential
`Tot^Π_2 ⟶ Tot^Π_1` is `d^h` on `D_{2,0}` minus `d^v` on `D_{1,1}`: horizontal sign `+1`,
vertical (Koszul) sign `(-1)^p` with `p = 1`. -/
theorem totalProd_d_two_one (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    [K.HasTotalProd (ComplexShape.down ℕ)] :
    (K.totalProd (ComplexShape.down ℕ)).d 2 1 ≫ K.πTotalProd (ComplexShape.down ℕ) 1 0 1 rfl =
      K.πTotalProd (ComplexShape.down ℕ) 2 0 2 rfl ≫ (K.d 2 1).f 0 -
        K.πTotalProd (ComplexShape.down ℕ) 1 1 2 rfl ≫ (K.X 1).d 1 0 := by
  have h₀ : (ComplexShape.down ℕ).symm.Rel 0 1 := rfl
  have h₁ : (ComplexShape.down ℕ).symm.Rel 1 2 := rfl
  have e₁ : ComplexShape.ε₁ (ComplexShape.down ℕ).symm (ComplexShape.down ℕ).symm
      (ComplexShape.down ℕ).symm (1, 0) = 1 := rfl
  have e₂ : ComplexShape.ε₂ (ComplexShape.down ℕ).symm (ComplexShape.down ℕ).symm
      (ComplexShape.down ℕ).symm (1, 0) = (-1 : ℤˣ) ^ 1 := rfl
  have key : K.opBicomplex.ιTotal _ 1 0 1 rfl ≫ (K.opBicomplex.total _).d 1 2 =
      (K.opBicomplex.d 1 2).f 0 ≫ K.opBicomplex.ιTotal (ComplexShape.down ℕ).symm 2 0 2 rfl -
        (K.opBicomplex.X 1).d 0 1 ≫ K.opBicomplex.ιTotal (ComplexShape.down ℕ).symm 1 1 2 rfl := by
    rw [HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
      HomologicalComplex₂.ι_D₂, K.opBicomplex.d₁_eq _ h₁ 0 2 rfl,
      K.opBicomplex.d₂_eq _ 1 h₀ 2 rfl, e₁, e₂, pow_one, one_smul, Units.neg_smul, one_smul,
      sub_eq_add_neg]
  exact congrArg Quiver.Hom.unop key

variable {ι : Type*} (c : ComplexShape ι)

/-- The horizontal differential `X^alt_{1,q} ⟶ X^alt_{0,q}` is `d₀ - d₁` in internal degree `q`. -/
theorem alternatingFaceMapDoubleComplex_d_one_zero (X : SimplicialObject (HomologicalComplex C c))
    (q : ι) :
    (((alternatingFaceMapDoubleComplex C c).obj X).d 1 0).f q = (X.δ 0).f q - (X.δ 1).f q := by
  change ((AlternatingFaceMapComplex.obj X).d (0 + 1) 0).f q = _
  rw [AlternatingFaceMapComplex.obj_d_eq]
  simp [Fin.sum_univ_two, HomologicalComplex.add_f_apply, HomologicalComplex.neg_f_apply]
  exact (sub_eq_add_neg _ _).symm

/-- For the constant simplicial object at a complex `K`, the horizontal differential
`X^alt_{2,*} ⟶ X^alt_{1,*}` is the identity `𝟙 - 𝟙 + 𝟙` of `K`. -/
theorem alternatingFaceMapDoubleComplex_const_d_two_one (K : HomologicalComplex C c) :
    ((alternatingFaceMapDoubleComplex C c).obj ((SimplicialObject.const _).obj K)).d 2 1 =
      𝟙 K := by
  change (AlternatingFaceMapComplex.obj ((SimplicialObject.const _).obj K)).d (1 + 1) 1 = _
  rw [AlternatingFaceMapComplex.obj_d_eq]
  simp [Fin.sum_univ_three, SimplicialObject.δ]

/-- For the constant simplicial object at a complex `K`, the horizontal differential
`X^alt_{1,*} ⟶ X^alt_{0,*}` is `𝟙 - 𝟙 = 0`. -/
theorem alternatingFaceMapDoubleComplex_const_d_one_zero (K : HomologicalComplex C c) :
    ((alternatingFaceMapDoubleComplex C c).obj ((SimplicialObject.const _).obj K)).d 1 0 = 0 := by
  change (AlternatingFaceMapComplex.obj ((SimplicialObject.const _).obj K)).d (0 + 1) 0 = _
  rw [AlternatingFaceMapComplex.obj_d_eq]
  simp [Fin.sum_univ_two, SimplicialObject.δ]
  rfl

/-- The horizontal differential `Z^alt_{0,q} ⟶ Z^alt_{1,q}` is `d⁰ - d¹` in internal degree `q`. -/
theorem alternatingCofaceMapDoubleComplex_d_zero_one
    (Z : CosimplicialObject (HomologicalComplex C c)) (q : ι) :
    (((alternatingCofaceMapDoubleComplex C c).obj Z).d 0 1).f q = (Z.δ 0).f q - (Z.δ 1).f q := by
  have h : (AlternatingCofaceMapComplex.obj Z).d 0 1 = AlternatingCofaceMapComplex.objD Z 0 :=
    by simp [AlternatingCofaceMapComplex.obj, CochainComplex.of.d]
  change ((AlternatingCofaceMapComplex.obj Z).d 0 1).f q = _
  rw [h]
  simp [Fin.sum_univ_two, HomologicalComplex.add_f_apply, HomologicalComplex.neg_f_apply]
  exact (sub_eq_add_neg _ _).symm

/-- For the constant cosimplicial object at a complex `K`, the horizontal differential
`Z^alt_{1,*} ⟶ Z^alt_{2,*}` is the identity `𝟙 - 𝟙 + 𝟙` of `K`. -/
theorem alternatingCofaceMapDoubleComplex_const_d_one_two (K : HomologicalComplex C c) :
    ((alternatingCofaceMapDoubleComplex C c).obj ((CosimplicialObject.const _).obj K)).d 1 2 =
      𝟙 K := by
  have h : (AlternatingCofaceMapComplex.obj ((CosimplicialObject.const _).obj K)).d 1 2 =
      AlternatingCofaceMapComplex.objD ((CosimplicialObject.const _).obj K) 1 :=
    by simp [AlternatingCofaceMapComplex.obj, CochainComplex.of.d]
  change (AlternatingCofaceMapComplex.obj ((CosimplicialObject.const _).obj K)).d 1 2 = _
  rw [h]
  simp [Fin.sum_univ_three, CosimplicialObject.δ]
  rfl

end AlternatingFaceMapComplexTotalSanity

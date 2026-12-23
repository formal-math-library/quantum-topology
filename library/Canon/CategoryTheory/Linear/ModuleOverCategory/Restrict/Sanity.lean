import Canon.CategoryTheory.Linear.ModuleOverCategory.Restrict

namespace CategoryTheory.ModuleOverCategoryRestrictSanity

open ChainDGCategory DGSymmetricMonoidalCategory
open scoped TensorProduct

/-- The grading of `ℚ` concentrated in degree `0`. -/
def deg0 (n : ℤ) : Submodule ℚ ℚ where
  carrier := {x | n = 0 ∨ x = 0}
  add_mem' := by
    rintro a b (h | rfl) hb
    · exact Or.inl h
    · simpa using hb
  zero_mem' := Or.inr rfl
  smul_mem' := by
    rintro r x (h | rfl)
    · exact Or.inl h
    · exact Or.inr (smul_zero r)

/-- The decomposition of `ℚ` graded in degree `0` only. -/
@[instance_reducible]
def deg0Decomposition : DirectSum.Decomposition deg0 :=
  DirectSum.Decomposition.ofLinearMap _
    (DirectSum.lof ℚ ℤ (fun n => deg0 n) 0 ∘ₗ
      LinearMap.id.codRestrict (deg0 0) (fun _ => Or.inl rfl))
    (by ext; simp; rfl)
    (by
      refine DirectSum.linearMap_ext ℚ fun i => ?_
      apply LinearMap.ext
      rintro ⟨x, hx | hx⟩
      · subst hx; simp; rfl
      · subst hx
        have h0 : (⟨0, Or.inr rfl⟩ : deg0 i) = 0 := rfl
        rw [h0, map_zero, map_zero])

/-- One object; every hom-module is `ℚ`, composition is multiplication. -/
def Pt : Type := PUnit.{1}

/-- The object of `Pt`. -/
def ptStar : Pt := PUnit.unit

instance : Category.{0} Pt where
  Hom _ _ := ℚ
  id _ := (1 : ℚ)
  comp f g := (f * g : ℚ)
  id_comp f := one_mul (f : ℚ)
  comp_id f := mul_one (f : ℚ)
  assoc f g h := mul_assoc (f : ℚ) g h

theorem pt_add_mul (a b c : ℚ) : (a + b) * c = a * c + b * c := add_mul a b c
theorem pt_mul_add (a b c : ℚ) : a * (b + c) = a * b + a * c := mul_add a b c
theorem pt_smul_mul (r a b : ℚ) : (r • a) * b = r • (a * b) := smul_mul_assoc r a b
theorem pt_mul_smul (r a b : ℚ) : a * (r • b) = r • (a * b) := mul_smul_comm r a b
theorem pt_ring3 (f g h : ℚ) : f * g * h * 1 = 1 * (f * (g * h)) := by ring
theorem pt_dt (p : ℤ) (f g : ℚ) : (0 : ℚ) = 0 * g + p.negOnePow • (f * 0) := by simp

theorem pt_mem {p q : ℤ} {f g : ℚ} (hf : p = 0 ∨ f = 0) (hg : q = 0 ∨ g = 0) :
    p + q = 0 ∨ f * g = 0 := by
  rcases hf with rfl | rfl
  · rcases hg with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (mul_zero f)
  · exact Or.inr (zero_mul g)

theorem pt_tc {p q : ℤ} {f g f' g' : ℚ} (hf : p = 0 ∨ f = 0) :
    f * g * (f' * g') = (p * q).negOnePow • (f * f' * (g * g')) := by
  rcases hf with rfl | rfl
  · simp only [zero_mul, Int.negOnePow_zero, one_smul]; ring
  · simp

theorem pt_bn {p q : ℤ} {f g : ℚ} (hf : p = 0 ∨ f = 0) :
    f * g * 1 = (p * q).negOnePow • (1 * (g * f)) := by
  rcases hf with rfl | rfl
  · simp only [zero_mul, Int.negOnePow_zero, one_smul]; ring
  · simp

/-- Multiplication of `ℚ`, as the tensor product of morphisms of `Pt`. -/
def ptTensor : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun a b => a * b) add_mul smul_mul_assoc mul_add mul_smul_comm

instance : Preadditive Pt where
  homGroup _ _ := inferInstanceAs (AddCommGroup ℚ)
  add_comp _ _ _ f f' g := pt_add_mul f f' g
  comp_add _ _ _ f g g' := pt_mul_add f g g'

instance : Linear ℚ Pt where
  homModule _ _ := inferInstanceAs (Module ℚ ℚ)
  smul_comp _ _ _ r f g := pt_smul_mul r f g
  comp_smul _ _ _ f r g := pt_mul_smul r f g

instance : ChainDGCategory ℚ Pt where
  homDeg _ _ := deg0
  decomposition _ _ := deg0Decomposition
  d _ _ := 0
  d_mem _ := Or.inr rfl
  d_d _ := rfl
  id_mem _ := Or.inl rfl
  comp_mem hf hg := pt_mem hf hg
  d_comp f g hg := by simp

instance : DGSymmetricMonoidalCategory ℚ Pt where
  tensorObj X _ := X
  tensorHom := ptTensor
  tensorHom_mem := by
    intro _ _ _ _ _ _ _ _ hf hg
    exact pt_mem hf hg
  d_tensorHom := by
    intro _ _ _ _ p f g _
    exact pt_dt p f g
  tensorHom_id _ _ := mul_one (1 : ℚ)
  tensorHom_comp := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ hf _
    exact pt_tc hf
  associator _ _ _ := Iso.refl _
  associator_mem _ _ _ := ⟨Or.inl rfl, rfl⟩
  associator_naturality := by
    intro _ _ _ _ _ _ f g h
    exact pt_ring3 f g h
  braiding _ _ := Iso.refl _
  braiding_mem _ _ := ⟨Or.inl rfl, rfl⟩
  braiding_naturality := by
    intro _ _ _ _ _ _ _ _ hf _
    exact pt_bn hf
  pentagon _ _ _ _ := (by norm_num : (1 : ℚ) * 1 * (1 * (1 * 1)) = 1 * 1)
  hexagon _ _ _ := (by norm_num : (1 : ℚ) * (1 * 1) = 1 * 1 * (1 * (1 * 1)))
  symmetry _ _ := mul_one (1 : ℚ)

theorem pt_double_natural (f g : ℚ) : f * g * 2 = 2 * (f * g) := by ring
theorem pt_double_assoc : (2 : ℚ) * 1 * (2 * 1) = 1 * (1 * 2 * 2) := by norm_num
theorem pt_double_symm : (1 : ℚ) * 2 = 2 * 1 := by norm_num

/-- The identity functor of `Pt` with structure maps `μ = 2` (closed of degree `0`). -/
def ptDouble : DGSymmetricMonoidalFunctor ℚ Pt Pt where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem h := h
  map_d _ := rfl
  μ _ _ := (2 : ℚ)
  μ_mem _ _ := ⟨Or.inl rfl, rfl⟩
  μ_natural f g := pt_double_natural f g
  associativity _ _ _ := pt_double_assoc
  symmetry _ _ := pt_double_symm

theorem pt_act_mem {p q : ℤ} {f m : ℚ} (hf : p = 0 ∨ f = 0) (hm : q = 0 ∨ m = 0) :
    q + p = 0 ∨ f * m = 0 := by
  rcases hf with rfl | rfl
  · rcases hm with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (mul_zero f)
  · exact Or.inr (zero_mul m)

theorem pt_act_comp (f g m : ℚ) : f * g * m = g * (f * m) := by ring

theorem pt_μ_act {p q : ℤ} {f g m m' : ℚ} (hm : p = 0 ∨ m = 0) :
    f * m * (g * m') = (p * q).negOnePow • (f * g * (m * m')) := by
  rcases hm with rfl | rfl
  · simp only [zero_mul, Int.negOnePow_zero, one_smul]; ring
  · simp

theorem pt_μ_assoc (m m' m'' : ℚ) : 1 * (m * m' * m'') = m * (m' * m'') := by ring

theorem pt_μ_braiding {p q : ℤ} {m m' : ℚ} (hm : p = 0 ∨ m = 0) :
    1 * (m * m') = (p * q).negOnePow • (m' * m) := by
  rcases hm with rfl | rfl
  · simp only [zero_mul, Int.negOnePow_zero, one_smul]; ring
  · simp

/-- The regular module of `Pt`: `ℚ` in degree `0`, `d = 0`, `act f m = f m`, `μ` the product. -/
noncomputable def ptModule : LeftModule.{0, 0, 0, 0} ℚ Pt where
  obj _ := ModuleCat.of ℚ ℚ
  deg _ := deg0
  decomposition _ := deg0Decomposition
  d _ := 0
  d_mem _ := Or.inr rfl
  d_d _ := rfl
  act := ptTensor
  act_mem hf hm := pt_act_mem hf hm
  d_act {_ _ p f} m _ := pt_dt p f m
  act_id m := one_mul (m : ℚ)
  act_comp f g m := pt_act_comp f g m
  μ _ _ := TensorProduct.lift ptTensor
  μ_mem {_ _ _ _ m m'} hm hm' := by
    simp only [TensorProduct.lift.tmul]
    exact pt_mem hm hm'
  d_μ {_ _ p m} m' _ := by
    simp only [TensorProduct.lift.tmul, LinearMap.zero_apply, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, map_zero, add_zero, smul_zero]
  μ_act {_ _ _ _ p q} f {g m} m' hm _ := by
    simp only [TensorProduct.lift.tmul]
    exact pt_μ_act hm
  μ_assoc m m' m'' := by
    simp only [TensorProduct.lift.tmul]
    exact pt_μ_assoc m m' m''
  μ_braiding {_ _ p q m m'} hm _ := by
    simp only [TensorProduct.lift.tmul]
    exact pt_μ_braiding hm

/-- Restricting the regular module of `Pt` along `ptDouble` gives the structure map
`m ⊗ m' ↦ 2 m m'`: the composite of `N.μ` with `N` applied to `μ_f = 2`. -/
theorem restrictScalarsMonoidalObj_μ_pt (X Y : Pt) (m m' : ℚ) :
    (LeftModule.restrictScalarsMonoidalObj ptDouble ptModule).μ X Y (m ⊗ₜ m') = 2 * (m * m') := by
  change ptModule.act (2 : ℚ) (ptModule.μ _ _ (m ⊗ₜ m')) = _
  simp only [ptModule]
  rfl

/-- The restricted action at `Pt`: `g` acts as `g * m`. -/
theorem restrictScalarsMonoidal_map_pt (X Y : Pt) (g : X ⟶ Y) (m : ℚ) :
    (LeftModule.restrictScalarsMonoidalObj ptDouble ptModule).act g m = (show ℚ from g) * m :=
  rfl

/-- The restricted module's structure maps are not zero: there are a symmetric monoidal functor
`f`, a module `N` and elements `m`, `m'` with `(f ^* N).μ (m ⊗ m') ≠ 0`. -/
theorem restrictScalarsMonoidal_μ_ne_zero :
    ∃ (A : Type) (_ : Category.{0} A) (_ : Preadditive A) (_ : Linear ℚ A)
      (_ : ChainDGCategory ℚ A) (_ : DGSymmetricMonoidalCategory ℚ A)
      (f : DGSymmetricMonoidalFunctor ℚ A A) (N : LeftModule.{0, 0, 0, 0} ℚ A) (X Y : A)
      (m : ((LeftModule.restrictScalarsMonoidal f).obj N).obj X)
      (m' : ((LeftModule.restrictScalarsMonoidal f).obj N).obj Y),
      ((LeftModule.restrictScalarsMonoidal f).obj N).μ X Y (m ⊗ₜ m') ≠ 0 := by
  refine ⟨Pt, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ptDouble, ptModule, ptStar, ptStar, (1 : ℚ), (1 : ℚ), ?_⟩
  change ptModule.act (2 : ℚ) (ptModule.μ ptStar ptStar ((1 : ℚ) ⊗ₜ (1 : ℚ))) ≠ 0
  simp only [ptModule]
  show (2 : ℚ) * (1 * 1) ≠ 0
  norm_num

end CategoryTheory.ModuleOverCategoryRestrictSanity

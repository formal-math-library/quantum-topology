/-
The path object of a differential graded symmetric monoidal category in characteristic zero.
-/
import Canon.Lemmas.CategoryTheory.Twisted.ClosedMorphisms
import Canon.Lemmas.CategoryTheory.Twisted.PolynomialPaths

/-!
# Path objects of differential graded symmetric monoidal categories

The polynomial forms `K[t, dt]` on the interval are a graded commutative algebra. So the morphisms
of a differential graded symmetric monoidal category `C` over a field `K` of characteristic `0` with
coefficients in these forms are the morphisms of another one.

## Main definitions

* `CategoryTheory.PathCategory`: the category of morphisms `p + dt q` for polynomial paths `p`, `q`.
-/

universe w v u

noncomputable section

namespace CategoryTheory

open ChainDGCategory DGSymmetricMonoidalCategory

namespace ChainDGCategory

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] {X Y Z : C}

variable (X Y) in
/-- The linear map that multiplies the morphisms of degree `n` by `(-1) ^ n`. -/
abbrev parity : (X ⟶ Y) →ₗ[R] (X ⟶ Y) := gradedScale (fun n => ((n.negOnePow : ℤ) : R)) X Y

theorem parity_of_mem {n : ℤ} {f : X ⟶ Y} (hf : f ∈ homDeg X Y n) :
    parity X Y f = n.negOnePow • f := by
  obtain ⟨m, rfl⟩ : ∃ m : homDeg X Y n, (m : X ⟶ Y) = f := ⟨⟨f, hf⟩, rfl⟩
  simp only [gradedScale, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe, ← DirectSum.lof_eq_of R,
    DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.subtype_apply, Units.smul_def,
    Int.cast_smul_eq_zsmul]

theorem parity_of_zero {f : X ⟶ Y} (hf : f ∈ homDeg X Y 0) : parity X Y f = f := by
  rw [parity_of_mem hf, Int.negOnePow_zero, one_smul]

/-- Linear maps are equal if they agree on the morphisms that have a degree. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module R M] {F G : (X ⟶ Y) →ₗ[R] M}
    (h : ∀ n, ∀ f ∈ homDeg X Y n, F f = G f) : F = G := by
  refine LinearMap.ext fun f => ?_
  induction f using DirectSum.Decomposition.inductionOn (ℳ := homDeg X Y) with
  | zero => simp
  | homogeneous f => exact h _ f f.2
  | add f g hf hg => rw [map_add, map_add, hf, hg]

theorem parity_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    parity X Z (f ≫ g) = parity X Y f ≫ parity Y Z g := by
  refine LinearMap.congr_fun (f := parity X Z ∘ₗ Linear.leftComp R Z f)
    (g := Linear.leftComp R Z (parity X Y f) ∘ₗ parity Y Z) (linearMap_ext fun q g hg => ?_) g
  refine LinearMap.congr_fun (f := parity X Z ∘ₗ Linear.rightComp R X g)
    (g := Linear.rightComp R X (parity Y Z g) ∘ₗ parity X Y) (linearMap_ext fun p f hf => ?_) f
  simp only [LinearMap.comp_apply, Linear.rightComp_apply, parity_of_mem (comp_mem hf hg),
    parity_of_mem hf, parity_of_mem hg, Int.negOnePow_add, Units.smul_def, Units.val_mul,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, mul_comm]

theorem parity_parity (f : X ⟶ Y) : parity X Y (parity X Y f) = f := by
  refine LinearMap.congr_fun (f := parity X Y ∘ₗ parity X Y) (g := LinearMap.id)
    (linearMap_ext fun n f hf => ?_) f
  rw [LinearMap.comp_apply, parity_of_mem hf, Units.smul_def, map_zsmul, parity_of_mem hf,
    Units.smul_def, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul,
    LinearMap.id_apply]

theorem parity_d (f : X ⟶ Y) : parity X Y (d X Y f) = -d X Y (parity X Y f) := by
  refine LinearMap.congr_fun (f := parity X Y ∘ₗ d X Y) (g := -(d X Y ∘ₗ parity X Y))
    (linearMap_ext fun n f hf => ?_) f
  rw [LinearMap.comp_apply, parity_of_mem (d_mem hf), LinearMap.neg_apply, LinearMap.comp_apply,
    parity_of_mem hf, Int.negOnePow_sub, Int.negOnePow_one, Units.smul_def, Units.smul_def,
    map_zsmul, mul_neg_one, Units.val_neg, neg_smul]

theorem parity_tensorHom [DGSymmetricMonoidalCategory R C] {X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    parity _ _ (tensorHom f g) = tensorHom (parity _ _ f) (parity _ _ g) := by
  refine LinearMap.congr_fun (f := parity _ _ ∘ₗ tensorHom f)
    (g := tensorHom (parity _ _ f) ∘ₗ parity _ _) (linearMap_ext fun q g hg => ?_) g
  refine LinearMap.congr_fun (f := parity _ _ ∘ₗ tensorHom.flip g)
    (g := tensorHom.flip (parity _ _ g) ∘ₗ parity _ _) (linearMap_ext fun p f hf => ?_) f
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, parity_of_mem (tensorHom_mem hf hg),
    parity_of_mem hf, parity_of_mem hg, Int.negOnePow_add, Units.smul_def, Units.val_mul,
    map_zsmul, LinearMap.smul_apply, smul_smul]

end ChainDGCategory

open PathForm

/-- The objects of the path object of `C`, which are those of `C`. -/
structure PathCategory (K : Type w) (C : Type u) : Type u where
  /-- The object of `C`. -/
  obj : C

namespace PathCategory

variable {K : Type w} [Field K] {C : Type u} [Category.{v} C] [Preadditive C] [Linear K C]
  [ChainDGCategory K C]

instance : Category (PathCategory K C) where
  Hom X Y := PathForm K (X.obj ⟶ Y.obj)
  id X := const (𝟙 X.obj)
  comp f g := mul (Linear.comp _ _ _) .id (parity _ _) f g
  id_comp _ := PathForm.ext (by simp) (by simp)
  comp_id _ := PathForm.ext (by simp) (by simp [parity_of_zero (id_mem _)])
  assoc _ _ _ := PathForm.ext (by simp) (by simp [parity_comp, add_assoc])

instance : Preadditive (PathCategory K C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (PathForm K (X.obj ⟶ Y.obj)))
  add_comp X Y Z :=
    (mul (Linear.comp X.obj Y.obj Z.obj) .id (parity Y.obj Z.obj)).map_add₂
  comp_add X Y Z f :=
    (mul (Linear.comp X.obj Y.obj Z.obj) .id (parity Y.obj Z.obj) f).map_add

instance : Linear K (PathCategory K C) where
  homModule X Y := inferInstanceAs (Module K (PathForm K (X.obj ⟶ Y.obj)))
  smul_comp X Y Z :=
    (mul (Linear.comp X.obj Y.obj Z.obj) .id (parity Y.obj Z.obj)).map_smul₂
  comp_smul X Y Z f :=
    (mul (Linear.comp X.obj Y.obj Z.obj) .id (parity Y.obj Z.obj) f).map_smul

section Values

variable {X Y Z : PathCategory K C} (f : X ⟶ Y) (g : Y ⟶ Z) (t : K)

theorem value_comp : value t (f ≫ g) = value t f ≫ value t g := rfl

theorem speed_comp : speed t (f ≫ g) =
    value t f ≫ speed t g + speed t f ≫ parity Y.obj Z.obj (value t g) := rfl

end Values

theorem value_id (X : PathCategory K C) (t : K) : value t (𝟙 X) = 𝟙 X.obj := value_const t _

theorem speed_id (X : PathCategory K C) (t : K) : speed t (𝟙 X) = 0 := rfl

/-- A constant path of morphisms. -/
abbrev constHom {X Y : PathCategory K C} (f : X.obj ⟶ Y.obj) : X ⟶ Y := PathForm.const f

theorem comp_eq_constHom {X Y Z : PathCategory K C} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X.obj ⟶ Y.obj}
    {g' : Y.obj ⟶ Z.obj} (hf : f = constHom f') (hg : g = constHom g') :
    f ≫ g = constHom (f' ≫ g') := by
  subst hf hg
  exact PathForm.ext (fun t => by simp [value_comp]) fun t => by simp [speed_comp]

/-- A constant path of isomorphisms. -/
def constIso {X Y : PathCategory K C} (e : X.obj ≅ Y.obj) : X ≅ Y where
  hom := constHom e.hom
  inv := constHom e.inv
  hom_inv_id := (comp_eq_constHom rfl rfl).trans (congrArg const e.hom_inv_id)
  inv_hom_id := (comp_eq_constHom rfl rfl).trans (congrArg const e.inv_hom_id)

section Unions

variable [DGSymmetricMonoidalCategory K C] {X X' Y Y' Z Z' : PathCategory K C}

/-- The union of two objects. -/
abbrev union (X Y : PathCategory K C) : PathCategory K C := ⟨tensorObj X.obj Y.obj⟩

/-- The union of two morphisms. -/
def unionHom : (X ⟶ X') →ₗ[K] (Y ⟶ Y') →ₗ[K] (union X Y ⟶ union X' Y') :=
  mul tensorHom (parity _ _) .id

theorem value_unionHom (f : X ⟶ X') (g : Y ⟶ Y') (t : K) :
    value t (unionHom f g) = tensorHom (value t f) (value t g) := rfl

theorem speed_unionHom (f : X ⟶ X') (g : Y ⟶ Y') (t : K) : speed t (unionHom f g) =
    tensorHom (parity _ _ (value t f)) (speed t g) + tensorHom (speed t f) (value t g) := rfl

theorem unionHom_constHom (f : X.obj ⟶ X'.obj) (g : Y.obj ⟶ Y'.obj) :
    unionHom (constHom f : X ⟶ X') (constHom g : Y ⟶ Y') = constHom (tensorHom f g) :=
  PathForm.ext (fun t => by
    rw [value_unionHom, value_const, value_const]
    exact (value_const t _).symm) fun t => by
    rw [speed_unionHom, speed_const, speed_const]
    simp

theorem unionHom_associator (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    unionHom (unionHom f g) h ≫ (constHom (associator X'.obj Y'.obj Z'.obj).hom :
        union (union X' Y') Z' ⟶ union X' (union Y' Z')) =
      (constHom (associator X.obj Y.obj Z.obj).hom : union (union X Y) Z ⟶ union X (union Y Z)) ≫
        unionHom f (unionHom g h) :=
  PathForm.ext (fun t => by
    have e := associator_naturality (value t f) (value t g) (value t h)
    show tensorHom (tensorHom (value t f) (value t g)) (value t h) ≫
        value t (const (associator X'.obj Y'.obj Z'.obj).hom) =
      value t (const (associator X.obj Y.obj Z.obj).hom) ≫
        tensorHom (value t f) (tensorHom (value t g) (value t h))
    rw [value_const, value_const, e]) fun t => by
    have e := fun f' g' h' => associator_naturality (X := X.obj) (X' := X'.obj) (Y := Y.obj)
      (Y' := Y'.obj) (Z := Z.obj) (Z' := Z'.obj) f' g' h'
    show tensorHom (tensorHom (value t f) (value t g)) (value t h) ≫
          speed t (const (associator X'.obj Y'.obj Z'.obj).hom) +
        (tensorHom (parity _ _ (tensorHom (value t f) (value t g))) (speed t h) + tensorHom
          (tensorHom (parity _ _ (value t f)) (speed t g) + tensorHom (speed t f) (value t g))
            (value t h)) ≫ parity _ _ (value t (const (associator X'.obj Y'.obj Z'.obj).hom)) =
      value t (const (associator X.obj Y.obj Z.obj).hom) ≫
        (tensorHom (parity _ _ (value t f)) (tensorHom (parity _ _ (value t g)) (speed t h) +
          tensorHom (speed t g) (value t h)) + tensorHom (speed t f) (tensorHom (value t g)
            (value t h))) + speed t (const (associator X.obj Y.obj Z.obj).hom) ≫
              parity _ _ (tensorHom (value t f) (tensorHom (value t g) (value t h)))
    rw [value_const, value_const, parity_of_zero (associator_mem _ _ _).1, parity_tensorHom]
    simp [e, add_assoc]

end Unions

variable [CharZero K]

theorem slope_comp {X Y Z : PathCategory K C} (f : X ⟶ Y) (g : Y ⟶ Z) (t : K) :
    slope t (f ≫ g) = slope t f ≫ value t g + value t f ≫ slope t g :=
  slope_mul _ _ (Linear.comp X.obj Y.obj Z.obj) _ _ _

instance : ChainDGCategory K (PathCategory K C) where
  homDeg X Y := degree (homDeg X.obj Y.obj)
  decomposition X Y := (isInternal_degree (homDeg X.obj Y.obj)).chooseDecomposition
  d X Y := differential (d X.obj Y.obj)
  d_mem {X Y n f} hf := mem_degree.2 fun t => ⟨d_mem (mem_degree.1 hf t).1, by
    have h := slope_mem (S := homDeg X.obj Y.obj n) f t fun t => (mem_degree.1 hf t).1
    have h' := d_mem (mem_degree.1 hf t).2
    rw [add_sub_cancel_right] at h'
    rw [sub_add_cancel]
    exact sub_mem h h'⟩
  d_d f := differential_differential _ f fun g => d_d g
  id_mem X := mem_degree.2 fun t => ⟨(value_const t (𝟙 X.obj)).symm ▸ id_mem X.obj, zero_mem _⟩
  comp_mem {X Y Z p q f g} hf hg := mem_degree.2 fun t =>
    ⟨comp_mem (mem_degree.1 hf t).1 (mem_degree.1 hg t).1, by
      have h₁ := comp_mem (mem_degree.1 hf t).1 (mem_degree.1 hg t).2
      have h₂ := comp_mem (mem_degree.1 hf t).2 (mem_degree.1 hg t).1
      rw [speed_comp, parity_of_mem (mem_degree.1 hg t).1, Units.smul_def, Preadditive.comp_zsmul]
      rw [← add_assoc] at h₁
      rw [add_right_comm] at h₂
      exact add_mem h₁ (zsmul_mem h₂ _)⟩
  d_comp {X Y Z n} f {g} hg := PathForm.ext (fun t => d_comp (value t f) (mem_degree.1 hg t).1)
    fun t => by
      have h₁ := (mem_degree.1 hg t).1
      have h₂ := (mem_degree.1 hg t).2
      show slope t (f ≫ g) - d _ _ (value t f ≫ speed t g + speed t f ≫ parity _ _ (value t g)) =
        value t f ≫ (slope t g - d _ _ (speed t g)) + speed t f ≫ parity _ _ (d _ _ (value t g)) +
          n.negOnePow • (d _ _ (value t f) ≫ speed t g +
            (slope t f - d _ _ (speed t f)) ≫ parity _ _ (value t g))
      rw [slope_comp, map_add, d_comp _ h₂, parity_of_mem h₁, parity_of_mem (d_mem h₁)]
      obtain h | h := Int.even_or_odd n
      · simp [Int.negOnePow_even n h, Int.negOnePow_succ, Int.negOnePow_sub, d_comp _ h₁]
        abel
      · simp [Int.negOnePow_odd n h, Int.negOnePow_succ, Int.negOnePow_sub, d_comp _ h₁]
        abel

theorem closedDegZero_constHom {X Y : PathCategory K C} {f : X.obj ⟶ Y.obj}
    (hf : closedDegZero C f) : closedDegZero (PathCategory K C) (constHom f : X ⟶ Y) :=
  ⟨mem_degree.2 fun t => ⟨(value_const t f).symm ▸ hf.1, zero_mem _⟩,
    PathForm.ext (fun t => (congrArg _ (value_const t f)).trans hf.2) fun t => by
      show slope t (const f) - d _ _ (speed t (const f)) = 0
      rw [slope_const, speed_const, map_zero, sub_zero]⟩

section Monoidal

variable [DGSymmetricMonoidalCategory K C] {X X' X'' Y Y' Y'' : PathCategory K C} {p q : ℤ}

theorem slope_unionHom (f : X ⟶ X') (g : Y ⟶ Y') (t : K) : slope t (unionHom f g) =
    tensorHom (slope t f) (value t g) + tensorHom (value t f) (slope t g) := slope_mul _ _ _ _ _ _

theorem unionHom_mem {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : f ∈ homDeg X X' p) (hg : g ∈ homDeg Y Y' q) :
    unionHom f g ∈ homDeg _ _ (p + q) := mem_degree.2 fun t =>
  ⟨tensorHom_mem (mem_degree.1 hf t).1 (mem_degree.1 hg t).1, by
    have h₁ := tensorHom_mem (mem_degree.1 hf t).1 (mem_degree.1 hg t).2
    have h₂ := tensorHom_mem (mem_degree.1 hf t).2 (mem_degree.1 hg t).1
    rw [speed_unionHom, parity_of_mem (mem_degree.1 hf t).1, Units.smul_def, map_zsmul,
      LinearMap.smul_apply]
    rw [← add_assoc] at h₁
    rw [add_right_comm] at h₂
    exact add_mem (zsmul_mem h₁ _) h₂⟩

theorem d_unionHom {f : X ⟶ X'} (g : Y ⟶ Y') (hf : f ∈ homDeg X X' p) :
    d _ _ (unionHom f g) = unionHom (d _ _ f) g + p.negOnePow • unionHom f (d _ _ g) :=
  PathForm.ext (fun t => d_tensorHom (value t g) (mem_degree.1 hf t).1) fun t => by
    have h₁ := (mem_degree.1 hf t).1
    have h₂ := (mem_degree.1 hf t).2
    show slope t (unionHom f g) - d (tensorObj X.obj Y.obj) (tensorObj X'.obj Y'.obj)
        (tensorHom (parity _ _ (value t f)) (speed t g) + tensorHom (speed t f) (value t g)) =
      tensorHom (parity _ _ (d _ _ (value t f))) (speed t g) +
        tensorHom (slope t f - d _ _ (speed t f)) (value t g) +
          p.negOnePow • (tensorHom (parity _ _ (value t f)) (slope t g - d _ _ (speed t g)) +
            tensorHom (speed t f) (d _ _ (value t g)))
    rw [slope_unionHom, map_add, d_tensorHom _ h₂, parity_of_mem h₁,
      parity_of_mem (d_mem h₁)]
    obtain h | h := Int.even_or_odd p
    · simp [Int.negOnePow_even p h, Int.negOnePow_succ, Int.negOnePow_sub, d_tensorHom _ h₁]
      abel
    · simp [Int.negOnePow_odd p h, Int.negOnePow_succ, Int.negOnePow_sub, d_tensorHom _ h₁]
      abel

theorem unionHom_comp {f : X ⟶ X'} (f' : X' ⟶ X'') (g : Y ⟶ Y') {g' : Y' ⟶ Y''}
    (hf : f ∈ homDeg X X' p) (hg' : g' ∈ homDeg Y' Y'' q) :
    unionHom f g ≫ unionHom f' g' = (p * q).negOnePow • unionHom (f ≫ f') (g ≫ g') :=
  PathForm.ext (fun t => tensorHom_comp _ _ (mem_degree.1 hf t).1 (mem_degree.1 hg' t).1)
    fun t => by
      have h₁ := (mem_degree.1 hf t).1
      have h₃ := (mem_degree.1 hg' t).1
      have e₃ := fun f' g => tensorHom_comp (X'' := X''.obj) (Y := Y.obj) f' g h₁ h₃
      have e₄ := fun f' g => tensorHom_comp (X'' := X''.obj) (Y := Y.obj) f' g h₁
        (mem_degree.1 hg' t).2
      have e₅ := fun f' g => tensorHom_comp (X'' := X''.obj) (Y := Y.obj) f' g
        (mem_degree.1 hf t).2 h₃
      rw [mul_add, mul_one, Int.negOnePow_add] at e₄
      rw [add_mul, one_mul, Int.negOnePow_add] at e₅
      show tensorHom (value t f) (value t g) ≫ (tensorHom (parity _ _ (value t f')) (speed t g') +
          tensorHom (speed t f') (value t g')) + (tensorHom (parity _ _ (value t f)) (speed t g) +
          tensorHom (speed t f) (value t g)) ≫ parity _ _ (tensorHom (value t f') (value t g')) =
        (p * q).negOnePow • (tensorHom (parity _ _ (value t f ≫ value t f')) (value t g ≫ speed t g'
          + speed t g ≫ parity _ _ (value t g')) + tensorHom (value t f ≫ speed t f' +
            speed t f ≫ parity _ _ (value t f')) (value t g ≫ value t g'))
      rw [parity_tensorHom, parity_comp, parity_of_mem h₁, parity_of_mem h₃]
      obtain hp | hp := Int.units_eq_one_or p.negOnePow <;>
      obtain hq | hq := Int.units_eq_one_or q.negOnePow <;>
      obtain h | h := Int.units_eq_one_or (p * q).negOnePow <;>
      simp [hp, hq, h, e₃, e₄, e₅] <;> abel

theorem unionHom_braiding {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : f ∈ homDeg X X' p)
    (hg : g ∈ homDeg Y Y' q) :
    unionHom f g ≫ (constHom (braiding X'.obj Y'.obj).hom : union X' Y' ⟶ union Y' X') =
      (p * q).negOnePow • ((constHom (braiding X.obj Y.obj).hom : union X Y ⟶ union Y X) ≫
        unionHom g f) :=
  PathForm.ext (fun t => by
    have e := braiding_naturality (mem_degree.1 hf t).1 (mem_degree.1 hg t).1
    show tensorHom (value t f) (value t g) ≫ value t (const (braiding X'.obj Y'.obj).hom) =
      (p * q).negOnePow • (value t (const (braiding X.obj Y.obj).hom) ≫
        tensorHom (value t g) (value t f))
    rw [value_const, value_const, e]) fun t => by
    have h₁ := (mem_degree.1 hf t).1
    have h₃ := (mem_degree.1 hg t).1
    have e₁ := braiding_naturality h₁ (mem_degree.1 hg t).2
    have e₂ := braiding_naturality (mem_degree.1 hf t).2 h₃
    rw [mul_add, mul_one, Int.negOnePow_add] at e₁
    rw [add_mul, one_mul, Int.negOnePow_add] at e₂
    show tensorHom (value t f) (value t g) ≫ speed t (const (braiding X'.obj Y'.obj).hom) +
        (tensorHom (parity _ _ (value t f)) (speed t g) + tensorHom (speed t f) (value t g)) ≫
          parity _ _ (value t (const (braiding X'.obj Y'.obj).hom)) =
      (p * q).negOnePow • (value t (const (braiding X.obj Y.obj).hom) ≫
        (tensorHom (parity _ _ (value t g)) (speed t f) + tensorHom (speed t g) (value t f)) +
          speed t (const (braiding X.obj Y.obj).hom) ≫
            parity _ _ (tensorHom (value t g) (value t f)))
    rw [value_const, value_const, parity_of_zero (braiding_mem _ _).1, parity_of_mem h₁,
      parity_of_mem h₃]
    obtain hp | hp := Int.units_eq_one_or p.negOnePow <;>
    obtain hq | hq := Int.units_eq_one_or q.negOnePow <;>
    obtain h | h := Int.units_eq_one_or (p * q).negOnePow <;>
    simp [hp, hq, h] at e₁ e₂ ⊢ <;> rw [e₁, e₂] <;> abel

instance : DGSymmetricMonoidalCategory K (PathCategory K C) where
  tensorObj := union
  tensorHom := unionHom
  tensorHom_mem := unionHom_mem
  d_tensorHom := d_unionHom
  tensorHom_id X Y := (unionHom_constHom _ _).trans (congrArg const (tensorHom_id X.obj Y.obj))
  tensorHom_comp := unionHom_comp
  associator X Y Z := constIso (associator X.obj Y.obj Z.obj)
  associator_mem X Y Z := closedDegZero_constHom (associator_mem X.obj Y.obj Z.obj)
  associator_naturality := unionHom_associator
  braiding X Y := constIso (braiding X.obj Y.obj)
  braiding_mem X Y := closedDegZero_constHom (braiding_mem X.obj Y.obj)
  braiding_naturality := unionHom_braiding
  pentagon W X Y Z := (comp_eq_constHom (unionHom_constHom _ _)
    (comp_eq_constHom rfl (unionHom_constHom _ _))).trans
      ((congrArg const (pentagon W.obj X.obj Y.obj Z.obj)).trans (comp_eq_constHom rfl rfl).symm)
  hexagon X Y Z := (comp_eq_constHom rfl (comp_eq_constHom rfl rfl)).trans
    ((congrArg const (hexagon X.obj Y.obj Z.obj)).trans (comp_eq_constHom (unionHom_constHom _ _)
      (comp_eq_constHom rfl (unionHom_constHom _ _))).symm)
  symmetry X Y := (comp_eq_constHom rfl rfl).trans (congrArg const (symmetry X.obj Y.obj))

end Monoidal

end PathCategory

end CategoryTheory

import Canon.CategoryTheory.Monoidal.Rigid.Conjugate.Sanity

noncomputable section

namespace CategoryTheory.ConjugateAgreement

open MonoidalCategory

/-- The weight of the line of degree `a`: `1` in degree `0`, `2` elsewhere. -/
def wt (a : ℤ) : ℂ := if a = 0 then 1 else 2

theorem wt_ne_zero (a : ℤ) : wt a ≠ 0 := by
  unfold wt; split_ifs <;> norm_num

theorem star_wt (a : ℤ) : star (wt a) = wt a := by
  unfold wt; split_ifs <;> simp only [star_one, star_ofNat]

/-- The hom space of weighted lines, all of `ℂ`. -/
abbrev homSpace : Submodule ℂ ℂ := ⊤

/-- An object of weighted lines, its degree. -/
structure WL where
  /-- The degree. -/
  as : ℤ

/-- The line of degree `a`. -/
abbrev L (a : ℤ) : WL := ⟨a⟩

/-- Composition multiplies scalars. -/
instance WL.categoryStruct : CategoryStruct WL where
  Hom _ _ := homSpace
  id _ := ⟨1, Submodule.mem_top⟩
  comp f g := ⟨Subtype.val f * Subtype.val g, Submodule.mem_top⟩

namespace WL

/-- The scalar of a morphism. -/
def v {X Y : WL} (f : X ⟶ Y) : ℂ := Subtype.val (p := fun z => z ∈ homSpace) f

/-- The morphism with scalar `z`. -/
def ofScalar (X Y : WL) (z : ℂ) : X ⟶ Y := ⟨z, Submodule.mem_top⟩

theorem hom_ext {X Y : WL} {f g : X ⟶ Y} (h : v f = v g) : f = g := Subtype.ext h

theorem hom_ext_iff {X Y : WL} {f g : X ⟶ Y} : f = g ↔ v f = v g :=
  ⟨fun h => h ▸ rfl, hom_ext⟩

@[simp] theorem v_ofScalar (X Y : WL) (z : ℂ) : v (ofScalar X Y z) = z := rfl
@[simp] theorem v_id (X : WL) : v (𝟙 X) = 1 := rfl
@[simp] theorem v_comp {X Y Z : WL} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g := rfl

/-- Weighted lines form a category. -/
instance category : Category WL where
  id_comp _ := hom_ext (by simp only [v_comp, v_id, one_mul])
  comp_id _ := hom_ext (by simp only [v_comp, v_id, mul_one])
  assoc _ _ _ := hom_ext (by simp only [v_comp, mul_assoc])

/-- The hom spaces are abelian groups. -/
instance preadditive : Preadditive WL where
  homGroup _ _ := inferInstanceAs (AddCommGroup homSpace)
  add_comp _ _ _ f f' g := hom_ext (add_mul (v f) (v f') (v g))
  comp_add _ _ _ f g g' := hom_ext (mul_add (v f) (v g) (v g'))

@[simp] theorem v_zero (X Y : WL) : v (0 : X ⟶ Y) = 0 := rfl
@[simp] theorem v_add {X Y : WL} (f g : X ⟶ Y) : v (f + g) = v f + v g := rfl

/-- The hom spaces are complex vector spaces. -/
instance linear : Linear ℂ WL where
  homModule _ _ := inferInstanceAs (Module ℂ homSpace)
  smul_comp _ _ _ c f g := hom_ext (mul_assoc c (v f) (v g))
  comp_smul _ _ _ f c g := hom_ext (mul_left_comm (v f) c (v g))

@[simp] theorem v_smul {X Y : WL} (c : ℂ) (f : X ⟶ Y) : v (c • f) = c * v f := rfl

/-- The morphism with scalar `1` between any two lines. -/
def isoOne (X Y : WL) : X ≅ Y where
  hom := ofScalar X Y 1
  inv := ofScalar Y X 1
  hom_inv_id := hom_ext (mul_one (1 : ℂ))
  inv_hom_id := hom_ext (mul_one (1 : ℂ))

/-- The tensor product adds degrees and multiplies scalars. -/
instance monoidalStruct : MonoidalCategoryStruct WL where
  tensorObj X Y := ⟨X.as + Y.as⟩
  whiskerLeft _ _ _ f := ⟨v f, Submodule.mem_top⟩
  whiskerRight f _ := ⟨v f, Submodule.mem_top⟩
  tensorHom f g := ⟨v f * v g, Submodule.mem_top⟩
  tensorUnit := ⟨0⟩
  associator _ _ _ := isoOne _ _
  leftUnitor _ := isoOne _ _
  rightUnitor _ := isoOne _ _

@[simp] theorem tensorObj_as (X Y : WL) : (X ⊗ Y).as = X.as + Y.as := rfl
@[simp] theorem tensorUnit_as : (𝟙_ WL).as = 0 := rfl

@[simp] theorem v_whiskerLeft (X : WL) {Y Z : WL} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl
@[simp] theorem v_whiskerRight {X Y : WL} (f : X ⟶ Y) (Z : WL) : v (f ▷ Z) = v f := rfl
@[simp] theorem v_tensorHom {X₁ Y₁ X₂ Y₂ : WL} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl
@[simp] theorem v_associator_hom (X Y Z : WL) : v (α_ X Y Z).hom = 1 := rfl
@[simp] theorem v_associator_inv (X Y Z : WL) : v (α_ X Y Z).inv = 1 := rfl
@[simp] theorem v_leftUnitor_hom (X : WL) : v (λ_ X).hom = 1 := rfl
@[simp] theorem v_leftUnitor_inv (X : WL) : v (λ_ X).inv = 1 := rfl
@[simp] theorem v_rightUnitor_hom (X : WL) : v (ρ_ X).hom = 1 := rfl
@[simp] theorem v_rightUnitor_inv (X : WL) : v (ρ_ X).inv = 1 := rfl

/-- Weighted lines form a monoidal category. -/
instance monoidal : MonoidalCategory WL where
  tensorHom_def _ _ := hom_ext (by simp only [v_tensorHom, v_comp, v_whiskerLeft, v_whiskerRight])
  id_tensorHom_id _ _ := hom_ext (by simp only [v_tensorHom, v_id, mul_one])
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp only [v_comp, v_tensorHom]; ring)
  whiskerLeft_id _ _ := hom_ext (by simp only [v_whiskerLeft, v_id])
  id_whiskerRight _ _ := hom_ext (by simp only [v_whiskerRight, v_id])
  associator_naturality _ _ _ := hom_ext (by
    simp only [v_comp, v_tensorHom, v_associator_hom]; ring)
  leftUnitor_naturality _ := hom_ext (by
    simp only [v_comp, v_whiskerLeft, v_leftUnitor_hom]; ring)
  rightUnitor_naturality _ := hom_ext (by
    simp only [v_comp, v_whiskerRight, v_rightUnitor_hom]; ring)
  pentagon _ _ _ _ := hom_ext (by
    simp only [v_comp, v_whiskerLeft, v_whiskerRight, v_associator_hom]; ring)
  triangle _ _ := hom_ext (by
    simp only [v_comp, v_whiskerLeft, v_whiskerRight, v_associator_hom, v_leftUnitor_hom,
      v_rightUnitor_hom]; ring)

/-- The adjoint for the weights, `z* = z̄ · wt b / wt a` for `z : L a ⟶ L b`. -/
instance dagger : DaggerCategory WL where
  dagger {X Y} f := ofScalar Y X (star (v f) * (wt Y.as / wt X.as))
  dagger_id X := hom_ext (by
    simp only [v_ofScalar, v_id, star_one, one_mul, div_self (wt_ne_zero X.as)])
  dagger_comp {X Y Z} f g := hom_ext (by
    simp only [v_ofScalar, v_comp, star_mul']
    have := wt_ne_zero Y.as
    field_simp)
  dagger_dagger {X Y} f := hom_ext (by
    simp only [v_ofScalar, star_mul', star_star, star_div₀, star_wt]
    have := wt_ne_zero X.as
    have := wt_ne_zero Y.as
    field_simp)

@[simp] theorem v_dagger {X Y : WL} (f : X ⟶ Y) : v f† = star (v f) * (wt Y.as / wt X.as) := rfl

end WL

open WL

/-- Instance (model): the weighted adjoint on `WL` is a positive ∗-operation: additive,
antilinear, and `f f* = |f|² · wt b / wt a = 0` forces `f = 0`.
Catalogue: qt-def-star-category-structure. -/
theorem isPositiveStar_WL : IsPositiveStar WL :=
  { dagger_add := fun _ _ => hom_ext (by simp only [v_dagger, v_add, star_add]; ring)
    dagger_smul := fun _ _ => hom_ext (by simp only [v_dagger, v_smul, star_mul']; ring)
    eq_zero_of_comp_dagger_eq_zero := fun {X Y} f h => hom_ext (by
      have h' := congrArg v h
      simp only [v_comp, v_dagger, v_zero, mul_eq_zero, star_eq_zero, div_eq_zero_iff] at h'
      rcases h' with h' | h' | h' | h'
      · exact h'.trans (v_zero X Y).symm
      · exact h'.trans (v_zero X Y).symm
      · exact absurd h' (wt_ne_zero _)
      · exact absurd h' (wt_ne_zero _)) }

/-- Test (model): in `WL` the ∗-operation does not commute with `⊗`. For `f = 1 : L 0 ⟶ L 1`,
`(f ⊗ f)* : L 2 ⟶ L 0` has scalar `wt 2 / wt 0 = 2`, while `f* ⊗ f*` has scalar
`(wt 1 / wt 0)² = 4`.
Catalogue: qt-def-star-category-structure. -/
theorem dagger_tensorHom_ofScalar_WL :
    v (ofScalar (L 0) (L 1) 1 ⊗ₘ ofScalar (L 0) (L 1) 1)† = 2 ∧
      v ((ofScalar (L 0) (L 1) 1)† ⊗ₘ (ofScalar (L 0) (L 1) 1)†) = 4 := by
  refine ⟨?_, ?_⟩ <;>
  · simp only [v_dagger, v_tensorHom, v_ofScalar, tensorObj_as, wt]
    norm_num

/-- Non-instance: a positive ∗-operation need not be monoidal. `WL` is a positive
∗-category (`IsPositiveStar`), and `(s ⊗ t)* = s* ⊗ t*` fails in it, so it is not
`IsDaggerMonoidal`: the source's requirement that the ∗-operation be compatible with the tensor
product is carried by `IsDaggerMonoidal`, not by `IsStarCategory` or `IsPositiveStar`.
Catalogue: qt-def-star-category-structure. -/
theorem isPositiveStar_and_not_isDaggerMonoidal_WL :
    IsPositiveStar WL ∧ ¬ IsDaggerMonoidal WL := by
  refine ⟨isPositiveStar_WL, fun hD => ?_⟩
  have h := congrArg v
    (hD.dagger_tensorHom (ofScalar (L 0) (L 1) 1) (ofScalar (L 0) (L 1) 1))
  rw [dagger_tensorHom_ofScalar_WL.1, dagger_tensorHom_ofScalar_WL.2] at h
  norm_num at h

/-- Instance (model): graded lines `ZL` of the file of checks, with complex conjugation, are a
tensor ∗-category: `IsPositiveStar ZL` and `IsDaggerMonoidal ZL` hold together, so there
`(s ⊗ t)* = s* ⊗ t*`.
Catalogue: qt-def-star-category-structure. -/
theorem isPositiveStar_and_isDaggerMonoidal_ZL :
    IsPositiveStar ConjugateSanity.ZL ∧ IsDaggerMonoidal ConjugateSanity.ZL :=
  ⟨ConjugateSanity.isPositiveStar_ZL, inferInstance⟩

end CategoryTheory.ConjugateAgreement

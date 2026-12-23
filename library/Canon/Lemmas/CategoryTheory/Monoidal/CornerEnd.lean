/-
The algebra of morphisms `Y ⊗ Q ⟶ Q ⊗ Y` for a Frobenius algebra `Q`.
-/
import Canon.CategoryTheory.Monoidal.Fusion.MoritaContext
import Mathlib.Algebra.Algebra.Defs
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The corner algebra of an object over a Frobenius algebra

For a Frobenius algebra `Q` in a monoidal category and an object `Y`, the morphisms
`Y ⊗ Q ⟶ Q ⊗ Y` are the 2-morphisms `J Y J̄ ⟶ J Y J̄` of Müger's bicategory of `Q`, and his
vertical composition is `FrobeniusObj.moritaComp`. In a linear category they form an algebra,
with unit `Y ◁ ε` followed by `η ▷ Y`.

* `CategoryTheory.FrobeniusObj.CornerEnd Q Y`: the algebra. The product `f * g` applies `g`
  first.
* `moritaComp_one_left`, `moritaComp_one_right`: the unit laws.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory MonObj ComonObj

namespace CategoryTheory.FrobeniusObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (Q : C) [FrobeniusObj Q]

/-- The unit morphism `Y ⊗ Q ⟶ Y ≅ Y ⟶ Q ⊗ Y` of the corner algebra: the counit, then the
unit. -/
def cornerUnit (Y : C) : Y ⊗ Q ⟶ Q ⊗ Y :=
  Y ◁ ε[Q] ≫ (ρ_ Y).hom ≫ (λ_ Y).inv ≫ η[Q] ▷ Y

/-- The unit morphism is neutral in the first place of the vertical composition. -/
theorem moritaComp_one_left {Y Z : C} (s : Y ⊗ Q ⟶ Q ⊗ Z) :
    moritaComp Q (cornerUnit Q Y) s = s := by
  calc _ = 𝟙 _ ⊗≫ Y ◁ (Δ[Q] ≫ ε[Q] ▷ Q) ⊗≫ (η[Q] ▷ (Y ⊗ Q) ≫ Q ◁ s) ⊗≫ μ[Q] ▷ Z := by
        unfold moritaComp cornerUnit; monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ (λ_ Q).inv ⊗≫ (𝟙_ C ◁ s ≫ η[Q] ▷ (Q ⊗ Z)) ⊗≫ μ[Q] ▷ Z := by
        rw [ComonObj.counit_comul, ← whisker_exchange]
    _ = 𝟙 _ ⊗≫ s ⊗≫ (η[Q] ▷ Q ≫ μ[Q]) ▷ Z ⊗≫ 𝟙 _ := by monoidal
    _ = s := by rw [MonObj.one_mul]; monoidal

/-- The unit morphism is neutral in the second place of the vertical composition. -/
theorem moritaComp_one_right {Y Z : C} (s : Y ⊗ Q ⟶ Q ⊗ Z) :
    moritaComp Q s (cornerUnit Q Z) = s := by
  calc _ = 𝟙 _ ⊗≫ Y ◁ Δ[Q] ⊗≫ (s ▷ Q ≫ (Q ⊗ Z) ◁ ε[Q]) ⊗≫ (Q ◁ η[Q] ≫ μ[Q]) ▷ Z := by
        unfold moritaComp cornerUnit; monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ Δ[Q] ⊗≫ ((Y ⊗ Q) ◁ ε[Q] ≫ s ▷ 𝟙_ C) ⊗≫ (Q ◁ η[Q] ≫ μ[Q]) ▷ Z := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ Y ◁ (Δ[Q] ≫ Q ◁ ε[Q]) ⊗≫ s ⊗≫ (Q ◁ η[Q] ≫ μ[Q]) ▷ Z := by monoidal
    _ = s := by rw [ComonObj.comul_counit, MonObj.mul_one]; monoidal

/-- The morphisms `Y ⊗ Q ⟶ Q ⊗ Y`, to carry the algebra structure of vertical composition. -/
def CornerEnd (Y : C) : Type v :=
  Y ⊗ Q ⟶ Q ⊗ Y

namespace CornerEnd

variable {Q} {Y : C}

/-- An element of the corner algebra as a morphism. -/
def hom (f : CornerEnd Q Y) : Y ⊗ Q ⟶ Q ⊗ Y :=
  f

/-- The product applies the right factor first. -/
instance : Monoid (CornerEnd Q Y) where
  mul f g := moritaComp Q g f
  one := cornerUnit Q Y
  mul_assoc f g h := (moritaComp_assoc Q h g f).symm
  one_mul := moritaComp_one_right Q
  mul_one := moritaComp_one_left Q

variable [Preadditive C]

instance : AddCommGroup (CornerEnd Q Y) :=
  inferInstanceAs (AddCommGroup (Y ⊗ Q ⟶ Q ⊗ Y))

variable [MonoidalPreadditive C]

/-- Vertical composition is additive in the first place. -/
theorem moritaComp_add_left (s s' t : Y ⊗ Q ⟶ Q ⊗ Y) :
    moritaComp Q (s + s') t = moritaComp Q s t + moritaComp Q s' t := by
  simp only [moritaComp, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
    Preadditive.comp_add]

/-- Vertical composition is additive in the second place. -/
theorem moritaComp_add_right (s t t' : Y ⊗ Q ⟶ Q ⊗ Y) :
    moritaComp Q s (t + t') = moritaComp Q s t + moritaComp Q s t' := by
  simp only [moritaComp, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
    Preadditive.comp_add]

/-- Vertical composition with zero in the first place is zero. -/
theorem moritaComp_zero_left (t : Y ⊗ Q ⟶ Q ⊗ Y) : moritaComp Q (0 : Y ⊗ Q ⟶ Q ⊗ Y) t = 0 := by
  simp only [moritaComp, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
    Limits.comp_zero]

/-- Vertical composition with zero in the second place is zero. -/
theorem moritaComp_zero_right (s : Y ⊗ Q ⟶ Q ⊗ Y) :
    moritaComp Q s (0 : Y ⊗ Q ⟶ Q ⊗ Y) = 0 := by
  simp only [moritaComp, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp,
    Limits.comp_zero]

instance : Ring (CornerEnd Q Y) where
  __ := (inferInstance : AddCommGroup (CornerEnd Q Y))
  __ := (inferInstance : Monoid (CornerEnd Q Y))
  zero_mul s := moritaComp_zero_right (Q := Q) s
  mul_zero s := moritaComp_zero_left (Q := Q) s
  left_distrib f g h := moritaComp_add_left (Q := Q) g h f
  right_distrib f g h := moritaComp_add_right (Q := Q) h f g

variable {k : Type w} [CommRing k] [Linear k C] [MonoidalLinear k C]

instance : Module k (CornerEnd Q Y) :=
  inferInstanceAs (Module k (Y ⊗ Q ⟶ Q ⊗ Y))

instance : Algebra k (CornerEnd Q Y) :=
  Algebra.ofModule
    (fun c f g => show moritaComp Q g.hom (c • f.hom) = c • moritaComp Q g.hom f.hom by
      simp only [moritaComp, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul])
    (fun c f g => show moritaComp Q (c • g.hom) f.hom = c • moritaComp Q g.hom f.hom by
      simp only [moritaComp, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul])

end CornerEnd

end CategoryTheory.FrobeniusObj

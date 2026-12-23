/-
Graded lines as a dagger monoidal category.
-/
import Canon.CategoryTheory.Monoidal.Rigid.Conjugate
import Mathlib.Analysis.Complex.Norm

/-!
# Graded lines

The one-dimensional `ℤ`-graded complex vector spaces: a dagger monoidal category without direct
sums, for the tests of C*-tensor categories.  A morphism is a complex number, which is `0` between
lines of different degrees, and the dagger is complex conjugation.
-/

noncomputable section

namespace CategoryTheory.CompactQuantumGroupSanity

open MonoidalCategory

/-- The hom space, `ℂ` in equal degrees and `0` otherwise. -/
def homSpace (a b : ℤ) : Submodule ℂ ℂ := if a = b then ⊤ else ⊥

theorem mem_homSpace {a b : ℤ} {z : ℂ} : z ∈ homSpace a b ↔ (a ≠ b → z = 0) := by
  unfold homSpace; split_ifs with h <;> simp [h]

theorem mul_mem {a b c : ℤ} {x y : ℂ} (hx : x ∈ homSpace a b) (hy : y ∈ homSpace b c) :
    x * y ∈ homSpace a c := by
  rw [mem_homSpace] at *
  intro h
  by_cases h1 : a = b
  · rw [hy fun e => h (h1.trans e), mul_zero]
  · rw [hx h1, zero_mul]

theorem tensor_mem {a b c d : ℤ} {x y : ℂ} (hx : x ∈ homSpace a b) (hy : y ∈ homSpace c d) :
    x * y ∈ homSpace (a + c) (b + d) := by
  rw [mem_homSpace] at *
  intro h
  by_cases h1 : a = b
  · rw [hy fun e => h (by rw [h1, e]), mul_zero]
  · rw [hx h1, zero_mul]

theorem eq_mem {a b : ℤ} (h : a = b) (x : ℂ) : x ∈ homSpace a b :=
  mem_homSpace.2 fun h' => absurd h h'

theorem star_mem {a b : ℤ} {x : ℂ} (hx : x ∈ homSpace a b) : star x ∈ homSpace b a := by
  rw [mem_homSpace] at *
  intro h
  rw [hx (Ne.symm h), star_zero]

theorem whiskerLeft_mem (a : ℤ) {b c : ℤ} {x : ℂ} (hx : x ∈ homSpace b c) :
    x ∈ homSpace (a + b) (a + c) := by
  simpa using tensor_mem (eq_mem rfl 1) hx

theorem whiskerRight_mem {b c : ℤ} {x : ℂ} (hx : x ∈ homSpace b c) (a : ℤ) :
    x ∈ homSpace (b + a) (c + a) := by
  simpa using tensor_mem hx (eq_mem rfl 1)

/-- An object of graded lines, its degree. -/
structure ZL where
  /-- The degree. -/
  as : ℤ

/-- The line of degree `a`. -/
abbrev L (a : ℤ) : ZL := ⟨a⟩

/-- Composition multiplies scalars. -/
instance ZL.categoryStruct : CategoryStruct ZL where
  Hom X Y := homSpace X.as Y.as
  id _ := ⟨1, eq_mem rfl 1⟩
  comp f g := ⟨Subtype.val f * Subtype.val g, mul_mem (Subtype.property f) (Subtype.property g)⟩

namespace ZL

/-- The scalar of a morphism. -/
def v {X Y : ZL} (f : X ⟶ Y) : ℂ := Subtype.val (p := fun z => z ∈ homSpace X.as Y.as) f

theorem hom_ext {X Y : ZL} {f g : X ⟶ Y} (h : v f = v g) : f = g := Subtype.ext h

theorem hom_ext_iff {X Y : ZL} {f g : X ⟶ Y} : f = g ↔ v f = v g :=
  ⟨fun h => h ▸ rfl, hom_ext⟩

theorem v_eq_zero {X Y : ZL} (f : X ⟶ Y) (h : X.as ≠ Y.as) : v f = 0 :=
  mem_homSpace.1 (Subtype.property (p := fun z => z ∈ homSpace X.as Y.as) f) h

@[simp] theorem v_id (X : ZL) : v (𝟙 X) = 1 := rfl
@[simp] theorem v_comp {X Y Z : ZL} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g := rfl

/-- Graded lines form a category. -/
instance category : Category ZL where
  id_comp _ := hom_ext (by simp)
  comp_id _ := hom_ext (by simp)
  assoc _ _ _ := hom_ext (by simp [mul_assoc])

/-- The hom spaces are abelian groups. -/
instance preadditive : Preadditive ZL where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSpace X.as Y.as))
  add_comp _ _ _ f f' g := hom_ext (add_mul (v f) (v f') (v g))
  comp_add _ _ _ f g g' := hom_ext (mul_add (v f) (v g) (v g'))

@[simp] theorem v_zero (X Y : ZL) : v (0 : X ⟶ Y) = 0 := rfl
@[simp] theorem v_add {X Y : ZL} (f g : X ⟶ Y) : v (f + g) = v f + v g := rfl

/-- The hom spaces are complex vector spaces. -/
instance linear : Linear ℂ ZL where
  homModule X Y := inferInstanceAs (Module ℂ (homSpace X.as Y.as))
  smul_comp _ _ _ c f g := hom_ext (mul_assoc c (v f) (v g))
  comp_smul _ _ _ f c g := hom_ext (mul_left_comm (v f) c (v g))

@[simp] theorem v_smul {X Y : ZL} (c : ℂ) (f : X ⟶ Y) : v (c • f) = c * v f := rfl

/-- The morphism with scalar `1` between lines of equal degree. -/
def isoOfEq {X Y : ZL} (h : X.as = Y.as) : X ≅ Y where
  hom := ⟨1, eq_mem h 1⟩
  inv := ⟨1, eq_mem h.symm 1⟩
  hom_inv_id := hom_ext (mul_one (1 : ℂ))
  inv_hom_id := hom_ext (mul_one (1 : ℂ))

/-- The tensor product adds degrees and multiplies scalars. -/
instance monoidalStruct : MonoidalCategoryStruct ZL where
  tensorObj X Y := ⟨X.as + Y.as⟩
  whiskerLeft X _ _ f := ⟨v f, whiskerLeft_mem X.as (Subtype.property f)⟩
  whiskerRight f Y := ⟨v f, whiskerRight_mem (Subtype.property f) Y.as⟩
  tensorHom f g := ⟨v f * v g, tensor_mem (Subtype.property f) (Subtype.property g)⟩
  tensorUnit := ⟨0⟩
  associator X Y Z := isoOfEq (add_assoc X.as Y.as Z.as)
  leftUnitor X := isoOfEq (zero_add X.as)
  rightUnitor X := isoOfEq (add_zero X.as)

@[simp] theorem v_whiskerLeft (X : ZL) {Y Z : ZL} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl
@[simp] theorem v_whiskerRight {X Y : ZL} (f : X ⟶ Y) (Z : ZL) : v (f ▷ Z) = v f := rfl
@[simp] theorem v_tensorHom {X₁ Y₁ X₂ Y₂ : ZL} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl
@[simp] theorem v_associator_hom (X Y Z : ZL) : v (α_ X Y Z).hom = 1 := rfl
@[simp] theorem v_associator_inv (X Y Z : ZL) : v (α_ X Y Z).inv = 1 := rfl
@[simp] theorem v_leftUnitor_hom (X : ZL) : v (λ_ X).hom = 1 := rfl
@[simp] theorem v_leftUnitor_inv (X : ZL) : v (λ_ X).inv = 1 := rfl
@[simp] theorem v_rightUnitor_hom (X : ZL) : v (ρ_ X).hom = 1 := rfl
@[simp] theorem v_rightUnitor_inv (X : ZL) : v (ρ_ X).inv = 1 := rfl

/-- Graded lines form a monoidal category. -/
instance monoidal : MonoidalCategory ZL where
  tensorHom_def _ _ := hom_ext (by simp)
  id_tensorHom_id _ _ := hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp [mul_left_comm, mul_assoc])
  whiskerLeft_id _ _ := hom_ext (by simp)
  id_whiskerRight _ _ := hom_ext (by simp)
  associator_naturality _ _ _ := hom_ext (by simp [mul_assoc])
  leftUnitor_naturality _ := hom_ext (by simp)
  rightUnitor_naturality _ := hom_ext (by simp)
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

/-- `⊗` is bilinear. -/
instance monoidalPreadditive : MonoidalPreadditive ZL where
  whiskerLeft_zero := hom_ext (by simp)
  zero_whiskerRight := hom_ext (by simp)
  whiskerLeft_add _ _ := hom_ext (by simp)
  add_whiskerRight _ _ := hom_ext (by simp)

/-- The dagger is complex conjugation. -/
instance dagger : DaggerCategory ZL where
  dagger f := ⟨star (v f), star_mem (Subtype.property f)⟩
  dagger_id _ := hom_ext (show star (1 : ℂ) = 1 from star_one ℂ)
  dagger_comp f g := hom_ext (star_mul (v f) (v g))
  dagger_dagger f := hom_ext (star_star (v f))

@[simp] theorem v_dagger {X Y : ZL} (f : X ⟶ Y) : v f† = star (v f) := rfl

/-- Graded lines are dagger monoidal. -/
instance isDaggerMonoidal : IsDaggerMonoidal ZL where
  dagger_tensorHom _ _ := hom_ext (by simp)
  isUnitary_associator _ _ _ := ⟨hom_ext (by simp), hom_ext (by simp)⟩
  isUnitary_leftUnitor _ := ⟨hom_ext (by simp), hom_ext (by simp)⟩
  isUnitary_rightUnitor _ := ⟨hom_ext (by simp), hom_ext (by simp)⟩

@[simp] theorem v_neg {X Y : ZL} (f : X ⟶ Y) : v (-f) = -v f := rfl
@[simp] theorem v_sub {X Y : ZL} (f g : X ⟶ Y) : v (f - g) = v f - v g := rfl

/-- `⊗` is `ℂ`-bilinear. -/
instance monoidalLinear : MonoidalLinear ℂ ZL where
  whiskerLeft_smul _ _ _ _ _ := hom_ext (by simp)
  smul_whiskerRight _ _ _ _ _ := hom_ext (by simp)

/-- The modulus norm on `Hom(X, Y)`. -/
def hnorm (X Y : ZL) : AddGroupNorm (X ⟶ Y) where
  toFun f := ‖v f‖
  map_zero' := by simp
  add_le' f g := by simpa using norm_add_le (v f) (v g)
  neg' f := by simp
  eq_zero_of_map_eq_zero' f h := hom_ext (by simpa using h)

@[simp] theorem hnorm_apply {X Y : ZL} (f : X ⟶ Y) : hnorm X Y f = ‖v f‖ := rfl

end ZL

end CategoryTheory.CompactQuantumGroupSanity

end

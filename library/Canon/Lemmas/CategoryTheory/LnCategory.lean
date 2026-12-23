import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.Tactic.Ring

/-!
# The category of lines graded by a group

For a field `k` and a group `G`, the category `Ln k G` has the elements of `G` as objects and
`k` as the space of morphisms from an object to itself, with no nonzero morphism between
distinct objects. It is a skeletal model of the one-dimensional `G`-graded vector spaces: a
`k`-linear rigid monoidal category with `g ⊗ h = g h`, strict coherence isomorphisms, right
duals `gᘁ = g⁻¹` and all objects simple. Morphisms are read through their scalar `v f`.
-/

noncomputable section

namespace CategoryTheory.SphericalStructureSanity

open MonoidalCategory

/-- The objects of `Ln k G`. -/
structure Ln (k : Type) [Field k] (G : Type) [Group G] : Type where
  /-- The degree. -/ as : G

variable {k : Type} [Field k] {G : Type} [Group G]

/-- The scalars allowed from degree `g` to degree `h`. -/
def diag (k : Type) [Field k] {G : Type} (g h : G) : Submodule k k where
  carrier := {x | g ≠ h → x = 0}
  add_mem' {a b} ha hb hne := by rw [ha hne, hb hne, add_zero]
  zero_mem' _ := rfl
  smul_mem' c x hx hne := by rw [hx hne, smul_zero]

/-- The category structure. -/
instance : Category (Ln k G) where
  Hom X Y := ↥(diag k X.as Y.as)
  id _ := ⟨1, fun h => (h rfl).elim⟩
  comp {X Y Z} f g := ⟨f.1 * g.1, fun h => by
    by_cases hXY : X.as = Y.as
    · rw [g.2 (fun hYZ => h (hXY.trans hYZ)), mul_zero]
    · rw [f.2 hXY, zero_mul]⟩
  id_comp f := Subtype.ext (one_mul f.1)
  comp_id f := Subtype.ext (mul_one f.1)
  assoc f g h := Subtype.ext (mul_assoc f.1 g.1 h.1)

/-- The scalar of a morphism. -/
def v {X Y : Ln k G} (f : X ⟶ Y) : k := f.1

lemma hom_ext {X Y : Ln k G} {f g : X ⟶ Y} (h : v f = v g) : f = g := Subtype.ext h

lemma v_eq_zero {X Y : Ln k G} (f : X ⟶ Y) (h : X.as ≠ Y.as) : v f = 0 := f.2 h

/-- The morphism with scalar `x` between objects of equal degree. -/
def ofEq {A B : Ln k G} (h : A.as = B.as) (x : k) : A ⟶ B := ⟨x, fun h' => (h' h).elim⟩

/-- The isomorphism with scalar `u` between objects of equal degree. -/
def isoOfEq {A B : Ln k G} (h : A.as = B.as) (u : kˣ) : A ≅ B where
  hom := ofEq h u
  inv := ofEq h.symm ↑u⁻¹
  hom_inv_id := Subtype.ext (u.mul_inv)
  inv_hom_id := Subtype.ext (u.inv_mul)

@[simp] lemma v_comp {X Y Z : Ln k G} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g := rfl
@[simp] lemma v_id (X : Ln k G) : v (𝟙 X) = 1 := rfl
@[simp] lemma v_ofEq {A B : Ln k G} (h : A.as = B.as) (x : k) : v (ofEq h x) = x := rfl
@[simp] lemma v_isoOfEq_hom {A B : Ln k G} (h : A.as = B.as) (u : kˣ) :
    v (isoOfEq h u).hom = u := rfl
@[simp] lemma v_isoOfEq_inv {A B : Ln k G} (h : A.as = B.as) (u : kˣ) :
    v (isoOfEq h u).inv = ↑u⁻¹ := rfl

/-- The monoidal structure `g ⊗ h = g h` with identity coherence maps. -/
instance lnMonoidalStruct : MonoidalCategoryStruct (Ln k G) where
  tensorObj X Y := ⟨X.as * Y.as⟩
  whiskerLeft X _ _ f := ⟨f.1, fun h => f.2 fun e => h (congrArg (X.as * ·) e)⟩
  whiskerRight f Y := ⟨f.1, fun h => f.2 fun e => h (congrArg (· * Y.as) e)⟩
  tensorHom {X₁ Y₁ X₂ Y₂} f g := ⟨f.1 * g.1, fun h => by
    by_cases e : X₁.as = Y₁.as
    · rw [g.2 (fun e' => h (congrArg₂ (· * ·) e e')), mul_zero]
    · rw [f.2 e, zero_mul]⟩
  tensorUnit := ⟨1⟩
  associator X Y Z := isoOfEq (mul_assoc X.as Y.as Z.as) 1
  leftUnitor X := isoOfEq (one_mul X.as) 1
  rightUnitor X := isoOfEq (mul_one X.as) 1

@[simp] lemma tensor_as (X Y : Ln k G) : (X ⊗ Y).as = X.as * Y.as := rfl
@[simp] lemma v_whiskerLeft (X : Ln k G) {Y Z : Ln k G} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl
@[simp] lemma v_whiskerRight {X Y : Ln k G} (f : X ⟶ Y) (Z : Ln k G) : v (f ▷ Z) = v f := rfl
@[simp] lemma v_tensorHom {X₁ Y₁ X₂ Y₂ : Ln k G} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl
@[simp] lemma v_associator_hom (X Y Z : Ln k G) : v (α_ X Y Z).hom = 1 := rfl
@[simp] lemma v_associator_inv (X Y Z : Ln k G) : v (α_ X Y Z).inv = 1 := by simp [v]; rfl
@[simp] lemma v_leftUnitor_hom (X : Ln k G) : v (λ_ X).hom = 1 := rfl
@[simp] lemma v_leftUnitor_inv (X : Ln k G) : v (λ_ X).inv = 1 := by simp [v]; rfl
@[simp] lemma v_rightUnitor_hom (X : Ln k G) : v (ρ_ X).hom = 1 := rfl
@[simp] lemma v_rightUnitor_inv (X : Ln k G) : v (ρ_ X).inv = 1 := by simp [v]; rfl

/-- The monoidal category `Ln k G`. -/
instance : MonoidalCategory (Ln k G) where
  tensorHom_def _ _ := hom_ext (by simp)
  id_tensorHom_id _ _ := hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp; ring)
  whiskerLeft_id _ _ := hom_ext (by simp)
  id_whiskerRight _ _ := hom_ext (by simp)
  associator_naturality _ _ _ := hom_ext (by simp; ring)
  leftUnitor_naturality _ := hom_ext (by simp)
  rightUnitor_naturality _ := hom_ext (by simp)
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

/-- `gᘁ = g⁻¹`, with unit and counit `1`. -/
instance : RightRigidCategory (Ln k G) where
  rightDual X :=
    { rightDual := ⟨X.as⁻¹⟩
      exact :=
        { coevaluation' := ofEq (by exact (mul_inv_cancel X.as).symm) 1
          evaluation' := ofEq (by exact inv_mul_cancel X.as) 1
          coevaluation_evaluation' := hom_ext (by simp)
          evaluation_coevaluation' := hom_ext (by simp) } }

@[simp] lemma rightDual_as (X : Ln k G) : (Xᘁ).as = X.as⁻¹ := rfl
@[simp] lemma v_coev (X : Ln k G) : v (η_ X Xᘁ) = 1 := rfl
@[simp] lemma v_ev (X : Ln k G) : v (ε_ X Xᘁ) = 1 := rfl
@[simp] lemma v_rightAdjointMate {X Y : Ln k G} (f : X ⟶ Y) : v (fᘁ) = v f := by
  simp [rightAdjointMate]

/-- Hom spaces are `k`-modules, composition is bilinear. -/
instance : Preadditive (Ln k G) where
  homGroup X Y := inferInstanceAs (AddCommGroup ↥(diag k X.as Y.as))
  add_comp _ _ _ f f' g := Subtype.ext (add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (mul_add f.1 g.1 g'.1)

/-- `k`-linear structure. -/
instance : Linear k (Ln k G) where
  homModule X Y := inferInstanceAs (Module k ↥(diag k X.as Y.as))
  smul_comp _ _ _ r f g := Subtype.ext (smul_mul_assoc r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (mul_smul_comm r f.1 g.1)

@[simp] lemma v_smul {X Y : Ln k G} (r : k) (f : X ⟶ Y) : v (r • f) = r * v f := rfl
@[simp] lemma v_zero {X Y : Ln k G} : v (0 : X ⟶ Y) = 0 := rfl

/-- Every object of `Ln k G` is simple. -/
lemma simple_ln (X : Ln k G) : Simple X where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro hf h0
      have h : v (𝟙 Y) = v (f ≫ inv f) := by rw [IsIso.hom_inv_id]
      subst h0
      rw [Limits.zero_comp, v_id, v_zero] at h
      exact one_ne_zero h
    · intro hf
      have hY : Y.as = X.as := by
        by_contra h; exact hf (hom_ext (by rw [v_eq_zero f h]; rfl))
      have hv : v f ≠ 0 := fun h => hf (hom_ext (by rw [h]; rfl))
      exact ⟨⟨ofEq hY.symm (v f)⁻¹, hom_ext (by simp [hv]), hom_ext (by simp [hv])⟩⟩

end CategoryTheory.SphericalStructureSanity

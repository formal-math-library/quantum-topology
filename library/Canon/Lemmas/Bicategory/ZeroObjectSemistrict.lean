import Canon.CategoryTheory.Bicategory.Semistrict.Basic
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# The locally discrete semistrict monoidal 2-category of a zero object and a unit

Take the category with two objects, a zero object and an object whose endomorphisms are the
booleans under conjunction, so that `false` is the zero morphism.  Conjunction of objects and of
morphisms makes it a strict monoidal category, with the nonzero object as unit, and its locally
discrete 2-category is semistrict monoidal.  A zero morphism into or out of the zero object is the
only one, so a composite through the zero object is the identity only on the zero object.

## Main definitions

* `ZeroObject.Obj`: the objects, a boolean saying whether the object is nonzero.
* `ZeroObject.semistrict`: the semistrict monoidal 2-category.
-/

open CategoryTheory Bicategory

namespace ZeroObject

/-- An object: `nonzero` is `false` for the zero object and `true` for the unit. -/
@[ext]
structure Obj : Type where
  /-- Whether the object is nonzero. -/
  nonzero : Bool

/-- A morphism: a boolean, `false` unless both objects are nonzero. -/
@[ext]
structure Hom (a b : Obj) : Type where
  /-- The boolean of the morphism. -/
  val : Bool
  le_and : (val && (a.nonzero && b.nonzero)) = val

instance : Category Obj where
  Hom := Hom
  id a := ⟨a.nonzero, by cases a.nonzero <;> rfl⟩
  comp {a b c} f g := ⟨f.val && g.val, by
    have h := f.le_and
    have h' := g.le_and
    revert h h'
    cases f.val <;> cases g.val <;> cases a.nonzero <;> cases b.nonzero <;> cases c.nonzero <;> simp⟩
  id_comp {a b} f := Hom.ext (by
    change (a.nonzero && f.val) = f.val
    have h := f.le_and
    revert h
    cases f.val <;> cases a.nonzero <;> simp)
  comp_id {a b} f := Hom.ext (by
    change (f.val && b.nonzero) = f.val
    have h := f.le_and
    revert h
    cases f.val <;> cases b.nonzero <;> simp)
  assoc f g h := Hom.ext (Bool.and_assoc _ _ _)

/-- The boolean of a 1-morphism of the locally discrete 2-category. -/
def val {x y : LocallyDiscrete Obj} (f : x ⟶ y) : Bool := Hom.val f.as

/-- Two parallel 1-morphisms with the same boolean are equal. -/
theorem cell_ext {x y : LocallyDiscrete Obj} {f g : x ⟶ y} (h : val f = val g) : f = g :=
  Discrete.ext (Hom.ext h)

/-- Isomorphic 1-morphisms have the same boolean. -/
theorem val_eq_of_iso {x y : LocallyDiscrete Obj} {f g : x ⟶ y} (i : f ≅ g) : val f = val g :=
  congrArg Hom.val (Discrete.eq_of_hom i.hom)

@[simp]
theorem val_id (x : LocallyDiscrete Obj) : val (𝟙 x) = x.as.nonzero :=
  rfl

@[simp]
theorem val_comp {x y z : LocallyDiscrete Obj} (f : x ⟶ y) (g : y ⟶ z) :
    val (f ≫ g) = (val f && val g) :=
  rfl

/-- A 1-morphism out of the zero object is zero. -/
theorem val_eq_false_of_source {x y : LocallyDiscrete Obj} (f : x ⟶ y)
    (h : x.as.nonzero = false) : val f = false := by
  have hf : (val f && (x.as.nonzero && y.as.nonzero)) = val f := f.as.le_and
  simpa [h] using hf.symm

/-- A 1-morphism into the zero object is zero. -/
theorem val_eq_false_of_target {x y : LocallyDiscrete Obj} (f : x ⟶ y)
    (h : y.as.nonzero = false) : val f = false := by
  have hf : (val f && (x.as.nonzero && y.as.nonzero)) = val f := f.as.le_and
  simpa [h] using hf.symm

/-- The object of a boolean in the locally discrete 2-category. -/
abbrev obj (t : Bool) : LocallyDiscrete Obj := ⟨⟨t⟩⟩

/-- The tensor product of a 1-morphism with the object of the boolean `t`. -/
def tensor (t : Bool) {x y : LocallyDiscrete Obj} :
    (x ⟶ y) ⥤ (obj (t && x.as.nonzero) ⟶ obj (t && y.as.nonzero)) :=
  Discrete.functor fun f => ⟨⟨t && f.val, by
    have h := f.le_and
    revert h
    cases t <;> cases f.val <;> cases x.as.nonzero <;> cases y.as.nonzero <;> simp⟩⟩

@[simp]
theorem val_tensor (t : Bool) {x y : LocallyDiscrete Obj} (f : x ⟶ y) :
    val ((tensor t).obj f) = (t && val f) :=
  rfl

/-- The tensor product of a 1-morphism with the object of the boolean `t`, on the other side. -/
def tensor' (t : Bool) {x y : LocallyDiscrete Obj} :
    (x ⟶ y) ⥤ (obj (x.as.nonzero && t) ⟶ obj (y.as.nonzero && t)) :=
  Discrete.functor fun f => ⟨⟨f.val && t, by
    have h := f.le_and
    revert h
    cases t <;> cases f.val <;> cases x.as.nonzero <;> cases y.as.nonzero <;> simp⟩⟩

@[simp]
theorem val_tensor' (t : Bool) {x y : LocallyDiscrete Obj} (f : x ⟶ y) :
    val ((tensor' t).obj f) = (val f && t) :=
  rfl

/-- Two functors of hom-categories with equal ends and equal booleans are equal. -/
theorem functor_heq {x y x' y' x'' y'' : LocallyDiscrete Obj} (hx : x' = x'') (hy : y' = y'')
    (F : (x ⟶ y) ⥤ (x' ⟶ y')) (G : (x ⟶ y) ⥤ (x'' ⟶ y''))
    (h : ∀ f, val (F.obj f) = val (G.obj f)) : HEq F G := by
  subst hx hy
  exact heq_of_eq (CategoryTheory.Functor.ext (fun f => cell_ext (h f))
    (fun _ _ _ => Subsingleton.elim _ _))

/-- Two 2-morphisms between 1-morphisms with equal ends and equal booleans are equal. -/
theorem twoCell_heq {x y x' y' : LocallyDiscrete Obj} (hx : x = x') (hy : y = y') {f g : x ⟶ y}
    {f' g' : x' ⟶ y'} (hf : val f = val f') (hg : val g = val g') (φ : f ⟶ g) (ψ : f' ⟶ g') :
    HEq φ ψ := by
  subst hx hy
  obtain rfl := cell_ext hf
  obtain rfl := cell_ext hg
  exact heq_of_eq (Subsingleton.elim _ _)

/-- The semistrict monoidal 2-category of a zero object and a unit: the tensor product is the
conjunction and all 2-morphisms are identities. -/
def semistrict : SemistrictMonoidal (LocallyDiscrete Obj) where
  tensorObj a b := obj (a.as.nonzero && b.as.nonzero)
  tensorUnit := obj true
  tensorLeft a _ _ := tensor a.as.nonzero
  tensorRight b _ _ := tensor' b.as.nonzero
  tensorLeft_id _ _ := cell_ext rfl
  tensorLeft_comp a _ _ _ f g := cell_ext (by
    simp only [val_tensor, val_comp]; cases a.as.nonzero <;> simp)
  tensorLeft_whiskerLeft := by intros; exact Subsingleton.elim _ _
  tensorLeft_whiskerRight := by intros; exact Subsingleton.elim _ _
  tensorRight_id _ _ := cell_ext rfl
  tensorRight_comp a _ _ _ f g := cell_ext (by
    simp only [val_tensor', val_comp]; cases a.as.nonzero <;> simp)
  tensorRight_whiskerLeft := by intros; exact Subsingleton.elim _ _
  tensorRight_whiskerRight := by intros; exact Subsingleton.elim _ _
  tensorObj_unit_left _ := rfl
  tensorObj_unit_right a := by simp [obj]
  tensorObj_assoc _ _ _ := by simp [obj, Bool.and_assoc]
  tensorLeft_unit _ _ := functor_heq rfl rfl _ _ fun _ => rfl
  tensorRight_unit x y := functor_heq (by simp [obj]) (by simp [obj]) _ _ fun f => by simp
  tensorLeft_tensorLeft a a' x y := functor_heq (by simp [obj, Bool.and_assoc])
    (by simp [obj, Bool.and_assoc]) _ _ fun f => by simp [Bool.and_assoc]
  tensorRight_tensorRight a a' x y := functor_heq (by simp [obj, Bool.and_assoc])
    (by simp [obj, Bool.and_assoc]) _ _ fun f => by simp [Bool.and_assoc]
  tensorLeft_tensorRight a a' x y := functor_heq (by simp [obj, Bool.and_assoc])
    (by simp [obj, Bool.and_assoc]) _ _ fun f => by simp [Bool.and_assoc]
  interchange {a a' x x'} f g := eqToIso (cell_ext (by
    simp only [val_comp, val_tensor, val_tensor']
    have hf : (val f && (a.as.nonzero && a'.as.nonzero)) = val f := f.as.le_and
    have hg : (val g && (x.as.nonzero && x'.as.nonzero)) = val g := g.as.le_and
    revert hf hg
    cases val f <;> cases val g <;> cases a.as.nonzero <;> cases a'.as.nonzero <;>
      cases x.as.nonzero <;> cases x'.as.nonzero <;> simp))
  interchange_id_left := by intros; exact Subsingleton.elim _ _
  interchange_id_right := by intros; exact Subsingleton.elim _ _
  interchange_comp_left := by intros; exact Subsingleton.elim _ _
  interchange_comp_right := by intros; exact Subsingleton.elim _ _
  interchange_naturality_left := by intros; exact Subsingleton.elim _ _
  interchange_naturality_right := by intros; exact Subsingleton.elim _ _
  interchange_tensorLeft a _ _ _ _ g h := twoCell_heq (by simp [obj, Bool.and_assoc])
    (by simp [obj, Bool.and_assoc]) (by cases a.as.nonzero <;> simp)
    (by cases a.as.nonzero <;> simp) _ _
  interchange_tensorRight_tensorLeft _ _ _ _ _ f h := twoCell_heq (by simp [obj, Bool.and_assoc])
    (by simp [obj, Bool.and_assoc]) (by simp [Bool.and_assoc]) (by simp [Bool.and_assoc]) _ _
  interchange_tensorRight c _ _ _ _ f g := twoCell_heq (by simp [obj, Bool.and_assoc])
    (by simp [obj, Bool.and_assoc]) (by cases c.as.nonzero <;> simp)
    (by cases c.as.nonzero <;> simp) _ _

end ZeroObject

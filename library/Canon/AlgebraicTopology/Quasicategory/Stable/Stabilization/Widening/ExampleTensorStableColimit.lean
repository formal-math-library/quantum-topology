import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization
import Mathlib.Tactic.Ring

universe v u

namespace TensorStableColimitWidening

open CategoryTheory MonoidalCategory Limits

/-- The objects: an integer, the degree. -/
structure Obj : Type where
  /-- The degree. -/
  deg : ℤ

/-- The morphisms between two objects of the same degree: an integer. -/
structure Hom (X Y : Obj) : Type where
  /-- The degrees agree. -/
  deg_eq : X.deg = Y.deg
  /-- The value. -/
  val : ℤ

/-- Composition adds the values. -/
instance : Category Obj where
  Hom := Hom
  id _ := ⟨rfl, 0⟩
  comp f g := ⟨f.deg_eq.trans g.deg_eq, f.val + g.val⟩
  id_comp f := by cases f; simp
  comp_id f := by cases f; simp
  assoc f g h := by cases f; cases g; cases h; simp [add_assoc]

/-- Two morphisms with the same value are equal. -/
theorem hom_ext {X Y : Obj} {f g : X ⟶ Y} (h : Hom.val f = Hom.val g) : f = g := by
  obtain ⟨_, a⟩ := f
  obtain ⟨_, b⟩ := g
  cases h
  rfl

/-- The value of the identity is `0`. -/
@[simp]
theorem id_val (X : Obj) : Hom.val (𝟙 X) = 0 := rfl

/-- The value of a composite is the sum of the values. -/
@[simp]
theorem comp_val {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.val (f ≫ g) = Hom.val f + Hom.val g := rfl

/-- The morphism of value `a` between two objects of the same degree. -/
def mkHom {X Y : Obj} (h : X.deg = Y.deg) (a : ℤ) : X ⟶ Y := ⟨h, a⟩

/-- The value of `mkHom h a` is `a`. -/
@[simp]
theorem mkHom_val {X Y : Obj} (h : X.deg = Y.deg) (a : ℤ) : Hom.val (mkHom h a) = a := rfl

/-- The isomorphism of value `a`, with inverse of value `-a`. -/
def mkIso {X Y : Obj} (h : X.deg = Y.deg) (a : ℤ) : X ≅ Y where
  hom := mkHom h a
  inv := mkHom h.symm (-a)
  hom_inv_id := hom_ext (by simp)
  inv_hom_id := hom_ext (by simp)

/-- The value of the morphism of `mkIso h a` is `a`. -/
@[simp]
theorem mkIso_hom_val {X Y : Obj} (h : X.deg = Y.deg) (a : ℤ) :
    Hom.val (mkIso h a).hom = a := rfl

/-- The value of the inverse of `mkIso h a` is `-a`. -/
@[simp]
theorem mkIso_inv_val {X Y : Obj} (h : X.deg = Y.deg) (a : ℤ) :
    Hom.val (mkIso h a).inv = -a := rfl

/-- Degrees and values add under the tensor product; associator and unitors have value `0`. -/
instance : MonoidalCategoryStruct Obj where
  tensorObj X Y := ⟨X.deg + Y.deg⟩
  whiskerLeft X _ _ f := mkHom (congrArg (X.deg + ·) (Hom.deg_eq f)) (Hom.val f)
  whiskerRight f Y := mkHom (congrArg (· + Y.deg) (Hom.deg_eq f)) (Hom.val f)
  tensorHom f g :=
    mkHom (congrArg₂ (· + ·) (Hom.deg_eq f) (Hom.deg_eq g)) (Hom.val f + Hom.val g)
  tensorUnit := ⟨0⟩
  associator X Y Z := mkIso (add_assoc X.deg Y.deg Z.deg) 0
  leftUnitor X := mkIso (zero_add X.deg) 0
  rightUnitor X := mkIso (add_zero X.deg) 0

/-- The degree of a tensor product is the sum of the degrees. -/
@[simp]
theorem tensorObj_deg (X Y : Obj) : (X ⊗ Y).deg = X.deg + Y.deg := rfl

/-- Left whiskering keeps the value. -/
@[simp]
theorem whiskerLeft_val (X : Obj) {Y Z : Obj} (f : Y ⟶ Z) : Hom.val (X ◁ f) = Hom.val f := rfl

/-- Right whiskering keeps the value. -/
@[simp]
theorem whiskerRight_val {X Y : Obj} (f : X ⟶ Y) (Z : Obj) : Hom.val (f ▷ Z) = Hom.val f := rfl

/-- The value of a tensor product of morphisms is the sum of the values. -/
@[simp]
theorem tensorHom_val {X₁ Y₁ X₂ Y₂ : Obj} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    Hom.val (f ⊗ₘ g) = Hom.val f + Hom.val g := rfl

/-- The associator has value `0`. -/
@[simp]
theorem associator_hom_val (X Y Z : Obj) : Hom.val (α_ X Y Z).hom = 0 := rfl

/-- The inverse associator has value `0`. -/
@[simp]
theorem associator_inv_val (X Y Z : Obj) : Hom.val (α_ X Y Z).inv = 0 := neg_zero

/-- The left unitor has value `0`. -/
@[simp]
theorem leftUnitor_hom_val (X : Obj) : Hom.val (λ_ X).hom = 0 := rfl

/-- The right unitor has value `0`. -/
@[simp]
theorem rightUnitor_hom_val (X : Obj) : Hom.val (ρ_ X).hom = 0 := rfl

/-- The monoidal structure: every law is an identity between sums of integers. -/
instance : MonoidalCategory Obj where
  tensorHom_def f g := hom_ext (by simp)
  id_tensorHom_id X Y := hom_ext (by simp)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := hom_ext (by simp; ring)
  whiskerLeft_id X Y := hom_ext (by simp)
  id_whiskerRight X Y := hom_ext (by simp)
  associator_naturality f₁ f₂ f₃ := hom_ext (by simp; ring)
  leftUnitor_naturality f := hom_ext (by simp)
  rightUnitor_naturality f := hom_ext (by simp)
  pentagon W X Y Z := hom_ext (by simp)
  triangle X Y := hom_ext (by simp)

/-- The braiding `X ⊗ Y ≅ Y ⊗ X` has value `X.deg * Y.deg`. -/
instance : BraidedCategory Obj where
  braiding X Y := mkIso (add_comm X.deg Y.deg) (X.deg * Y.deg)
  braiding_naturality_right X Y Z f := hom_ext (by
    have h := Hom.deg_eq f
    simp only [comp_val, whiskerLeft_val, whiskerRight_val, mkIso_hom_val]
    rw [h]
    ring)
  braiding_naturality_left f Z := hom_ext (by
    have h := Hom.deg_eq f
    simp only [comp_val, whiskerLeft_val, whiskerRight_val, mkIso_hom_val]
    rw [h]
    ring)
  hexagon_forward X Y Z := hom_ext (by simp; ring)
  hexagon_reverse X Y Z := hom_ext (by simp; ring)

/-- The braiding has value `X.deg * Y.deg`. -/
@[simp]
theorem braiding_hom_val (X Y : Obj) : Hom.val (β_ X Y).hom = X.deg * Y.deg := rfl

/-- The braiding of `Obj` is not symmetric: at degree `1` the double braiding has value `2`. -/
theorem not_symmetric :
    ¬ ∀ X Y : Obj, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := fun h => by
  have e := congrArg Hom.val (h ⟨1⟩ ⟨1⟩)
  norm_num at e

section

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The constant sequence at the unit algebra `𝟙_ C`. -/
abbrev constSeq : ℕ ⥤ CommMon C := (Functor.const ℕ).obj (CommMon.trivial C)

/-- The cocone on the underlying sequence with apex `𝟙_ C` and identity legs. -/
def unitCocone : Cocone (constSeq C ⋙ CommMon.forget C) where
  pt := 𝟙_ C
  ι :=
    { app := fun _ => 𝟙 (𝟙_ C)
      naturality := fun _ _ _ => rfl }

/-- (∗′) holds of the constant sequence at the unit algebra, in any braided monoidal
category. -/
theorem isTensorStableColimit_unitCocone :
    CommMon.IsTensorStableColimit (constSeq C) (unitCocone C) := by
  intro Y
  refine ⟨{ desc := fun s => s.ι.app 0, fac := ?_, uniq := ?_ }⟩
  · intro s j
    have h := s.w (homOfLE (Nat.zero_le j))
    have e : ((constSeq C ⋙ CommMon.forget C) ⋙ tensorRight Y).map
        (homOfLE (Nat.zero_le j)) = 𝟙 _ :=
      (congrArg (tensorRight Y).map ((CommMon.forget C).map_id (CommMon.trivial C))).trans
        ((tensorRight Y).map_id _)
    have e₂ : ((tensorRight Y).mapCocone (unitCocone C)).ι.app j = 𝟙 _ :=
      (tensorRight Y).map_id _
    rw [e, Category.id_comp] at h
    rw [e₂]
    exact (Category.id_comp _).trans h.symm
  · intro s m hm
    have h := hm 0
    have e₂ : ((tensorRight Y).mapCocone (unitCocone C)).ι.app 0 = 𝟙 _ :=
      (tensorRight Y).map_id _
    rw [e₂] at h
    exact (Category.id_comp _).symm.trans h

end

/-- The witness of the width: `Obj` is braided monoidal, its braiding is not symmetric
(Lurie's standing assumption, a symmetric monoidal category, fails for it), and (∗′) holds in it
of the constant sequence at the unit algebra. Only the sequence is degenerate.
See more: Lurie, Higher Algebra, §3.1.1, unnumbered, labeled (∗′).
Catalogue: qt-def-condition-local-cocontinuity-along-a-sequence-of-commutative. -/
theorem widening_tensorStableColimit :
    (¬ ∀ X Y : Obj, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) ∧
      CommMon.IsTensorStableColimit (constSeq Obj) (unitCocone Obj) :=
  ⟨not_symmetric, isTensorStableColimit_unitCocone Obj⟩

/-- The printed case: over a symmetric monoidal category the same predicate is read through the
braiding of the symmetric structure, and it holds of the same sequence. -/
theorem printed_tensorStableColimit (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] :
    (∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) ∧
      CommMon.IsTensorStableColimit (constSeq C) (unitCocone C) :=
  ⟨SymmetricCategory.symmetry, isTensorStableColimit_unitCocone C⟩

end TensorStableColimitWidening

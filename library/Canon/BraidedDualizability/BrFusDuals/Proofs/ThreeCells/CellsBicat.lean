/-
The bicategory of the 2-, 3- and 4-morphisms between two 1-morphisms of a sub-4-category.
-/
import Canon.BraidedDualizability.BrFusAdjoints.Proofs.FunctorAdjoints
import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.CellsLinear
import Canon.Lemmas.BraidedDualizability.TransportedBicategory
import Canon.PrTensor.SubBrTens

/-!
# The bicategory of cells between two 1-morphisms of a sub-4-category

Centered bimodule categories, centered bimodule functors and bimodule transformations of a
sub-4-category form a linear bicategory. In `BrFus` all its 1-morphisms have both adjoints.

* `BraidedDualizability.ThreeCells.cellsData`, `Cells`: the bicategory.
* `BraidedDualizability.ThreeCells.Cells.exists_adjunctions`: adjoints.
-/

noncomputable section

namespace BraidedDualizability.ThreeCells

open CategoryTheory Bicategory PrTensor

universe u

variable {k : Type u} [Field k] {S : SubBrTens k} {X Y : S.Obj} (C D : S.One X Y)

/-- The category of 3-morphisms between two 2-morphisms, with all bimodule transformations. -/
@[reducible]
def threeCategory (M N : S.Two C D) : Category.{u + 1} (S.Three M N) where
  Hom f g := f.1 ⟶ g.1
  id f := 𝟙 f.1
  comp η θ := η ≫ θ

/-- The cells between `C` and `D`, inside the bicategory of centered bimodule categories. -/
def cellsData : TransportData (CenteredBimod C.1 D.1) (S.Two C D) where
  obj := Subtype.val
  Hom := S.Three
  category := threeCategory C D
  toHom M N :=
    letI := threeCategory C D M N
    { obj := Subtype.val
      map := fun η => η
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  full M N :=
    letI := threeCategory C D M N
    ⟨fun η => ⟨η, rfl⟩⟩
  faithful M N :=
    letI := threeCategory C D M N
    ⟨fun h => h⟩
  id M := ⟨𝟙 M.1, S.three_id M.2⟩
  idIso _ := Iso.refl _
  comp f g := ⟨f.1 ≫ g.1, S.three_comp f.2 g.2⟩
  compIso _ _ := Iso.refl _

/-- The bicategory of the cells between `C` and `D`. -/
abbrev Cells : Type (u + 2) :=
  (cellsData C D).Index

variable {C D} {M N P : Cells C D}

namespace Cells

/-- The centered bimodule functor of a 1-morphism. -/
abbrev functor (f : M ⟶ N) : M.val.1 ⟶ N.val.1 :=
  ((cellsData C D).map M N).obj f

/-- The transformation of a 2-morphism. -/
abbrev transformation {f g : M ⟶ N} (η : f ⟶ g) : functor f ⟶ functor g :=
  ((cellsData C D).map M N).map η

/-- Whiskering on the left is whiskering of transformations. -/
theorem transformation_whiskerLeft (f : M ⟶ N) {g g' : N ⟶ P} (η : g ⟶ g') :
    transformation (f ◁ η) = functor f ◁ transformation η := by
  rw [transformation, TransportData.map_whiskerLeft]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- Whiskering on the right is whiskering of transformations. -/
theorem transformation_whiskerRight {f f' : M ⟶ N} (η : f ⟶ f') (g : N ⟶ P) :
    transformation (η ▷ g) = transformation η ▷ functor g := by
  rw [transformation, TransportData.map_whiskerRight]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- Sums of 2-morphisms are sums of transformations. -/
instance preadditive (M N : Cells C D) : Preadditive (M ⟶ N) where
  homGroup f g := inferInstanceAs (AddCommGroup (functor f ⟶ functor g))
  add_comp f g h η θ ι := Preadditive.add_comp (functor f) (functor g) (functor h) η θ ι
  comp_add f g h η θ ι := Preadditive.comp_add (functor f) (functor g) (functor h) η θ ι

/-- Multiples of 2-morphisms are multiples of transformations. -/
instance linear (M N : Cells C D) : Linear k (M ⟶ N) where
  homModule f g := inferInstanceAs (Module k (functor f ⟶ functor g))
  smul_comp f g h r η θ := Linear.smul_comp (functor f) (functor g) (functor h) r η θ
  comp_smul f g h η r θ := Linear.comp_smul (functor f) (functor g) (functor h) η r θ

instance (M N : Cells C D) : ((cellsData C D).map M N).Additive where
  map_add := rfl

/-- Whiskering on the left is additive. -/
theorem whiskerLeft_add (f : M ⟶ N) {g h : N ⟶ P} (η θ : g ⟶ h) :
    f ◁ (η + θ) = f ◁ η + f ◁ θ := by
  refine ((cellsData C D).map M P).map_injective ?_
  rw [Functor.map_add]
  exact (transformation_whiskerLeft f _).trans
    ((ThreeCells.whiskerLeft_add _ _ _).trans (congrArg₂ (· + ·)
      (transformation_whiskerLeft f η).symm (transformation_whiskerLeft f θ).symm))

/-- Whiskering on the right is additive. -/
theorem add_whiskerRight {f g : M ⟶ N} (η θ : f ⟶ g) (h : N ⟶ P) :
    (η + θ) ▷ h = η ▷ h + θ ▷ h := by
  refine ((cellsData C D).map M P).map_injective ?_
  rw [Functor.map_add]
  exact (transformation_whiskerRight _ h).trans
    ((ThreeCells.add_whiskerRight _ _ _).trans (congrArg₂ (· + ·)
      (transformation_whiskerRight η h).symm (transformation_whiskerRight θ h).symm))

/-- In `BrFus` every 1-morphism of the bicategory of cells has a left and a right adjoint. -/
theorem exists_adjunctions (hS : S.IsBrFus) (f : M ⟶ N) :
    (∃ g : N ⟶ M, Nonempty (Adjunction g f)) ∧ ∃ g : N ⟶ M, Nonempty (Adjunction f g) := by
  obtain ⟨⟨G, ⟨h⟩⟩, G', ⟨h'⟩⟩ :=
    FunctorAdjoints.exists_adjoints_three hS (M := M.val) (N := N.val) f
  exact ⟨⟨G, ⟨(cellsData C D).liftAdjunction (a := N) (b := M) (f := G) (g := f) h⟩⟩,
    G', ⟨(cellsData C D).liftAdjunction (a := M) (b := N) (f := f) (g := G') h'⟩⟩

end Cells

end BraidedDualizability.ThreeCells

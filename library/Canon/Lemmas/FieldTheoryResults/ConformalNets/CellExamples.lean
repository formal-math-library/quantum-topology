/-
Objects of cells over a point.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SmallExamples
import Canon.FieldTheoryResults.ConcreteTwoCategory.SymmetricMonoidal
import Canon.FieldTheoryResults.ConformalNets.Basic
import Canon.FieldTheoryResults.Dicategory.Data
import Mathlib.CategoryTheory.Category.Cat

/-!
# Objects of cells over a point

The category with one morphism, alone and as a symmetric monoidal category, gives objects of
cells. Its category is not that of finite conformal nets, of which there are at least two.

## Main definitions

* `FieldTheoryResults.ConformalNets.CellExamples.pointCells`: in categories.
* `FieldTheoryResults.ConformalNets.CellExamples.monoidalPointCells`: in symmetric monoidal categories.
-/

noncomputable section

namespace FieldTheoryResults.ConformalNets.CellExamples

open CategoryTheory ConformalNet ConformalNet.SmallNets

/-- The category with one morphism, in the universe of finite nets. -/
abbrev Point : Type 1 :=
  InducedCategory (Discrete PUnit.{1}) fun _ : PUnit.{2} => (⟨⟨⟩⟩ : Discrete PUnit.{1})

instance : Subsingleton Point := inferInstanceAs (Subsingleton PUnit.{2})

instance (a b : Point) : Subsingleton (a ⟶ b) :=
  ⟨fun _ _ => InducedCategory.hom_ext (Subsingleton.elim _ _)⟩

/-- All morphisms of a point are invertible. -/
theorem isIso_point {a b : Point} (f : a ⟶ b) : IsIso f :=
  ⟨⟨eqToHom (Subsingleton.elim b a), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- The point as an object of categories. -/
abbrev point : ConcreteTwoCategory.cat.{1, 0}.Obj := ⟨Point, PUnit.unit⟩

/-- The cells of a point. -/
def pointCells : Dicategory.Cells ConcreteTwoCategory.cat.{1, 0} where
  C₀ := point
  C₁ := point
  C₂ := point
  s₀ := 𝟙 point
  t₀ := 𝟙 point
  s₁ := 𝟙 point
  t₁ := 𝟙 point
  target_source := rfl
  target_target := rfl
  isIso₀ := isIso_point
  isIso₁ := isIso_point
  fibration₁ := fun D _ _ _ _ => ⟨D, Iso.refl D, Subsingleton.elim (α := Point) _ _,
    Subsingleton.elim (α := Point) _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  fibration₂ := fun h _ _ _ _ _ _ => ⟨h, Iso.refl h, Subsingleton.elim (α := Point) _ _,
    Subsingleton.elim (α := Point) _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- The one monoidal structure of a point. -/
@[instance_reducible]
def monoidalPointCategory : MonoidalCategory Point where
  tensorObj a _ := a
  whiskerLeft _ _ _ _ := eqToHom (Subsingleton.elim _ _)
  whiskerRight _ _ := eqToHom (Subsingleton.elim _ _)
  tensorUnit := (PUnit.unit : PUnit.{2})
  associator _ _ _ := eqToIso (Subsingleton.elim _ _)
  leftUnitor _ := eqToIso (Subsingleton.elim _ _)
  rightUnitor _ := eqToIso (Subsingleton.elim _ _)
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

attribute [local instance] monoidalPointCategory

/-- Its symmetry. -/
@[instance_reducible]
def symmetricPointCategory : SymmetricCategory Point where
  braiding _ _ := eqToIso (Subsingleton.elim _ _)
  braiding_naturality_right _ _ _ _ := Subsingleton.elim _ _
  braiding_naturality_left _ _ := Subsingleton.elim _ _
  hexagon_forward _ _ _ := Subsingleton.elim _ _
  hexagon_reverse _ _ _ := Subsingleton.elim _ _
  symmetry _ _ := Subsingleton.elim _ _

/-- The point as a symmetric monoidal category. -/
abbrev monoidalPoint : ConcreteTwoCategory.smc.{1, 0}.Obj :=
  ⟨Point, ⟨monoidalPointCategory, symmetricPointCategory⟩⟩

/-- The cells of a point as a symmetric monoidal category. -/
def monoidalPointCells : Dicategory.Cells ConcreteTwoCategory.smc.{1, 0} where
  C₀ := monoidalPoint
  C₁ := monoidalPoint
  C₂ := monoidalPoint
  s₀ := 𝟙 monoidalPoint
  t₀ := 𝟙 monoidalPoint
  s₁ := 𝟙 monoidalPoint
  t₁ := 𝟙 monoidalPoint
  target_source := rfl
  target_target := rfl
  isIso₀ := isIso_point
  isIso₁ := isIso_point
  fibration₁ := fun D _ _ _ _ => ⟨D, Iso.refl D, Subsingleton.elim (α := Point) _ _,
    Subsingleton.elim (α := Point) _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  fibration₂ := fun h _ _ _ _ _ _ => ⟨h, Iso.refl h, Subsingleton.elim (α := Point) _ _,
    Subsingleton.elim (α := Point) _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- The category of a point is not that of finite conformal nets. -/
theorem catOf_point_ne : Cat.of Point ≠ Cat.of FiniteNet := fun h => by
  have e : (Point : Type 1) = FiniteNet := congrArg (fun C : Cat.{0, 1} => (C : Type 1)) h
  have : Subsingleton FiniteNet := e ▸ (inferInstanceAs (Subsingleton Point))
  let A : FiniteNet :=
    ⟨twoPointNet, SmallExamples.isConformal_twoPointNet, SmallExamples.isFinite_twoPointNet⟩
  let I : Interval := ⟨0, 1, one_pos⟩
  have hn : A.net = Net.trivial :=
    congrArg FiniteNet.net
      (Subsingleton.elim A ⟨Net.trivial, Net.isConformal_trivial, isFinite_netTrivial⟩)
  have hr : Module.finrank ℂ (twoPointNet.alg I).space =
      Module.finrank ℂ (Net.trivial.alg I).space :=
    congrArg (fun N : Net => Module.finrank ℂ (N.alg I).space) hn
  have h1 : Module.finrank ℂ (Net.trivial.alg I).space = 1 := Module.finrank_self ℂ
  have h2 : Module.finrank ℂ (twoPointNet.alg I).space = 2 := finrank_euclideanSpace_fin
  omega

end FieldTheoryResults.ConformalNets.CellExamples

end

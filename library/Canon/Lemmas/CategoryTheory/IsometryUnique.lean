import Canon.CategoryTheory.Monoidal.TensorCategory.GeneralLinear
import Mathlib.CategoryTheory.Monoidal.Conv
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Uniqueness of the inverse matrix and of a Hopf algebra structure

* A Hopf algebra of a braided monoidal category is determined by its algebra, its
  comultiplication and its counit: the antipode of a bialgebra is unique (`hopfObj_ext`).
* For an object `V` with a dual `V*`, the object `V* ⊗ V` is the coalgebra of matrices
  (`glComonObj`): its comultiplication is the coevaluation of `V` inserted between `V*` and `V`
  and its counit is the evaluation of `V`.
* The relations of the general linear group scheme say that two matrices with entries in a
  commutative algebra are inverse to each other for the convolution product, so that the
  inverse matrix is unique (`rel_eq`).
* The comultiplication and the counit of a Hopf algebra structure on a commutative algebra `F`
  are morphisms of commutative algebras to `F ⊗ F` and to the unit object
  (`comulHom`, `counitHom`).
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory Limits
open scoped MonObj ComonObj

namespace CategoryTheory.IsometryUnique

section Ext

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Two bialgebra structures on an object with the same algebra, comultiplication and counit
are equal. -/
theorem bimonObj_ext {X : C} {b b' : BimonObj X} (hm : b.toMonObj = b'.toMonObj)
    (hc : b.comul = b'.comul) (hu : b.counit = b'.counit) : b = b' := by
  cases b with
  | @mk m cm h4 h5 h6 h7 =>
    cases b' with
    | @mk m' cm' h4' h5' h6' h7' =>
      cases cm with
      | mk u c h1 h2 h3 =>
        cases cm' with
        | mk u' c' h1' h2' h3' =>
          change m = m' at hm
          change c = c' at hc
          change u = u' at hu
          subst hm hc hu
          rfl

/-- Two Hopf algebra structures on an object with the same algebra, comultiplication and counit
have the same antipode: the antipode of a bialgebra is unique. -/
theorem antipode_eq {X : C} {h h' : HopfObj X} (hm : h.toMonObj = h'.toMonObj)
    (hc : h.comul = h'.comul) (hu : h.counit = h'.counit) : h.antipode = h'.antipode := by
  have hb : @IsBimonHom _ _ _ _ _ _ h.toBimonObj h'.toBimonObj (𝟙 X) :=
    @IsBimonHom.mk _ _ _ _ _ _ h.toBimonObj h'.toBimonObj (𝟙 X)
      (@IsMonHom.mk _ _ _ _ _ h.toMonObj h'.toMonObj (𝟙 X)
        ((Category.comp_id _).trans (congrArg (fun m => @MonObj.one _ _ _ X m) hm))
        (((Category.comp_id _).trans (congrArg (fun m => @MonObj.mul _ _ _ X m) hm)).trans
          ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (id_tensorHom_id _ _).symm))))
      (@IsComonHom.mk _ _ _ _ _ h.toComonObj h'.toComonObj (𝟙 X)
        ((Category.id_comp _).trans hu.symm)
        (((Category.id_comp _).trans hc.symm).trans
          ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (id_tensorHom_id _ _).symm))))
  exact ((Category.comp_id _).symm.trans
    (@HopfObj.hom_antipode _ _ _ _ _ _ h h' (𝟙 X) hb).symm).trans (Category.id_comp _)

/-- Two Hopf algebra structures on an object with the same algebra, comultiplication and counit
are equal. -/
theorem hopfObj_ext {X : C} {h h' : HopfObj X} (hm : h.toMonObj = h'.toMonObj)
    (hc : h.comul = h'.comul) (hu : h.counit = h'.counit) : h = h' := by
  have ha : h.antipode = h'.antipode := antipode_eq hm hc hu
  have hb : h.toBimonObj = h'.toBimonObj := bimonObj_ext hm hc hu
  cases h with
  | @mk b a h8 h9 =>
    cases h' with
    | @mk b' a' h8' h9' =>
      change b = b' at hb
      change a = a' at ha
      subst hb ha
      rfl

end Ext

section Matrix

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (V : C) [HasRightDual V]

/-- The evaluation of `V` is a right counit of the comultiplication of `V* ⊗ V`. -/
theorem glComul_counit_right :
    glComul V ≫ (Vᘁ ⊗ V) ◁ ε_ V Vᘁ = (ρ_ (Vᘁ ⊗ V)).inv := by
  calc glComul V ≫ (Vᘁ ⊗ V) ◁ ε_ V Vᘁ
      = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ (η_ V Vᘁ ▷ V ≫ (α_ V Vᘁ V).hom ≫ V ◁ ε_ V Vᘁ) ⊗≫ 𝟙 _ := by
        unfold glComul
        monoidal
    _ = (ρ_ (Vᘁ ⊗ V)).inv := by
        rw [ExactPairing.evaluation_coevaluation]
        monoidal

/-- The evaluation of `V` is a left counit of the comultiplication of `V* ⊗ V`. -/
theorem glComul_counit_left :
    glComul V ≫ ε_ V Vᘁ ▷ (Vᘁ ⊗ V) = (λ_ (Vᘁ ⊗ V)).inv := by
  calc glComul V ≫ ε_ V Vᘁ ▷ (Vᘁ ⊗ V)
      = 𝟙 _ ⊗≫ ((Vᘁ : C) ◁ η_ V Vᘁ ≫ (α_ Vᘁ V Vᘁ).inv ≫ ε_ V Vᘁ ▷ (Vᘁ : C)) ▷ V ⊗≫ 𝟙 _ := by
        unfold glComul
        monoidal
    _ = (λ_ (Vᘁ ⊗ V)).inv := by
        rw [ExactPairing.coevaluation_evaluation]
        monoidal

/-- The comultiplication of `V* ⊗ V` is coassociative. -/
theorem glComul_assoc :
    glComul V ≫ (Vᘁ ⊗ V) ◁ glComul V =
      glComul V ≫ glComul V ▷ (Vᘁ ⊗ V) ≫ (α_ (Vᘁ ⊗ V) (Vᘁ ⊗ V) (Vᘁ ⊗ V)).hom := by
  calc glComul V ≫ (Vᘁ ⊗ V) ◁ glComul V
      = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ (η_ V Vᘁ ▷ 𝟙_ C ≫ (V ⊗ Vᘁ) ◁ η_ V Vᘁ) ▷ V ⊗≫ 𝟙 _ := by
        unfold glComul
        monoidal
    _ = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ (𝟙_ C ◁ η_ V Vᘁ ≫ η_ V Vᘁ ▷ (V ⊗ Vᘁ)) ▷ V ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = glComul V ≫ glComul V ▷ (Vᘁ ⊗ V) ≫ (α_ (Vᘁ ⊗ V) (Vᘁ ⊗ V) (Vᘁ ⊗ V)).hom := by
        unfold glComul
        monoidal

/-- The coalgebra of matrices: `V* ⊗ V` with the coevaluation of `V` inserted between `V*` and
`V` as comultiplication and the evaluation of `V` as counit. -/
abbrev glComonObj : ComonObj (Vᘁ ⊗ V) where
  counit := ε_ V Vᘁ
  comul := glComul V
  counit_comul := glComul_counit_left V
  comul_counit := glComul_counit_right V
  comul_assoc := glComul_assoc V

end Matrix

section Rel

variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type (u + 1)} [Category.{u} D] [MonoidalCategory D] [SymmetricCategory D]
  {I : C ⥤ D} [I.Braided] {V : C} [HasRightDual V]

/-- The inverse matrix is unique: two matrices `y`, `y'` with entries in a commutative algebra
`B` that satisfy the relations of the general linear group scheme with the same matrix `x` are
equal. The relations say that `y` is a left inverse and `y'` a right inverse of `x` for the
convolution product of the morphisms from the coalgebra of matrices to `B`. -/
theorem rel_eq {B : CommMon D} {x y y' : I.obj (Vᘁ ⊗ V) ⟶ B.X}
    (h : GeneralLinearGroupScheme.Rel I V B x y) (h' : GeneralLinearGroupScheme.Rel I V B x y') :
    y = y' := by
  let _ : ComonObj (Vᘁ ⊗ V) := glComonObj V
  let _ : ComonObj (I.obj (Vᘁ ⊗ V)) := Functor.obj.instComonObj (Vᘁ ⊗ V) I
  have key : ∀ a b c : Conv (I.obj (Vᘁ ⊗ V)) B.X, b * a = 1 → a * c = 1 → b = c :=
    fun _ _ _ => left_inv_eq_right_inv
  have h1 : (I.map (glComul V) ≫ Functor.OplaxMonoidal.δ I _ _) ≫ y ▷ _ ≫ _ ◁ x ≫ μ[B.X] =
      (I.map (ε_ V Vᘁ) ≫ Functor.OplaxMonoidal.η I) ≫ η[B.X] := by
    have e := h.2
    rw [Functor.map_comp, Category.assoc, Functor.map_braiding, Category.assoc, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, ← BraidedCategory.braiding_naturality_assoc,
      IsCommMonObj.mul_comm] at e
    rw [← tensorHom_def_assoc]
    exact ((Category.assoc _ _ _).trans e).trans (Category.assoc _ _ _).symm
  have h2 : (I.map (glComul V) ≫ Functor.OplaxMonoidal.δ I _ _) ≫ x ▷ _ ≫ _ ◁ y' ≫ μ[B.X] =
      (I.map (ε_ V Vᘁ) ≫ Functor.OplaxMonoidal.η I) ≫ η[B.X] := by
    rw [← tensorHom_def_assoc]
    exact ((Category.assoc _ _ _).trans h'.1).trans (Category.assoc _ _ _).symm
  exact key x y y' h1 h2

end Rel

section Hom

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]

/-- The comultiplication of a Hopf algebra structure on an algebra preserves the unit. -/
theorem one_comul_of_eq {X : D} [m : MonObj X] (h : HopfObj X) (hm : h.toMonObj = m) :
    η[X] ≫ h.comul = η[X ⊗ X] := by
  subst hm
  exact @BimonObj.one_comul _ _ _ _ X h.toBimonObj

/-- The comultiplication of a Hopf algebra structure on an algebra preserves the product. -/
theorem mul_comul_of_eq {X : D} [m : MonObj X] (h : HopfObj X) (hm : h.toMonObj = m) :
    μ[X] ≫ h.comul = (h.comul ⊗ₘ h.comul) ≫ μ[X ⊗ X] := by
  subst hm
  exact @BimonObj.mul_comul _ _ _ _ X h.toBimonObj

/-- The counit of a Hopf algebra structure on an algebra preserves the unit. -/
theorem one_counit_of_eq {X : D} [m : MonObj X] (h : HopfObj X) (hm : h.toMonObj = m) :
    η[X] ≫ h.counit = η[𝟙_ D] := by
  subst hm
  exact @BimonObj.one_counit _ _ _ _ X h.toBimonObj

/-- The counit of a Hopf algebra structure on an algebra preserves the product. -/
theorem mul_counit_of_eq {X : D} [m : MonObj X] (h : HopfObj X) (hm : h.toMonObj = m) :
    μ[X] ≫ h.counit = (h.counit ⊗ₘ h.counit) ≫ μ[𝟙_ D] := by
  subst hm
  exact @BimonObj.mul_counit _ _ _ _ X h.toBimonObj

/-- The comultiplication of a Hopf algebra structure `h` on a commutative algebra `F`, as a
morphism of commutative algebras from `F` to `F ⊗ F`. -/
def comulHom (F : CommMon D) (h : HopfObj F.X) (hm : h.toMonObj = F.mon) :
    F ⟶ CommMon.mk (F.X ⊗ F.X) :=
  CommMon.homMk (Mon.Hom.mk' h.comul (one_comul_of_eq h hm) (mul_comul_of_eq h hm))

/-- The counit of a Hopf algebra structure `h` on a commutative algebra `F`, as a morphism of
commutative algebras from `F` to the unit object. -/
def counitHom (F : CommMon D) (h : HopfObj F.X) (hm : h.toMonObj = F.mon) :
    F ⟶ CommMon.trivial D :=
  CommMon.homMk (Mon.Hom.mk' h.counit (one_counit_of_eq h hm) (mul_counit_of_eq h hm))

end Hom

end CategoryTheory.IsometryUnique

end

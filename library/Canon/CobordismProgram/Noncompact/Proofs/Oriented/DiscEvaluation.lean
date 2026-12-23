import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.CobordismLow.Structured.Proofs.Local.Setting
import Canon.CobordismProgram.CalabiYau
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange

/-!
# Evaluation at a family of discs

A family of points of a diagram on the shape of a 2-morphism with unital sides evaluates its
theories to pairs of their restrictions to objects and 1-morphisms and their values on the
family.  The evaluation at the round discs is the instance of the noncompact part, and the
property of being a weak equivalence moves along maps of diagrams and of parameters.

## Main definitions

* `CobordismProgram.Oriented.discLifts d G`, `evalFamily d G`: the pairs, and evaluation.

## Main results

* `CobordismProgram.Oriented.evalDiscs_eq`: evaluation at the round discs.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord Bundle
open CobordismLow.Local (Index)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismProgram.Oriented

/-- Restriction along equal functors of indices, compared by the identifications. -/
theorem reindex_eqToHom {D D' : Type} [SmallCategory D] [SmallCategory D'] {Φ Φ' : D' ⥤ D}
    (e : Φ = Φ') (F G : D ⥤ SSet.{0}) :
    coherentNat.reindex Φ F G ≫
        coherentNat.postcomp (Φ ⋙ F) (Functor.whiskerRight (eqToHom e) G) =
      coherentNat.reindex Φ' F G ≫
        coherentNat.precomp (Functor.whiskerRight (eqToHom e) F) (Φ' ⋙ G) := by
  subst e
  rw [eqToHom_refl, Functor.whiskerRight_id', Functor.whiskerRight_id', coherentNat.postcomp_id,
    coherentNat.precomp_id]

/-- A face of the shape is the shape of a 1-morphism among the indices of 1-morphisms. -/
theorem exists_heightFace_eq (j : Fin 2) :
    ∃ e : Prod.sectR (C := Ends) (some j) UnitalArrowShape ⋙ unitalCellIndex =
      unitalArrowIndex ⋙ lowIndex, heightFace j = eqToHom e := by
  refine ⟨CategoryTheory.Functor.ext (fun _ ↦ rfl) fun w w' f ↦ ?_,
    NatTrans.ext (funext fun w ↦ ?_)⟩
  · exact ((Category.comp_id _).symm.trans (((heightFace j).naturality f).trans
      (Category.id_comp _))).trans ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
  · rw [eqToHom_app]
    rfl

variable {K : SSet.{0}} {F F' : Index 2 ⥤ SSet.{0}}
  (d : (Functor.const (Ends × UnitalArrowShape)).obj K ⟶ unitalCellIndex ⋙ F)
  (G : Index 2 ⥤ SSet.{0})

variable (K) in
/-- Families over parameters of 2-morphisms with unital sides. -/
abbrev cellsOn : SSet.{0} :=
  coherentNat ((Functor.const (Ends × UnitalArrowShape)).obj K) (unitalCellIndex ⋙ G)

variable (K) in
/-- Families over parameters of 1-morphisms with unital ends. -/
abbrev arrowsOn : SSet.{0} :=
  coherentNat ((Functor.const UnitalArrowShape).obj K) (unitalArrowIndex ⋙ lowIndex ⋙ G)

variable (K) in
/-- The face at a height of a family of 2-morphisms. -/
def faceOn (j : Fin 2) : cellsOn K G ⟶ arrowsOn K G :=
  coherentNat.reindex (Prod.sectR (C := Ends) (some j) UnitalArrowShape) _ _ ≫
    coherentNat.postcomp _ (Functor.whiskerRight (heightFace j) G)

/-- The face at a height of a family of points. -/
def familyFace (j : Fin 2) :
    (Functor.const UnitalArrowShape).obj K ⟶ unitalArrowIndex ⋙ lowIndex ⋙ F :=
  Functor.whiskerLeft (Prod.sectR (C := Ends) (some j) UnitalArrowShape) d ≫
    Functor.whiskerRight (heightFace j) F

/-- The values on a face of a theory on objects and 1-morphisms. -/
def lowValues (j : Fin 2) : coherentNat (lowIndex ⋙ F) (lowIndex ⋙ G) ⟶ arrowsOn K G :=
  coherentNat.reindex unitalArrowIndex _ _ ≫ coherentNat.precomp (familyFace d j) _

/-- The values of a theory on the family. -/
def valuesOn : coherentNat F G ⟶ cellsOn K G :=
  coherentNat.reindex unitalCellIndex _ _ ≫ coherentNat.precomp d _

/-- The values on a face are those of the restriction. -/
theorem valuesOn_faceOn (j : Fin 2) :
    valuesOn d G ≫ faceOn K G j = coherentNat.reindex lowIndex F G ≫ lowValues d G j := by
  obtain ⟨e, he⟩ := exists_heightFace_eq j
  let S := Prod.sectR (C := Ends) (some j) UnitalArrowShape
  calc valuesOn d G ≫ faceOn K G j
      = (coherentNat.reindex (S ⋙ unitalCellIndex) F G ≫
          coherentNat.postcomp _ (Functor.whiskerRight (heightFace j) G)) ≫
            coherentNat.precomp (Functor.whiskerLeft S d) _ := rfl
    _ = (coherentNat.reindex (unitalArrowIndex ⋙ lowIndex) F G ≫
          coherentNat.precomp (Functor.whiskerRight (heightFace j) F) _) ≫
            coherentNat.precomp (Functor.whiskerLeft S d) _ := by
      rw [he, reindex_eqToHom e F G]
    _ = coherentNat.reindex lowIndex F G ≫ lowValues d G j := rfl

/-- The pairs of a theory on objects and 1-morphisms and values on the family with the same
faces. -/
abbrev discLifts : SSet.{0} :=
  pullback (CartesianMonoidalCategory.lift (faceOn K G 0) (faceOn K G 1))
    (CartesianMonoidalCategory.lift (lowValues d G 0) (lowValues d G 1))

/-- Evaluation of theories at the family. -/
def evalFamily : coherentNat F G ⟶ discLifts d G :=
  pullback.lift (valuesOn d G) (coherentNat.reindex lowIndex F G)
    (CartesianMonoidalCategory.hom_ext _ _ (by simpa using valuesOn_faceOn d G 0)
      (by simpa using valuesOn_faceOn d G 1))

section Naturality

variable (f : F ⟶ F')

/-- The family moved along a map of diagrams. -/
abbrev pushFamily : (Functor.const (Ends × UnitalArrowShape)).obj K ⟶ unitalCellIndex ⋙ F' :=
  d ≫ Functor.whiskerLeft unitalCellIndex f

/-- The faces of a moved family are moved. -/
theorem familyFace_pushFamily (j : Fin 2) :
    familyFace (pushFamily d f) j =
      familyFace d j ≫ Functor.whiskerLeft (unitalArrowIndex ⋙ lowIndex) f := by
  ext w : 2
  exact (Category.assoc _ _ _).trans ((congrArg (d.app _ ≫ ·) (f.naturality _).symm).trans
    (Category.assoc _ _ _).symm)

end Naturality

section RoundDiscs

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1))

/-- Forgetting the cells of objects carries the faces to those of a theory. -/
theorem precomp_fst_theoryFace (j : Fin 2) :
    coherentNat.precomp (CartesianMonoidalCategory.fst _ _ :
        objectsDiagram (oneDimensional E) ⟶ Functor.uncurry.obj (oneDimensional E)) _ ≫
      theoryFace E C j = lowValues (roundDiscFaces E) (Functor.uncurry.obj C) j :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (coherentNat.reindex unitalArrowIndex _ _ ≫
    coherentNat.precomp (discFace E j) _)) (((coherentNat.precomp_comp _ _ _).symm.trans
      (congrArg (coherentNat.precomp · _) (CartesianMonoidalCategory.lift_fst _ _))).trans
        (coherentNat.precomp_id _ _))).trans (Category.id_comp _))

/-- Pairs of the noncompact part as pairs of a theory and a lift. -/
def roundLifts (hC : IsSymmetricMonoidalComplete C) :
    discLifts (roundDiscFaces E) (Functor.uncurry.obj C) ⟶ circleLifts E C hC :=
  pullback.map _ _ _ _ (𝟙 _)
    (coherentNat.precomp (CartesianMonoidalCategory.fst _ _ :
      objectsDiagram (oneDimensional E) ⟶ Functor.uncurry.obj (oneDimensional E)) _) (𝟙 _)
    (by simp only [Category.id_comp]; rfl)
    ((Category.comp_id _).trans ((CartesianMonoidalCategory.comp_lift _ _ _).trans (congrArg₂
      CartesianMonoidalCategory.lift (precomp_fst_theoryFace E C 0)
        (precomp_fst_theoryFace E C 1))).symm)

/-- **Evaluation at the round discs.** -/
theorem evalDiscs_eq (hC : IsSymmetricMonoidalComplete C) :
    evalDiscs E C hC = coherentNat.precomp (oneCell (ncPart E)) (Functor.uncurry.obj C) ≫
      evalFamily (roundDiscFaces E) (Functor.uncurry.obj C) ≫ roundLifts E C hC := by
  refine pullback.hom_ext ?_ ?_
  · refine (pullback.lift_fst _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (coherentNat.precomp (oneCell (ncPart E)) _ ≫ ·) (Eq.symm ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (evalFamily _ _ ≫ ·)
      ((pullback.lift_fst _ _ _).trans (Category.comp_id _))).trans (pullback.lift_fst _ _ _))
  · refine (pullback.lift_snd _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (coherentNat.precomp (oneCell (ncPart E)) _ ≫ ·) (Eq.symm ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (evalFamily _ _ ≫ ·)
      (pullback.lift_snd _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (pullback.lift_snd _ _ _))))

end RoundDiscs

end CobordismProgram.Oriented

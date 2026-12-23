/-
Colimits in the Duskin nerve of a bicategory.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Colimits.ReadingMap
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Colimits.Universal
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Quasicategory
import Canon.Lemmas.InfinityCat.ColimitAdjunction
import Canon.Lemmas.InfinityCat.DiscreteColimitFamilies
import Canon.Lemmas.InfinityCat.UniversalArrowFullyFaithful

/-!
# Colimits in the Duskin nerve of a bicategory

A universal cocone in a bicategory is a colimit cocone in its Duskin nerve.

* `ComparisonTheorems.TCPresentation.IsReadAs c F`: the cocone `c` in the Duskin nerve is the cocone `F`
  in the bicategory.
* `ComparisonTheorems.TCPresentation.Diagrams.IsUniversal.isColimitCocone`: universal cocones are colimit
  cocones.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve
open CartesianMonoidalCategory InfinityCat
open MonoidalCategoryStruct (tensorObj)

namespace ComparisonTheorems.TCPresentation

open Diagrams

variable {K : SSet.{max v w w'}} {B : Type v} [Bicategory.{w, w'} B] {X : Diagrams K B} {Z : B}

/-- The map that reads constant maps acts on cells as the constant diagrams do. -/
theorem isOnCells_constRead (K : SSet.{max v w w'}) (B : Type v) [Bicategory.{w, w'} B] :
    IsOnCells (constPseudofunctor K B) fun _ => (constRead K B).app _ where
  vertex := constRead_cellVertex K
  edge := constRead_cellEdge K
  triangle θ := (constRead_cellTriangle K θ).trans (congrArg cellTriangle
    (Iso.ext (modification_ext fun _ => (Category.id_comp θ.hom).symm)))

/-- A universal cocone is a universal arrow to the map that reads constant maps. -/
theorem Diagrams.IsUniversal.isUniversalArrow {F : X ⟶ const K Z} (hF : IsUniversal F)
    {x : (duskinNerve (Diagrams K B)) _⦋0⦌} {e : Edge x ((constRead K B).app _ (cellVertex Z))}
    (he : e.edge = cellEdge F) : IsUniversalArrow (constRead K B) e :=
  (he ▸ hF.isUniversalOnSimplices (isOnCells_constRead K B)).isUniversalArrow
    (fillsBoundaries_duskinNerve B) (fillsBoundaries_duskinNerve (Diagrams K B))

/-- The map `c` from a cylinder to the Duskin nerve is the transformation `F` of diagrams, up to the
choice of the 1-cells on the diagonals of the squares. -/
def IsReadAs (c : tensorObj K Δ[1] ⟶ duskinNerve B) {Y : Diagrams K B} (F : X ⟶ Y) : Prop :=
  curry (Diagram.homEquiv.symm c) = cellEdge F

/-- **Universal cocones are colimit cocones.** -/
theorem Diagrams.IsUniversal.isColimitCocone {F : X ⟶ const K Z} (hF : IsUniversal F)
    {c : tensorObj K Δ[1] ⟶ duskinNerve B} (hc : IsReadAs c F)
    (h₁ : ι₁ ≫ c = SSet.const (cellVertex Z)) : IsColimitCocone c (cellVertex Z) := by
  have : Quasicategory (duskinNerve B) := quasicategory_duskinNerve
  have : Quasicategory (duskinNerve (Diagrams K B)) := quasicategory_duskinNerve
  obtain ⟨e, he⟩ : ∃ e : Edge (MapEdge.mapVertex (ι₀ ≫ c))
      ((constFunctor K (duskinNerve B)).app _ (cellVertex Z)), e.edge = TwoCells.funSimplex c :=
    ⟨.mk _ (MapEdge.mapEdge c rfl h₁).src_eq
      ((MapEdge.mapEdge c rfl h₁).tgt_eq.trans (constFunctor_app _).symm), rfl⟩
  have he' : (e.map (read K B)).edge = cellEdge F :=
    (Edge.map_edge e _).trans ((congrArg _ he).trans ((read_app_funSimplex c).trans hc))
  exact isColimitCocone_of_isUniversalArrow_constFunctor h₁
    ((congrArg _ he).trans (yonedaEquiv_symm_funSimplex c))
    (.of_map_fullyFaithful (isFullyFaithful_read K B) (hF.isUniversalArrow he'))

/-- A universal cocone under a map to the Duskin nerve gives a colimit cocone. -/
theorem Diagrams.IsUniversal.exists_isColimitCocone {F : X ⟶ const K Z} (hF : IsUniversal F) :
    ∃ c : tensorObj K Δ[1] ⟶ duskinNerve B, ι₀ ≫ c = Diagram.homEquiv X.as ∧ IsReadAs c F ∧
      IsColimitCocone c (cellVertex Z) := by
  have hX : (read K B).app _ (MapEdge.mapVertex (Diagram.homEquiv X.as)) = cellVertex X :=
    (read_app_mapVertex _).trans (congrArg (fun S => cellVertex (Diagrams.mk S))
      (Diagram.homEquiv.symm_apply_apply X.as))
  obtain ⟨e, he⟩ := exists_edge_app_eq (rlp_read K B)
    (x := MapEdge.mapVertex (Diagram.homEquiv X.as))
    (y := (constFunctor K (duskinNerve B)).app _ (cellVertex Z))
    (.mk (cellEdge F) ((δ_one_cellEdge F).trans hX.symm)
      ((δ_zero_cellEdge F).trans (constRead_cellVertex K Z).symm))
  obtain ⟨c, hc⟩ := TwoCells.exists_funSimplex_eq e.edge
  have h : IsReadAs c F :=
    (read_app_funSimplex c).symm.trans ((congrArg ((read K B).app _) hc).trans he)
  have h₀ : ι₀ ≫ c = Diagram.homEquiv X.as := MapEdge.mapVertex_injective <|
    (MapEdge.mapEdge c rfl rfl).src_eq.symm.trans ((congrArg _ hc).trans e.src_eq)
  have h₁ : ι₁ ≫ c = SSet.const (cellVertex Z) := MapEdge.mapVertex_injective <|
    (MapEdge.mapEdge c rfl rfl).tgt_eq.symm.trans ((congrArg _ hc).trans
      (e.tgt_eq.trans (constFunctor_app _)))
  exact ⟨c, h₀, h, hF.isColimitCocone h h₁⟩

end ComparisonTheorems.TCPresentation

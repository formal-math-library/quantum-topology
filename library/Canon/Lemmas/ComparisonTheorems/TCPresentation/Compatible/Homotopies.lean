/-
Transformations of diagrams in a bicategory as homotopies.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Colimits.Criterion
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.NormalFunctor
import Canon.Lemmas.InfinityCat.CylinderNerve
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Transformations of diagrams as homotopies

A transformation between diagrams in a bicategory is a homotopy between the maps to its Duskin
nerve, with the 1-cells of the transformation as edges.  So a transformation between normal
pseudofunctors is a homotopy between the maps of Duskin nerves.

* `ComparisonTheorems.TCPresentation.exists_isReadAs`: transformations of diagrams are homotopies.
* `ComparisonTheorems.TCPresentation.IsReadAs.component`: the edges of this homotopy.
* `ComparisonTheorems.TCPresentation.exists_homotopy`: transformations of normal pseudofunctors are
  homotopies.
-/

universe u v w w' v₂ w₂ w₂'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve
open CartesianMonoidalCategory InfinityCat stdSimplex

namespace ComparisonTheorems.TCPresentation

section

variable {K : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B] {C : Type v₂} [Bicategory.{w₂, w₂'} C]
  {F G : StrictlyUnitaryPseudofunctor B C}

/-- The transformation between the images of a diagram that a transformation of normal
pseudofunctors gives. -/
def mapTrans (τ : F.toPseudofunctor.StrongTrans G.toPseudofunctor) (X : Diagram K B) :
    (⟨mapDiagram F X⟩ : Diagrams K C) ⟶ ⟨mapDiagram G X⟩ where
  app x := τ.app (X.obj x)
  naturality e := τ.naturality (X.map e)
  naturality_comp {x y z e f g} t := by
    have h := (Iso.eq_comp_inv (whiskerLeftIso (τ.app (X.obj x)) (G.mapComp _ _))).2
      (τ.naturality_comp (X.map e) (X.map f))
    change ((F.mapComp _ _).inv ≫ F.map₂ (X.comp t).hom) ▷ τ.app (X.obj z) ≫ _ =
      (α_ (F.map (X.map e)) (F.map (X.map f)) (τ.app (X.obj z))).hom ≫ _ ≫ _ ≫ _ ≫ _ ≫
        τ.app (X.obj x) ◁ ((G.mapComp _ _).inv ≫ G.map₂ (X.comp t).hom)
    rw [comp_whiskerRight, Category.assoc, τ.naturality_naturality (X.comp t).hom,
      whiskerLeft_comp, h]
    simp only [Category.assoc, inv_hom_whiskerRight_assoc, whiskerLeftIso_inv]
    rfl

end

open MonoidalCategory

section

variable {K : SSet.{max v w w'}} {B : Type v} [Bicategory.{w, w'} B]

/-- A transformation of diagrams is a homotopy between the maps to the Duskin nerve. -/
theorem exists_isReadAs {X Y : Diagrams K B} (F : X ⟶ Y) :
    ∃ c : K ⊗ Δ[1] ⟶ duskinNerve B,
      ι₀ ≫ c = Diagram.homEquiv X.as ∧ ι₁ ≫ c = Diagram.homEquiv Y.as ∧ IsReadAs c F := by
  have h (X : Diagrams K B) : (read K B).app _ (MapEdge.mapVertex (Diagram.homEquiv X.as)) =
      cellVertex X := (read_app_mapVertex _).trans (congrArg (fun S => cellVertex (Diagrams.mk S))
    (Diagram.homEquiv.symm_apply_apply X.as))
  obtain ⟨e, he⟩ := exists_edge_app_eq (rlp_read K B)
    (x := MapEdge.mapVertex (Diagram.homEquiv X.as))
    (y := MapEdge.mapVertex (Diagram.homEquiv Y.as)) (.mk (cellEdge F)
      ((δ_one_cellEdge F).trans (h X).symm) ((δ_zero_cellEdge F).trans (h Y).symm))
  obtain ⟨c, hc⟩ := TwoCells.exists_funSimplex_eq e.edge
  refine ⟨c, MapEdge.mapVertex_injective ?_, MapEdge.mapVertex_injective ?_,
    (read_app_funSimplex c).symm.trans ((congrArg ((read K B).app _) hc).trans he)⟩
  · exact (MapEdge.mapEdge c rfl rfl).src_eq.symm.trans ((congrArg _ hc).trans e.src_eq)
  · exact (MapEdge.mapEdge c rfl rfl).tgt_eq.symm.trans ((congrArg _ hc).trans e.tgt_eq)

/-- Equal 1-cells have the same edge. -/
theorem cellEdge_congr {x y x' y' : B} {f : x ⟶ y} {f' : x' ⟶ y'} (hx : x = x') (hy : y = y')
    (hf : f ≍ f') : cellEdge f = cellEdge f' := by
  subst hx hy hf
  rfl

/-- The edges of the homotopy of a transformation are its 1-cells. -/
theorem IsReadAs.component {X Y : Diagrams K B} {F : X ⟶ Y}
    {c : MonoidalCategoryStruct.tensorObj K Δ[1] ⟶ duskinNerve B} (h : IsReadAs c F)
    (x : K _⦋0⦌) : SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ c) = cellEdge (F.app x) := by
  have h₁ := toHom_app_edge (Diagram.homEquiv.symm c) (prodEdge (.id x) edge₁)
  have h₂ : (Diagram.homEquiv.symm c).map (prodEdge (.id x) edge₁) ≍ F.app x :=
    congr_arg_heq (fun W : Diagram Δ[1] (Diagrams K B) => (W.map edge₁).app x) h
  have hX : (Diagram.homEquiv.symm c).obj ⟨x, obj₀Equiv.symm 0⟩ = X.as.obj x :=
    congrArg (fun W : Diagram Δ[1] (Diagrams K B) => (W.obj (obj₀Equiv.symm 0)).as.obj x) h
  have hY : (Diagram.homEquiv.symm c).obj ⟨x, obj₀Equiv.symm 1⟩ = Y.as.obj x :=
    congrArg (fun W : Diagram Δ[1] (Diagrams K B) => (W.obj (obj₀Equiv.symm 1)).as.obj x) h
  rw [show (Diagram.homEquiv.symm c).toHom = c from Diagram.homEquiv.apply_symm_apply c] at h₁
  have h₃ : ((K.σ 0 x, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{max v w w'}))) : (K ⊗ Δ[1]) _⦋1⦌) =
      (prodEdge (.id x) edge₁).edge := Prod.ext rfl (by
    ext i
    fin_cases i <;> rfl)
  exact (component_eq_app_σ c x).trans
    ((congrArg (c.app _) h₃).trans (h₁.trans (cellEdge_congr hX hY h₂)))

/-- The map of a constant diagram is constant. -/
theorem homEquiv_const (Z : B) :
    Diagram.homEquiv (Diagrams.const K Z).as = SSet.const (cellVertex Z) := by
  have h := cellVertex_injective ((read_app_mapVertex (SSet.const (cellVertex Z))).symm.trans
    ((congrArg ((read K B).app _) (constFunctor_app _).symm).trans (constRead_cellVertex K Z)))
  exact (Equiv.eq_symm_apply _).1 (congrArg Diagrams.as h).symm

end

section

variable {B C : Type v} [Bicategory.{w, w'} B] [Bicategory.{w, w'} C]

/-- The map of a composite of normal pseudofunctors. -/
theorem duskinMap_comp {D : Type v} [Bicategory.{w, w'} D] (F : StrictlyUnitaryPseudofunctor B C)
    (G : StrictlyUnitaryPseudofunctor C D) : duskinMap (F.comp G) = duskinMap F ≫ duskinMap G := by
  ext n X
  refine Diagram.ext_heq (fun _ => rfl) (fun _ => HEq.rfl) fun {x y z e f g} t =>
    heq_of_eq (Iso.ext ?_)
  change ((G.mapComp _ _).inv ≫ G.map₂ (F.mapComp _ _).inv) ≫ G.map₂ (F.map₂ _) =
    (G.mapComp _ _).inv ≫ G.map₂ ((F.mapComp _ _).inv ≫ F.map₂ _)
  rw [Category.assoc, G.map₂_comp]

variable (B) in
/-- The universal diagram in a bicategory, of the shape of its Duskin nerve. -/
def universalDiagram : Diagram (duskinNerve B) B :=
  Diagram.homEquiv.symm (𝟙 (duskinNerve B))

/-- The image of the universal diagram under a normal pseudofunctor is its map of Duskin nerves. -/
theorem homEquiv_mapDiagram_universalDiagram (F : StrictlyUnitaryPseudofunctor B C) :
    Diagram.homEquiv (mapDiagram F (universalDiagram B)) = duskinMap F :=
  (congrArg (· ≫ duskinMap F) (Diagram.homEquiv.apply_symm_apply (𝟙 (duskinNerve B)))).trans
    (Category.id_comp _)

/-- A transformation of normal pseudofunctors is a homotopy between the maps of Duskin nerves. -/
theorem exists_homotopy {F G : StrictlyUnitaryPseudofunctor B C}
    (τ : F.toPseudofunctor.StrongTrans G.toPseudofunctor) :
    ∃ c : duskinNerve B ⊗ Δ[1] ⟶ duskinNerve C, ι₀ ≫ c = duskinMap F ∧ ι₁ ≫ c = duskinMap G ∧
      IsReadAs c (mapTrans τ (universalDiagram B)) := by
  obtain ⟨c, h₀, h₁, h⟩ := exists_isReadAs (mapTrans τ (universalDiagram B))
  exact ⟨c, h₀.trans (homEquiv_mapDiagram_universalDiagram F),
    h₁.trans (homEquiv_mapDiagram_universalDiagram G), h⟩

end

end ComparisonTheorems.TCPresentation

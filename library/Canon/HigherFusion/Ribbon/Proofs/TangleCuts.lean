import Canon.HigherFusion.Ribbon.Proofs.TangleComparison
import Canon.Lemmas.HigherFusion.Ribbon.CutTangles
import Canon.Lemmas.HigherFusion.Ribbon.ParameterMaps

/-!
# The ribbon category of tangles agrees on tangles and their cuts

A tangle with its cuts is a family over the cone on the parameters of a cell.  At the apex it is
the tangle, and over the base it lies around the cell and is cut down to the cuts.  The apex and the
base are two natural maps to the cone, which read coherent transformations in the same way, so the
comparison of the ribbon category presented by tangles agrees on tangles and their cuts with the map
from the space of tangles.

## Main results

* `AdditionalLemmas.mk_precomp_cutTangles`
-/

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory HigherBord HigherCat HigherFusion
open TangleGeneral.Labels Supplements

noncomputable section

namespace AdditionalLemmas

/-- The bases of the cones on the parameters of cells. -/
def paramBase : boxParam ⟶ coneParam where
  app _ := SimplexCategory.mkHom (coneBase _)
  naturality _ _ _ := by
    ext i
    rfl

/-- The apexes of the cones on the parameters of cells. -/
def paramApex : boxParam ⟶ coneParam where
  app _ := SimplexCategory.mkHom (OrderHom.const _ 0)
  naturality _ _ _ := by
    ext i
    rfl

/-- The families of tangles with their cuts over the cones. -/
def tangleCones :
    cutTangles ⟶ parameterDiagram coneParam (BoxCell.toIndex.op ⋙ OrientedTang) where
  app _ := SSet.Subcomplex.ι _ ≫ fst _ _

/-- The labels of oriented framed tangles. -/
abbrev tangleLabels : BoxCell.toIndex.op ⋙ OrientedTang ⟶ labelledValues :=
  Functor.whiskerLeft BoxCell.toIndex.op orientedTangIso.hom

/-- Over the base of the cone the tangles lie around the cell. -/
def readBase : cutTangles ⟶ aroundDiagram where
  app J := SSet.Subcomplex.lift ((tangleCones ≫ readAlong paramBase tangleLabels).app J) (by
    rintro L _ ⟨x, rfl⟩ p θ η i
    have h := (x.2 p θ η).1 i
    rw [x.1.2.2.1 p θ η] at h
    exact h)
  naturality J K e := (cancel_mono (aroundCell K.unop).ι).1
    ((tangleCones ≫ readAlong paramBase tangleLabels).naturality e)

/-- A part of a tangle with frames as labels is a cut of the tangle. -/
theorem isCut_ofLabelled {k : Fin 3 → ℕ} {l : ℕ} (σ : OrientedTangSimplex k l)
    (S : ∀ i, IntSimplex (k i) l) (hS : ∀ i, IntervalsWithin (σ.toLabelled.I i) (S i)) :
    IsCut σ (OrientedTangSimplex.ofLabelled (labelledWithin σ.toLabelled S hS)) :=
  ⟨hS, rfl, fun _ hx => (dif_pos hx).trans (normalOfFrame_frameOfNormal _)⟩

/-- The tangles over the base are cut down to the cuts. -/
theorem readBase_cutDiagram : readBase ≫ cutDiagram = cutTangles.toCells :=
  NatTrans.ext (funext fun _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
    TangleFamily.ext' fun p θ η => (isCut_ofLabelled _ _ _).eq (x.2 p θ η) (x.1.2.2.1 p θ η).symm)

/-- The value at the apex is the tangle. -/
theorem tangleCones_readAlong_paramApex :
    tangleCones ≫ readAlong paramApex tangleLabels = cutTangles.toLevels ≫ tangleValues :=
  NatTrans.ext (funext fun J => SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun x =>
    ParameterFamily.ext' fun p θ η => by
      have h := x.1.1.2 L.unop.len p η (OrderHom.const _ 0) OrderHom.id
      exact (congrArg ((tangleLabels.app J).app (op ⦋p⦌)) h.symm).trans
        (NatTrans.naturality_apply _ _ _))

/-- **Tangles agree with their cuts in the ribbon category that they present.** -/
theorem mk_precomp_cutTangles {C : RotatedPictureExtension}
    {j : Picture.forget.op ⋙ OrientedTang.onCells ⟶ C.G} {i : OrientedTang ⟶ C.Y}
    {w : coherentNat (parameterDiagram boxParam labelledValues)
      (BoxCell.toIndex.op ⋙ C.Y) _⦋0⦌}
    (hw : SSet.π₀.mk
        ((coherentNat.precomp tangleValues (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) w) =
      SSet.π₀.mk (coherentNat.ofNatTrans (Functor.whiskerLeft BoxCell.toIndex.op i)))
    (hv : SSet.π₀.mk
        ((coherentNat.precomp (cutDiagram ≫ Functor.whiskerLeft BoxCell.toPicture.op j)
          (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) C.comparison) =
      SSet.π₀.mk ((coherentNat.precomp aroundInclusion
        (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) w)) :
    SSet.π₀.mk ((coherentNat.precomp
        (cutTangles.toCells ≫ Functor.whiskerLeft BoxCell.toPicture.op j)
        (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) C.comparison) =
      SSet.π₀.mk (coherentNat.ofNatTrans
        (cutTangles.toLevels ≫ Functor.whiskerLeft BoxCell.toIndex.op i)) := by
  have h₁ := congrArg (SSet.mapπ₀ (coherentNat.precomp readBase _)) hv
  have h₂ := congrArg (SSet.mapπ₀ (coherentNat.precomp tangleCones _))
    (mk_precomp_readAlong paramBase paramApex tangleLabels
      (fun J => C.isPresentation.1.1.kanComplex_obj 0 _) w)
  have h₃ := congrArg (SSet.mapπ₀ (coherentNat.precomp cutTangles.toLevels _)) hw
  have h₄ := congrArg (fun m => SSet.π₀.mk ((coherentNat.precomp m
    (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) w)) tangleCones_readAlong_paramApex
  rw [← readBase_cutDiagram]
  exact h₁.trans (h₂.trans (h₄.trans h₃))

end AdditionalLemmas

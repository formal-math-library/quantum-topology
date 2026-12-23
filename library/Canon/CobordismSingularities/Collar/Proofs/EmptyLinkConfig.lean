import Canon.CobordismSingularities.Collar.Proofs.EmptyLinkEncode
import Canon.CobordismSingularities.Collar.Proofs.Export
import Canon.CobordismSingularities.Proofs.Excision.EmptyLinkParts

/-!
# The model at an empty link

When the link at a label of the greatest codimension is empty, the collar parts at the label are
the configurations with this one label and those among them without top stratum have none.  So a
presentation of the bordisms of the datum by smooth configurations that keeps the labels of the
strata makes the encoded products at the label a model of this part.

## Main results

* `CobordismSingularities.Collar.isLabelModel_collarPartSub`: the model at an empty link.
-/

open CategoryTheory Simplicial Opposite HigherBord CobordismLow CobordismLow.Local Canon.Bordism
open HigherCat hiding toPoint
open CobordismLow.Opens (fieldBord)
open CobordismProgram.Retract (IsEquivFor)
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ} {X : SingularityDatum n (k + 1)} {x : X.Label (Fin.last (k + 1))}
  {f : Functor.uncurry.obj X.bord ⟶ fieldBord (configType X.toShape)}
  {H : SmoothPresentation (Set.univ : Set (Σ j, X.toShape.Label j)) f}

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
  {g : Functor.uncurry.obj X.below.bord ⟶ (lowerSub X.toShape).toDiagram}
  {W : Sub (fieldBord (configType X.toShape))} {hV : collarPartSub X.toShape x ≤ W}
  {f' : Functor.uncurry.obj X.bord ⟶ W.toDiagram}

/-- **The model at an empty link**: the collapsed square of the walls and a presentation make the
encoded products at the label a model of its collar part. -/
theorem isLabelModel_collarPartSub (hC : IsTarget C) (hH : KeepsLabels H)
    (hs : ∀ m K, HasConfigSmoothing X.toShape m K) (hE : IsEmptyLink X x)
    (h : IsProductLabel X x)
    (hsq : IsCocartesianFor C (toEmptyTuples (n - (k + 1)) n) (toSource (n - (k + 1)) n)
      (emptyTuples (n - (k + 1)) n).ι
      ((sourceSub (n - (k + 1)) n).ι ≫ wallMap (n - (k + 1)) n))
    (hf : f' ≫ W.ι = f)
    (hg : g ≫ (lowerSub X.toShape).ι = Functor.uncurry.map X.inclusion ≫ f) :
    IsLabelModel C g f' hV (phiBelow h) (sourcePhi h) (toSource (n - (k + 1)) n) := by
  have hVS : IsConfigPartOf _ (collarPartSub X.toShape x) :=
    isConfigPartOf_collarPartSub (X := X.toShape) (x := x) hE
  have hUS : IsConfigPartOf _ (Sub.inter (lowerSub X.toShape) (collarPartSub X.toShape x)) :=
    isConfigPartOf_inter_collarPartSub (X := X.toShape) (x := x) hE
  refine isLabelModel_of_isEmptyLink hE h hsq
    (isEquivFor_empty_encode hH hE hC hs hUS)
    (isEquivFor_stratum_encode hH hE hC hs hVS)
    ((cancel_mono (collarPartSub X.toShape x).ι).1 rfl)
    ((cancel_mono (lowerSub X.toShape).ι).1 ?_) ((cancel_mono W.ι).1 ?_)
  · rw [Category.assoc, hg, ← Category.assoc, phiBelow_comp_inclusion, Category.assoc]
    show _ = toEmptyTuples _ _ ≫ (emptyTuples _ _).ι ≫ stratumMap hE ≫ f
    rw [← Category.assoc (toEmptyTuples _ _), toEmptyTuples_ι, sourcePhi,
      phi_eq_wallMap_stratumMap hE h, ← toSource_ι]
    rfl
  · rw [Category.assoc, hf]
    rfl

end CobordismSingularities.Collar

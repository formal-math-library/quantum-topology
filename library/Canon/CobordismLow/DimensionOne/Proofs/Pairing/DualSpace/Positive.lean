import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Evaluation
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PairingSquare
import Canon.CobordismLow.DimensionOne.Proofs.Local.Corepresentable
import Mathlib.CategoryTheory.Adhesive.Basic

/-!
# The positive point of a pairing

The positive point is a monomorphism of the corepresentable diagram into the diagram of a pairing,
so taking the positive object of strict pairings is a fibration, and it models evaluation of
coherent pairings at the positive point.

## Main definitions and results

* `CobordismLow.DimensionOne.positivePoint`: the inclusion of the positive point.
* `CobordismLow.DimensionOne.evalAt_positive`: evaluation at the positive point through it.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat
open Canon (mapSpace)

namespace CobordismLow.DimensionOne

open Local

/-- The inclusion of the positive point in the diagram of a pairing. -/
noncomputable def positivePoint : corep (Index.mk 1 0) ⟶ dualBase :=
  corepMap (pointArrow 0) ≫ dualBase.points

/-- The inclusion of the positive point is a monomorphism. -/
instance : Mono positivePoint := by
  have hid : ((SegalGamma.ofFun ![1], 𝟙 _) : Index.mk 1 0 ⟶ Index.mk 2 0) ≫ pointArrow 0 = 𝟙 _ :=
    Prod.ext (SegalGamma.hom_ext (by decide)) (Category.comp_id _)
  have : IsSplitMono (corepMap (pointArrow 0)) := ⟨⟨⟨corepMap (SegalGamma.ofFun ![1], 𝟙 _), by
    rw [corepMap_comp, hid]
    ext d l u
    exact Category.id_comp u⟩⟩⟩
  have : Mono dualBase.points := by
    have h : Mono (pushout.inr pairingEnds pairingAttach) :=
      Adhesive.mono_of_isPushout_of_mono_left (IsPushout.of_hasPushout _ _)
    exact ⟨fun a b e => (cancel_mono (coprod.inl : corep (Index.mk 2 0) ⟶ _ ⨿ _)).1
      (h.right_cancellation _ _ ((Category.assoc _ _ _).trans
          (e.trans (Category.assoc _ _ _).symm)))⟩
  unfold positivePoint
  infer_instance

/-- The positive object of strict pairings is the first of their two points. -/
theorem precomp_positivePoint_evalCorep (G : Diagram) :
    Canon.mapSpace.precomp positivePoint G ≫ (Canon.mapSpace.evalCorep (Index.mk 1 0) G).hom =
      (Canon.mapSpace.precomp dualBase.points G ≫ (Canon.mapSpace.evalCorep _ G).hom) ≫
        G.map (pointArrow 0) := by
  refine ((congrArg (· ≫ _) (Canon.mapSpace.precomp_comp _ _ G)).trans
    (Category.assoc _ _ _)).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (Canon.mapSpace.precomp_corepMap (pointArrow 0) G)

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)

/-- Evaluation of coherent pairings at the positive point is the positive object of strict
pairings, followed by the value at the index. -/
theorem evalAt_positive :
    coherentNat.evalAt (G := Functor.uncurry.obj C) (Index.mk 1 0) dualBase.positive =
      (Bridge.coherentNatIso dualBase (Functor.uncurry.obj C)).hom ≫
        Canon.mapSpace.precomp positivePoint (model C) ≫
          (Canon.mapSpace.evalCorep (Index.mk 1 0) (model C)).hom ≫
            Canon.InjectiveReplacement.counit (Functor.uncurry.obj C) (Index.mk 1 0) := by
  rw [← Category.assoc, ← Bridge.precomp_coherentNatIso, Category.assoc]
  refine Eq.trans ?_ (congrArg (_ ≫ ·)
    (coherentNatIso_evalCorep_counit (Functor.uncurry.obj C) (Index.mk 1 0))).symm
  refine Eq.trans ?_ (coherentNat.precomp_evalAt positivePoint _ _).symm
  exact congrArg (fun t => coherentNat.evalAt (G := Functor.uncurry.obj C) (Index.mk 1 0)
    ((dualBase.points.app (Index.mk 1 0)).app (op ⦋0⦌) t)) (Category.comp_id _).symm

end CobordismLow.DimensionOne

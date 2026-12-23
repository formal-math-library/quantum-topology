import Canon.CobordismLow.DimensionOne.Proofs.Setting
import Canon.HigherCat.HoMonoidal
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# The diagram of a pairing

A coherent transformation out of the diagram of a pairing consists of two objects, given by a
point over `⟨2⟩`, and an arrow over `⟨1⟩` whose source is their fold and whose target is the unit,
the image of the point over `⟨0⟩`.  It is the free diagram on two points `pt+`, `pt-` and a cap.

## Main definitions

* `CobordismLow.DimensionOne.dualBase`: the diagram of a pairing.
* `CobordismLow.DimensionOne.dualBase.positive`: the positive point over `⟨1⟩`.
-/

open CategoryTheory Limits Simplicial Opposite HigherCat

namespace CobordismLow.DimensionOne

open Local

/-- The arrow of indices taking the source (`i = 1`) or the target (`i = 0`) of an arrow at the
label `1`. -/
def endArrow (i : Fin 2) : Index.mk 1 1 ⟶ Index.mk 1 0 :=
  (𝟙 _, Quiver.Hom.op fun _ => SimplexCategory.δ i)

/-- The arrow of indices folding two labels, on objects. -/
def foldTwo : Index.mk 2 0 ⟶ Index.mk 1 0 :=
  (SegalGamma.ofFun ![1, 1], 𝟙 _)

/-- The arrow of indices selecting one of two labels, on objects. -/
def pointArrow (β : Fin 2) : Index.mk 2 0 ⟶ Index.mk 1 0 :=
  (SegalGamma.segalMorphism 2 β, 𝟙 _)

/-- The arrow of indices of the unit, on objects. -/
def unitArrow : Index.mk 0 0 ⟶ Index.mk 1 0 :=
  (SegalGamma.ofFun ![], 𝟙 _)

/-- The two ends of the arrow of a pairing, in its corepresentable diagram. -/
noncomputable def pairingEnds :
    corep (Index.mk 1 0) ⨿ corep (Index.mk 1 0) ⟶ corep (Index.mk 1 1) :=
  coprod.desc (corepMap (endArrow 1)) (corepMap (endArrow 0))

/-- The fold of two points and the unit, where the ends of a pairing are attached. -/
noncomputable def pairingAttach :
    corep (Index.mk 1 0) ⨿ corep (Index.mk 1 0) ⟶
      corep (Index.mk 2 0) ⨿ corep (Index.mk 0 0) :=
  coprod.map (corepMap foldTwo) (corepMap unitArrow)

/-- The diagram of a pairing: an arrow from the fold of two points to the unit. -/
noncomputable def dualBase : Diagram :=
  pushout pairingEnds pairingAttach

namespace dualBase

/-- The arrow of a pairing. -/
noncomputable def arrow : corep (Index.mk 1 1) ⟶ dualBase :=
  pushout.inl _ _

/-- The two points of a pairing. -/
noncomputable def points : corep (Index.mk 2 0) ⟶ dualBase :=
  coprod.inl ≫ pushout.inr _ _

/-- The unit of a pairing. -/
noncomputable def unit : corep (Index.mk 0 0) ⟶ dualBase :=
  coprod.inr ≫ pushout.inr _ _

/-- The positive point. -/
noncomputable def positive : (dualBase.obj (Index.mk 1 0)) _⦋0⦌ :=
  (points.app _).app _ (pointArrow 0)

/-- The source of the arrow is the fold of the two points. -/
theorem source_arrow : corepMap (endArrow 1) ≫ arrow = corepMap foldTwo ≫ points := by
  have h := (coprod.inl : corep (Index.mk 1 0) ⟶ _) ≫= pushout.condition (f := pairingEnds)
    (g := pairingAttach)
  simp only [pairingEnds, pairingAttach, coprod.inl_desc_assoc, coprod.inl_map_assoc] at h
  exact h

/-- The target of the arrow is the unit. -/
theorem target_arrow : corepMap (endArrow 0) ≫ arrow = corepMap unitArrow ≫ unit := by
  have h := (coprod.inr : corep (Index.mk 1 0) ⟶ _) ≫= pushout.condition (f := pairingEnds)
    (g := pairingAttach)
  simp only [pairingEnds, pairingAttach, coprod.inr_desc_assoc, coprod.inr_map_assoc] at h
  exact h

end dualBase

end CobordismLow.DimensionOne

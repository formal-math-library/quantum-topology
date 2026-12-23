import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Colours
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Cover
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Elbow

/-!
# Coloured points of either sign

Theories of coloured curves may be read on the bordisms with coloured framings, where elbows live.
There the negative point is the positive one with its framing reversed, so over contractible
colours evaluation at either is a weak equivalence; over no colours there is one theory.

## Main definitions

* `CobordismLow.Slices.colouredFields X`: bordisms with coloured framings, in two directions.
* `CobordismLow.Slices.toFields X`: the comparison with coloured curves.
* `CobordismLow.Slices.reverseFrames X`: reversal of the framings.
* `CobordismLow.Slices.fieldPointAt x`, `negPointAt x`: the coloured points of both signs.

## Main results

* `CobordismLow.Slices.isWeakEquivalence_precomp_toFields`, `toFields_natural`
* `CobordismLow.Slices.isWeakEquivalence_precomp_fieldPointAt`,
  `isWeakEquivalence_precomp_negPointAt`
* `CobordismLow.Slices.subsingleton_hom_mapSpace_of_isEmpty`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat
  HigherBord Canon.Bordism Set
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismLow.Slices

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- Bordisms with coloured framings, read in two directions. -/
abbrev colouredFields (X : Type) [TopologicalSpace X] : Local.Diagram 2 :=
  forgetLast ⋙ Opens.fieldBord (colouredFrameType X)

/-- Coloured curves as bordisms with coloured framings. -/
abbrev toFields (X : Type) [TopologicalSpace X] : colouredCurves X ⟶ colouredFields X :=
  Functor.whiskerLeft forgetLast (colouredPairing X)

/-- The comparison commutes with recolouring. -/
theorem toFields_natural (c : C(X, Y)) :
    colourMap c ≫ toFields Y = toFields X ≫ Functor.whiskerLeft forgetLast (recolour c) := by
  ext d L z
  obtain ⟨x, u⟩ := z
  refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_
  exact (value_colouredPairing Y (forgetLast.obj d) L x ((extSing.map c).app L u) ⟨p, hp⟩).trans
    (congrArg (fun v : (colouredFrameType X).Value ↦ ((v.1, c v.2) : (colouredFrameType Y).Value))
      (value_colouredPairing X (forgetLast.obj d) L x u ⟨p, hp⟩)).symm

/-- For complete targets theories of coloured curves are theories of coloured framings. -/
theorem isWeakEquivalence_precomp_toFields [T1Space X] (hC : IsSymmetricMonoidalComplete C) :
    Canon.IsWeakEquivalence (Canon.mapSpace.precomp (toFields X) (Local.model C)) :=
  isWeakEquivalence_precomp_forgetLast (isLocal_colouredPairing X) hC

/-- The positive point of a colour, among coloured framings. -/
def fieldPointAt (x : X) : Local.corep (objectIndex 2) ⟶ colouredFields X :=
  pointAt x ≫ toFields X

/-- Reversal of framings, on their values. -/
def negateValue (X : Type) [TopologicalSpace X] :
    C((colouredFrameType X).Value, (colouredFrameType X).Value) :=
  ⟨fun v ↦ ((fun i ↦ -v.1 i), v.2),
    (continuous_pi fun i ↦ ((continuous_apply i).comp continuous_fst).neg).prodMk continuous_snd⟩

/-- Reversed framings are framings. -/
theorem isAdmissible_negateValue (W : Submodule ℝ (Ambient 1))
    (v : (colouredFrameType X).Value) (h : (colouredFrameType X).IsAdmissible W v) :
    (colouredFrameType X).IsAdmissible W (negateValue X v) := by
  have h1 : LinearIndependent ℝ v.1 := h.1.1
  have h2 : ∀ i, v.1 i ∈ W := h.1.2
  refine ⟨⟨?_, fun i ↦ W.neg_mem (h2 i)⟩, trivial⟩
  exact h1.map' (-LinearMap.id) (LinearMap.ker_eq_bot.2 neg_injective)

/-- Reversal of the framings of coloured bordisms. -/
def reverseFrames (X : Type) [TopologicalSpace X] :
    Opens.fieldBord (colouredFrameType X) ⟶ Opens.fieldBord (colouredFrameType X) :=
  Opens.fieldBordMap (negateValue X) isAdmissible_negateValue

/-- Reversing twice changes nothing. -/
theorem reverseFrames_reverseFrames : reverseFrames X ≫ reverseFrames X = 𝟙 _ := by
  ext d L σ
  exact StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦
    Prod.ext (funext fun i ↦ neg_neg _) rfl

/-- Reversal commutes with recolouring. -/
theorem reverseFrames_recolour (c : C(X, Y)) :
    reverseFrames X ≫ recolour c = recolour c ≫ reverseFrames Y := by
  ext d L σ
  exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

/-- The negative point of a colour. -/
def negPointAt (x : X) : Local.corep (objectIndex 2) ⟶ colouredFields X :=
  fieldPointAt x ≫ Functor.whiskerLeft forgetLast (reverseFrames X)

/-- Recolouring moves the positive points. -/
theorem fieldPointAt_recolour (c : C(X, Y)) (x : X) :
    fieldPointAt x ≫ Functor.whiskerLeft forgetLast (recolour c) = fieldPointAt (c x) := by
  rw [fieldPointAt, fieldPointAt, Category.assoc, ← toFields_natural, ← Category.assoc,
    pointAt_colourMap]

/-- Recolouring moves the negative points. -/
theorem negPointAt_recolour (c : C(X, Y)) (x : X) :
    negPointAt x ≫ Functor.whiskerLeft forgetLast (recolour c) = negPointAt (c x) := by
  rw [negPointAt, negPointAt, Category.assoc, ← Functor.whiskerLeft_comp, reverseFrames_recolour,
    Functor.whiskerLeft_comp, ← Category.assoc, fieldPointAt_recolour]

/-- **Evaluation at a positive point is a weak equivalence over contractible colours.** -/
theorem isWeakEquivalence_precomp_fieldPointAt [T1Space X] [ContractibleSpace X]
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) (x : X) :
    Canon.IsWeakEquivalence (Canon.mapSpace.precomp (fieldPointAt x) (Local.model C)) := by
  rw [fieldPointAt, Canon.mapSpace.precomp_comp]
  exact (isWeakEquivalence_precomp_toFields hC).comp (isWeakEquivalence_precomp_pointAt hC hD x)

/-- **Evaluation at a negative point is a weak equivalence over contractible colours.** -/
theorem isWeakEquivalence_precomp_negPointAt [T1Space X] [ContractibleSpace X]
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) (x : X) :
    Canon.IsWeakEquivalence (Canon.mapSpace.precomp (negPointAt x) (Local.model C)) := by
  have : IsIso (reverseFrames X) :=
    ⟨reverseFrames X, reverseFrames_reverseFrames, reverseFrames_reverseFrames⟩
  rw [negPointAt, Canon.mapSpace.precomp_comp]
  exact ((Local.isLocal_of_isIso
    (Functor.whiskerLeft forgetLast (reverseFrames X))).isWeakEquivalence
      (Local.isTarget_of_isSymmetricMonoidalComplete hC)).comp
    (isWeakEquivalence_precomp_fieldPointAt hC hD x)

/-- Curves coloured by the empty space have no simplices, so one theory. -/
theorem subsingleton_hom_mapSpace_of_isEmpty [IsEmpty X] {Z : Local.Diagram 2} {T : SSet.{0}}
    (f g : T ⟶ Canon.mapSpace (colouredCurves X) Z) : f = g := by
  refine Canon.mapSpace.homEquiv.injective ?_
  ext d L z
  let u : C(ExtSimplex L.unop.len, X) := z.1.2
  exact isEmptyElim
    (u (stdToExt (show Canon.TopologicalSimplex L.unop.len from stdSimplex.vertex 0)))

end CobordismLow.Slices

/-
Composites of evaluations in models of one presentation.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.RightUnit
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Whisker
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Restriction.EssentialSurjectivity
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationPostcomposition.Transformation

/-!
# Evaluations in models of one presentation

Let `G` be a homomorphism into the bicategory presented by `P`, and `Z` one whose restriction
along evaluation in a model `J₀` is equivalent to evaluation in a model `J`. Then evaluation of `G`
in `J₀` followed by `Z` is equivalent to evaluation of `G` in `J`. So if evaluation in the models
`I` and `J` of a presentation are biequivalences, the homomorphisms
`evaluate J (inverseHomomorphism hI)` and `evaluate I (inverseHomomorphism hJ)` compose to data
equivalent to the identity.

## Main definitions

* `Canon.SymmetricMonoidalHomomorphismData.IsEquivalentTo`: data joined by a transformation
  satisfying the four equations whose components are equivalences.

## Main results

* `Canon.SymmetricMonoidalPresentation.Free.exists_restrict_evaluate`: the inverse of an evaluation,
  evaluated in another model and restricted.
* `Canon.SymmetricMonoidalPresentation.Free.isEquivalentTo_evaluate`: the composite of an
  evaluation with `Z`.
* `Canon.SymmetricMonoidalPresentation.Free.isEquivalentTo_evaluate_comp`: the composite of the
  two evaluations is equivalent to the identity.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃ u

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

namespace SymmetricMonoidalHomomorphismData

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategoryData B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [SymmetricMonoidalBicategoryData C]

/-- Homomorphism data joined by transformation data that satisfy the four equations and have
equivalences as components. -/
def IsEquivalentTo (X Y : SymmetricMonoidalHomomorphismData B C) : Prop :=
  ∃ θ : SymmetricMonoidalTransformationData X Y, ((∀ a b c, θ.MBTA1 a b c) ∧ (∀ a, θ.MBTA2 a) ∧
    (∀ a, θ.MBTA3 a) ∧ ∀ a b, θ.BTA1 a b) ∧ ∀ a, ∃ e : X.obj a ≌ Y.obj a, e.hom = θ.app a

/-- Homomorphism data on one pseudofunctor with equal comparisons and cells are equal. -/
theorem eq_of_fields {X Y : SymmetricMonoidalHomomorphismData B C}
    (hF : X.toPseudofunctor = Y.toPseudofunctor)
    (ht : HEq X.tensorComparison Y.tensorComparison)
    (hn : HEq (@SymmetricMonoidalHomomorphismData.tensorComparisonNat _ _ _ _ _ _ X)
      (@SymmetricMonoidalHomomorphismData.tensorComparisonNat _ _ _ _ _ _ Y))
    (hu : HEq X.unitComparison Y.unitComparison)
    (ha : HEq X.associativityCell Y.associativityCell)
    (hl : HEq X.leftUnitCell Y.leftUnitCell) (hr : HEq X.rightUnitCell Y.rightUnitCell)
    (hb : HEq X.braidingCell Y.braidingCell) : X = Y := by
  obtain ⟨F, t, n, u, a, l, r, b⟩ := X
  obtain ⟨F', t', n', u', a', l', r', b'⟩ := Y
  cases hF; cases ht; cases hn; cases hu; cases ha; cases hl; cases hr; cases hb
  rfl

end SymmetricMonoidalHomomorphismData

section

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategory B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [SymmetricMonoidalBicategory C]

/-- Homomorphisms with equal data are equal. -/
theorem SymmetricMonoidalHomomorphism.eq_of_data {H K : SymmetricMonoidalHomomorphism B C}
    (h : H.toSymmetricMonoidalHomomorphismData = K.toSymmetricMonoidalHomomorphismData) :
    H = K := by
  cases H
  cases K
  cases h
  rfl

/-- Equivalent data are composable. -/
theorem SymmetricMonoidalHomomorphismData.IsEquivalentTo.trans
    {X Y Z : SymmetricMonoidalHomomorphismData B C} (h : X.IsEquivalentTo Y)
    (h' : Y.IsEquivalentTo Z) : X.IsEquivalentTo Z := by
  obtain ⟨θ, ⟨h₁, h₂, h₃, h₄⟩, he⟩ := h
  obtain ⟨θ', ⟨h₁', h₂', h₃', h₄'⟩, he'⟩ := h'
  refine ⟨θ.comp θ', ⟨fun a b c => SymmetricMonoidalTransformationData.comp_mbta1
      SymmetricMonoidalBicategory.isTransformation (h₁ a b c) (h₁' a b c),
    fun a => SymmetricMonoidalTransformationData.comp_mbta2
      SymmetricMonoidalBicategory.isTransformation (h₂ a) (h₂' a),
    fun a => SymmetricMonoidalTransformationData.comp_mbta3
      SymmetricMonoidalBicategory.isTransformation (h₃ a) (h₃' a),
    fun a b => SymmetricMonoidalTransformationData.comp_bta1
      SymmetricMonoidalBicategory.isTransformation (h₄ a b) (h₄' a b)⟩, fun a => ?_⟩
  obtain ⟨e, he⟩ := he a
  obtain ⟨e', he'⟩ := he' a
  refine ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    ((WeakInverse.ofEquivalence e).comp (WeakInverse.ofEquivalence e')).unit
    ((WeakInverse.ofEquivalence e).comp (WeakInverse.ofEquivalence e')).counit, ?_⟩
  change e.hom ≫ e'.hom = θ.app a ≫ θ'.app a
  rw [he, he']

namespace SymmetricMonoidalTransformation

/-- A transformation with equivalences as components joins the data. -/
theorem isEquivalentTo {H K : SymmetricMonoidalHomomorphism B C}
    (θ : SymmetricMonoidalTransformation H K)
    (hθ : ∀ a, ∃ e : H.obj a ≌ K.obj a, e.hom = θ.app a) :
    H.toSymmetricMonoidalHomomorphismData.IsEquivalentTo K.toSymmetricMonoidalHomomorphismData :=
  ⟨θ.toSymmetricMonoidalTransformationData, ⟨θ.mbta1, θ.mbta2, θ.mbta3, θ.bta1⟩, hθ⟩

/-- A transformation out of homomorphism data gives one out of the composite with the identity. -/
theorem isEquivalentTo_compId {H K : SymmetricMonoidalHomomorphism B C}
    (θ : SymmetricMonoidalTransformation H K)
    (hθ : ∀ a, ∃ e : H.obj a ≌ K.obj a, e.hom = θ.app a) :
    (compId H).IsEquivalentTo K.toSymmetricMonoidalHomomorphismData :=
  ⟨compIdData θ, compIdData_axioms θ, hθ⟩

/-- A whiskered transformation with equivalences as components gives equivalent composites. -/
theorem isEquivalentTo_preWhisker {A : Type u₃} [Bicategory.{w₃, v₃} A]
    [SymmetricMonoidalBicategoryData A] (G : SymmetricMonoidalHomomorphismData A B)
    {W W' : SymmetricMonoidalHomomorphism B C} (θ : SymmetricMonoidalTransformation W W')
    (hθ : ∀ a, ∃ e : W.obj (G.obj a) ≌ W'.obj (G.obj a), e.hom = θ.app (G.obj a)) :
    (G.comp W.toSymmetricMonoidalHomomorphismData).IsEquivalentTo
      (G.comp W'.toSymmetricMonoidalHomomorphismData) :=
  ⟨preWhisker G θ, preWhisker_axioms G θ, hθ⟩

end SymmetricMonoidalTransformation

end

end Canon

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
  SymmetricMonoidalHomomorphismData SymmetricMonoidalHomomorphism

variable {P : SymmetricMonoidalPresentation.{u}} {B : Type u₁} [Bicategory.{w₁, v₁} B]
  [SymmetricMonoidalBicategory B] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  [SymmetricMonoidalBicategory M] {C : Type u₃} [Bicategory.{w₃, v₃} C]
  [SymmetricMonoidalBicategory C]

/-- Evaluation of the data of the identity. -/
theorem evaluateData_idData (J : P.Model C) :
    evaluateData J (idData P.Free) = evalData J :=
  eq_of_fields rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

/-- Evaluation of data in one model commutes with restriction along another. -/
theorem restrictData_evaluateData (I : P.Model M) (J : P.Model C)
    (G : SymmetricMonoidalHomomorphismData M P.Free) :
    restrictData I (evaluateData J G) = evaluateData J (restrictData I G) :=
  eq_of_fields rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

/-- Restriction of the identity is evaluation. -/
theorem restrict_id (J : P.Model C) :
    restrict J (SymmetricMonoidalHomomorphism.id C) = evalHomomorphism J :=
  eq_of_data rfl

/-- Evaluation of the identity is evaluation. -/
theorem evaluate_id (J : P.Model C) :
    evaluate J (SymmetricMonoidalHomomorphism.id P.Free) = evalHomomorphism J :=
  eq_of_data (evaluateData_idData J)

/-- Evaluation in one model commutes with restriction along another. -/
theorem restrict_evaluate (I : P.Model M) (J : P.Model C)
    (G : SymmetricMonoidalHomomorphism M P.Free) :
    restrict I (evaluate J G) = evaluate J (restrict I G) :=
  eq_of_data (restrictData_evaluateData I J G.toSymmetricMonoidalHomomorphismData)

set_option maxHeartbeats 4000000 in
-- The comparisons agree field by field, up to unfolding evaluation.
/-- Evaluation followed by a homomorphism restricts the latter. -/
theorem evaluate_comp (J₀ : P.Model M) (G : SymmetricMonoidalHomomorphism B P.Free)
    (Z : SymmetricMonoidalHomomorphism M C) :
    (evaluate J₀ G).toSymmetricMonoidalHomomorphismData.comp
        Z.toSymmetricMonoidalHomomorphismData =
      G.toSymmetricMonoidalHomomorphismData.comp
        (restrict J₀ Z).toSymmetricMonoidalHomomorphismData :=
  eq_of_fields rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

variable {I : P.Model M} {J₀ : P.Model M} {J : P.Model C}

/-- The inverse of evaluation in `I`, evaluated in `J` and restricted along `I`, is equivalent to
evaluation in `J`. -/
theorem exists_restrict_evaluate (hI : IsBiequivalence (evalPseudofunctor I)) (J : P.Model C) :
    ∃ θ : SymmetricMonoidalTransformation (restrict I (evaluate J (inverseHomomorphism hI)))
        (evalHomomorphism J),
      ∀ x, ∃ e : (restrict I (evaluate J (inverseHomomorphism hI))).obj x ≌
        (evalHomomorphism J).obj x, e.hom = θ.app x := by
  rw [restrict_evaluate, ← evaluate_id]
  exact ⟨evaluateTransformation J (restrictInverseTransformation hI),
    fun x => ⟨evalEquivalence J (wordEquivalence hI x), rfl⟩⟩

/-- If `Z` restricted along evaluation in `J₀` is equivalent to evaluation in `J`, evaluation of a
homomorphism in `J₀` followed by `Z` is equivalent to its evaluation in `J`. -/
theorem isEquivalentTo_evaluate (G : SymmetricMonoidalHomomorphism B P.Free)
    {Z : SymmetricMonoidalHomomorphism M C}
    (θ : SymmetricMonoidalTransformation (restrict J₀ Z) (evalHomomorphism J))
    (hθ : ∀ x, ∃ e : (restrict J₀ Z).obj x ≌ (evalHomomorphism J).obj x, e.hom = θ.app x) :
    ((evaluate J₀ G).toSymmetricMonoidalHomomorphismData.comp
        Z.toSymmetricMonoidalHomomorphismData).IsEquivalentTo
      (evaluate J G).toSymmetricMonoidalHomomorphismData := by
  have h := SymmetricMonoidalTransformation.isEquivalentTo_compId
    (SymmetricMonoidalTransformation.id (evaluate J G))
    fun _ => ⟨Bicategory.Equivalence.id _, rfl⟩
  rw [evaluate_comp]
  refine (SymmetricMonoidalTransformation.isEquivalentTo_preWhisker
    G.toSymmetricMonoidalHomomorphismData θ fun a => hθ (G.obj a)).trans ?_
  rw [← restrict_id, ← evaluate_comp]
  exact h

variable (hI : IsBiequivalence (evalPseudofunctor I)) (hJ : IsBiequivalence (evalPseudofunctor J))

/-- The evaluation in `J` of the inverse of evaluation in `I`, followed by the evaluation in `I`
of the inverse of evaluation in `J`, is equivalent to the identity. -/
theorem isEquivalentTo_evaluate_comp :
    ((evaluate J (inverseHomomorphism hI)).toSymmetricMonoidalHomomorphismData.comp
        (evaluate I (inverseHomomorphism hJ)).toSymmetricMonoidalHomomorphismData).IsEquivalentTo
      (SymmetricMonoidalHomomorphism.id M).toSymmetricMonoidalHomomorphismData := by
  obtain ⟨θ, hθ⟩ := exists_restrict_evaluate hJ I
  exact (isEquivalentTo_evaluate (inverseHomomorphism hI) θ hθ).trans
    ((evaluateInverseTransformation hI).isEquivalentTo fun x => ⟨liftEquivalence hI x, rfl⟩)

end Canon.SymmetricMonoidalPresentation.Free

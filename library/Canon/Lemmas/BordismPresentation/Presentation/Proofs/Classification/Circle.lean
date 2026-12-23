/-
Circle pseudomonoids and the inputs from which standard models are built.
-/
import Canon.Lemmas.BordismPresentation.Model.Proofs.StandardAssembly

/-!
# Circle pseudomonoids

* `Classification.circlePseudomonoid`: the balanced pseudomonoid of an input of the circle.
* `Classification.exists_isCirclePseudomonoid`: the circle is a balanced pseudomonoid.
* `Classification.exists_eq_circlePseudomonoid`: every circle pseudomonoid is that of an input,
  completed by folds and cofolds of its pair of pants and of its disc.
-/

open CategoryTheory Bicategory BordismB
open BordismB.TwoBordism Oriented
open scoped Manifold

noncomputable section

namespace BordismPresentation.Classification

open Model

/-- The balanced pseudomonoid of an input of the circle. -/
@[reducible]
def circlePseudomonoid {I : BuildInput} (hI : I.IsCircleInput) :
    BalancedPseudomonoid (BordismBicat 1) where
  carrier := circleObj
  mul := I.mul
  one := I.unit
  assoc := I.assoc
  leftUnit := I.leftUnit
  rightUnit := I.rightUnit
  pentagon := hI.pentagon
  triangle := hI.triangle
  braid := I.braid
  twist := I.twist
  hexagon := hI.hexagon
  hexagon' := hI.hexagon'
  balance := hI.balanceLaw
  twist_one := hI.twistUnit

/-- The pseudomonoid of an input is a circle pseudomonoid. -/
theorem isCirclePseudomonoid_circlePseudomonoid {I : BuildInput} (hI : I.IsCircleInput) :
    (BordismBicat.monoidalCells 1).IsCirclePseudomonoid (circlePseudomonoid hI) :=
  BordismBicat.isCirclePseudomonoid_iff_isCircleCells.2 ⟨rfl, hI.circleCells⟩

/-- The circle is a balanced pseudomonoid. -/
theorem exists_isCirclePseudomonoid :
    ∃ P : BalancedPseudomonoid (BordismBicat 1),
      (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P :=
  let ⟨_, hI⟩ := exists_isCircleInput
  ⟨_, isCirclePseudomonoid_circlePseudomonoid hI⟩

/-- Every circle pseudomonoid is the pseudomonoid of an input of the circle. -/
theorem exists_eq_circlePseudomonoid {P : BalancedPseudomonoid (BordismBicat 1)}
    (hP : (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P) :
    ∃ (I : BuildInput) (hI : I.IsCircleInput), P = circlePseudomonoid hI := by
  obtain ⟨⟨X, m, u, α, l, r, hp, ht⟩, β, θ, hh, hh', hb, htu⟩ := P
  obtain ⟨hX, hc⟩ := BordismBicat.isCirclePseudomonoid_iff_isCircleCells.1 hP
  change X = circleObj at hX
  subst hX
  have hcirc : Nonempty circle.carrier := ⟨(1 : Circle)⟩
  have hfold : ∀ {M N : ClosedOrientedManifold 1} (S : BordismB M N),
      Nonempty (M.carrier ⊕ N.carrier) → ∃ W q, Fold.IsFoldMap (BuildInput.reversePoint S) W q :=
    fun S h => haveI := h; Fold.exists_isFoldMap S
  obtain ⟨Wη, qη, hη⟩ := hfold m (hcirc.map Sum.inr)
  obtain ⟨Wε, qε, hε⟩ :=
    exists_isCofoldMap_of_reverse m (hfold (BordismB.reverse m) (hcirc.map Sum.inl))
  obtain ⟨Wν, qν, hν⟩ := hfold u (hcirc.map Sum.inr)
  obtain ⟨Wμ, qμ, hμ⟩ :=
    exists_isCofoldMap_of_reverse u (hfold (BordismB.reverse u) (hcirc.map Sum.inl))
  exact ⟨⟨m, u, α, l, r, β, θ, Class.mk Wη, Class.mk Wε, Class.mk Wν, Class.mk Wμ⟩,
    ⟨hc, ⟨Wη, qη, rfl, hη⟩, ⟨Wε, qε, rfl, hε⟩, ⟨Wν, qν, rfl, hν⟩, ⟨Wμ, qμ, rfl, hμ⟩⟩, rfl⟩

end BordismPresentation.Classification

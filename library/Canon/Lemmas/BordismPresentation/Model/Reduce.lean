/-
Reductions of the relations of the anomaly-free modular presentation by a reversal of 2-cells.
-/
import Canon.Lemmas.BordismPresentation.Model.Pivotality
import Canon.Lemmas.BordismPresentation.Model.ZigzagReversal
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# Relations that follow by reversing 2-cells

For data of a modular object whose daggers are the reversals of the generators
(`BordismPresentation.Model.CellReversal`) about half of the relations follow from the others:

* Rigidity says that the two Frobeniusators are inverted by the reversal;
* the zig-zags of the daggers are the reversals of those of `(η, ε)` and `(ν, μ)`
  (`BordismPresentation.Model.CellReversal.biadjointLaw`);
* each Pivotality relation says that the closing half of a bubble is inverted by the reversal
  (`BordismPresentation.Model.CellReversal.pivotalityLaw`);
* the rotated Modularity relation is the reversal of the Modularity relation.

## Main results

* `BordismPresentation.Model.CellReversal.isAnomalyFree`: the reduced list of relations implies
  `ModularObjectData.IsAnomalyFree`.
-/

universe w v u

open CategoryTheory Bicategory

namespace BordismPresentation.Model

variable {N : SymMonBicat.{w, v, u}} {D : ModularObjectData N}

/-- The reversal `R` exchanges each of `η`, `ε`, `ν`, `μ` with its dagger and inverts the
associator and the twist. -/
structure IsReversedData (R : CellReversal N) (D : ModularObjectData N) : Prop where
  rev_eta : R.rev D.eta = D.etaDagger
  rev_epsilon : R.rev D.epsilon = D.epsilonDagger
  rev_epsilonDagger : R.rev D.epsilonDagger = D.epsilon
  rev_nu : R.rev D.nu = D.nuDagger
  rev_mu : R.rev D.mu = D.muDagger
  rev_muDagger : R.rev D.muDagger = D.mu
  rev_assoc : R.rev D.assoc.hom = D.assoc.inv
  rev_twist : R.rev D.twist.hom = D.twist.inv

namespace CellReversal

variable (R : CellReversal N)

/-- If the reversal of an isomorphism is its inverse, then the reversal of the inverse is the
isomorphism. -/
theorem rev_inv {a b : N.carrier} {f g : a ⟶ b} {e : f ≅ g} (h : R.rev e.hom = e.inv) :
    R.rev e.inv = e.hom := by
  have h' : R.rev e.inv ≫ e.inv = 𝟙 f := by rw [← R.rev_id, ← e.hom_inv_id, R.rev_comp, h]
  rw [← cancel_mono e.inv, h', e.hom_inv_id]

variable (hD : IsReversedData R D)
include hD

/-- The reversal of a bubble is the bubble of the reversed cells. -/
theorem rev_bubble (x y : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    R.rev (D.bubble x y) = D.bubble (R.rev x) (R.rev y) := by
  simp only [ModularObjectData.bubble, bicategoricalComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, R.rev_comp, R.rev_id,
    R.rev_whiskerLeft, R.rev_whiskerRight, R.rev_leftUnitor,
    R.rev_inv (R.rev_leftUnitor _), R.rev_tensorIdIso,
    R.rev_inv (R.rev_tensorIdIso _ _), R.rev_tensorMap₂, hD.rev_epsilon, hD.rev_epsilonDagger]
  bicategory

/-- The rotated Modularity relation is the reversal of the Modularity relation. -/
theorem modularityLaw (h : D.bubble D.twist.hom D.twist.inv = D.muDagger ≫ D.mu) :
    D.ModularityLaw := by
  refine ⟨h, ?_⟩
  rw [← hD.rev_twist, ← hD.rev_muDagger, ← hD.rev_mu]
  have h' := congrArg R.rev h
  rw [R.rev_bubble hD, R.rev_inv hD.rev_twist, R.rev_comp] at h'
  rw [h', hD.rev_mu]

/-- **The reduced list of relations.**  With the daggers given by a reversal, anomaly-freeness of
the data needs one composite for each Frobeniusator, two pairs of zig-zags, two opened bubbles
and one Modularity relation, besides the Monoidal, Balanced, Ribbon and anomaly relations. -/
theorem isAnomalyFree
    (hpent : Pseudomonoid.PentagonLaw N.monoidal.pentagonator D.mul D.assoc)
    (htri : Pseudomonoid.TriangleLaw N.monoidal.twoUnitors D.mul D.unit D.assoc D.leftUnit
      D.rightUnit)
    (hhex : BalancedPseudomonoid.HexagonLaw N.symmetric.hexagonators D.mul D.assoc D.braid)
    (hhex' : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
    (hbal : BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist)
    (hunit : D.unit ◁ D.twist.hom = 𝟙 _)
    (hl : ∃ φ : _ ≅ _, φ.hom = D.frobeniusatorLeft ∧ φ.inv = R.rev D.frobeniusatorLeft)
    (hr : ∃ φ : _ ≅ _, φ.hom = D.frobeniusatorRight ∧ φ.inv = R.rev D.frobeniusatorRight)
    (hribbon : D.RibbonLaw)
    (hz₁ : leftZigzag D.eta D.epsilon = (λ_ _).hom ≫ (ρ_ _).inv)
    (hz₂ : rightZigzag D.eta D.epsilon = (ρ_ _).hom ≫ (λ_ _).inv)
    (hz₃ : leftZigzag D.nu D.mu = (λ_ _).hom ≫ (ρ_ _).inv)
    (hz₄ : rightZigzag D.nu D.mu = (ρ_ _).hom ≫ (λ_ _).inv)
    (hp₁ : ∃ φ : _ ≅ _, φ.hom = firstLegClose D ∧ φ.inv = R.rev (firstLegClose D))
    (hp₂ : ∃ φ : _ ≅ _, φ.hom = secondLegClose D ∧ φ.inv = R.rev (secondLegClose D))
    (hmod : D.bubble D.twist.hom D.twist.inv = D.muDagger ≫ D.mu)
    (hanom : D.anomaly = 𝟙 _) : D.IsAnomalyFree :=
  ⟨⟨isRibbon_of_laws hpent htri hhex hhex' hbal hunit
    (R.rigidityLaw D hD.rev_eta hD.rev_epsilon hD.rev_assoc (R.rev_inv hD.rev_assoc) hl hr)
    hribbon
    (R.biadjointLaw D hD.rev_eta hD.rev_epsilon hD.rev_nu hD.rev_mu ⟨hz₁, hz₂⟩ ⟨hz₃, hz₄⟩)
    (pivotalityLaw D R hD.rev_mu hD.rev_epsilon hp₁ hp₂),
    R.modularityLaw hD hmod⟩, hanom⟩

end CellReversal

end BordismPresentation.Model

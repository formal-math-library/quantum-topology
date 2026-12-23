/-
The reversal of zig-zags.
-/
import Canon.Lemmas.BordismPresentation.Model.RigidityReversal

/-!
# The reversal of zig-zags

A reversal of 2-cells sends the unit and the counit of an adjunction `f ⊣ g` to the counit and the
unit of an adjunction `g ⊣ f`.  So of the eight Biadjoint equations four follow from the other four
once the reversal exchanges each handle attachment with its dagger.

## Main results

* `BordismPresentation.Model.CellReversal.rev_leftZigzag`, `rev_rightZigzag`.
* `BordismPresentation.Model.CellReversal.biadjointLaw`: the reduction of the Biadjoint relations.
-/

universe w v u₁

open CategoryTheory Bicategory

namespace BordismPresentation.Model.CellReversal

variable {N : SymMonBicat.{w, v, u₁}} (R : CellReversal N) {a b : N.carrier} {f : a ⟶ b}
  {g : b ⟶ a}

/-- The reversal of a left zig-zag is the right zig-zag of the reversed cells. -/
theorem rev_leftZigzag (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    R.rev (leftZigzag η ε) = rightZigzag (R.rev ε) (R.rev η) := by
  simp only [leftZigzag, rightZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.refl_hom,
    Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, R.rev_comp, R.rev_id,
    R.rev_whiskerLeft, R.rev_whiskerRight, R.rev_associator]
  bicategory

/-- The reversal of a right zig-zag is the left zig-zag of the reversed cells. -/
theorem rev_rightZigzag (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    R.rev (rightZigzag η ε) = leftZigzag (R.rev ε) (R.rev η) := by
  simp only [leftZigzag, rightZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.refl_hom,
    Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, R.rev_comp, R.rev_id,
    R.rev_whiskerLeft, R.rev_whiskerRight, R.rev_associator_inv]
  bicategory

/-- The zig-zag equations of reversed cells follow from those of the cells. -/
theorem zigzag_rev {η : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 b}
    (hl : leftZigzag η ε = (λ_ f).hom ≫ (ρ_ f).inv)
    (hr : rightZigzag η ε = (ρ_ g).hom ≫ (λ_ g).inv) :
    leftZigzag (R.rev ε) (R.rev η) = (λ_ g).hom ≫ (ρ_ g).inv ∧
      rightZigzag (R.rev ε) (R.rev η) = (ρ_ f).hom ≫ (λ_ f).inv := by
  have e : ∀ {c d : N.carrier} (h : c ⟶ d), R.rev ((ρ_ h).hom) = (ρ_ h).inv := by
    intro c d h
    calc R.rev (ρ_ h).hom = R.rev (ρ_ h).hom ≫ (ρ_ h).hom ≫ (ρ_ h).inv := by simp
      _ = R.rev ((ρ_ h).inv ≫ (ρ_ h).hom) ≫ (ρ_ h).inv := by
        rw [R.rev_comp, R.rev_rightUnitor_inv, Category.assoc]
      _ = (ρ_ h).inv := by simp [R.rev_id]
  have e' : ∀ {c d : N.carrier} (h : c ⟶ d), R.rev ((λ_ h).inv) = (λ_ h).hom := by
    intro c d h
    calc R.rev (λ_ h).inv = R.rev (λ_ h).inv ≫ (λ_ h).inv ≫ (λ_ h).hom := by simp
      _ = R.rev ((λ_ h).hom ≫ (λ_ h).inv) ≫ (λ_ h).hom := by
        rw [R.rev_comp, R.rev_leftUnitor, Category.assoc]
      _ = (λ_ h).hom := by simp [R.rev_id]
  constructor
  · rw [← R.rev_rightZigzag, hr, R.rev_comp, e, e']
  · rw [← R.rev_leftZigzag, hl, R.rev_comp, R.rev_leftUnitor, R.rev_rightUnitor_inv]

/-- **Reduction of the Biadjoint relations.**  If the reversal sends `η`, `ε`, `ν`, `μ` to their
daggers, the zig-zag equations of `(η, ε)` and of `(ν, μ)` give all eight. -/
theorem biadjointLaw (D : ModularObjectData N) (hη : R.rev D.eta = D.etaDagger)
    (hε : R.rev D.epsilon = D.epsilonDagger) (hν : R.rev D.nu = D.nuDagger)
    (hμ : R.rev D.mu = D.muDagger)
    (h₁ : leftZigzag D.eta D.epsilon = (λ_ _).hom ≫ (ρ_ _).inv ∧
      rightZigzag D.eta D.epsilon = (ρ_ _).hom ≫ (λ_ _).inv)
    (h₂ : leftZigzag D.nu D.mu = (λ_ _).hom ≫ (ρ_ _).inv ∧
      rightZigzag D.nu D.mu = (ρ_ _).hom ≫ (λ_ _).inv) :
    D.BiadjointLaw := by
  refine ⟨h₁, h₂, ?_, ?_⟩
  · rw [← hε, ← hη]
    exact R.zigzag_rev h₁.1 h₁.2
  · rw [← hμ, ← hν]
    exact R.zigzag_rev h₂.1 h₂.2

end BordismPresentation.Model.CellReversal

/-
The Rigidity relations from a reversal of 2-cells.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation
import Canon.Lemmas.Bicategory.FreeSymmetric.TensorComponents

/-!
# Rigidity from a reversal of 2-cells

A reversal of the 2-cells of a symmetric monoidal bicategory `N` sends a 2-cell `f ⟶ g` to a 2-cell
`g ⟶ f`, contravariantly for the vertical composition and covariantly for the whiskerings and the
tensor product, and sends the structure cells to their inverses; the time-reversal of bordisms
between bordisms is one.  If a reversal exchanges `η` with `η†`, `ε` with `ε†` and the associator
`α` with its inverse, then it exchanges each Frobeniusator with the composite named as its
inverse.  So the Rigidity relations hold as soon as each Frobeniusator is an invertible 2-cell
whose inverse is its reversal.

## Main definitions

* `BordismPresentation.Model.CellReversal N`: a reversal of the 2-cells of `N`.

## Main results

* `BordismPresentation.Model.CellReversal.rev_frobeniusatorLeft`,
  `BordismPresentation.Model.CellReversal.rev_frobeniusatorRight`.
* `BordismPresentation.Model.CellReversal.rigidityLaw`: the reduction of the Rigidity relations.
-/

universe w v u₁

open CategoryTheory Bicategory

namespace BordismPresentation.Model

/-- A reversal of the 2-cells of a symmetric monoidal bicategory: it turns the vertical
composition around, commutes with whiskering and with the tensor product, and inverts the
structure cells of the bicategory and of the tensor product. -/
structure CellReversal (N : SymMonBicat.{w, v, u₁}) where
  /-- The reversal of a 2-cell. -/
  rev {a b : N.carrier} {f g : a ⟶ b} (x : f ⟶ g) : g ⟶ f
  rev_id {a b : N.carrier} (f : a ⟶ b) : rev (𝟙 f) = 𝟙 f
  rev_comp {a b : N.carrier} {f g h : a ⟶ b} (x : f ⟶ g) (y : g ⟶ h) :
    rev (x ≫ y) = rev y ≫ rev x
  rev_whiskerLeft {a b c : N.carrier} (f : a ⟶ b) {g h : b ⟶ c} (x : g ⟶ h) :
    rev (f ◁ x) = f ◁ rev x
  rev_whiskerRight {a b c : N.carrier} {f g : a ⟶ b} (x : f ⟶ g) (h : b ⟶ c) :
    rev (x ▷ h) = rev x ▷ h
  rev_associator {a b c d : N.carrier} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    rev (α_ f g h).hom = (α_ f g h).inv
  rev_associator_inv {a b c d : N.carrier} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    rev (α_ f g h).inv = (α_ f g h).hom
  rev_leftUnitor {a b : N.carrier} (f : a ⟶ b) : rev (λ_ f).hom = (λ_ f).inv
  rev_rightUnitor_inv {a b : N.carrier} (f : a ⟶ b) : rev (ρ_ f).inv = (ρ_ f).hom
  rev_tensorMap₂ {a b a' b' : N.carrier} {f g : a ⟶ b} {f' g' : a' ⟶ b'} (x : f ⟶ g)
    (y : f' ⟶ g') :
    rev (tensorMap₂ N.monoidal.tensor x y) = tensorMap₂ N.monoidal.tensor (rev x) (rev y)
  rev_tensorComp {a a' a'' b b' b'' : N.carrier} (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b')
    (g' : b' ⟶ b'') : rev (tensorator N.monoidal.tensor f f' g g').hom =
      (tensorator N.monoidal.tensor f f' g g').inv
  rev_tensorIdIso (X Y : N.carrier) :
    rev (N.monoidal.tensorIdIso X Y).hom = (N.monoidal.tensorIdIso X Y).inv
  rev_assocCounit (X Y Z : N.carrier) :
    rev (N.monoidal.assocCounitIso X Y Z).hom = (N.monoidal.assocCounitIso X Y Z).inv

namespace CellReversal

variable {N : SymMonBicat.{w, v, u₁}} (R : CellReversal N) (D : ModularObjectData N)

/-- The reversal of the counit of an adjunction tensored on the left is the unit so made of the
reversal. -/
theorem rev_leftTensorCounit (X : N.carrier) {Y Y' : N.carrier} {f : Y ⟶ Y'} {g : Y' ⟶ Y}
    (x : f ≫ g ⟶ 𝟙 Y) :
    R.rev (N.monoidal.leftTensorCounit X x) = N.monoidal.leftTensorUnit X (R.rev x) := by
  have e : R.rev (N.monoidal.tensorCompLeft X f g).inv = (N.monoidal.tensorCompLeft X f g).hom := by
    change R.rev ((tensorator N.monoidal.tensor (𝟙 X) (𝟙 X) f g).hom ≫
        tensorMap₂ N.monoidal.tensor (λ_ (𝟙 X)).hom (𝟙 (f ≫ g))) =
      tensorMap₂ N.monoidal.tensor (λ_ (𝟙 X)).inv (𝟙 (f ≫ g)) ≫
        (tensorator N.monoidal.tensor (𝟙 X) (𝟙 X) f g).inv
    rw [R.rev_comp, R.rev_tensorComp, R.rev_tensorMap₂, R.rev_leftUnitor, R.rev_id]
  unfold TensorAssociator.leftTensorCounit TensorAssociator.leftTensorUnit
  rw [R.rev_comp, R.rev_comp, e, R.rev_tensorIdIso, R.rev_tensorMap₂, R.rev_id, Category.assoc]

/-- The reversal of the counit of an adjunction tensored on the right is the unit so made of the
reversal. -/
theorem rev_rightTensorCounit {Y Y' : N.carrier} {f : Y ⟶ Y'} {g : Y' ⟶ Y} (x : f ≫ g ⟶ 𝟙 Y)
    (Z : N.carrier) :
    R.rev (N.monoidal.rightTensorCounit x Z) = N.monoidal.rightTensorUnit (R.rev x) Z := by
  have e : R.rev (N.monoidal.tensorCompRight f g Z).inv =
      (N.monoidal.tensorCompRight f g Z).hom := by
    change R.rev ((tensorator N.monoidal.tensor f g (𝟙 Z) (𝟙 Z)).hom ≫
        tensorMap₂ N.monoidal.tensor (𝟙 (f ≫ g)) (λ_ (𝟙 Z)).hom) =
      tensorMap₂ N.monoidal.tensor (𝟙 (f ≫ g)) (λ_ (𝟙 Z)).inv ≫
        (tensorator N.monoidal.tensor f g (𝟙 Z) (𝟙 Z)).inv
    rw [R.rev_comp, R.rev_tensorComp, R.rev_tensorMap₂, R.rev_leftUnitor, R.rev_id]
  unfold TensorAssociator.rightTensorCounit TensorAssociator.rightTensorUnit
  rw [R.rev_comp, R.rev_comp, e, R.rev_tensorIdIso, R.rev_tensorMap₂, R.rev_id, Category.assoc]

/-- The reversal exchanges the left Frobeniusator with the composite named as its inverse. -/
theorem rev_frobeniusatorLeft (hη : R.rev D.eta = D.etaDagger)
    (hε : R.rev D.epsilon = D.epsilonDagger) (hα : R.rev D.assoc.hom = D.assoc.inv) :
    R.rev D.frobeniusatorLeft = D.frobeniusatorLeftInv := by
  unfold ModularObjectData.frobeniusatorLeft ModularObjectData.frobeniusatorLeftInv
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.refl_hom, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, R.rev_comp, R.rev_id, R.rev_whiskerLeft,
    R.rev_whiskerRight, R.rev_associator, R.rev_associator_inv, R.rev_leftUnitor,
    R.rev_rightUnitor_inv, R.rev_leftTensorCounit,
    R.rev_assocCounit, hη, hε, hα]
  bicategory

/-- The reversal exchanges the right Frobeniusator with the composite named as its inverse. -/
theorem rev_frobeniusatorRight (hη : R.rev D.eta = D.etaDagger)
    (hε : R.rev D.epsilon = D.epsilonDagger) (hα : R.rev D.assoc.inv = D.assoc.hom) :
    R.rev D.frobeniusatorRight = D.frobeniusatorRightInv := by
  unfold ModularObjectData.frobeniusatorRight ModularObjectData.frobeniusatorRightInv
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.refl_hom, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, R.rev_comp, R.rev_id, R.rev_whiskerLeft,
    R.rev_whiskerRight, R.rev_associator, R.rev_associator_inv, R.rev_leftUnitor,
    R.rev_rightUnitor_inv, R.rev_rightTensorCounit,
    hη, hε, hα]
  bicategory

/-- **Reduction of the Rigidity relations.**  If the reversal exchanges `η` with `η†`, `ε` with
`ε†` and `α` with its inverse, and each Frobeniusator is invertible with its reversal as inverse,
then the Rigidity relations hold. -/
theorem rigidityLaw (hη : R.rev D.eta = D.etaDagger) (hε : R.rev D.epsilon = D.epsilonDagger)
    (hα : R.rev D.assoc.hom = D.assoc.inv) (hα' : R.rev D.assoc.inv = D.assoc.hom)
    (hl : ∃ φ : _ ≅ _, φ.hom = D.frobeniusatorLeft ∧ φ.inv = R.rev D.frobeniusatorLeft)
    (hr : ∃ φ : _ ≅ _, φ.hom = D.frobeniusatorRight ∧ φ.inv = R.rev D.frobeniusatorRight) :
    D.RigidityLaw := by
  obtain ⟨φ, h₁, h₂⟩ := hl
  obtain ⟨ψ, k₁, k₂⟩ := hr
  rw [R.rev_frobeniusatorLeft D hη hε hα] at h₂
  rw [R.rev_frobeniusatorRight D hη hε hα'] at k₂
  unfold ModularObjectData.RigidityLaw
  rw [← h₁, ← h₂, ← k₁, ← k₂]
  exact ⟨⟨φ.hom_inv_id, φ.inv_hom_id⟩, ψ.hom_inv_id, ψ.inv_hom_id⟩

end CellReversal

end BordismPresentation.Model

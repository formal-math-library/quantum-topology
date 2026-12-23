import Canon.CobordismSingularities.Proofs.Assembly.Cells
import Canon.CobordismSingularities.Proofs.Assembly.Chain
import Canon.CobordismSingularities.Proofs.Assembly.Pairs
import Canon.CobordismSingularities.Proofs.Assembly.SumSquares

/-!
# Pairs from cells attached in a model

Let equivalences for a target compare the diagrams of `B` and `A` with a part `U` of a model `D`.
If the images in the model of the arrows out of the unit of a family in `A`, with targets in `B`,
are attached to `U` by a cocartesian square, then the functors out of `A` are the pairs of a
functor out of `B` and a family of arrows out of the unit.

## Main definitions

* `CobordismSingularities.UnitPart.trivialVertex`: cells as vertices.

## Main results

* `CobordismSingularities.isCocartesianFor_compose`: equivalences before and after a square.
* `CobordismSingularities.isWeakEquivalence_lift_evalCells_of_isCocartesianFor_image`: `A`
  mapping to a diagram in which the images of the cells make a cocartesian square.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities

variable {n : ℕ}

namespace UnitPart

variable {c : Fin n → SimplexCategory} {B : UnitPart c}

/-- A cell with trivial boundary of a `Γ`-object, as a vertex. -/
abbrev trivialVertex {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    {p : ((A.obj (1 : ℕ)).obj (op c)) _⦋0⦌} (hp : B.IsTrivialOn p) :
    (B.trivialCells (Functor.uncurry.obj A) : SSet.{0}) _⦋0⦌ :=
  ⟨p, mem_trivialCells_of_isTrivialOn hp⟩

end UnitPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {J : Type}

/-- **Equivalences before and after a square.**  Generators seen by the target as others, and a
base seen as another, are attached by cocartesian squares together. -/
theorem isCocartesianFor_compose (hC : IsTarget C) {S T P Q : J → Diagram n}
    {l : ∀ j, S j ⟶ T j} {l' : ∀ j, P j ⟶ Q j} {U D B A : Diagram n} {ι' : U ⟶ D} {ι : B ⟶ A}
    {φ : ∀ j, P j ⟶ U} {ψ : ∀ j, Q j ⟶ D} (wD : ∀ j, φ j ≫ ι' = l' j ≫ ψ j)
    (h : IsCocartesianFor C (sigmaDesc φ) (sigmaMap l') ι' (sigmaDesc ψ))
    {p : ∀ j, S j ⟶ P j} {q : ∀ j, T j ⟶ Q j} (hp : ∀ j, IsEquivFor C (p j))
    (hq : ∀ j, IsEquivFor C (q j)) (wl : ∀ j, l j ≫ q j = p j ≫ l' j)
    {g : U ⟶ B} {f : D ⟶ A} (hg : IsEquivFor C g) (hf : IsEquivFor C f)
    (wι : g ≫ ι = ι' ≫ f) :
    IsCocartesianFor C (sigmaDesc fun j => p j ≫ φ j ≫ g) (sigmaMap l) ι
      (sigmaDesc fun j => q j ≫ ψ j ≫ f) := by
  have w₁ : sigmaMap p ≫ sigmaMap l' = sigmaMap l ≫ sigmaMap q :=
    sigmaMap_square fun j => (wl j).symm
  have h₁ : IsCocartesianFor C (sigmaMap p) (sigmaMap l) (sigmaMap l') (sigmaMap q) :=
    (isCocartesianFor_iff_bottom (isEquivFor_sigmaMap hC p hp) w₁).2
      (isEquivFor_sigmaMap hC q hq)
  have h₂ := h₁.paste (sigma_hom_ext wD) h
  have h₃ := h₂.paste wι ((isCocartesianFor_iff_bottom hg wι).2 hf)
  have et : (sigmaMap p ≫ sigmaDesc φ) ≫ g = sigmaDesc fun j => p j ≫ φ j ≫ g :=
    sigma_hom_ext fun j => rfl
  have eb : (sigmaMap q ≫ sigmaDesc ψ) ≫ f = sigmaDesc fun j => q j ≫ ψ j ≫ f :=
    sigma_hom_ext fun j => rfl
  rwa [et, eb] at h₃

section Pairs

variable {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {ι : B ⟶ A} {i : Fin n}
  {p : J → ((A.obj (1 : ℕ)).obj (op (morphismIndex n (i.val + 1)))) _⦋0⦌}
  {hp : ∀ j, (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).IsTrivialOn (p j)}
  {q : J → ((B.obj (1 : ℕ)).obj (op (morphismIndex n i.val))) _⦋0⦌}
  {hq : ∀ j, (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn (q j)}

variable (h : ∀ j, cellImage ι (q j) = ((A.obj (1 : ℕ)).map (targetHom i).op).app _ (p j))
  {U D : Diagram n} {ι' : U ⟶ D}

/-- **Pairs from the square of images.**  Equivalences of `B` and `A` with other diagrams let
the square of the images of the cells stand for that of the cells. -/
theorem isWeakEquivalence_lift_evalCells_of_isCocartesianFor_image (hC : IsTarget C)
    {g : Functor.uncurry.obj B ⟶ U} {f : Functor.uncurry.obj A ⟶ D}
    (hg : IsEquivFor C g) (hf : IsEquivFor C f) (wι : Functor.uncurry.map ι ≫ f = g ≫ ι')
    (hsq : IsCocartesianFor C (sigmaDesc fun j => (UnitPart.looped i.val
      (morphismIndex n i.val)).cellNat (q j) (hq j) ≫ g)
      (sigmaMap fun _ : J => targetCells i) ι'
      (sigmaDesc fun j => (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).cellNat (p j) (hp j)
        ≫ f)) :
    IsWeakEquivalence
      (hoPullback.lift (coreRestrict_evalCells (C := C) (hp := hp) (hq := hq) h)) := by
  refine isWeakEquivalence_lift_evalCells_of_isCocartesianFor hC h ?_
  have w : ∀ j, (UnitPart.looped i.val (morphismIndex n i.val)).cellNat (q j) (hq j)
    ≫ Functor.uncurry.map ι =
      targetCells i ≫ (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).cellNat (p j)
        (hp j) := fun j => by
    have hw := congrArg (sigmaι j ≫ ·) (pairsDiagramSquare (hp := hp) (hq := hq) h)
    exact hw
  exact (isCocartesianFor_iff_image hC hg hf wι _ _ w).2 hsq

end Pairs

end CobordismSingularities

end

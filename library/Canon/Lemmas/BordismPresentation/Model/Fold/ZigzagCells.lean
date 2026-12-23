/-
The shapes of the two zigzags of a cobordism and its reverse.
-/
import Canon.Lemmas.BordismPresentation.Model.Fold.Reverse
import Canon.Lemmas.BordismPresentation.Model.Fold.ZigzagShape
import Canon.Lemmas.BordismPresentation.Model.Normal
import Canon.Lemmas.BordismPresentation.Model.TimeReverseCells
import Canon.Lemmas.BordismPresentation.Model.ZigzagReversal

/-!
# The zigzags of a fold and a cofold as 2-cells

A fold and a cofold of a cobordism `f` and its reverse `g` are 2-cells `𝟙 ⟶ f ≫ g` and
`g ≫ f ⟶ 𝟙`.  Both of their zigzags have the shape of the composite of unitors to which a triangle
identity compares them, in every dimension.

## Main results

* `BordismPresentation.Fold.hasShape_leftZigzag`, `BordismPresentation.Fold.hasShape_rightZigzag`.
-/

open CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Model
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.Fold

variable {m : ℕ} {X Y : CobBicat m} {f : X ⟶ Y} {g : Y ⟶ X}

/-- The left zigzag of a fold and a cofold and the composite of unitors have one shape. -/
theorem hasShape_leftZigzag (r : f.carrier → g.carrier) (hr : Function.Surjective r)
    {η : 𝟙 X ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 Y}
    (hη : ∃ W q, Class.mk W = η ∧ IsFoldMap (M := X.as) (N := Y.as) (S := f) (S' := g) r W q)
    (hε : ∃ W q, Class.mk W = ε ∧ IsCofoldMap (M := X.as) (N := Y.as) (S := f) (S' := g) r W q) :
    HasShape (M := X.as) (N := Y.as) (leftZigzag η ε) (unitShape (M := X.as) (N := Y.as) f) ∧
      HasShape (M := X.as) (N := Y.as) ((λ_ f).hom ≫ (ρ_ f).inv)
        (unitShape (M := X.as) (N := Y.as) f) := by
  obtain ⟨W, q, rfl, hW⟩ := hη
  obtain ⟨W', q', rfl, hW'⟩ := hε
  rw [leftZigzag_eq]
  exact ⟨hasShape_zigzag hr hW hW', hasShape_unitShape⟩

/-- The right zigzag of a fold and a cofold and the composite of unitors have one shape. -/
theorem hasShape_rightZigzag (r : f.carrier ≃ₜ g.carrier)
    (hin : ∀ x, r (f.inCollar (halfLineMk 0, x)) = g.outCollar (halfLineMk 0, x))
    (hout : ∀ y, r (f.outCollar (halfLineMk 0, y)) = g.inCollar (halfLineMk 0, y))
    {η : 𝟙 X ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 Y}
    (hη : ∃ W q, Class.mk (M := X.as) (N := X.as) W = η ∧
      IsFoldMap (M := X.as) (N := Y.as) (S := f) (S' := g) r W q)
    (hε : ∃ W q, Class.mk (M := Y.as) (N := Y.as) W = ε ∧
      IsCofoldMap (M := X.as) (N := Y.as) (S := f) (S' := g) r W q) :
    HasShape (M := Y.as) (N := X.as) (rightZigzag η ε)
        (unitShape (M := Y.as) (N := X.as) g).reverse ∧
      HasShape (M := Y.as) (N := X.as) ((ρ_ g).hom ≫ (λ_ g).inv)
        (unitShape (M := Y.as) (N := X.as) g).reverse := by
  obtain ⟨W, q, rfl, hq⟩ := hη
  obtain ⟨W', q', rfl, hq'⟩ := hε
  have h := hasShape_leftZigzag (f := g) (g := f) r.symm r.symm.surjective
    (η := cellReverse (Class.mk W')) (ε := cellReverse (Class.mk W))
    ⟨_, _, rfl, hq'.timeReverse r hin hout⟩ ⟨_, _, rfl, hq.timeReverse r hin hout⟩
  have e₁ : cellReverse (leftZigzag (cellReverse (Class.mk W')) (cellReverse (Class.mk W))) =
      rightZigzag (cellReverse (cellReverse (Class.mk W)))
        (cellReverse (cellReverse (Class.mk W'))) :=
    (cellReversal m).rev_leftZigzag _ _
  rw [cellReverse_cellReverse, cellReverse_cellReverse] at e₁
  have e₂ : cellReverse ((λ_ g).hom ≫ (ρ_ g).inv) = (ρ_ g).hom ≫ (λ_ g).inv := by
    rw [cellReverse_comp, cellReverse_inv (e := ρ_ g) (cellReverse_mapCyl _)]
    exact congrArg ((ρ_ g).hom ≫ ·) (cellReverse_mapCyl _)
  exact ⟨e₁ ▸ h.1.timeReverse, e₂ ▸ h.2.timeReverse⟩

end BordismPresentation.Fold

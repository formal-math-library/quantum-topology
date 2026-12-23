/-
The left zigzag of a fold and a cofold.
-/
import Canon.Bordism.BordismBicat
import Canon.Lemmas.BordismPresentation.Model.Fold.ZigzagShape
import Canon.Lemmas.BordismPresentation.Model.Normal
import Canon.Lemmas.BordismPresentation.Model.Proofs.HomeoEquiv

/-!
# The zigzag of a fold and a cofold is trivial

For a surface `f` and a surface `g` with a surjection of points, a fold and a cofold of the two
satisfy the first triangle identity: the zigzag and the composite of the two unit isomorphisms
both have the shape of the product of the segment and `f`, read through the units, so they are
equal.

## Main results

* `BordismPresentation.Model.leftZigzag_eq_of_isFold`: the triangle identity.
-/

open scoped Manifold ContDiff
open Set Function CategoryTheory Bicategory BordismB BordismB.TwoBordism
open Oriented Oriented.CobBicat

noncomputable section

namespace BordismPresentation.Model

/-- Every component of the product read through the two unit isomorphisms meets its source. -/
theorem isReached_unitShape {M N : ClosedOrientedManifold 1} (S : BordismB M N) :
    (Fold.unitShape S).IsReached := by
  rintro ⟨s, p⟩
  refine ⟨(Fold.left, p), .inl (.inl ⟨(leftUnitDiffeo S 1 one_pos).symm p, ?_⟩), ?_⟩
  · exact Prod.ext rfl ((leftUnitDiffeo S 1 one_pos).toDiffeomorph.apply_symm_apply p)
  · have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    have h : IsPreconnected (range fun u : Icc (0 : ℝ) 1 => (u, p)) :=
      isPreconnected_range (Continuous.prodMk_left p)
    exact h.subset_connectedComponent ⟨s, rfl⟩ ⟨Fold.left, rfl⟩

/-- **The zigzag of a fold and a cofold.** -/
theorem leftZigzag_eq_of_isFold {X Y : CobBicat 1} {f : X ⟶ Y} {g : Y ⟶ X}
    (r : f.carrier → g.carrier) (hr : Surjective r) {η : 𝟙 X ⟶ f ≫ g} {μ : g ≫ f ⟶ 𝟙 Y}
    (hη : ∃ W q, Class.mk W = η ∧ Fold.IsFoldMap (M := X.as) (N := Y.as) (S := f) (S' := g) r W q)
    (hμ : ∃ W q, Class.mk W = μ ∧
      Fold.IsCofoldMap (M := X.as) (N := Y.as) (S := f) (S' := g) r W q) :
    leftZigzag η μ = (λ_ f).hom ≫ (ρ_ f).inv := by
  obtain ⟨W, q, rfl, hW⟩ := hη
  obtain ⟨W', q', rfl, hW'⟩ := hμ
  rw [leftZigzag_eq]
  exact HasShape.eq (Fold.hasShape_zigzag hr hW hW') Fold.hasShape_unitShape
    (isReached_unitShape (M := X.as) (N := Y.as) f)

end BordismPresentation.Model

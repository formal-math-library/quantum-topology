/-
Models of the fillings of atoms in space.
-/
import Canon.Bordism.Extended
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Block
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Thinning

/-!
# Member models

A model of a filling of a surface in space lies, with its upright segments, in an open set about
a holed rectangle over which its shadow lies.  Every embedding of the filling in a closed
manifold, with a bicollar of the image of the surface, extends along the model to this open set.

## Main definitions

* `FieldTheoryResults.Orbifold.IsMemberModel N m ι V`: the map `ι` with the domain `V` is such a model.

## Main results

* `FieldTheoryResults.Orbifold.IsMemberModel.isBlock_extension`: an extension of an embedded filling is a
  block.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- **A model of a filling** with `m` holes in space. -/
structure IsMemberModel {S : BordismB.ExtendedSurface}
    (N : BordismB.ExtendedBordismB BordismB.ExtendedSurface.empty S) (m : ℕ)
    (ι : N.toBordismB.carrier → EuclideanSpace ℝ (Fin 3)) (V : Set (EuclideanSpace ℝ (Fin 3))) :
        Prop where
  /-- The model is continuous. -/
  continuous : Continuous ι
  /-- The domain is open. -/
  isOpen : IsOpen V
  /-- The domain contains the holed rectangle. -/
  holedRect_subset : holedRect m ⊆ V
  /-- The domain contains the upright segments. -/
  segment_mem : ∀ w, ∀ s ∈ Icc (0 : ℝ) 1, scaleNormal s (ι w) ∈ V
  /-- The shadow lies on the holed rectangle. -/
  shadow_mem : ∀ w, scaleNormal 0 (ι w) ∈ holedRect m
  /-- Embeddings with bicollars extend to the domain. -/
  exists_extension : ∀ (X : BordismB BordismB.ExtendedSurface.empty.surface
      BordismB.ExtendedSurface.empty.surface) (j : N.toBordismB.carrier → X.carrier)
      (β : ℝ × S.surface.carrier → X.carrier),
    Continuous j → Injective j →
    (∀ w, w ∉ N.toBordismB.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j w ∧
        N.toBordismB.orientation.PreservesAt X.orientation j w) →
    Injective β → IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ β →
    ((Manifold.Orientation.euclidean 1).prod S.surface.orientation).Preserves X.orientation
      (fun p : EuclideanSpace ℝ (Fin 1) × S.surface.carrier => β (p.1 0, p.2)) →
    (∀ t y, 0 ≤ t → β (-t, y) = j (N.toBordismB.outCollar (Manifold.halfLineMk t, y))) →
    (∀ t y, 0 < t → β (t, y) ∉ range j) →
    ∃ e : EuclideanSpace ℝ (Fin 3) → X.carrier, InjOn e V ∧
      (∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ (2 + 1)) ∞ e x ∧
        (Manifold.Orientation.euclidean 3).PreservesAt X.orientation e x) ∧
      (∀ w, e (ι w) = j w) ∧ e '' V ⊆ range j ∪ range β

/-- An extension of an embedded filling is a block. -/
theorem IsMemberModel.isBlock_extension {S : BordismB.ExtendedSurface}
    {N : BordismB.ExtendedBordismB BordismB.ExtendedSurface.empty S} {m : ℕ}
    {ι : N.toBordismB.carrier → EuclideanSpace ℝ (Fin 3)} {V : Set (EuclideanSpace ℝ (Fin 3))}
        (h : IsMemberModel N m ι V)
    {X : BordismB BordismB.ExtendedSurface.empty.surface
      BordismB.ExtendedSurface.empty.surface} {e : EuclideanSpace ℝ (Fin 3) → X.carrier}
          (hinj : InjOn e V)
    (he : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ (2 + 1)) ∞ e x ∧
      (Manifold.Orientation.euclidean 3).PreservesAt X.orientation e x) :
    IsBlock X.orientation m e := by
  obtain ⟨d, hd, hdV⟩ :=
    (isCompact_holedRect m).exists_thickening_subset_open h.isOpen h.holedRect_subset
  exact ⟨d, hd, hinj.mono hdV, fun x hx => he x (hdV hx)⟩

end FieldTheoryResults.Orbifold

end

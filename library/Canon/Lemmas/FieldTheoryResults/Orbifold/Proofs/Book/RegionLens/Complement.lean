/-
The complement of the handlebodies inside the lenses.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Region
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Spanning.HandlebodyAtoms

/-!
# The complement of the handlebodies in the lenses

A bordism is placed as the complement of the open handlebodies inside lenses when it maps
injectively onto that complement, with its orientation, and near its incoming end runs along the
collars of the handlebodies in space.

## Main definitions

* `FieldTheoryResults.Orbifold.collarPoint`: a point of the collar in the rounded handlebody.
* `FieldTheoryResults.Orbifold.IsLensComplement`: the complement, placed.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff
open SkeinStructure.GraphBasis (Model.openSolid)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The point of the collar over a point of the surface, in the rounded handlebody. -/
def collarPoint (g : ℕ) (z : Canon.HandlebodyProfile.Surface g) (u : ℝ) : closedRounded g :=
  ⟨Knot.coords3 (Canon.DoubleModel.spaceCollar g (z, u)), (mem_closedRounded_iff _).2 <| by
    rw [Skein.ofCoords3_coords3, Canon.DoubleModel.rounded_spaceCollar]
    exact (Canon.DoubleModel.collarLevel_mem g u).1.le⟩

variable {ι : Type} {g : ι → ℕ} {B₀ B₁ A₀ A₁ : BordismB.ClosedOrientedManifold 2}
  {V : BordismB B₀ B₁}

/-- **The complement of the handlebodies in the lenses**, as the image `j` of a bordism `W`
whose incoming end consists of the surfaces `e i`. -/
structure IsLensComplement (Φ : ∀ i, C(closedRounded (g i), V.carrier)) (W : BordismB A₀ A₁)
    (e : ∀ i, (atomSurface (g i)).surface.carrier → A₀.carrier)
    (j : C(W.carrier, V.carrier)) : Prop where
  /-- There is no outgoing end. -/
  isEmpty : IsEmpty A₁.carrier
  /-- The map is injective. -/
  injective : Injective j
  /-- It is onto the points outside the open handlebodies. -/
  range_eq : range j = (⋃ i, Φ i '' {y | y.1 ∈ Model.openSolid (g i)})ᶜ
  /-- Inside it is a local diffeomorphism that keeps the orientation. -/
  regular : ∀ x ∉ (𝓡∂ (2 + 1)).boundary W.carrier,
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j x ∧
      W.orientation.PreservesAt V.orientation j x
  /-- The surfaces cover the end. -/
  end_surjective : ∀ y, ∃ i z, e i z = y
  /-- They are local diffeomorphisms. -/
  end_regular : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (e i)
  /-- Near the end the bordism runs along the collars in space. -/
  collar : ∀ i, ∀ᶠ u in 𝓝[≥] (0 : ℝ), ∀ z,
    j (W.inCollar (Manifold.halfLineMk u, e i z)) = Φ i (collarPoint (g i) z (-u))

end FieldTheoryResults.Orbifold

end

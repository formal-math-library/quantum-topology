/-
Maps of surfaces that close pairs of caps.
-/
import Canon.DefectTQFT.FRS.Cut
import Canon.Lemmas.DefectTQFT.FRS.ArcPairs

/-!
# Maps that close pairs of caps

A map from a surface with pairs of caps to a second surface closes the pairs when off the closed
caps it is an injective orientation-preserving local diffeomorphism, next to the rims of each pair
it is one map of a band of the sphere about the equator, read on the two sides of the equator
through the two caps, it is onto, and it carries the marked points off the centres to those of
the second surface.  These are the data from which the gluing cobordism is built.

## Main definitions

* `DefectTQFT.FRS.ArcPairs.closedCaps`: the caps with their rims.
* `DefectTQFT.FRS.IsFolded P glue`: `glue` closes the pairs `P`.
-/

open CategoryTheory DGGPR RibbonGraphB Set
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C}

/-- The caps with their rims. -/
def ArcPairs.closedCaps (P : ArcPairs S) : Set S.surface.carrier :=
  ⋃ i, ⋃ b, P.cap i b '' hemisphere b

/-- The map `glue` closes the pairs of caps `P`. -/
structure IsFolded (P : ArcPairs S) (glue : S.surface.carrier → T.surface.carrier) : Prop where
  /-- Off the closed caps it is smooth and preserves orientation. -/
  smooth : ∀ s ∉ P.closedCaps, ContMDiffAt (𝓡 2) (𝓡 2) ∞ glue s ∧
    S.surface.orientation.PreservesAt T.surface.orientation glue s
  /-- Off the closed caps it is injective. -/
  injOn : InjOn glue P.closedCapsᶜ
  /-- Next to the rims it is one map of a band about the equator. -/
  exists_rim : ∃ (γ : Fin P.num → ℝ × ℝ × ℝ → T.surface.carrier) (δ : ℝ), 0 < δ ∧
    (∀ i, ∃ O, IsOpen O ∧ equator ⊆ O ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (γ i) O) ∧
    (∀ i, ∀ p ∈ equator, ∀ v w : ℝ × ℝ × ℝ,
      p.1 * v.1 + p.2.1 * v.2.1 + p.2.2 * v.2.2 = 0 →
      p.1 * w.1 + p.2.1 * w.2.1 + p.2.2 * w.2.2 = 0 → 0 < det3 p v w →
        IsPositiveFrame T.surface.orientation (γ i p)
          ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (γ i) p v,
            mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (γ i) p w]) ∧
    (∀ i j, ∀ p ∈ equator, ∀ p' ∈ equator, γ i p = γ j p' → i = j ∧ p = p') ∧
    (∀ i, ∀ p ∈ equator, ∀ s ∉ P.closedCaps, glue s ≠ γ i p) ∧
    ∀ i b, ∀ p ∈ roundSphere, |p.2.2| < δ → side b * p.2.2 ≤ 0 →
      glue (P.cap i b p) = γ i p
  /-- It is onto from the complement of the open caps. -/
  surj : ∀ t, ∃ s ∉ P.openCaps, glue s = t
  /-- The marked points off the centres go to marked points with their decorations. -/
  marks : ∀ m ∈ S.marks, m.pt ∉ P.centres → m.pt ∉ P.closedCaps ∧ ∃ m' ∈ T.marks,
    m'.pt = glue m.pt ∧ m'.positive = m.positive ∧ m'.colour = m.colour ∧
    (mfderiv (𝓡 2) (𝓡 2) glue m.pt m.vec : EuclideanSpace ℝ (Fin 2)) = m'.vec
  /-- Every marked point is the image of one off the centres. -/
  marks_surj : ∀ m' ∈ T.marks, ∃ m ∈ S.marks, m.pt ∉ P.centres ∧ glue m.pt = m'.pt

end DefectTQFT.FRS

end

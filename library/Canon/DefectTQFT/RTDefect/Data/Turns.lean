/-
Turns of the strands at the punctures of spheres.
-/
import Canon.DefectTQFT.RTDefect.PointLabels.SphereDrawing

/-!
# Turns of strands

The strand at a puncture can be turned there by a number of walls if this gives the same list of
walls.  The multimodules of lines are equivariant for this, and full turns are twists.

## Main definitions

* `DefectTQFT.RTDefect.StrandLabel.IsTurn X r ρ`: the turns of a strand.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

/-- The automorphism of an object by `c` full turns. -/
def fullTurns {B : Type u} [Category.{v} B] (θ : 𝟭 B ≅ 𝟭 B) (c : ℤ) (X : B) : X ≅ X :=
  (show 𝟭 B ≅ 𝟭 B from (show Aut (𝟭 B) from θ) ^ c).app X

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- The automorphism `ρ` of the object of a strand is its **turn** by `r` walls.  The turns of a
line form the group that the equivariance isomorphisms of its multimodule generate
(`DefectTQFT.RTDefect.StrandLabel.isTurn_iff_mem_closure`).

Lines have no framing, so a line can be turned around itself if this gives the same list of walls.
The cyclic structure of its multimodule says what happens to the object then.  A turn by all walls
is a full turn, which is the twist.  At a point of a wall two pieces of this wall meet, which have
different signs, so that only full turns remain.

See more: crs-orbifolds-reshetikhin-turaev p.13
See more: cmrss-reshetikhin-turaev-tqfts p.16
Convention: the equivariance of `CyclicMultimodule` (rotation by `p` walls), with `c` full turns: `r = p + c n` for `n` walls, `ρ` being the rotation followed by the twist's power `c`; on the product of the regions at the puncture, as the multimodule; on a point of a wall `n = 2`, `p = 0`. -/
def StrandLabel.IsTurn {I : Finset ι} : ∀ X : StrandLabel P E I, ℤ → (X.obj ≅ X.obj) → Prop
  | .inl x, r, ρ => ∃ (p : ℕ) (c : ℤ), r = p + c * x.1.size ∧ ∃ hp h,
      ρ = (FurtherNotions.RTDefect.regionInclusion E x.2).mapIso (x.1.multimodule.rotation p hp h) ≪≫
        fullTurns (regionProduct E I).twist c _
  | .inr _, r, ρ => ∃ c : ℤ, r = c * 2 ∧ ρ = fullTurns (regionProduct E I).twist c _

end DefectTQFT.RTDefect

end

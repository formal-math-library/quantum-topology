/-
A level with one torus split into a solid torus and a level with two tori.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Level
import Canon.Other.Proofs.Manifold.SolidTorus

/-!
# Split levels

A level with one torus is split when it is the union of a solid torus in its interior and a level
whose frontier is the torus of the whole and that of the solid torus, both of bounded size, with
fibres that the inclusions carry to the fibre of the whole.  A torus of bounded size that
separates a drilled level gives such a split, and the frontier of a cut of the outer piece gives
another one with the other cone order inside.

## Main definitions and results

* `LowDimensionalTopology.Tower.IsSolidSplit`: a split level.
* `LowDimensionalTopology.Tower.IsSolidSplit.subset_left`, `LowDimensionalTopology.Tower.IsSolidSplit.subset_right`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The level `X` is the union of the solid torus `V` and the level `C`, which meet in the torus of
`V`, with fibres carried to that of `X`, and both are of size `B` at most. -/
structure IsSolidSplit (B : ℕ) (X : Set (EuclideanSpace ℝ (Fin 3)))
    (h : ∀ x : X, FundamentalGroup X x) (V C : Set (EuclideanSpace ℝ (Fin 3)))
    (hV : ∀ x : V, FundamentalGroup V x) (hC : ∀ x : C, FundamentalGroup C x) : Prop where
  union_eq : V ∪ C = X
  inter_eq : V ∩ C = frontier V
  subset_interior : V ⊆ interior X
  frontier_right : frontier C = frontier X ∪ frontier V
  level_left : IsSeifertLevel B V hV
  level_right : IsSeifertLevel B C hC
  solidTorus : Nonempty (V ≃ₜ Canon.SolidTorus)
  map_left : ∀ (hVX : V ⊆ X) (x : V),
    FundamentalGroup.map (⟨inclusion hVX, continuous_inclusion hVX⟩ : C(V, X)) x (hV x) =
      h (inclusion hVX x)
  map_right : ∀ (hCX : C ⊆ X) (x : C),
    FundamentalGroup.map (⟨inclusion hCX, continuous_inclusion hCX⟩ : C(C, X)) x (hC x) =
      h (inclusion hCX x)

namespace IsSolidSplit

variable {B : ℕ} {X V C : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}
  {hV : ∀ x : V, FundamentalGroup V x} {hC : ∀ x : C, FundamentalGroup C x}

/-- The solid torus lies in the level. -/
theorem subset_left (hs : IsSolidSplit B X h V C hV hC) : V ⊆ X :=
  hs.union_eq ▸ subset_union_left

/-- The outer piece lies in the level. -/
theorem subset_right (hs : IsSolidSplit B X h V C hV hC) : C ⊆ X :=
  hs.union_eq ▸ subset_union_right

/-- A larger size is one as well. -/
theorem mono (hs : IsSolidSplit B X h V C hV hC) {B' : ℕ} (hB : B ≤ B') :
    IsSolidSplit B' X h V C hV hC :=
  { hs with
    level_left := { hs.level_left with polyhedron := hs.level_left.polyhedron.mono hB }
    level_right := { hs.level_right with polyhedron := hs.level_right.polyhedron.mono hB } }

end IsSolidSplit

end LowDimensionalTopology.Tower

end

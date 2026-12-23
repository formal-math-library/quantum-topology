import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.SquareTools

/-!
# A unit and a counit on a chain

In a calculus of squares the adjunctions are recorded on a chain `r, l, r, l` of length four: a
globular unit and counit with whiskerings along its triangles, and conditions on the two zigzags.

## Main definitions

* `HigherCat.PointedMorita.SquareData.IsZigzagChain`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

/-- A globular unit `η` and counit `ε` on a chain `r, l, r, l` of length four, with whiskerings
along its triangles, the first zigzag invertible and the second with a section. -/
structure SquareData.IsZigzagChain (C : SquareData.{u}) (ω : C.Ob 4) (η ε : C.Mor 1) : Prop where
  src_unit : C.src η = C.res (vtx ![1, 1]) ω
  tgt_unit : C.tgt η = C.res (vtx ![1, 3]) ω
  unit_sides : C.IsOne (C.resM (vtx ![0]) η) ∧ C.IsOne (C.resM (vtx ![1]) η)
  src_counit : C.src ε = C.res (vtx ![0, 2]) ω
  tgt_counit : C.tgt ε = C.res (vtx ![2, 2]) ω
  counit_sides : C.IsOne (C.resM (vtx ![0]) ε) ∧ C.IsOne (C.resM (vtx ![1]) ε)
  right_zigzag : ∃ W V : C.Mor 2,
    C.src W = C.res (vtx ![0, 1, 1]) ω ∧ C.tgt W = C.res (vtx ![0, 1, 3]) ω ∧
    C.IsOne (C.resM (vtx ![0, 1]) W) ∧ C.resM (vtx ![1, 2]) W = η ∧
    C.src V = C.res (vtx ![0, 2, 3]) ω ∧ C.tgt V = C.res (vtx ![2, 2, 3]) ω ∧
    C.resM (vtx ![0, 1]) V = ε ∧ C.IsOne (C.resM (vtx ![1, 2]) V) ∧
    ∀ k, C.IsIso (C.comp (C.resM (vtx ![0, 2]) W) (C.resM (vtx ![0, 2]) V) k)
  left_zigzag : ∃ W V : C.Mor 2,
    C.src W = C.res (vtx ![3, 3, 4]) ω ∧ C.tgt W = C.res (vtx ![1, 3, 4]) ω ∧
    C.resM (vtx ![0, 1]) W = η ∧ C.IsOne (C.resM (vtx ![1, 2]) W) ∧
    C.src V = C.res (vtx ![1, 2, 4]) ω ∧ C.tgt V = C.res (vtx ![1, 2, 2]) ω ∧
    C.IsOne (C.resM (vtx ![0, 1]) V) ∧ C.resM (vtx ![1, 2]) V = ε ∧
    ∀ k, C.IsSplitEpi (C.comp (C.resM (vtx ![0, 2]) W) (C.resM (vtx ![0, 2]) V) k)

end HigherCat.PointedMorita

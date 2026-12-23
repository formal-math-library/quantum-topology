import Canon.AlgebraicTopology.Quasicategory.LeftFibration

/-!
# The ∞-category of left fibrations over a simplicial set: definition

The left fibrations over a small simplicial set `S` form a simplicial category, with the complexes
of maps over `S` as mapping complexes; `LFib(S)` is its homotopy coherent nerve.  Its functoriality
in `S` and the fibre functors are in `Canon.InfinityFoundations.LeftFibrationCategory`.

## Main definition

* `InfinityFoundations.leftFibrationCategory`: the ∞-category `LFib(S)`.
-/

universe u

open CategoryTheory Simplicial

namespace InfinityFoundations

/-- The ∞-category `LFib(S)`: the homotopy coherent nerve of the simplicial category whose
objects are the left fibrations `X ⟶ S` and whose mapping complex from `X` to `Y` is the complex
`Fun_S(X, Y)` of maps over `S`, the fibre of `Fun(X, Y) ⟶ Fun(X, S)` over `X ⟶ S`.

See more: gepner-haugseng-enriched p.7 ; lurie-htt p.88
Convention: small means belonging to `SSet.{u}`; over a small `S` a left fibration with small fibres is one with total space in `SSet.{u}`, up to isomorphism. -/
noncomputable def leftFibrationCategory (S : SSet.{u}) : SSet.{u + 1} :=
  SSet.LFib.nerve S

end InfinityFoundations

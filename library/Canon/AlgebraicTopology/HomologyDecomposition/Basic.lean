import Canon.Topology.Homotopy.MappingCone
import Canon.Topology.MooreSpace
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Topology.Homotopy.Equiv

open CategoryTheory Set

namespace Topology

/-- Hatcher's construction of a CW complex `X` with `Hₙ(X) ≅ Gₙ` (`n ≥ 1`) from abelian groups
`Gₙ`: `X` is the union of subcomplexes `X₁ ⊆ X₂ ⊆ ⋯`, `X₁` is a Moore space `M(G₁, 1)` and
`Xₙ₊₁` is the mapping cone of a cellular map `hₙ : M(Gₙ₊₁, n) → Xₙ` inducing `0` on `Hₙ`, with
`Xₙ` as its base. The Moore spaces `M(G, n)` with `n > 1` are simply connected, as Hatcher
recommends. Indexing: `stage k = X_{k+1}`, `moore k = M(G_{k+2}, k+1)`, `attach k = h_{k+1}`;
`G 0` is unused. Cellular: `hₙ` maps each skeleton `Mᵐ` into `Xᵐ`. The cells of `Xₙ₊₁` outside `Xₙ`
are not asked to be the cones on those of `M(Gₙ₊₁, n)`: any cell structure of `X` is allowed in
which the `Xₙ` are subcomplexes. All spaces are in `Type`.
See more: Miller, Lectures on Algebraic Topology.
Catalogue: ht-con-cw-complex-x-with-hn-x-gn-built-from-a-sequence-of-abelian-g. -/
structure HomologyDecompositionTower (G : ℕ → AddCommGrpCat.{0}) where
  /-- The total space `X`. -/
  carrier : TopCat.{0}
  /-- The CW structure of `X`. -/
  [cwSpace : CWSpace carrier]
  /-- The stages: `stage k` is the subcomplex `X_{k+1}`. -/
  stage : ℕ → RelCWComplex.Subcomplex (univ : Set carrier)
  monotone_stage : Monotone stage
  iUnion_stage : ⋃ k, (stage k : Set carrier) = univ
  /-- `X₁` is a Moore space `M(G₁, 1)`. -/
  isMooreSpace_stage_zero : IsMooreSpace (G 1) 1 (stage 0)
  /-- The Moore spaces `moore k = M(G_{k+2}, k+1)`. -/
  moore : ℕ → TopCat.{0}
  /-- The CW structures of the Moore spaces. -/
  [cwSpace_moore : ∀ k, CWSpace (moore k)]
  isMooreSpace_moore : ∀ k, IsMooreSpace (G (k + 2)) (k + 1) (moore k)
  /-- The attaching maps `h_{k+1} : M(G_{k+2}, k+1) → X_{k+1}`. -/
  attach : ∀ k, C(moore k, stage k)
  isCellular_attach : ∀ (k m : ℕ), MapsTo (fun x => (attach k x : carrier))
    (RelCWComplex.skeletonLT (univ : Set (moore k)) m)
    (RelCWComplex.skeletonLT (univ : Set carrier) m)
  homology_attach : ∀ k, (TopCat.singularHomology ℤ (k + 1)).map (TopCat.ofHom (attach k)) = 0
  /-- `X_{k+2}` is the mapping cone of `h_{k+1}`. -/
  coneEquiv : ∀ k, (attach k).AttachingMappingCone ≃ₜ stage (k + 1)
  coneEquiv_incl : ∀ k (x : stage k),
    (coneEquiv k (ContinuousMap.AttachingMappingCone.incl (attach k) x) : carrier) = x

attribute [instance] HomologyDecompositionTower.cwSpace HomologyDecompositionTower.cwSpace_moore

/-- A *homology decomposition* of a space `Y`: a CW complex `X` built by
`HomologyDecompositionTower` from the groups `Gₙ = Hₙ(Y; ℤ)`, with a homotopy equivalence
`f : X → Y`. (Hatcher's maps `fₙ = f|Xₙ` then induce `Hᵢ(Xₙ) ≅ Hᵢ(Y)` for `i ≤ n`.)
Original citation: Hatcher, Algebraic Topology.
See more: Dutta, Homology self closeness number and cofibration sequence, arXiv:2305.04089, Definition
3.1.
Catalogue: ht-def-homology-decomposition. -/
structure HomologyDecomposition (Y : Type) [TopologicalSpace Y] where
  /-- The tower `X₁ ⊆ X₂ ⊆ ⋯ ⊆ X` for `Gₙ = Hₙ(Y; ℤ)`. -/
  tower : HomologyDecompositionTower fun n =>
    AddCommGrpCat.of ((TopCat.singularHomology ℤ n).obj (TopCat.of Y))
  /-- The homotopy equivalence `f : X → Y`. -/
  homotopyEquiv : ContinuousMap.HomotopyEquiv tower.carrier Y

end Topology

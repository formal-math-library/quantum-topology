import Canon.AlgebraicTopology.Spectrum.Equivariant.Transfer.TransferMaps.Collapse
import Canon.AlgebraicTopology.Spectrum.Equivariant.Transfer.TransferMaps.Restriction

/-!
# Transfers of equivariant homotopy groups

For a closed subgroup `H` of a compact Lie group `G`, the Wirthmüller map, and the transfers where
it is an isomorphism.

## Main definitions

* `OrthogonalGSpectrum.TransferData`: the choices in the construction.
* `OrthogonalGSpectrum.TransferData.wirthmuller`: the Wirthmüller map.
* `OrthogonalGSpectrum.TransferData.transfer`: the transfer.
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace OrthogonalGSpectrum

open ComplementaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  (I : ModelWithCorners ℝ E M) {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace M G]
  [LieGroup I ∞ G] {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (𝒰 : CoordinateFree.GUniverse G U) (H : Subgroup G)

/-- The choices in the construction of the transfers from a subgroup `H` to a Lie group `G`:
coordinates of the tangent space `L = T_{eH}(G/H)` for an invariant inner product, in which `H` acts
by `ρ`, and a slice. The homotopy groups are computed in the universe `𝒰`, which is complete.

See more: schwede-global-homotopy-theory p.279
See more: schwede-global-homotopy-theory p.280
See more: schwede-global-homotopy-theory p.249
Convention: `G` may be any Lie group and `H` any subgroup, where the source takes a closed subgroup of a compact Lie group, for which there are such choices. -/
structure TransferData where
  complete : 𝒰.IsComplete
  /-- The dimension of `L`. -/
  dim : ℕ
  /-- The action of `H` on `L`. -/
  ρ : H →* Matrix.orthogonalGroup (Fin dim) ℝ
  continuous_ρ : Continuous ρ
  /-- The identification of `L` with the tangent space of `G/H`. -/
  tangent : TangentRepresentation I (CoordinateFreeOrthogonalSpectrum.isometryForm ρ)
  slice : H.Slice tangent

namespace TransferData

variable {I 𝒰 H} [IsTopologicalGroup G] [CompactSpace G] [CompactSpace H]
  (D : TransferData I 𝒰 H) (k : ℤ)

/-- The Wirthmüller map from `π_k^G(G ⋉_H Y)` to `π_k^H(Y ∧ S^L)`: the restriction to `H`, followed
by the map that the collapse `G ⋉_H Y → Y ∧ S^L` induces. The source writes the levels of `G ⋉_H Y`
with the diagonal action of `H`, which changes the collapse by a homotopy; for the action of `H` on
`Y` alone, used here, it is a map of orthogonal `H`-spectra.
See more: Schwede, Global homotopy theory, (3.2.6). -/
def wirthmuller : induction H ⋙ homotopyGroup 𝒰 k ⟶
    sphereSmash D.ρ D.continuous_ρ ⋙ subgroupHomotopyGroup 𝒰 H k :=
  Functor.whiskerLeft (induction H) (restriction 𝒰 H k) ≫
    Functor.whiskerRight (collapse D.slice D.continuous_ρ) (subgroupHomotopyGroup 𝒰 H k)

/-- The external transfer from `π_k^H(Y ∧ S^L)` to `π_k^G(G ⋉_H Y)`, where the Wirthmüller map is an
isomorphism: the involution `-1` of `S^L`, followed by the inverse of the Wirthmüller map.
See more: Schwede, Global homotopy theory, Construction 3.2.17. -/
def externalTransfer (Y : OrthogonalGSpectrum.{0} H) [IsIso ((D.wirthmuller k).app Y)] :
    (subgroupHomotopyGroup 𝒰 H k).obj ((sphereSmash D.ρ D.continuous_ρ).obj Y) ⟶
      (homotopyGroup 𝒰 k).obj ((induction H).obj Y) :=
  (subgroupHomotopyGroup 𝒰 H k).map ((sphereNeg D.ρ D.continuous_ρ).app Y) ≫
    inv ((D.wirthmuller k).app Y)

variable (X : OrthogonalGSpectrum.{0} G) [IsIso ((D.wirthmuller k).app ((restrict H).obj X))]

/-- The dimension shifting transfer from `π_k^H(X ∧ S^L)` to `π_k^G(X)`: the external transfer,
followed by the action map `G ⋉_H X → X`.
See more: Schwede, Global homotopy theory, Construction 3.2.22. -/
def dimensionShiftingTransfer : (subgroupHomotopyGroup 𝒰 H k).obj
    ((sphereSmash D.ρ D.continuous_ρ).obj ((restrict H).obj X)) ⟶ (homotopyGroup 𝒰 k).obj X :=
  D.externalTransfer k ((restrict H).obj X) ≫
    (homotopyGroup 𝒰 k).map ((inductionAdjunction H).counit.app X)

/-- The transfer from `π_k^H(X)` to `π_k^G(X)`: the inclusion of the origin `S^0 → S^L`, followed by
the dimension shifting transfer.
See more: Schwede, Global homotopy theory, Construction 3.2.22. -/
def transfer : (subgroupHomotopyGroup 𝒰 H k).obj ((restrict H).obj X) ⟶
    (homotopyGroup 𝒰 k).obj X :=
  (subgroupHomotopyGroup 𝒰 H k).map ((sphereOrigin D.ρ D.continuous_ρ).app ((restrict H).obj X)) ≫
    D.dimensionShiftingTransfer k X

end TransferData

end OrthogonalGSpectrum

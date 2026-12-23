import Canon.AlgebraicTopology.TQFT.DijkgraafWitten.Basic
import Canon.Algebra.Vertex.Orbifold.Modular
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.LinearAlgebra.Trace

open Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace groupCohomology

variable {G M : Type*} [Group G] [CommGroup M]

/-- The 2-cochain `c_h(g₁, g₂) = α(h, g₁, g₂) α(g₁, g₂, h) / α(g₁, h, g₂)` derived from a
3-cochain `α` and `h ∈ G`: the action of `Y × S¹` on the three-tetrahedron triangulation; a
2-cocycle of the stabilizer `N_h` when `α` is a 3-cocycle.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (8.77), Fig. 22.
Catalogue: qt-con-explicit-formula-for-c-h-via-a-triangulation-of-y-x-s-1. -/
def stabilizerCocycle (α : G → G → G → M) (h : G) (g : G × G) : M :=
  α h g.1 g.2 * α g.1 g.2 h / α g.1 h g.2

/-- The 1-cochain `β_h(g) = β(g, h) β(h, g)⁻¹` on `N_h` induced by a 2-cochain `β`: under the
gauge transformation `α ↦ α · δβ`, `c_h ↦ c_h · δβ_h`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (8.78).
Catalogue: qt-def-induced-gauge-transformation-of-c-h. -/
def stabilizerGaugeCochain (β : G × G → M) (h : G) (g : G) : M :=
  β (g, h) / β (h, g)

/-- `κ` trivialises the family of stabilizer cocycles `c_g`: for every `g` and all `h`, `k` that
commute with `g`, `c_g(h, k) = κ_g(h) κ_g(k) κ_g(h k)⁻¹`. Such phases exist when each `c_g` is a
coboundary on the stabilizer `N_g`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, eq. (8.90).
See more: dijkgraaf-witten-topological-gauge-theories, Equation (6.45).
Catalogue: qt-def-phases-g-h-for-the-abelian-trivial-cocycle-case. -/
def IsTrivializingPhase (c : G → G × G → M) (κ : G → G → M) : Prop :=
  ∀ g h k : G, Commute g h → Commute g k → c g (h, k) = κ g h * κ g k / κ g (h * k)

end groupCohomology

namespace DijkgraafWitten

variable {G : Type*} [Group G]

/-- The 3-torus action `W(g, h, k)`: the product of the values of `α` at the six orderings of
`(g, h, k)`, those at odd permutations inverted. It is the value of the triangulation of
`S¹ × S¹ × S¹` by six simplices at the commuting holonomies `g, h, k`; the formula is stated for
all triples.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, eq. (8.80).
Catalogue: qt-con-action-w-g-h-k-for-the-3-torus. -/
def threeTorusAction {M : Type*} [CommGroup M] (α : G → G → G → M) (g h k : G) : M :=
  α g h k * α h k g * α k g h / (α g k h * α h g k * α k h g)

/-- `Y × S¹` (`Y` the pair of pants) with its gauge-field coordinates: a compact connected
Hausdorff 3-manifold with boundary, oriented and based, with loops `a₁, a₂` (monodromies around two
punctures of `Y`) and `z` (the `S¹` factor) that present `π₁` as `F₂ × ℤ`. The manifold is described
by these data and not as a product, and the product of the pair of pants and the circle has them.
The marking is tied to the source's cycles: `∂M` is exactly three distinct based boundary tori
`T_i`, and `a_i` (with `a₃ = (a₁a₂)⁻¹`) and `z` lie in the image of `π₁(T_i)`. This excludes
non-peripheral bases (e.g. `a₂ ↦ a₂a₁²`) and extra sphere boundary components. Two freedoms
remain: the fibre twists `a_i ↦ a_i zᵏ`, which self-homeomorphisms of `Y × S¹` realise, and
orientation reversal. The orientation is independent of the marking: `P` with `orientation` reversed
has the same carrier, basepoint, loops and boundary tori. The source's `c_h` is read at the
orientation compatible with the marking, the one making `(a_i, z)` a positive basis on each boundary
torus `T_i`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (8.65).
See more: dijkgraaf-witten-topological-gauge-theories, Eq. (6.20).
Catalogue: qt-def-the-function-c-h-associated-to-the-pair-of-pants-times-the-c. -/
structure MarkedPantsTimesCircle where
  /-- The manifold `Y × S¹`. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [connectedSpace : ConnectedSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 3) carrier]
  [isManifold : IsManifold (𝓡∂ 3) ∞ carrier]
  [compactSpace : CompactSpace carrier]
  /-- The orientation, independent of the marking. The source's `c_h` uses the one compatible
  with it (`(a_i, z)` a positive basis on each `T_i`); for the cocycle action the reversed
  orientation gives `c_h⁻¹`. -/
  orientation : HQFT.ManifoldOrientation (𝓡∂ 3) carrier
  /-- The basepoint. -/
  base : carrier
  /-- `(w, n) ↦ w(a₁, a₂) · zⁿ`. -/
  loop : FreeGroup (Fin 2) × Multiplicative ℤ →* FundamentalGroup.Concat carrier base
  bijective_loop : Function.Bijective loop
  /-- The three boundary tori `T_i = (∂Y)_i × S¹`, with tails from the basepoint. -/
  boundary : Fin 3 → BasedBoundaryComponent carrier base
  pairwise_disjoint_boundary :
    Pairwise fun i j => Disjoint (range (boundary i).incl) (range (boundary j).incl)
  iUnion_range_boundary : ⋃ i, range (boundary i).incl = (𝓡∂ 3).boundary carrier
  /-- `a_i` is peripheral in `T_i`: `a₁`, `a₂`, `a₃ = (a₁a₂)⁻¹` loop around the three holes. -/
  loop_mem_range_boundary : ∀ i, loop
    (![FreeGroup.of 0, FreeGroup.of 1, (FreeGroup.of 0 * FreeGroup.of 1)⁻¹] i, 1) ∈
      (boundary i).restrict.range
  /-- `z` is the `S¹` fibre of every `T_i`. -/
  loop_fibre_mem_range_boundary : ∀ i,
    loop (1, Multiplicative.ofAdd 1) ∈ (boundary i).restrict.range

attribute [instance] MarkedPantsTimesCircle.topologicalSpace
  MarkedPantsTimesCircle.connectedSpace MarkedPantsTimesCircle.chartedSpace
  MarkedPantsTimesCircle.isManifold MarkedPantsTimesCircle.compactSpace

instance (P : MarkedPantsTimesCircle.{u}) : T2Space P.carrier := P.t2Space

namespace MarkedPantsTimesCircle

/-- The flat `G`-bundle on `Y × S¹` with monodromies `g₁, g₂` around the punctures and `h` along
`S¹` (`g₁, g₂ ∈ N_h`): the homomorphism `π₁ → G` with `a₁ ↦ g₁`, `a₂ ↦ g₂`, `z ↦ h`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (8.65).
See more: dijkgraaf-witten-topological-gauge-theories, Eq. (6.20).
Catalogue: qt-def-the-function-c-h-associated-to-the-pair-of-pants-times-the-c. -/
def holonomy (P : MarkedPantsTimesCircle.{u}) (h : G)
    (g : Subgroup.centralizer ({h} : Set G) × Subgroup.centralizer ({h} : Set G)) :
    FundamentalGroup.Concat P.carrier P.base →* G :=
  (MonoidHom.noncommCoprod ((Subgroup.centralizer ({h} : Set G)).subtype.comp
      (FreeGroup.lift ![g.1, g.2])) (zpowersHom G h) fun w n =>
    Commute.zpow_right
      (Subgroup.mem_centralizer_singleton_iff.1 (FreeGroup.lift ![g.1, g.2] w).2) n.toAdd).comp
    (MulEquiv.ofBijective P.loop P.bijective_loop).symm.toMonoidHom

end MarkedPantsTimesCircle

/-- The modular invariant (discrete torsion) `σ(g|h) = κ_g(h) κ_h(g)` of commuting `g, h`, built
from trivialising phases `κ` of the stabilizer cocycles; Dijkgraaf's thesis writes it `σ(g|h)`
in (8.92), the `S`-phase of the orbifold blocks (5.52).
See more: dijkgraaf-witten-topological-gauge-theories, Equation (6.47).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, eq. (8.92).
Catalogue: qt-def-discrete-torsion-modular-invariant-sigma-g-h-of-finite-dijkg,
qt-con-invariants-a-g-h-built-from-the-phases. -/
def torusPhase {M : Type*} [CommGroup M] (κ : G → G → M) (g h : G) : M :=
  κ g h * κ h g

end DijkgraafWitten

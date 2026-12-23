import Canon.AlgebraicTopology.CellularHomology.EulerCharacteristic
import Canon.AlgebraicTopology.Spectrum.Equivariant.Wirthmuller
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Module.PUnit
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

open CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff Matrix

universe u

local notation "𝕊" n:max => OnePoint (Fin n → ℝ)
local notation:35 A " ∧ₛ[" a ", " b "] " B =>
  Quotient (TopCat.kSmashSetoid (X := TopCat.of A) (Y := TopCat.of B) a b)

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Hm : Type*} [TopologicalSpace Hm]
  (I : ModelWithCorners ℝ E Hm) {B : Type u} [TopologicalSpace B] [ChartedSpace Hm B]
  {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The normal space `ν_b = V - (di)(T_b B)` of `i : B → V` at `b`: the orthogonal complement in
`V` of the image of the tangent space `T_b B` under the differential of `i`.
See more: Schwede, Global homotopy theory, p. 306, prose.
Catalogue: ht-def-wide-smooth-k-equivariant-embedding. -/
def euclideanNormalSpace (i : B → V) (b : B) : Submodule ℝ V :=
  (Submodule.span ℝ (Set.range fun w : TangentSpace I b => (mfderiv I 𝓘(ℝ, V) i b w : V)))ᗮ

variable (B) in
/-- A wide smooth `K`-equivariant embedding `i : B → V` of a closed smooth `K`-manifold `B` into an
orthogonal `K`-representation `ρ`: a smooth immersion that is a topological embedding and
`K`-equivariant, such that `(b, v) ↦ i(b) + v` is injective on the unit disc bundle `D(ν)`.
See more: Schwede, Global homotopy theory, p. 306, prose.
Catalogue: ht-def-wide-smooth-k-equivariant-embedding. -/
structure WideEmbedding (K : Type*) [Group K] [MulAction K B] [IsManifold I ∞ B] [CompactSpace B]
    [BoundarylessManifold I B] [FiniteDimensional ℝ V] (ρ : K →* (V ≃ₗᵢ[ℝ] V)) where
  toFun : B → V
  contMDiff : ContMDiff I 𝓘(ℝ, V) ∞ toFun
  injective_mfderiv : ∀ b, Function.Injective (mfderiv I 𝓘(ℝ, V) toFun b)
  isEmbedding : Topology.IsEmbedding toFun
  map_smul : ∀ (k : K) (b : B), toFun (k • b) = ρ k (toFun b)
  injOn_disc : ∀ (b b' : B) (v v' : V), v ∈ euclideanNormalSpace I toFun b →
    v' ∈ euclideanNormalSpace I toFun b' →
    ‖v‖ ≤ 1 → ‖v'‖ ≤ 1 → toFun b + v = toFun b' + v' → b = b' ∧ v = v'

variable {I} {K : Type*} [Group K] [MulAction K B] [IsManifold I ∞ B] [CompactSpace B]
  [BoundarylessManifold I B] [FiniteDimensional ℝ V] {ρ : K →* (V ≃ₗᵢ[ℝ] V)}

open Classical in
/-- The Thom–Pontryagin collapse map `c_B : S^V → S^V ∧ B₊` (`B₊ = B ⊕ ∗`): a point `i(b) + v`,
`v ∈ ν_b`, `|v| < 1`, goes to `(v/(1 - |v|)) ∧ b`; points outside the open tube and `∞` go to `∗`.
See more: Schwede, Global homotopy theory, equation (3.4.1), p. 306.
Catalogue: ht-con-thom-pontryagin-collapse-map. -/
def WideEmbedding.collapse (e : WideEmbedding I B K ρ) :
    OnePoint V →
      (OnePoint V ∧ₛ[(OnePoint.infty : OnePoint V), (Sum.inr () : B ⊕ Unit)] (B ⊕ Unit)) :=
  fun x => x.elim (Quotient.mk _ (OnePoint.infty, Sum.inr ())) fun x =>
    if h : ∃ p : B × V, p.2 ∈ euclideanNormalSpace I e.toFun p.1 ∧ ‖p.2‖ < 1 ∧
        x = e.toFun p.1 + p.2 then
      Quotient.mk _ ((((1 - ‖h.choose.2‖)⁻¹ • h.choose.2 : V) : OnePoint V), Sum.inl h.choose.1)
    else Quotient.mk _ (OnePoint.infty, Sum.inr ())

end Manifold

/-- A `G`-ENR: a `G`-space `X` with an equivariant continuous `s : X → ℝⁿ` into a `G`-invariant open
`U` of a finite-dimensional representation `ρ` (continuous in `(g, v)`) and an equivariant
continuous retraction `r : U → X`, defined on `U` only, with `r ∘ s = id`; so `s` is a
`G`-homeomorphism of `X` onto the `G`-retract `s(X)` of `U` (`X = ∅` is the retract `∅` of `U = ∅`).
See more: Schwede, Global homotopy theory, Example 4.2.8 (ii), unnumbered definition.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §4, unnumbered (prose
definition).
Catalogue: ht-def-g-enr-equivariant-euclidean-neighborhood-retract. -/
def IsGENR (G X : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] :
    Prop :=
  ∃ (n : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℝ) (U : Set (Fin n → ℝ))
    (hU : ∀ g, ∀ v ∈ U, (ρ g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v ∈ U)
    (s : X → Fin n → ℝ) (hs : ∀ x, s x ∈ U) (r : U → X),
    (Continuous fun p : G × (Fin n → ℝ) => (ρ p.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ p.2) ∧
    IsOpen U ∧ Continuous s ∧ Continuous r ∧ (∀ x, r ⟨s x, hs x⟩ = x) ∧
    (∀ g x, s (g • x) = (ρ g : Matrix (Fin n) (Fin n) ℝ) *ᵥ s x) ∧
    ∀ g (v : U), r ⟨_, hU g v v.2⟩ = g • r v

/-- The internal Euler characteristic `χ^#(M) = χ(M̄) - χ(δM)`, `δM = M̄ - M`, of a subset `M` of a
space `Q` (Schwede: `Q = K\B`, `M` a component of an orbit type manifold `K\B_(L)`), with `χ` the
integral-homology Euler characteristic `TopCat.integralHomologyEulerChar` (a `finsum`: `0` if
infinitely many ranks are nonzero, which never happens for the finite complexes `M̄`, `δM`).
See more: Schwede, Global homotopy theory, Construction 3.4.4.
Catalogue: ht-con-internal-euler-characteristic. -/
def Set.internalEulerChar {Q : Type} [TopologicalSpace Q] (M : Set Q) : ℤ :=
  TopCat.integralHomologyEulerChar (TopCat.of (closure M)) -
    TopCat.integralHomologyEulerChar (TopCat.of ↥(closure M \ M))

/-- The double coset space `K\G/H`: the quotient of `G/H` by the left translation action of `K`,
with the quotient topology of `G/H` (itself the quotient topology of `G`).
See more: Schwede, Global homotopy theory, p. 310-311, prose.
Catalogue: ht-def-double-coset-space. -/
abbrev Subgroup.DoubleCosetSpace {G : Type*} [Group G] (K H : Subgroup G) : Type _ :=
  MulAction.orbitRel.Quotient K (G ⧸ H)

namespace OrthogonalGSpectrum

variable {G : Type} [Group G] [TopologicalSpace G] (U : Type) [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] (ρU : G →* (U ≃ₗᵢ[ℝ] U))

/-- Auxiliary: the carrier `π₀^G(𝕊)` over an arbitrary inner product space `U` with an arbitrary
isometric `G`-action `ρU` (not tied to `G`: `U = 0` is allowed).
See more: Schwede, Global homotopy theory, p. 304, prose (auxiliary; the printed notion is
`OrthogonalGSpectrum.CompleteBurnsideRing`).
Catalogue: ht-def-burnside-ring-3. -/
abbrev BurnsideRing (S : SuspensionSpectrum.{0} (G := G) Unit) : Type :=
  S.spectrum.stableHomotopyGroupZero U ρU

/-- The Burnside ring `A(G) = π₀^G(𝕊)`: the `0`th equivariant stable homotopy group of the sphere
spectrum `𝕊 = Σ^∞_+ ∗` (given as the suspension spectrum `S` of the point), over a complete
`G`-universe `𝒰` on `U` (countably infinite dimension, continuous action, the union of its
finite-dimensional sub-representations, each of them infinitely often, and every
finite-dimensional continuous orthogonal `G`-representation embedded). Elements are classes of
based `G`-maps `S^V → 𝕊(V)`, `V ∈ s(U)`. The source's regime, `G` a compact Lie group of positive
dimension, is carried by users: here `G` is any topological group. Only the carrier set is
realised: the abelian group law and the ring structure of `π₀^G(𝕊)` are not defined.
Not claimed: independence of the choice of the complete universe.
See more: Schwede, Global homotopy theory, p. 304, prose.
Catalogue: ht-def-burnside-ring-3. -/
abbrev CompleteBurnsideRing (𝒰 : CoordinateFree.GUniverse G U) (_h𝒰 : 𝒰.IsComplete)
    (S : SuspensionSpectrum.{0} (G := G) Unit) : Type :=
  S.spectrum.stableHomotopyGroupZero U 𝒰.act

end OrthogonalGSpectrum

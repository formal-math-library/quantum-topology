/-
The Liouville measure of Goldman's form on conjugacy classes of representations.
-/
import Canon.AlgebraicGeometry.CharacterVariety.OutAction
import Canon.Goldman.CupPairing
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# The Liouville measure of the Goldman pairing

For a group `π`, a real Lie group `G`, an invariant form `B` on the Lie algebra and a 2-chain `c`
of the bar complex of `π`, the Goldman pairing is a 2-form on the space of conjugacy classes of
representations wherever this space is smooth, or an orbifold, with tangent spaces `H¹(π; 𝔤_φ)`.
Its Liouville measure is described here by its values on the classes of smoothly parametrised
families of representations, so that no manifold structure has to be chosen.

## Main definitions

* `Goldman.homConjTopology π G`: the quotient topology on `Hom(π, G)/G`.
* `Goldman.centralLocus π G`: representations whose centraliser is the centre of `G`.
* `Goldman.pairingDensity I B c ρ x`: the density of the pairing in a parametrisation.
* `Goldman.IsLiouvilleMeasure I B c U ν`: `ν` is the Liouville measure of the classes of `U`,
  extended by zero.
-/

open MeasureTheory
open CharacterVariety (HomConj)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Goldman

/-- The quotient topology on the conjugacy classes `Hom(π, G)/G` of representations, from the
topology of pointwise convergence on the representations: a set of classes is open when the
representations in these classes form an open set. For the fundamental group of a compact connected
manifold and a compact group it makes `Hom(π, G)/G` homeomorphic to the moduli space of flat
connections, each in the class of its holonomy
(`FlatConnection.GaugeModuli.exists_homeomorph_homConj`). For a closed surface group and a compact
Hausdorff group `G`, the values at the generators make it a closed subspace of the space of orbits
of `G` on the `2g`-tuples of its elements (`Goldman.isClosedEmbedding_toOrbit`).

See more: pickrell-xia-ergodicity-mapping-class p.1
See more: goldman-symplectic-nature p.2
Convention: `π` is discrete, so pointwise convergence is the compact-open topology. -/
@[reducible]
def homConjTopology (π G : Type*) [Group π] [Group G] [TopologicalSpace G] :
    TopologicalSpace (HomConj π G) :=
  TopologicalSpace.coinduced HomConj.mk (homTopology π G)

/-- The representations of `π` in `G` whose centraliser in `G` is the centre of `G`
(`Checks.CentralLocus.mem_centralLocus_iff_centralizer`): an element of `G` that fixes such a
representation under conjugation is central. For the group of a closed surface of genus at least two
and a compact connected `G` their classes carry the Lebesgue class of the nonsingular points, those
with minimal infinitesimal centraliser: `Goldman.isLiouvilleMeasure_centralLocus_iff`.

See more: pickrell-xia-ergodicity-mapping-class p.1
See more: goldman-symplectic-nature p.9
Convention: the centraliser is taken in `G` itself, so disconnected centralisers are seen. -/
def centralLocus (π G : Type*) [Group π] [Group G] : Set (π →* G) :=
  {φ | ∀ h : G, (MulAut.conj h).toMonoidHom.comp φ = φ → h ∈ Subgroup.center G}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {π : Type} [Group π]

/-- The density `√|det (ω (τ i, τ j))|` of the pairing `ω` of the chain `c` and the form `B` at the
parameter `x` of a family `ρ` of representations, `τ i` being the velocity of the family in the
`i`-th coordinate direction. Where the pairing is symplectic, at a smooth family with `2m`
parameters, it is the density of the volume `|ω ^ m / m!|`, `ω` being the two-form on the parameters
that pairs the velocities in two directions: `Checks.LiouvilleVolume.exists_form_pairingDensity_eq`.

See more: standard textbooks
Convention: velocities are translated to the identity from the right, as in `Goldman.velocity`. -/
def pairingDensity (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (c : π × π →₀ ℤ) {n : ℕ}
    (ρ : EuclideanSpace ℝ (Fin n) → (π →* G)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt |(Matrix.of fun i j : Fin n => cupPairing I B (ρ x) c
    (velocity I fun t : ℝ => ρ (x + t • EuclideanSpace.single i 1))
    (velocity I fun t : ℝ => ρ (x + t • EuclideanSpace.single j 1))).det|

/-- The pairing of `c` and `B` is a symplectic form on `H¹(π; 𝔤_φ)`: on cocycles it is
alternating, and a cocycle pairs to zero with all cocycles exactly when it is a coboundary. -/
def IsSymplecticPairingAt (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (c : π × π →₀ ℤ)
    (φ : π →* G) : Prop :=
  ∀ u : groupCohomology.cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp φ)),
    cupPairing I B φ c u u = 0 ∧
    ((∀ v : groupCohomology.cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp φ)),
        cupPairing I B φ c u v = 0) ↔
      ∃ X, ∀ γ, u γ = LieGroup.adRepresentation I G (φ γ) X - X)

/-- The classes of `U` are covered by countably many measurable parametrised pieces: a piece is
the set of classes of a measurable part `A k` of the parameters of a smooth family in `U`, with
pairwise different classes, over an open set of `ℝ^(n k)`, `n k` being the dimension of
`H¹(π; 𝔤_φ)` at each member `φ` of the family. -/
def IsCoveredByParametrizations (U : Set (π →* G)) : Prop :=
  letI : TopologicalSpace (HomConj π G) := homConjTopology π G
  letI : MeasurableSpace (HomConj π G) := borel (HomConj π G)
  ∃ (n : ℕ → ℕ) (V A : ∀ k, Set (EuclideanSpace ℝ (Fin (n k))))
    (ρ : ∀ k, EuclideanSpace ℝ (Fin (n k)) → (π →* G)),
    (∀ k, IsOpen (V k) ∧
      (∀ γ : π, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n k))) I ∞ (fun x => ρ k x γ) (V k)) ∧
      (∀ x ∈ V k, ρ k x ∈ U ∧ Module.finrank ℝ
        (groupCohomology.H1 (Rep.of ((LieGroup.adRepresentation I G).comp (ρ k x)))) = n k) ∧
      A k ⊆ V k ∧ MeasurableSet (A k) ∧ Set.InjOn (fun x => HomConj.mk (ρ k x)) (A k) ∧
      MeasurableSet ((fun x => HomConj.mk (ρ k x)) '' A k)) ∧
    HomConj.mk '' U ⊆ ⋃ k, (fun x => HomConj.mk (ρ k x)) '' A k

/-- The Borel measure `ν` on `Hom(π, G)/G` is the Liouville measure of the pairing of `c` and `B`
on the classes of the set `U` of representations, extended by zero.  It is the volume `σ ^ m / m!`
of the symplectic form `σ` that the pairing gives on the manifold of these classes
(`Checks.LiouvilleMeasure.isLiouvilleMeasure_iff_symplecticVolume`).

* At each member `φ` of `U` the pairing is a symplectic form on `H¹(π; 𝔤_φ)`.
* The classes outside the image of `U` have measure zero.
* Let `ρ` be a smooth family in `U` over an open `V ⊆ ℝⁿ`, `n` the dimension of `H¹(π; 𝔤_φ)` at
  each member, and `A` a measurable part of `V` on which the classes are pairwise different.
  The classes of `A` have as measure the integral over `A` of `√|det (ω (τ i, τ j))|`.
* Countably many such parts `A`, with measurable sets of classes, cover the classes of `U`.

So no other measure satisfies them.  In charts of a smooth stratum this is `|ω ^ m / m!|`; at an
orbifold point it is the volume computed in orbifold charts.

See more: goldman-symplectic-nature p.2
See more: pickrell-xia-ergodicity-mapping-class p.1
See more: cmr-perturbative-quantum-gauge p.109
Convention: `√|det ω_ij|` is `|ω^m/m!|`; wider than the source (symmetric invariant nondegenerate `B`, surface cycle `c`, smooth `U`): any `B`, `c`, `U` with pairing symplectic on `H¹` along `U` (so `dim H¹ < ∞`) and classes covered by countably many parametrisations, so `ν` is unique; `π : Type`. -/
def IsLiouvilleMeasure [FiniteDimensional ℝ E] (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (c : π × π →₀ ℤ) (U : Set (π →* G))
    (ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
      @Measure (HomConj π G) (borel (HomConj π G))) : Prop :=
  (∀ φ ∈ U, IsSymplecticPairingAt I B c φ) ∧
    ν (HomConj.mk '' U)ᶜ = 0 ∧
    (∀ (n : ℕ) (V : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → (π →* G)),
      IsOpen V →
      (∀ γ : π, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ (fun x => ρ x γ) V) →
      (∀ x ∈ V, ρ x ∈ U ∧ Module.finrank ℝ
        (groupCohomology.H1 (Rep.of ((LieGroup.adRepresentation I G).comp (ρ x)))) = n) →
      ∀ A ⊆ V, MeasurableSet A → Set.InjOn (fun x => HomConj.mk (ρ x)) A →
        ν ((fun x => HomConj.mk (ρ x)) '' A) =
          ∫⁻ x in A, ENNReal.ofReal (pairingDensity I B c ρ x)) ∧
    IsCoveredByParametrizations I U

end Goldman

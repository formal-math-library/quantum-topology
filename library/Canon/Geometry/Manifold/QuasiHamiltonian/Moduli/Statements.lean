/-
Moduli of flat connections as reductions of fusion products of doubles and conjugacy classes.
-/
import Canon.Geometry.Manifold.FlatConnection.AtiyahBottGoldmanForm
import Canon.Geometry.Manifold.FlatConnection.BoundaryHolonomyModuli
import Canon.Geometry.Manifold.FlatConnection.GaugeModuli
import Canon.Geometry.Manifold.QuasiHamiltonian.Moduli
import Canon.Geometry.Manifold.RegularValueOn
import Canon.Goldman.LiouvilleMeasure
import Canon.Goldman.RelativeFundamentalCycle
import Canon.Surface.CompactOriented
import Canon.Surface.StandardGenerators

/-!
# Moduli spaces of flat connections as quasi-Hamiltonian reductions

* `LieGroup.moduliOfFlatConnections_eq_reducedSpace`: the fusion product of fused doubles and
  conjugacy classes reduces at `1` to the moduli space of flat connections on a surface, with the
  form of Atiyah, Bott and Goldman.
-/

open scoped Manifold ContDiff commutatorElement

universe u

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G] [ConnectedSpace G]

/-- **Moduli of flat connections as quasi-Hamiltonian reductions.** For a compact oriented
surface `S` of genus `g` with `r` boundary circles and conjugacy classes of `κ j`, the product of
`g` fused doubles and the classes, with the diagonal conjugation and the moment map
`∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ`, is quasi-Hamiltonian. Its reduced space at `1` is the moduli space of the flat
connections on `S` with holonomies in the classes along the boundary, by the holonomies along
standard generators, which exist; the holonomy also identifies this space with the classes of
homomorphisms. If `1` is a regular value the reduced space is a symplectic orbifold whose form comes
from the restriction of the two-form; in every chart the velocities of the holonomies give an
isomorphism with parabolic cohomology that carries this form to the cup product on the relative
fundamental class, paired by `(·, ·)`.

Catalogue: qt-thm-w-moduli-of-flat-connections-as-quasi-hamiltonian
First proved or stated (we believe): Alekseev, Malkin, Meinrenken (1998), Lie group valued moment maps [quasi-Hamiltonian reduction]; Goldman (1984), The symplectic nature of fundamental groups of surfaces [cup product description, closed surfaces]; Guruprasad, Huebschmann, Jeffrey, Weinstein (1997), Group systems, groupoids, and moduli spaces of parabolic bundles [cup product description, surfaces with boundary].
See more: ganev-jordan-safronov p.3
See more: amm-lie-group-valued p.19
Convention: the form of the moduli space is read through holonomy, loops composed first loop first; generating fields are velocities of `exp (t ξ) • x`. -/
theorem moduliOfFlatConnections_eq_reducedSpace (m : OrthogonalStructure I G)
    (_hm : ∀ X, X ≠ 0 → 0 < m.form X X) {g r : ℕ} (κ : Fin r → G)
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (σ : Surface.CompactOriented S g r) (x : S) :
    (∃ (a b : Fin g → FundamentalGroup.Concat S x) (ℓ : Fin r → FundamentalGroup.Concat S x),
      Surface.IsStandardGeneratorSystem σ.orientation x a b ℓ) ∧
    ∀ (a b : Fin g → FundamentalGroup.Concat S x) (ℓ : Fin r → FundamentalGroup.Concat S x),
      Surface.IsStandardGeneratorSystem σ.orientation x a b ℓ →
      (∃ z, Goldman.IsRelativeFundamentalGroupCycle σ.orientation x ℓ z) ∧
      let P := (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))
      letI : MulAction G P := MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
      let Φ : P → G := fun p =>
        (List.ofFn fun i => ⁅(p.1 i).1, (p.1 i).2⁆).prod * (List.ofFn fun j => (p.2 j).1).prod
      ∃ (k : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) P) (_ : IsManifold (𝓡 k) ∞ P)
        (ν : (p : P) → TangentSpace (𝓡 k) p [⋀^Fin 2]→L[ℝ] ℝ),
        m.IsSurfaceFusionForm (𝓡 k) ν ∧ IsQuasiHamiltonian (𝓡 k) m ν Φ ∧
        letI := Goldman.homConjTopology (FundamentalGroup.Concat S x) G
        let C : Fin r → ConjClasses G := fun j => ConjClasses.mk (κ j)
        let 𝓜 := FlatConnection.boundaryGaugeModuli.{u} (𝓡∂ 2) I ℓ C
        ∃ (e : reducedSpace Φ 1 ≃ₜ 𝓜) (hol : 𝓜 ≃ₜ FlatConnection.boundaryHolonomyModuli ℓ C),
          (∀ (p : {p : P // Φ p = 1}) (φ : FundamentalGroup.Concat S x →* G),
            (∀ i, φ (a i) = (p.1.1 i).1 ∧ φ (b i) = (p.1.1 i).2) →
            (∀ j, φ (ℓ j) = (p.1.2 j).1) → (e (Quotient.mk _ p)).1.HasHolonomy x φ) ∧
          (∀ A φ, A.1.HasHolonomy x φ ↔ (hol A).1 = CharacterVariety.HomConj.mk φ) ∧
          (Manifold.IsRegularValueOn (𝓡 k) I Φ 1 Set.univ →
            ∃ (n : ℕ) (A : SymplecticOrbifoldAtlas n (reducedSpace Φ 1)),
              IsReducedAtlas (𝓡 k) Φ 1 ν A ∧
              ∀ z, Goldman.IsRelativeFundamentalGroupCycle σ.orientation x ℓ z →
                Goldman.IsAtiyahBottGoldmanAtlas I A m a b ℓ z (hol ∘ e)) := sorry

end LieGroup

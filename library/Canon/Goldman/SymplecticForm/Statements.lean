/-
Goldman's symplectic form on the smooth part of the character variety of a closed surface group.
-/
import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Canon.Goldman.CupPairing
import Canon.Goldman.TangentIdentification
import Canon.Surface.Basic
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Goldman's symplectic form

The fundamental group is `(FundamentalGroup S x)ᵐᵒᵖ`, in which a product of loops runs through
the first factor first.  The statement covers every manifold that is the smooth quotient of an
invariant open set of representations whose infinitesimal centraliser is the centre of the Lie
algebra.
-/

open scoped Manifold ContDiff Topology
open groupCohomology

noncomputable section

universe u

namespace Goldman

/-- **Goldman's symplectic form.**  Let `S` be a closed connected oriented surface of genus
`g ≥ 1`, `π` its fundamental group, `G` a second countable Lie group and `B` a symmetric
nondegenerate `Ad`-invariant form on its Lie algebra `𝔤`.  Let `W` be the set of representations
`φ` of `π` in `G` whose infinitesimal centraliser, the vectors fixed by every `Ad (φ γ)`, is the
centre of `𝔤`.

* `W` is invariant under conjugation, open, and made of smooth points of `Hom(π, G)`.
* An invariant open part of `W` on which `G ⧸ Z(G)` acts freely and properly has a manifold as
  smooth quotient.
* For every invariant open part `U` of `W` with a manifold `M` as smooth quotient there is the
  tangent identification `Θ φ` of `H¹(π; 𝔤_φ)` with the tangent space of `M` at the class of `φ`,
  through velocities of curves.  There is a symplectic form on `M`, a smooth closed nondegenerate
  alternating 2-form, whose value on the classes of two cocycles `u` and `v` at `φ` is
  `⟨B_* (u ∪ v), [S]⟩`, evaluated on any cycle that represents the fundamental class.

Catalogue: qt-thm-w-goldman-s-symplectic-form-on-the-smooth-part-of
Convention: `π` has the product that runs through the first loop first; tangent vectors of representations are translated to the identity from the right; `M` is Hausdorff.
First proved or stated (we believe): Atiyah, Bott (1983), The Yang–Mills equations over Riemann surfaces (compact groups); Goldman (1984), The symplectic nature of fundamental groups of surfaces (general case). -/
theorem symplecticForm_characterVariety
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ)
    (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) (x : S)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type u} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hsymm : B.IsSymm) (hnondeg : B.Nondegenerate)
    (hinv : ∀ (h : G) X Y, B (LieGroup.adRepresentation 𝓘(ℝ, E) G h X)
      (LieGroup.adRepresentation 𝓘(ℝ, E) G h Y) = B X Y) :
    let W : Set ((FundamentalGroup S x)ᵐᵒᵖ →* G) := {φ | ∀ X : GroupLieAlgebra 𝓘(ℝ, E) G,
      (∀ γ, LieGroup.adRepresentation 𝓘(ℝ, E) G (φ γ) X = X) ↔
        X ∈ LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
    ((∀ (h : G), ∀ φ ∈ W, (MulAut.conj h).toMonoidHom.comp φ ∈ W) ∧
      IsOpen[homTopology (FundamentalGroup S x)ᵐᵒᵖ G] W ∧
      ∀ φ ∈ W, IsSmoothPoint 𝓘(ℝ, E) φ) ∧
    (∀ U ⊆ W, IsOpen[homTopology (FundamentalGroup S x)ᵐᵒᵖ G] U →
      (∀ (h : G), ∀ φ ∈ U, (MulAut.conj h).toMonoidHom.comp φ ∈ U) →
      ActsFreelyProperlyModCenter U →
      ∃ (d : ℕ) (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) M) (_ : IsManifold (𝓡 d) ∞ M) (p : U → M),
        IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p) ∧
    (∃ c, IsFundamentalGroupCycle oS x c) ∧
    ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
      (U : Set ((FundamentalGroup S x)ᵐᵒᵖ →* G)) (p : U → M),
      U ⊆ W → IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p →
      ∃ Θ : ∀ φ : U, H1 (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ.1)) ≃ₗ[ℝ]
          TangentSpace (𝓡 d) (p φ),
        IsTangentIdentification 𝓘(ℝ, E) (𝓡 d) U p Θ ∧
        ∃ σ : SymplecticForm (𝓡 d) M,
          ∀ (φ : U) (c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ),
            IsFundamentalGroupCycle oS x c →
            ∀ u v : cocycles₁ (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ.1)),
              σ.toFun (p φ) ![Θ φ (H1π _ u), Θ φ (H1π _ v)] =
                cupPairing 𝓘(ℝ, E) B φ.1 c u v :=
  sorry

end Goldman

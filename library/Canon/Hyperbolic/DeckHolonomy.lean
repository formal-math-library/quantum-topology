/-
The holonomy of a hyperbolic mapping torus on the deck group of the universal cover of the fibre.
-/
import Canon.Hyperbolic.FibreHolonomy
import Canon.Hyperbolic.PeripheralDeck
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Matrix

/-!
# The fibre holonomy on the deck group

Let `p : E → S` be a universal covering of the fibre with deck group `G`.  Then `E × ℝ` is the
universal cover of the mapping torus, and a complete hyperbolic structure of the mapping torus
has a developing map `E × ℝ → H³`, equivariant for a homomorphism of the deck transformations
into `PSL(2, ℂ)`.  Its restriction to `G` is the holonomy of the fibre, defined up to
conjugation.  The injective homomorphisms of `G` to `PSL(2, ℂ)` that send the elements of the
peripheral subgroups to parabolics form a space with the topology of pointwise convergence, in
which the Fuchsian ones single out components.

## Main definitions

* `Hyperbolic.IsDeckHolonomy o φ hp r`: `r` is the holonomy of the fibre on the deck group.
* `Hyperbolic.IsInFuchsianComponent hp r`: `r` is in the component of a Fuchsian homomorphism,
  among the injective homomorphisms for which the peripheral subgroups are parabolic.
-/

open scoped Manifold MatrixGroups

universe u

namespace Hyperbolic

/-- The homomorphism `r` on the deck group `G` of the universal cover `p : E → S` of the fibre is
a *holonomy of the fibre* of the hyperbolic mapping torus of `φ`: a complete hyperbolic structure
`K` of the mapping torus that induces the orientation has a developing map `D : E × ℝ → H³`, a
lift through the projection of `K` of the covering `(x, t) ↦ [p x, t]`, such that every deck
transformation `g` of the fibre satisfies `D (g • x, t) = r g (D (x, t))`, with `r g` in the group
of `K`.  So `r` is the restriction of the holonomy of the structure to the group of the fibre.

See more: bonahon-liu-quantum-teichmuller-representations p.33 ; entries p.9101
Convention: wider than the source (`S` of finite type, χ < 0, φ aperiodic): any surface and φ with a complete hyperbolic mapping torus, given as an orbit space of `H³`; a developing map is a lift through its projection (another lift conjugates `r`); the fibre's group is the deck group of its universal cover. -/
def IsDeckHolonomy {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) 1 S] {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E]
    {G : Type*} [Group G] [MulAction G E] {p : E → S} (o : Manifold.Orientation 𝓘(ℝ, ℂ) S)
    (φ : S ≃ₜ S) (_hp : IsQuotientCoveringMap p G)
    (r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) : Prop :=
  ∃ (K : CompleteStructure (MappingTorusB φ)) (D : C(E × ℝ, UpperHalfSpace)),
    IsOrientedFor o φ K ∧ (∀ (x : E) (t : ℝ), K.proj (D (x, t)) = MappingTorusB.mk φ (p x, t)) ∧
      ∀ g : G, pslIsometry (r g) ∈ K.Γ ∧
        ∀ (x : E) (t : ℝ), D (g • x, t) = pslIsometry (r g) (D (x, t))

/-- Let `G` be the fundamental group of the punctured surface `S`, as the deck group of the
universal cover `p : E → S`.  The homomorphism `r : G → PSL(2, ℂ)` is in the *component of a
Fuchsian homomorphism*: among the injective homomorphisms that send the elements of the peripheral
subgroups, other than `1`, to parabolics, with pointwise convergence, it is in the connected
component of one with discrete image in `PSL(2, ℝ)`.

See more: bonahon-liu-quantum-teichmuller-representations p.34
Convention: `S` may be any space with a universal cover, the source's being a punctured surface; the source names the injective homomorphisms alone, while its argument uses that their peripheral subgroups are parabolic, as asked here. -/
def IsInFuchsianComponent {S : Type*} [TopologicalSpace S] {E : Type*} [TopologicalSpace E]
    [SimplyConnectedSpace E] {G : Type*} [Group G] [MulAction G E] {p : E → S}
    (hp : IsQuotientCoveringMap p G) (r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    Prop :=
  ∃ r₁ : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
    Function.Injective r₁ ∧ DiscreteTopology r₁.range ∧
    (∀ g : G, ∃ M : SL(2, ℝ),
      (Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) M :
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r₁ g) ∧
    (⇑r : G → Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ connectedComponentIn
      {f | ∃ s : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
        Function.Injective s ∧
          (∀ g : G, IsPeripheralDeck hp g → g ≠ 1 → ∀ M : SL(2, ℂ),
            (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = s g →
              (Matrix.SpecialLinearGroup.toGL M).IsParabolic) ∧ ⇑s = f} ⇑r₁

end Hyperbolic

import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.Connected
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Algebra.TopologicallyNilpotent
import Mathlib.Topology.LocallyConstant.Algebra

universe u

open CategoryTheory Opposite

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} (R₀ : R.Pi0Ring) (p : ℕ)
  [Fact p.Prime]

namespace PDivisibleGroupCat

/-- A *short exact sequence* `0 → G₁ →f G →g G₂ → 0` of p-divisible groups over `R`. The square
`(f, g)` with zero corner satisfies condition (1) of EC2 Proposition 2.4.8: it is a pullback, so
`f` is injective with image `ker g` on points, and `g` is a strict epimorphism. The nullhomotopy of
`g ∘ f` is the equation `g ∘ f = 0`.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 2.4.9.
Catalogue: ht-def-short-exact-sequence. -/
structure IsShortExact {G₁ G G₂ : PDivisibleGroupCat R₀ p} (f : G₁ ⟶ G) (g : G ⟶ G₂) :
    Prop where
  /-- `G₁(A) → G(A)` is injective. -/
  injective (A : CommAlgCat.{u} R₀.ring) : Function.Injective (f.hom.app A).hom
  /-- The image of `G₁(A) → G(A)` is the kernel of `G(A) → G₂(A)`. -/
  exact (A : CommAlgCat.{u} R₀.ring) : Function.Exact (f.hom.app A).hom (g.hom.app A).hom
  /-- `g` is a strict epimorphism of p-divisible groups. -/
  isStrictEpimorphism : IsStrictEpimorphism R₀ p g

end PDivisibleGroupCat

/-- The *constant sheaf* `M̲` with value the abelian group `M`: on a `π₀R`-algebra `A`, the group
of locally constant functions `|Spec A| → M` under pointwise addition; a map `A → B` acts by
precomposition with `Spec B → Spec A`. It is the flat, étale or Zariski sheafification of the
constant presheaf `M`.
See more: Lurie, Elliptic Cohomology II: Orientations, Example 2.5.7.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Construction 2.7.5.
Catalogue: ht-con-constant-sheaf. -/
def constantSheaf (M : Type u) [AddCommGroup M] : CommAlgCat.{u} R₀.ring ⥤ AddCommGrpCat.{u} where
  obj A := AddCommGrpCat.of (LocallyConstant (PrimeSpectrum A) M)
  map f := AddCommGrpCat.ofHom (LocallyConstant.comapAddMonoidHom
    ⟨PrimeSpectrum.comap f.hom.toRingHom, PrimeSpectrum.continuous_comap _⟩)
  map_id A := by
    ext φ x
    exact congrArg φ (PrimeSpectrum.ext (Ideal.ext fun _ => Iff.rfl))
  map_comp f g := by
    ext φ x
    exact congrArg φ (PrimeSpectrum.ext (Ideal.ext fun _ => Iff.rfl))

namespace PDivisibleGroupCat

/-- A p-divisible group `G` over `R` is *étale*: its `p`-torsion `G[p] : A ↦ Hom(ℤ/p, G(A))` is
corepresented by an étale `π₀R`-algebra (condition (3) of EC2 Proposition 2.5.2).
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 2.5.3.
Catalogue: ht-def-tale-p-divisible-group. -/
def IsEtale (G : PDivisibleGroupCat R₀ p) : Prop :=
  ∃ B : CommAlgCat.{u} R₀.ring, Algebra.Etale R₀.ring B ∧
    Nonempty (torsion R₀ G.obj (ULift.{u} (ZMod p)) ⋙ forget AddCommGrpCat ≅ coyoneda.obj (op B))

end PDivisibleGroupCat

/-- `BT^p_ét(R)`: the full subcategory of `BT^p(R)` spanned by the étale p-divisible groups.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 2.5.3.
Catalogue: ht-con-category-of-tale-p-divisible-groups-bt-p-t-r. -/
abbrev EtalePDivisibleGroupCat : Type (u + 1) :=
  ObjectProperty.FullSubcategory (PDivisibleGroupCat.IsEtale R₀ p)

namespace PDivisibleGroupCat

/-- `0 → G₁ →f G →g G₂ → 0` is a *connected-étale sequence* over the adic `E∞`-ring `A`: `A` is
complete, `p` is topologically nilpotent in `π₀A`, the sequence is short exact, `G₁` is formally
connected and `G₂` is étale. Then `G₁` is the identity component of `G` and `G₂` its étale quotient.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 2.5.1.
See more: Lurie, Survey of elliptic cohomology, p. 31, prose.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 2.5.15.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Remark 1.1.20, unnumbered.
Catalogue: ht-def-connected-tale-sequence-of-a-p-divisible-group. -/
structure IsConnectedEtaleSequence (A : AdicEInfinityRing P) {G₁ G G₂ : PDivisibleGroupCat A.pi0 p}
    (f : G₁ ⟶ G) (g : G ⟶ G₂) : Prop where
  /-- `A` is complete. -/
  isComplete : A.IsComplete
  /-- `p` is topologically nilpotent in `π₀A`. -/
  isTopologicallyNilpotent : IsTopologicallyNilpotent (p : A.pi0.ring)
  /-- The sequence is short exact. -/
  isShortExact : IsShortExact A.pi0 p f g
  /-- `G₁` is formally connected. -/
  isFormallyConnected : IsFormallyConnected p A G₁
  /-- `G₂` is étale. -/
  isEtale : IsEtale A.pi0 p G₂

end PDivisibleGroupCat

end EInfinityRingSpace

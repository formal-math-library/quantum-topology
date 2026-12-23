import Canon.AlgebraicTopology.Localization.Cellular
import Mathlib.GroupTheory.Nilpotent

universe u v

open CategoryTheory

namespace Group

/-- A group `G` is *uniquely `q`-divisible* if the `q`-th power function `G → G`, `g ↦ g ^ q`,
is a bijection: every element has exactly one `q`-th root. A standard treatment takes `q` prime.

Original citation: May, Ponto, More Concise Algebraic Topology, §5.4.
See more: Christensen–Opie–Rijke–Scoccola, Localization in Homotopy Type Theory, arXiv:1807.04155,
Definition 4.1; Weibel, The K-book, Chapter III.
Catalogue: ht-def-uniquely-divisible-group-at-a-prime-q. -/
def IsUniquelyDivisibleBy (G : Type u) [Group G] (q : ℕ) : Prop :=
  Function.Bijective fun g : G => g ^ q

/-- A group `G` is *T-local*, for a set of primes `T`, if it is nilpotent and uniquely
`q`-divisible for every prime `q ∉ T`. For `T` the set of all primes this is nilpotence; for an
abelian group it is `AddCommGroup.IsLocalAt T`.

Original citation: May, Ponto, More Concise Algebraic Topology, Definition 5.4.3.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §8 (P-local groups; NIL_P,
after Proposition 4).
Catalogue: ht-def-t-local-nilpotent-group. -/
def IsLocalAt (T : Set ℕ) (G : Type u) [Group G] : Prop :=
  Group.IsNilpotent G ∧ ∀ q : ℕ, q.Prime → q ∉ T → IsUniquelyDivisibleBy G q

end Group

namespace MonoidHom

/-- A homomorphism `φ : G → H` is a *localization of `G` at `T`* if `H` is a T-local group and
`φ` is universal among homomorphisms from `G` to T-local groups: every `ψ : G → K` with `K`
T-local is `χ ∘ φ` for exactly one `χ : H → K`. This is the universal property defining `A_T`
for abelian groups, in the category of nilpotent groups.

Original citation: May, Ponto, More Concise Algebraic Topology, §5.4.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §8 (NIL_P reflective,
after Proposition 4; P-localizing homomorphisms).
Catalogue: ht-def-localization-of-a-group-at-a-set-of-primes. -/
def IsLocalizationAt (T : Set ℕ) {G : Type u} {H : Type v} [Group G] [Group H]
    (φ : G →* H) : Prop :=
  Group.IsLocalAt T H ∧ ∀ (K : Type v) [Group K], Group.IsLocalAt T K →
    ∀ ψ : G →* K, ∃! χ : H →* K, χ.comp φ = ψ

/-- A homomorphism `φ : G → G₀` is a *rationalization* if it is a localization at the empty set
of primes: `G₀` is nilpotent and uniquely divisible by every prime, and `φ` is universal among
homomorphisms to such groups.

Original citation: May, Ponto, More Concise Algebraic Topology, §6.7.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §8 (G_∅ = G_Q); §9 (X_Q,
rational equivalence, Proposition 5).
Catalogue: ht-def-rationalization. -/
def IsRationalization {G : Type u} {H : Type v} [Group G] [Group H] (φ : G →* H) : Prop :=
  φ.IsLocalizationAt ∅

end MonoidHom

namespace ContinuousMap

/-- A based map `φ : X → X₀` is a *rationalization* of `X` if it is a localization at the empty
set of primes (written `X_∅` logically, `X_0` usually): `X₀` is ∅-local and `φ` is a
`ℚ`-homology isomorphism (`ℤ_∅ = ℚ`).

Original citation: May, Ponto, More Concise Algebraic Topology, §6.7.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §8 (G_∅ = G_Q); §9 (X_Q,
rational equivalence, Proposition 5).
Catalogue: ht-def-rationalization. -/
def IsRationalization {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (φ : BasedMap x₀ y₀) : Prop :=
  IsTLocalization ∅ φ

end ContinuousMap

namespace PointedTopCat.TCWComplex

open PointedTopCat

/-- Given localizations `φ : X → X_T` and `φ' : X' → X'_T` into T-CW complexes `K`, `K'`, a based
map `g : X_T → X'_T` is a *cellular localization* `f_T` of a based map `f : X → X'` if
`g ∘ φ ≃ φ' ∘ f` by a based homotopy and `g` is cellular: it carries the skeleton `Y^{q-1}` of
`K` into the skeleton `Y'^{q-1}` of `K'` for every `q`. For cellular `f` and cellularly
constructed `φ`, `φ'` such a `g` exists and is unique up to cellular homotopy.

Original citation: May, Ponto, More Concise Algebraic Topology, pp. 124–125.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-con-induced-cellular-map-on-cellular-localizations. -/
def IsCellularLocalizationMap {T : Set ℕ} {L : CircleLocalization.{u} T}
    {X X' Y Y' : PointedTopCat.{u}} (K : TCWComplex L Y) (K' : TCWComplex L Y') (φ : X ⟶ Y)
    (φ' : X' ⟶ Y') (f : X ⟶ X') (g : Y ⟶ Y') : Prop :=
  homotopic (φ ≫ g) (f ≫ φ') ∧ ∀ q : ℕ, Set.MapsTo g.right.hom (K.skeletonLT q) (K'.skeletonLT q)

end PointedTopCat.TCWComplex

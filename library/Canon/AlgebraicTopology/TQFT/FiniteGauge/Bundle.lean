import Canon.AlgebraicTopology.TQFT.FiniteGauge
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.CategoryTheory.Action
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Maps and gluing of principal bundles, and the mass of a groupoid

This file collects what finite gauge theory needs beside the groupoid `PrincipalBundle.Bun` of
the principal bundles over one space: a free space of orthonormal families on which a group acts,
maps between bundles over different spaces, the gluing of a bundle along two copies of a subspace,
and the weight `1 / #Aut` of the objects of a category.

## Main definitions

* `StiefelEG Γ`, `StiefelBG Γ`: the orthonormal families indexed by `Γ`, and their orbit space.
* `PrincipalBundle.BundleMap P Q`: the continuous maps of bundles over two spaces.
* `PrincipalBundle.Equivalent P Q`: the bundles `P` and `Q` over one space are equivalent.
* `PrincipalBundle.GluingRel`: the relation between a bundle with identified restriction and the
  bundles glued from it.
* `CategoryTheory.isoClassMass`: the weight of an isomorphism class.
* `CategoryTheory.ConjGroupoid G`: the groupoid `G//G` of a group acting on itself by conjugation.
-/

open CategoryTheory MulOpposite
open scoped ENNReal lp

universe u u' v w w'

noncomputable section

variable (Γ : Type v) [Group Γ]

/-- The orthonormal families of vectors of `ℓ²(ℕ, ℂ)` that are indexed by `Γ`. For a finite
group this is the space of the orthonormal frames with as many vectors as `Γ` has elements. -/
abbrev StiefelEG := {v : Γ → ℓ²(ℕ, ℂ) // Orthonormal ℂ v}

/-- The group acts from the right by translation of the indices: the member of `v · g` at `h` is
the member of `v` at `h * g⁻¹`. -/
instance : MulAction Γᵐᵒᵖ (StiefelEG Γ) where
  smul g v := ⟨fun h => v.1 (h * g.unop⁻¹), v.2.comp _ (mul_left_injective _)⟩
  one_smul v := Subtype.ext (funext fun h => congrArg v.1
    (show h * (1 : Γᵐᵒᵖ).unop⁻¹ = h by simp only [unop_one, inv_one, mul_one]))
  mul_smul g g' v := Subtype.ext (funext fun h => congrArg v.1
    (show h * (g * g').unop⁻¹ = h * g.unop⁻¹ * g'.unop⁻¹ by
      simp only [unop_mul, mul_inv_rev, mul_assoc]))

/-- The orbit space of the orthonormal families indexed by `Γ`. -/
abbrev StiefelBG := Quotient (MulAction.orbitRel Γᵐᵒᵖ (StiefelEG Γ))

/-- The projection of the orthonormal families to their orbits. -/
def StiefelEG.proj : C(StiefelEG Γ, StiefelBG Γ) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

namespace PrincipalBundle

variable {Γ} [TopologicalSpace Γ]

/-- A continuous map of principal `Γ`-bundles, from `P` over the space `B` to `Q` over the space
`B'`: a continuous map `toFun` of the total spaces that commutes with the right actions of `Γ`,
recorded together with the continuous map `baseMap` of the bases that it covers. The map of the
bases is no further choice, because every point of `B` is the projection of a point of `P`.

This is wider than the notion of the source, which has bundles over manifolds and asks for a smooth
map: over manifolds an equivariant map that is continuous but not smooth is a `BundleMap` too. The
smooth maps are `FiniteGauge.PrincipalBundleB.SmoothBundleMap`. If the projections are local
diffeomorphisms, as for a finite group, then `toFun` is smooth exactly when `baseMap` is
(`PrincipalBundle.BundleMap.contMDiff_toFun_iff`).

See more: freed-quinn-finite-gauge-group p.4
Convention: the bundles are topological, over any two spaces and for any group with a topology, so the map is continuous and smoothness is not asked, unlike in the source; the right action of `g` is the action of `op g`. -/
structure BundleMap {B : Type w} {B' : Type w'} [TopologicalSpace B] [TopologicalSpace B']
    (P : PrincipalBundle.{u} Γ B) (Q : PrincipalBundle.{u'} Γ B') where
  /-- The map of the total spaces. -/
  toFun : C(P.E, Q.E)
  /-- The map of the bases. -/
  baseMap : C(B, B')
  /-- The map of the total spaces covers the map of the bases. -/
  proj_comp : ∀ p, Q.proj (toFun p) = baseMap (P.proj p)
  /-- The map of the total spaces commutes with the right actions. -/
  map_smul : ∀ (g : Γᵐᵒᵖ) (p : P.E), toFun (g • p) = g • toFun p

variable {X : Type u} [TopologicalSpace X]

/-- Two principal `Γ`-bundles over one space are equivalent: there is a morphism from the first
to the second. For a topological group every morphism has an inverse, so the relation is then
symmetric. The bundles are topological ones over any space; for a discrete group over a manifold
their morphisms are smooth (`PrincipalBundle.Hom.contMDiff_toFun`).

See more: freed-quinn-finite-gauge-group p.4 -/
def Equivalent (P Q : PrincipalBundle.{u} Γ X) : Prop := Nonempty (P ⟶ Q)

variable (Γ) [DiscreteTopology Γ]

/-- The principal `Γ`-bundles over `X` with an isomorphism of their restriction to the subspace
`S` with the given bundle `Q`. A morphism is an isomorphism of the bundles over `X` that carries
one identification to the other. -/
abbrev BunRel (S : Set X) (Q : Bun Γ S) :=
  CostructuredArrow (restrictFunctor (F := Γ) S).core Q

variable {Γ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {S : Set X} {Q₂ : Bun Γ S}
  {Q : PrincipalBundle.{u} Γ N}

/-- `Φ` exhibits the bundle `P` over `M` as glued from the bundle `x` over `X`: it covers the map
`c` from `X` to `M`, it is a quotient map, and the different points that it identifies are exactly
the pairs to which `ι₁` and `ι₂` carry one point of `Q`, read in `x` through the identification of
its restriction to `S`. -/
def IsGluing (c : C(X, M)) (ι₁ ι₂ : BundleMap Q Q₂.of) (x : BunRel Γ S Q₂) (P : Bun Γ M)
    (Φ : BundleMap x.left.of P.of) : Prop :=
  let a : Q.E → x.left.of.E := fun q => (Hom.toFun x.hom.iso.inv (ι₁.toFun q)).1
  let b : Q.E → x.left.of.E := fun q => (Hom.toFun x.hom.iso.inv (ι₂.toFun q)).1
  Φ.baseMap = c ∧ Topology.IsQuotientMap Φ.toFun ∧
    ∀ p p', Φ.toFun p = Φ.toFun p' ↔ p = p' ∨ ∃ q, p = a q ∧ p' = b q ∨ p = b q ∧ p' = a q

/-- The class `b` of bundles over `M` is glued from the class `a` of bundles over `X` with an
identified restriction to `S`: some members of the two classes are related by a gluing map. -/
def GluingRel (c : C(X, M)) (ι₁ ι₂ : BundleMap Q Q₂.of)
    (a : Quotient (isIsomorphicSetoid (BunRel Γ S Q₂)))
    (b : Quotient (isIsomorphicSetoid (Bun Γ M))) : Prop :=
  ∃ (x : BunRel Γ S Q₂) (P : Bun Γ M) (Φ : BundleMap x.left.of P.of),
    Quotient.mk _ x = a ∧ Quotient.mk _ P = b ∧ IsGluing c ι₁ ι₂ x P Φ

/-- The map `c` glues `X` along the subspace `S`: `X` is Hausdorff, `S` is closed and is the
disjoint union of two open copies of `N`, embedded by the base maps of `ι₁` and `ι₂`, and `c` is
the quotient map that identifies the two copies of each point of `N` and nothing else. -/
def IsCutGluing (c : C(X, M)) (ι₁ ι₂ : BundleMap Q Q₂.of) : Prop :=
  T2Space X ∧ IsClosed S ∧
    Topology.IsOpenEmbedding ι₁.baseMap ∧ Topology.IsOpenEmbedding ι₂.baseMap ∧
    Disjoint (Set.range ι₁.baseMap) (Set.range ι₂.baseMap) ∧
    Set.range ι₁.baseMap ∪ Set.range ι₂.baseMap = Set.univ ∧
    Topology.IsQuotientMap c ∧
    ∀ x x' : X, c x = c x' ↔ x = x' ∨
      ∃ n : N, (x = (ι₁.baseMap n).1 ∧ x' = (ι₂.baseMap n).1) ∨
        (x = (ι₂.baseMap n).1 ∧ x' = (ι₁.baseMap n).1)

/-- The relation `GluingRel` for a map `c` that glues `X` along two copies of `N`. -/
def GluingRelOnCut {c : C(X, M)} {ι₁ ι₂ : BundleMap Q Q₂.of} (_hcut : IsCutGluing c ι₁ ι₂)
    (a : Quotient (isIsomorphicSetoid (BunRel Γ S Q₂)))
    (b : Quotient (isIsomorphicSetoid (Bun Γ M))) : Prop :=
  GluingRel c ι₁ ι₂ a b

end PrincipalBundle

namespace CategoryTheory

variable {C : Type u} [Category.{w} C]

/-- The weight `1 / #Aut x` of an object, as a number in `[0, ∞]`; it is `0` if `x` has infinitely
many automorphisms. -/
def autMass (x : C) : ℝ≥0∞ := ((ENat.card (Aut x) : ℕ∞) : ℝ≥0∞)⁻¹

/-- The weight `1 / #Aut x` of an isomorphism class of any category, for any object `x` of the
class, as a number in `[0, ∞]`; it is `0` if `x` has infinitely many automorphisms. For the groupoid
of the principal bundles over a space this is the measure that finite gauge theory puts on the set
of equivalence classes of bundles.

See more: freed-quinn-finite-gauge-group p.9 -/
def isoClassMass (c : Quotient (isIsomorphicSetoid C)) : ℝ≥0∞ := autMass c.out

/-- The groupoid `G//G` of a group `G`, finite or not, acting on itself by conjugation: the objects
are the elements of `G`, and a morphism from `g` to `g'` is an element `h` with `h * g * h⁻¹ = g'`.

See more: freed-cobordism-hypothesis p.18 -/
abbrev ConjGroupoid (G : Type u) [Group G] := ActionCategory (ConjAct G) G

end CategoryTheory

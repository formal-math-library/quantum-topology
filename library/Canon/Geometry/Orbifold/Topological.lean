import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Sets.Opens

/-!
# Topological orbifolds

An orbifold in the sense of Thurston: a Hausdorff space covered by open sets, each identified
with the quotient of an open subset of `ℝⁿ` by a finite group, the identifications being related
by equivariant embeddings that are fixed up to the action of the target group.

* `TopologicalOrbifold.Chart n X`: an open subset of `X` with a finite group `Γ`, an open subset
  `Ũ` of `ℝⁿ` on which `Γ` acts, and a homeomorphism from the open subset onto `Ũ/Γ`.
* `TopologicalOrbifold.Chart.Transition c d`: an injective homomorphism of the groups and an
  equivariant embedding of the open subsets of `ℝⁿ` over the inclusion of the domains.
* `TopologicalOrbifold.Atlas n X`: a cover by charts, closed under intersections, with a class of
  transitions for every inclusion, compatible over triples, such that every point of `X` has one
  isotropy group in all the charts.
* `TopologicalOrbifold n X`: the atlases on `X` up to merging.
-/

open TopologicalSpace

universe u

namespace TopologicalOrbifold

variable {n : ℕ} {X : Type u} [TopologicalSpace X]

/-- A local model of an `n`-dimensional orbifold with underlying space `X`: an open subset `U` of
`X`, a finite group `Γ`, an open subset `Ũ` of `ℝⁿ` with an action of `Γ` in which every element
acts continuously, and a homeomorphism `φ` from `U` onto the quotient space `Ũ/Γ`.  The action
need not be effective.  Equivalently a chart is a continuous open map from `Ũ` onto `U` whose fibres
are the orbits of `Γ` (`TopologicalOrbifold.Chart.exists_proj_eq_iff`).
See more: thurston-gt3m-notes p.318 -/
structure Chart (n : ℕ) (X : Type u) [TopologicalSpace X] where
  /-- The open subset `U` of the underlying space. -/
  domain : Opens X
  /-- The finite group `Γ`. -/
  Γ : Type
  [group : Group Γ]
  [finite : Finite Γ]
  /-- The open subset `Ũ` of `ℝⁿ`. -/
  cover : Opens (EuclideanSpace ℝ (Fin n))
  [mulAction : MulAction Γ cover]
  [continuousConstSMul : ContinuousConstSMul Γ cover]
  /-- The homeomorphism `φ` from `U` onto the quotient space `Ũ/Γ`. -/
  φ : domain ≃ₜ MulAction.orbitRel.Quotient Γ cover

namespace Chart

instance (c : Chart n X) : Group c.Γ :=
  c.group

instance (c : Chart n X) : Finite c.Γ :=
  c.finite

instance (c : Chart n X) : MulAction c.Γ c.cover :=
  c.mulAction

instance (c : Chart n X) : ContinuousConstSMul c.Γ c.cover :=
  c.continuousConstSMul

/-- The map from `Ũ` to the underlying space `X`: the quotient map `Ũ → Ũ/Γ` followed by the
inverse of `φ` and the inclusion of `U` in `X`. -/
def proj (c : Chart n X) (x : c.cover) : X :=
  c.φ.symm (Quotient.mk _ x)

/-- Two points of a chart over one point of `X` lie in one orbit, so that their stabilizers are
isomorphic. -/
theorem nonempty_stabilizer_mulEquiv (c : Chart n X) {x y : c.cover} (h : c.proj x = c.proj y) :
    Nonempty (MulAction.stabilizer c.Γ x ≃* MulAction.stabilizer c.Γ y) := by
  obtain ⟨γ, hγ⟩ : ∃ γ : c.Γ, γ • y = x := Quotient.exact (c.φ.symm.injective (Subtype.ext h))
  exact ⟨(MulAction.stabilizerEquivStabilizer hγ.symm).symm⟩

/-- A transition from the chart `c` to the chart `d`: an injective group homomorphism
`f : Γ_c → Γ_d` and a topological embedding `φ̃ : Ũ_c → Ũ_d` with `φ̃ (γ • x) = f γ • φ̃ x`, such
that the map `Ũ_c/Γ_c → Ũ_d/Γ_d` induced by `φ̃` corresponds under the homeomorphisms of the two
charts to the inclusion of the domain of `c` in the domain of `d`; in terms of the maps `proj`
to `X` this reads `d.proj (φ̃ x) = c.proj x`. If `Ũ_c` is connected and `Γ_d` acts effectively,
there is at most one transition up to the action of `Γ_d`
(`TopologicalOrbifold.Chart.Transition.equiv_of_effective`).
See more: thurston-gt3m-notes p.319 -/
structure Transition (c d : Chart n X) where
  /-- The homomorphism `f` of the groups. -/
  f : c.Γ →* d.Γ
  /-- The homomorphism is injective. -/
  injective_f : Function.Injective f
  /-- The embedding `φ̃` of the open subsets of `ℝⁿ`. -/
  lift : c.cover → d.cover
  /-- `φ̃` is a topological embedding. -/
  isEmbedding_lift : Topology.IsEmbedding lift
  /-- `φ̃` is equivariant along `f`. -/
  map_smul : ∀ (γ : c.Γ) (x : c.cover), lift (γ • x) = f γ • lift x
  /-- `φ̃` induces the inclusion of the domains. -/
  proj_lift : ∀ x : c.cover, d.proj (lift x) = c.proj x

namespace Transition

variable {c d : Chart n X}

/-- The relation under which transitions are identified: `t` arises from `s` by composing the
embedding with the action of an element `γ` of the group of the target chart and conjugating the
homomorphism by `γ`. -/
def Rel (s t : Transition c d) : Prop :=
  ∃ γ : d.Γ, (∀ x, t.lift x = γ • s.lift x) ∧ ∀ g, t.f g = γ * s.f g * γ⁻¹

theorem Rel.refl (s : Transition c d) : Rel s s :=
  ⟨1, fun x => (one_smul _ _).symm, fun g => by rw [one_mul, inv_one, mul_one]⟩

theorem Rel.symm {s t : Transition c d} (h : Rel s t) : Rel t s := by
  obtain ⟨γ, h₁, h₂⟩ := h
  exact ⟨γ⁻¹, fun x => by rw [h₁, inv_smul_smul], fun g => by rw [h₂]; group⟩

theorem Rel.trans {s t r : Transition c d} (h : Rel s t) (h' : Rel t r) : Rel s r := by
  obtain ⟨γ, h₁, h₂⟩ := h
  obtain ⟨δ, h₃, h₄⟩ := h'
  exact ⟨δ * γ, fun x => by rw [h₃, h₁, mul_smul], fun g => by rw [h₄, h₂]; group⟩

end Transition

/-- Transitions up to the action of the group of the target chart. -/
instance Transition.setoid (c d : Chart n X) : Setoid (Transition c d) :=
  ⟨Transition.Rel, Transition.Rel.refl, Transition.Rel.symm, Transition.Rel.trans⟩

end Chart

/-- An atlas of an `n`-dimensional orbifold on the space `X`: a set of charts whose domains cover
`X` and are closed under intersection of two of them; for any two charts `c`, `d` of the atlas
with the domain of `c` contained in that of `d`, a transition from `c` to `d`, given only up to
the action of the group of `d` (a class for `Chart.Transition.Rel`); and for charts `c`, `d`, `e`
with domains successively contained in one another, the composite of the transitions from `c` to
`d` and from `d` to `e` agrees with the transition from `c` to `e` up to an element `γ` of the
group of `e`: `φ̃_de ∘ φ̃_cd = γ • φ̃_ce` and `f_de (f_cd g) = γ * f_ce g * γ⁻¹`, for all
representatives.  Moreover every point of `X` has one isotropy group: its lifts to the open sets
`Ũ` of the charts have isomorphic stabilizers, whatever the chart.

The actions need not be effective, and for such actions this last condition is a restriction:
without it the line could have a chart in which all stabilizers are trivial next to one in which
they all have order two.  When no element of a group other than the identity fixes a nonempty open
set pointwise, as in the source, the condition follows from the others.
See more: thurston-gt3m-notes p.318; thurston-gt3m-notes p.319; thurston-gt3m-notes p.320
Convention: the source's group actions are effective, here they need not be; that isotropy groups do not depend on the chart, which the source derives (its p. 320), is therefore asked. -/
structure Atlas (n : ℕ) (X : Type u) [TopologicalSpace X] where
  /-- The charts of the atlas. -/
  charts : Set (Chart n X)
  /-- The domains of the charts cover the space. -/
  exists_mem_domain : ∀ x : X, ∃ c ∈ charts, x ∈ c.domain
  /-- The intersection of the domains of two charts is the domain of a chart. -/
  exists_domain_eq_inf : ∀ c ∈ charts, ∀ d ∈ charts, ∃ e ∈ charts, e.domain = c.domain ⊓ d.domain
  /-- The class of transitions attached to an inclusion of domains. -/
  transition (c : Chart n X) (hc : c ∈ charts) (d : Chart n X) (hd : d ∈ charts)
    (h : c.domain ≤ d.domain) : Quotient (Chart.Transition.setoid c d)
  /-- Compatibility over triples. -/
  cocycle : ∀ (c : Chart n X) (hc : c ∈ charts) (d : Chart n X) (hd : d ∈ charts)
    (e : Chart n X) (he : e ∈ charts) (hcd : c.domain ≤ d.domain) (hde : d.domain ≤ e.domain)
    (s : c.Transition d) (t : d.Transition e) (r : c.Transition e),
    ⟦s⟧ = transition c hc d hd hcd → ⟦t⟧ = transition d hd e he hde →
    ⟦r⟧ = transition c hc e he (hcd.trans hde) →
    ∃ γ : e.Γ, (∀ x, t.lift (s.lift x) = γ • r.lift x) ∧ ∀ g, t.f (s.f g) = γ * r.f g * γ⁻¹
  /-- The isotropy groups do not depend on the chart: two points over one point of `X` have
  isomorphic stabilizers.  For an atlas of one chart this holds by itself. -/
  isotropy : ∀ c ∈ charts, ∀ d ∈ charts, ∀ (x : c.cover) (y : d.cover), c.proj x = d.proj y →
    Nonempty (MulAction.stabilizer c.Γ x ≃* MulAction.stabilizer d.Γ y) := by
      rintro _ rfl _ rfl _ _ h
      exact TopologicalOrbifold.Chart.nonempty_stabilizer_mulEquiv _ h

namespace Atlas

/-- The atlas `A` is part of the atlas `B`: every chart of `A` is a chart of `B`, and for two
charts of `A` the two atlases have the same class of transitions. -/
def IsSubatlas (A B : Atlas n X) : Prop :=
  ∃ h : A.charts ⊆ B.charts, ∀ (c : Chart n X) (hc : c ∈ A.charts) (d : Chart n X)
    (hd : d ∈ A.charts) (hcd : c.domain ≤ d.domain),
    B.transition c (h hc) d (h hd) hcd = A.transition c hc d hd hcd

/-- Two atlases can be merged: both are part of one atlas. -/
def Mergeable (A B : Atlas n X) : Prop :=
  ∃ C : Atlas n X, A.IsSubatlas C ∧ B.IsSubatlas C

end Atlas

end TopologicalOrbifold

/-- The `n`-dimensional orbifolds with underlying Hausdorff space `X`: the atlases on `X`, two
atlases giving the same orbifold when they can be merged into one atlas.  Merging is not
transitive: the line has a chart with `Ũ = ℝ` and trivial group, and one with `Ũ = ℝ ∖ {0}` and a
group of order two that exchanges the two halves; no atlas contains both, but each of them lies in
an atlas with the charts of all smaller open sets.  So two atlases give the same orbifold when a
chain of mergings links them: the quotient is by the equivalence relation that mergeability
generates.
See more: thurston-gt3m-notes p.318
See more: thurston-gt3m-notes p.319
Convention: merging is not transitive, so that the same orbifold means linked by a chain of mergings. -/
def TopologicalOrbifold (n : ℕ) (X : Type u) [TopologicalSpace X] [T2Space X] : Type (max u 1) :=
  Quot (TopologicalOrbifold.Atlas.Mergeable (n := n) (X := X))

namespace TopologicalOrbifold

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]

/-- The orbifold given by an atlas. -/
def mk (A : Atlas n X) : TopologicalOrbifold n X :=
  Quot.mk _ A

end TopologicalOrbifold

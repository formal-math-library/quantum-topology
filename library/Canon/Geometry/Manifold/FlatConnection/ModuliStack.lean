import Canon.CategoryTheory.Groupoid.Topological
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Core
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Moduli stacks of flat connections

Let `G` be a topological group and `M` a space. A flat `G`-connection on `M` is given, up to
isomorphism, by its parallel transport, a functor from the fundamental groupoid of `M` to `G`. So
the flat connections and their isomorphisms form a topological groupoid, which presents the moduli
stack `M_M`. For the circle it is equivalent to the adjoint quotient `G//G` of `G` acting on
itself by conjugation.

## Main definitions

* `FlatConnection.adjointQuotientStack G`: the stack `G//G`.
* `FlatConnection.moduliStack M G`: the moduli stack of flat `G`-connections on `M`.
-/

open CategoryTheory

noncomputable section

universe u v

namespace FlatConnection

variable (M : Type v) [TopologicalSpace M] (G : Type u) [Group G] [TopologicalSpace G]

/-- An arrow of the action groupoid of conjugation as a pair: the element that conjugates and the
element that it conjugates. -/
def conjugationPair
    (f : @Arrow (ActionCategory (ConjAct G) G) Groupoid.toCategory) : G × G :=
  (ConjAct.ofConjAct (show ConjAct G from f.hom.val), f.left.back)

/-- The elements of `G`, as the objects of the action groupoid of conjugation, with their
topology. -/
@[instance_reducible]
def conjugationTopology : TopologicalSpace (ActionCategory (ConjAct G) G) :=
  .induced ActionCategory.back inferInstance

/-- The arrows of the action groupoid of conjugation, with the topology of `G × G`. -/
@[instance_reducible]
def conjugationArrowTopology :
    TopologicalSpace (@Arrow (ActionCategory (ConjAct G) G) Groupoid.toCategory) :=
  .induced (conjugationPair G) inferInstance

attribute [local instance] conjugationTopology conjugationArrowTopology

/-- Conjugation, multiplication and inversion being continuous, the action groupoid of
conjugation is a topological groupoid. -/
theorem isTopologicalGroupoid_conjugation [IsTopologicalGroup G] :
    IsTopologicalGroupoid (ActionCategory (ConjAct G) G) := by
  have hp : Continuous (conjugationPair G) := continuous_induced_dom
  have ht : ∀ f : @Arrow (ActionCategory (ConjAct G) G) Groupoid.toCategory,
      f.right.back = (conjugationPair G f).1 * (conjugationPair G f).2 *
        (conjugationPair G f).1⁻¹ := fun f => by
    have h : (show ConjAct G from f.hom.val) • f.left.back = f.right.back := f.hom.property
    exact h.symm.trans (ConjAct.smul_def _ _)
  refine ⟨continuous_induced_rng.2 hp.snd,
    continuous_induced_rng.2 (((hp.fst.mul hp.snd).mul hp.fst.inv).congr fun f => (ht f).symm),
    continuous_induced_rng.2 ?_, continuous_induced_rng.2 ?_, continuous_induced_rng.2 ?_⟩
  · exact ((continuous_const (y := (1 : G))).prodMk continuous_induced_dom).congr fun _ => rfl
  · exact (hp.fst.inv.prodMk ((hp.fst.mul hp.snd).mul hp.fst.inv)).congr fun f =>
      Prod.ext rfl (ht f).symm
  · have h₁ := hp.comp (continuous_fst.comp (continuous_subtype_val (p := fun p :
      @Arrow (ActionCategory (ConjAct G) G) Groupoid.toCategory ×
        @Arrow (ActionCategory (ConjAct G) G) Groupoid.toCategory => p.1.right = p.2.left)))
    have h₂ := hp.comp (continuous_snd.comp (continuous_subtype_val (p := fun p :
      @Arrow (ActionCategory (ConjAct G) G) Groupoid.toCategory ×
        @Arrow (ActionCategory (ConjAct G) G) Groupoid.toCategory => p.1.right = p.2.left)))
    refine ((h₂.fst.mul h₁.fst).prodMk h₁.snd).congr ?_
    rintro ⟨⟨⟨a, b, f⟩, ⟨b', c, g⟩⟩, h⟩
    obtain rfl : b = b' := h
    refine Prod.ext ?_ rfl
    change _ = ConjAct.ofConjAct
      ((show ConjAct G from g.val) * 1 * (show ConjAct G from f.val))
    rw [mul_one, ConjAct.ofConjAct_mul]
    rfl

/-- The adjoint quotient `G//G` of a topological group `G`: the quotient stack of `G` acting on
itself by `g • h = g h g⁻¹`, presented by the action groupoid, with space of objects `G` and space
of arrows `G × G`, the pair `(g, h)` being the arrow from `h` to `g h g⁻¹`.

See more: fht-consistent-orientation-moduli p.5
See more: fht-consistent-orientation-moduli p.18
See more: fht-consistent-orientation-moduli p.4
See more: fht-consistent-orientation-moduli p.5
Convention: the stack is given by its presenting topological groupoid; `G` may be any topological group, where the source takes a compact Lie group. -/
def adjointQuotientStack [IsTopologicalGroup G] : TopGpd.{u, u} :=
  @TopologicalGroupoid.mk (ActionCategory (ConjAct G) G) _ _ _ (isTopologicalGroupoid_conjugation G)

variable {M G}

/-- The parallel transport of a flat connection along each class of paths. -/
def transport (F : Core (FundamentalGroupoid M ⥤ SingleObj G))
    (γ : Arrow (FundamentalGroupoid M)) : G :=
  F.of.map γ.hom

/-- The element of `G` that an isomorphism of flat connections has at each point. -/
def gauge (f : Arrow (Core (FundamentalGroupoid M ⥤ SingleObj G)))
    (x : FundamentalGroupoid M) : G :=
  f.hom.iso.hom.app x

/-- Flat connections with the topology of pointwise convergence of parallel transports. -/
@[instance_reducible]
def connectionTopology : TopologicalSpace (Core (FundamentalGroupoid M ⥤ SingleObj G)) :=
  .induced transport inferInstance

attribute [local instance] connectionTopology

/-- Isomorphisms of flat connections, recorded by their two ends and their values. -/
@[instance_reducible]
def gaugeTopology : TopologicalSpace (Arrow (Core (FundamentalGroupoid M ⥤ SingleObj G))) :=
  .induced (fun f => (f.left, f.right, gauge f)) inferInstance

attribute [local instance] gaugeTopology

/-- Flat connections and their isomorphisms form a topological groupoid. -/
theorem isTopologicalGroupoid_connections [IsTopologicalGroup G] :
    IsTopologicalGroupoid (Core (FundamentalGroupoid M ⥤ SingleObj G)) := by
  have hrec : Continuous fun f : Arrow (Core (FundamentalGroupoid M ⥤ SingleObj G)) =>
      (f.left, f.right, gauge f) := continuous_induced_dom
  refine ⟨hrec.fst, hrec.snd.fst, continuous_induced_rng.2 ?_, continuous_induced_rng.2 ?_,
    continuous_induced_rng.2 ?_⟩
  · exact continuous_id.prodMk (continuous_id.prodMk
      ((continuous_const (y := fun _ => (1 : G))).congr fun _ => rfl))
  · refine hrec.snd.fst.prodMk (hrec.fst.prodMk (hrec.snd.snd.inv.congr fun f => funext fun x => ?_))
    exact (eq_inv_of_mul_eq_one_left (f.hom.iso.hom_inv_id_app x)).symm
  · have h₁ := hrec.comp (continuous_fst.comp (continuous_subtype_val (p := fun p :
      Arrow (Core (FundamentalGroupoid M ⥤ SingleObj G)) ×
        Arrow (Core (FundamentalGroupoid M ⥤ SingleObj G)) => p.1.right = p.2.left)))
    have h₂ := hrec.comp (continuous_snd.comp (continuous_subtype_val (p := fun p :
      Arrow (Core (FundamentalGroupoid M ⥤ SingleObj G)) ×
        Arrow (Core (FundamentalGroupoid M ⥤ SingleObj G)) => p.1.right = p.2.left)))
    refine h₁.fst.prodMk (h₂.snd.fst.prodMk ((h₂.snd.snd.mul h₁.snd.snd).congr ?_))
    rintro ⟨⟨⟨a, b, f⟩, ⟨b', c, g⟩⟩, h⟩
    obtain rfl : b = b' := h
    funext x
    simp [gauge, SingleObj.comp_as_mul]

variable (M G)

/-- The moduli stack `M_M` of flat `G`-connections on `M`, described by holonomy. An object is a
functor from the fundamental groupoid of `M` to `G`, the parallel transport of a flat connection;
an isomorphism is a natural isomorphism, an element of `G` at each point. With a base point in
each path component it is equivalent to the product of the `Hom(π₁(M, mᵢ), G) // G`.

See more: fht-consistent-orientation-moduli p.4
See more: fht-consistent-orientation-moduli p.5
See more: fht-consistent-orientation-moduli p.10
See more: fht-consistent-orientation-moduli p.4
Convention: flat bundles with connection are taken through their holonomy and the stack through its presenting topological groupoid, with pointwise convergence; `M` may be any space and `G` any topological group, where the source takes a manifold and a compact Lie group. -/
def moduliStack [IsTopologicalGroup G] : TopGpd.{max u v, max u v} :=
  @TopologicalGroupoid.mk (Core (FundamentalGroupoid M ⥤ SingleObj G)) _ _ _
    isTopologicalGroupoid_connections

end FlatConnection

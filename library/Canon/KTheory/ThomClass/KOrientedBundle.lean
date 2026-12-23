/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.GroupRestriction
import Canon.KTheory.ThomClass.ThomHomomorphism
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# `K`-oriented vector bundles and the Thom homomorphism

Let `G` be a compact group.  An equivariant real vector bundle over a compact space is `K`-oriented
by a Thom class: a class with compact supports on its total space that restricts on every fibre to
the Thom class of a module of spinors.  Multiplication by the Thom class is the Thom homomorphism
from the twisted `K`-theory of the base to that of the total space.

## Main definitions

* `KTheory.EquivariantVectorBundle G X`: equivariant real vector bundles.
* `KTheory.EquivariantVectorBundle.IsThomClass`: their Thom classes in equivariant `K`-theory.
* `KTheory.KOrientedBundle G X`: `K`-oriented vector bundles.
* `KTheory.KOrientedBundle.thomHom`: the Thom homomorphism.
-/

noncomputable section

open Bundle Topology

namespace KTheory

open CompactOperatorBundle

/-- An **equivariant real vector bundle** over a space `X` with a continuous action of `G`, or
`G`-vector bundle: a real vector bundle `p : E → X` with a continuous action of `G` on the total
space `E`, such that `p` is equivariant and each `g : G` maps the fibre over `x` to the fibre over
`g • x` by a linear map.  Over a point these are the finite-dimensional real representations of `G`:
`KTheory.exists_equivariantVectorBundle_iff`.

The bundle is given by its fibres, the topology of its total space and local trivialisations, which
are linear on the fibres.  The rank may change from point to point.  The bundles of rank `n` are the
vector bundles with fibre `ℝⁿ` in the sense of Mathlib, with a continuous action that is linear on
the fibres: `KTheory.exists_equivariantVectorBundle_iff_vectorBundle`.

See more: schwede-global-homotopy-theory p.178
Convention: `G` may be any topological group, where the source takes a compact Lie group. -/
structure EquivariantVectorBundle (G X : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] where
  /-- The fibre over a point. -/
  Fibre : X → Type
  /-- Addition of vectors. -/
  [addCommGroup : ∀ x, AddCommGroup (Fibre x)]
  /-- Multiplication by real numbers. -/
  [module : ∀ x, Module ℝ (Fibre x)]
  /-- The topology of the total space, the set of the pairs of a point and a vector over it. -/
  [topologicalSpace : TopologicalSpace (TotalSpace ℝ Fibre)]
  /-- Near each point the bundle is isomorphic to a product with some `ℝⁿ`. -/
  exists_trivialization : ∀ x, ∃ (n : ℕ) (e : Trivialization (Fin n → ℝ) (π ℝ Fibre)),
    x ∈ e.baseSet ∧ ∀ y ∈ e.baseSet, IsLinearMap ℝ fun v : Fibre y => (e ⟨y, v⟩).2
  /-- The action of the group on the total space. -/
  [mulAction : MulAction G (TotalSpace ℝ Fibre)]
  /-- It is continuous. -/
  [continuousSMul : ContinuousSMul G (TotalSpace ℝ Fibre)]
  /-- Each element of the group maps fibres to fibres by linear maps. -/
  exists_linearMap_smul : ∀ (g : G) (x : X), ∃ L : Fibre x →ₗ[ℝ] Fibre (g • x),
    ∀ v, g • (⟨x, v⟩ : TotalSpace ℝ Fibre) = ⟨g • x, L v⟩

namespace EquivariantVectorBundle

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] (E : EquivariantVectorBundle G X)

instance (x : X) : AddCommGroup (E.Fibre x) := E.addCommGroup x

instance (x : X) : Module ℝ (E.Fibre x) := E.module x

/-- The total space of a vector bundle. -/
abbrev Total : Type _ :=
  TotalSpace ℝ E.Fibre

instance : TopologicalSpace E.Total := E.topologicalSpace

instance : MulAction G E.Total := E.mulAction

instance : ContinuousSMul G E.Total := E.continuousSMul

/-- The topology of a fibre is that of a subspace of the total space. -/
instance (x : X) : TopologicalSpace (E.Fibre x) := .induced (TotalSpace.mk x) E.topologicalSpace

/-- The projection to `X` is continuous. -/
theorem continuous_proj : Continuous (π ℝ E.Fibre) :=
  continuous_iff_continuousAt.2 fun v => by
    obtain ⟨n, e, he, -⟩ := E.exists_trivialization v.1
    exact e.continuousAt_proj (e.mem_source.2 he)

/-- The projection to `X` is equivariant. -/
theorem proj_smul (g : G) (v : E.Total) : (g • v).1 = g • v.1 := by
  obtain ⟨L, hL⟩ := E.exists_linearMap_smul g v.1
  exact congrArg TotalSpace.proj (hL v.2)

/-- The zero vector of the fibre over a point. -/
def zeroAt (x : X) : E.Total :=
  ⟨x, 0⟩

/-- The zero section is continuous. -/
theorem continuous_zeroAt : Continuous E.zeroAt :=
  continuous_iff_continuousAt.2 fun x => by
    obtain ⟨n, e, hx, he⟩ := E.exists_trivialization x
    refine ((e.toOpenPartialHomeomorph.continuousAt_symm (e.mem_target.2 hx)).comp
      (f := fun y => (y, (0 : Fin n → ℝ))) (Continuous.prodMk_left _).continuousAt).congr ?_
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact (congrArg e.toOpenPartialHomeomorph.symm (Prod.ext (e.coe_fst' (x := ⟨y, 0⟩) hy)
      (he y hy).map_zero).symm).trans (e.left_inv (e.mem_source.2 hy))

/-- The zero section is equivariant. -/
theorem smul_zeroAt (g : G) (x : X) : g • E.zeroAt x = E.zeroAt (g • x) := by
  obtain ⟨L, hL⟩ := E.exists_linearMap_smul g x
  exact (hL 0).trans (congrArg _ (map_zero L))

/-- The vector over `x` that is a given point of the total space over `x`. -/
def vector {x : X} (v : E.Total) (h : v.1 = x) : E.Fibre x :=
  h ▸ v.2

/-- It is that point. -/
theorem mk_vector {x : X} (v : E.Total) (h : v.1 = x) : (⟨x, E.vector v h⟩ : E.Total) = v := by
  subst h
  rfl

/-- The stabiliser of a point acts on the fibre. -/
instance (x : X) : MulAction (MulAction.stabilizer G x) (E.Fibre x) where
  smul g v := E.vector ((g : G) • (⟨x, v⟩ : E.Total)) ((E.proj_smul g ⟨x, v⟩).trans g.2)
  one_smul _ := TotalSpace.mk_injective (F := ℝ) x ((E.mk_vector _ _).trans (one_smul G _))
  mul_smul g h _ := TotalSpace.mk_injective (F := ℝ) x ((E.mk_vector _ _).trans
    ((mul_smul (g : G) (h : G) _).trans
      ((congrArg ((g : G) • ·) (E.mk_vector _ _).symm).trans (E.mk_vector _ _).symm)))

/-- The action on the fibre is that on the total space. -/
theorem mk_smul {x : X} (g : MulAction.stabilizer G x) (v : E.Fibre x) :
    (⟨x, g • v⟩ : E.Total) = (g : G) • ⟨x, v⟩ :=
  E.mk_vector _ _

instance (x : X) : ContinuousSMul (MulAction.stabilizer G x) (E.Fibre x) :=
  ⟨continuous_induced_rng.2 (((continuous_subtype_val.comp continuous_fst).smul
    (continuous_induced_dom.comp continuous_snd)).congr fun q => (E.mk_smul q.1 q.2).symm)⟩

/-- The inclusion of the stabiliser of a point. -/
def stabilizerHom (x : X) : MulAction.stabilizer G x →ₜ* G :=
  ⟨(MulAction.stabilizer G x).subtype, continuous_subtype_val⟩

/-- The inclusion of a fibre in the total space. -/
def fibreMap (x : X) (v : E.Fibre x) : Along (stabilizerHom (G := G) x) E.Total :=
  Along.mk _ ⟨x, v⟩

variable [T2Space X]

/-- The total space is a Hausdorff space. -/
instance : T2Space E.Total where
  t2 v w h := by
    by_cases hx : v.1 = w.1
    · obtain ⟨n, e, he, -⟩ := E.exists_trivialization v.1
      have hv := e.mem_source.2 he
      have hw := e.mem_source.2 (hx ▸ he)
      obtain ⟨A, B, hA, hB, hvA, hwB, hd⟩ := t2_separation fun h' => h (e.injOn hv hw h')
      exact ⟨e.source ∩ e ⁻¹' A, e.source ∩ e ⁻¹' B,
        e.continuousOn_toFun.isOpen_inter_preimage e.open_source hA,
        e.continuousOn_toFun.isOpen_inter_preimage e.open_source hB, ⟨hv, hvA⟩, ⟨hw, hwB⟩,
        (hd.preimage e).mono inf_le_right inf_le_right⟩
    · exact separated_by_continuous E.continuous_proj hx

/-- A fibre is closed in the total space. -/
theorem isProperMap_fibreMap (x : X) : IsProperMap (E.fibreMap x) := by
  have he : Set.range (TotalSpace.mk (F := ℝ) x : E.Fibre x → E.Total) = π ℝ E.Fibre ⁻¹' {x} :=
    Set.ext fun v => ⟨by rintro ⟨w, rfl⟩; rfl, fun h => ⟨E.vector v h, E.mk_vector v h⟩⟩
  exact IsClosedEmbedding.isProperMap (f := (TotalSpace.mk (F := ℝ) x : E.Fibre x → E.Total))
    ⟨⟨⟨rfl⟩, TotalSpace.mk_injective x⟩, he ▸ isClosed_singleton.preimage E.continuous_proj⟩

/-- The inclusion of a fibre as a map of the trivial twistings. -/
theorem isBundleMap_fibreMap (x : X) :
    IsBundleMap (trivialTwisting (MulAction.stabilizer G x) (E.Fibre x) ℂ)
      ((trivialTwisting G E.Total ℂ).along (stabilizerHom x)) (E.fibreMap x)
      (fun p => Along.mk _ ((E.fibreMap x p.1).out, p.2)) where
  continuous_map :=
    ((E.isProperMap_fibreMap x).continuous.comp continuous_fst).prodMk continuous_snd
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g p := Prod.ext (E.mk_smul g p.1) rfl

variable [CompactSpace G]

/-- The stabiliser of a point is compact. -/
instance compactSpace_stabilizer (x : X) : CompactSpace (MulAction.stabilizer G x) :=
  isCompact_iff_compactSpace.1 (isClosed_eq (continuous_id.smul continuous_const)
    continuous_const).isCompact

/-- The equivariant `K`-group with compact supports of the total space. -/
abbrev totalK : AddSubgroup (equivariantK0 (trivialTwisting G E.Total ℂ).action) :=
  (trivialTwisting G E.Total ℂ).twistedK

/-- A class `u` in the equivariant `K`-group with compact supports of the total space of `E` is a
**Thom class** of `E` when its restriction to the fibre over each point is the Thom class of a
module of spinors of this fibre, as a representation of the stabiliser of the point.  For every
compact group these are the classes whose restriction to each fibre freely generates the `K`-group
of the fibre with compact supports over the representation ring of the stabiliser and, multiplied by
its complex conjugate, gives the Thom class of the exterior algebra of the complexified fibre:
`KTheory.EquivariantVectorBundle.isThomClass_iff_conjClass`.  If the stabilisers are connected, it
is enough that the restriction freely generates over the representation ring and, without the
action, over the integers: `KTheory.EquivariantVectorBundle.isThomClass_iff_isFreeGenerator`.  For
other stabilisers, as the group of order five, it is not:
`KTheory.exists_isFreeGenerator_not_isThomClass`.  Spinors of a Euclidean fibre are an orientation
with a lift of the action to `Spin^c`: `KTheory.SpinorModule.exists_equiv_spincLifts`.

See more: standard textbooks
Convention: the fibres then have even dimension, and a Thom class exists over compact spaces only; spinors on each fibre are a `Spin^c` structure with its orientation. -/
def IsThomClass (u : E.totalK) : Prop :=
  ∀ x : X, ∃ (q : E.Fibre x → ℝ) (S : SpinorModule (MulAction.stabilizer G x) (E.Fibre x) q),
    (E.isBundleMap_fibreMap x).twistedMap (E.isProperMap_fibreMap x) u = S.compactThomClass

end EquivariantVectorBundle

/-- A **`K`-oriented vector bundle** over a compact Hausdorff space `X` with an action of a compact
group `G`: an equivariant real vector bundle with a Thom class in equivariant `K`-theory.  For every
compact group, a class on the total space of an equivariant vector bundle is of this kind exactly
when on each fibre it freely generates the `K`-group with compact supports over the representation
ring of the stabiliser and, multiplied by its complex conjugate, gives the Thom class of the
complexified fibre: `KTheory.KOrientedBundle.exists_eq_iff_conjClass`.  If the stabilisers are
connected, it is enough that on each fibre the class freely generates over the representation ring
and, without the action, over the integers: `KTheory.KOrientedBundle.exists_eq_iff_isFreeGenerator`.
The rank is even: `KTheory.KOrientedBundle.even_finrank`.

See more: standard textbooks
Convention: the rank is even; a bundle of odd rank is oriented after adding a trivial line. -/
structure KOrientedBundle (G X : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
    [ContinuousSMul G X] extends EquivariantVectorBundle G X where
  /-- The Thom class. -/
  thomClass : toEquivariantVectorBundle.totalK
  /-- It is a Thom class. -/
  isThomClass : toEquivariantVectorBundle.IsThomClass thomClass

namespace KOrientedBundle

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]
  (N : KOrientedBundle G X) (a : ℕ)

/-- The projection to `X` of the product of the total space with `ℝᵃ`. -/
def toBase : EquivariantMap G (Suspended G N.Total a) X :=
  ⟨⟨fun v => v.1.1, N.continuous_proj.comp continuous_fst⟩, fun g v => N.proj_smul g v.1⟩

/-- The closed embedding `(v, t) ↦ ((π v, t), v)` of the product of the total space with `ℝᵃ`. -/
def graph (v : Suspended G N.Total a) : Suspended G X a × N.Total :=
  ((v.1.1, v.2), v.1)

/-- It is a closed embedding, hence proper. -/
theorem isProperMap_graph : IsProperMap (N.graph a) := by
  have hc : Continuous (N.graph a) :=
    ((N.continuous_proj.comp continuous_fst).prodMk continuous_snd).prodMk continuous_fst
  have hg : Continuous fun q : Suspended G X a × N.Total => (q.2, q.1.2) :=
    continuous_snd.prodMk (continuous_snd.comp continuous_fst)
  refine IsClosedEmbedding.isProperMap ⟨.of_comp hc hg .id, ?_⟩
  have he : Set.range (N.graph a) = {q | q.1.1 = q.2.1} := by
    ext q
    constructor
    · rintro ⟨v, rfl⟩
      rfl
    · intro hq
      exact ⟨(q.2, q.1.2), Prod.ext (Prod.ext hq.symm rfl) rfl⟩
  rw [he]
  exact isClosed_eq (continuous_fst.comp continuous_fst) (N.continuous_proj.comp continuous_snd)

variable {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (σ : CompactOperatorBundle G X H P)

/-- The embedding as a map of the pull-backs of a twisting of `X`. -/
theorem isBundleMap_graph : IsBundleMap (σ.pullback (N.toBase a))
    ((σ.pullback (compFst (V := N.Total)
      (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X))).along (.id G)) (N.graph a)
    (fun q => ⟨(N.graph a q.1.1, q.1.2), q.2⟩) where
  continuous_map := (((N.isProperMap_graph a).continuous.comp (continuous_fst.comp
    continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g q := Subtype.ext (Prod.ext (Prod.ext (Prod.ext (N.proj_smul g q.1.1.1) rfl) rfl) rfl)

/-- The **Thom homomorphism** `K^{σ-a}(X) → K^{σ-a}(N)` of a `K`-oriented vector bundle with total
space `N`, for a twisting `σ` of `X` and its pull-back to `N`: a class is pulled back to `N` and
multiplied by the Thom class.  This product is the restriction of the exterior product to the graph
`v ↦ (π v, v)` of the projection.  On a product with a representation, and on every bundle
isomorphic to one, with the Thom class of its spinors, it is the Thom homomorphism of the
representation (`KTheory.KOrientedBundle.thomHom_eq`), which is an isomorphism for every compact
group and every twisting (`KTheory.CompactOperatorBundle.thomHom_bijective`).

See more: standard textbooks
Convention: for a `K`-oriented bundle, whose own twisting is trivial; groups are those with compact supports, degree `-a` being the product with `ℝᵃ`; the rank is even, so the degree does not change. -/
def thomHom : σ.TwistedKDegree a →+ (σ.pullback (N.toBase a)).twistedK :=
  ((N.isBundleMap_graph a σ).twistedMap (N.isProperMap_graph a)).comp
    (((σ.scalarPairing (V := N.Total) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)
      ).exteriorProduct IsHomeomorph.id).flip N.thomClass)

end KOrientedBundle

end KTheory

import Canon.HigherCat.SegalCondition.Widening.ConstantSpace
import Canon.HigherCat.SegalCondition.Widening.DiscreteLevels
import Canon.HigherCat.SegalCondition.Widening.IteratedPullback
import Canon.HigherCat.SegalCondition.Widening.SegalMapReplacement
import Canon.HigherCat.SegalCondition.Widening.StrictSegal
import Canon.HigherCat.SegalSpace.Sanity
import Canon.Lemmas.Topology.DeltaGeneratedWeakEquiv
import Canon.Lemmas.Topology.DeltaGeneratedCircle

/-!
# Tests of the Segal condition for simplicial topological spaces

The Segal maps are first read off: the chain of a simplex consists of its consecutive edges and
of constant paths at its inner vertices, the second Segal map has the faces `d₂` and `d₀` as its
two arrows, and the first Segal map is a homeomorphism, so that the condition only constrains
the levels `n ≥ 2`.  The spaces of chains are iterated homotopy fibre products in the sense of
`ContinuousMap.HomotopyPullback`: the space of chains of `m + 2` arrows is the homotopy fibre
product of the space of chains of `m + 1` arrows and the space of arrows.

Constant simplicial spaces are Segal spaces, whatever the space: a chain of arrows and paths
of a constant simplicial space on `T` is a chain of points of `T` joined by paths, and such a
chain can be shrunk to its first point.  The Segal maps of the constant simplicial space on the
unit interval are not surjective, so the fibre products of the condition are homotopy fibre
products and not strict ones, and the Segal maps are weak homotopy equivalences without being
bijections.

On a simplicial set with the discrete topology on its levels the condition is Mathlib's strict
Segal condition: nerves of categories satisfy it, the inner horn `Λ[2, 1]` does not, and the
condition agrees there with `HigherCat.IsSegalSpace`, the Segal condition for simplicial spaces
modelled by simplicial sets.

When the space of objects is discrete the homotopy fibre products are the strict ones, and the
condition is one on the strict Segal maps.  In general it is not: there is a simplicial space
whose strict Segal maps are homeomorphisms and which is not a Segal space.

The definition allows levels that are not Δ-generated and forms the homotopy fibre products
among all spaces.  When the levels are Δ-generated, the Segal maps lift to the Δ-generated
replacements of the spaces of chains, the homotopy fibre products formed among Δ-generated
spaces, and the condition holds exactly when these lifts are weak homotopy equivalences.  For
every simplicial space the condition is the same as
`CategoryTheory.SimplicialObject.IsSegalSpace`, which replaces the Segal maps by their
Δ-generated coreflections.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite
open scoped unitInterval

/-! ### The Segal maps -/

section SegalMaps

variable (X : SimplicialObject TopCat.{u})

/-- The source of an arrow is its face `d₁`. -/
theorem source_eq_δ : SatisfiesSegalCondition.source X = (X.δ 1).hom :=
  congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => (X.map f.op).hom)
    SimplexCategory.δ_one_eq_const.symm

/-- The target of an arrow is its face `d₀`. -/
theorem target_eq_δ : SatisfiesSegalCondition.target X = (X.δ 0).hom :=
  congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => (X.map f.op).hom)
    SimplexCategory.δ_zero_eq_const.symm

/-- The arrows of the chain of a simplex are its consecutive edges: the `i`-th one is the
restriction of the simplex to the edge `{i, i + 1}`. -/
theorem segalMap_apply_fst (m : ℕ) (x : X _⦋m + 1⦌) (i : Fin (m + 1)) :
    (SatisfiesSegalCondition.segalMap X m x).1.1 i =
      (X.map (SimplexCategory.mkOfSucc i).op).hom x :=
  rfl

/-- The paths of the chain of a simplex are constant: the `i`-th one stays at the vertex
`i + 1` of the simplex. -/
theorem segalMap_apply_snd (m : ℕ) (x : X _⦋m + 1⦌) (i : Fin m) (t : I) :
    (SatisfiesSegalCondition.segalMap X m x).1.2 i t =
      (X.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ i.succ.castSucc).op).hom x :=
  rfl

/-- The second Segal map sends a `2`-simplex to its faces `d₂`, the edge from the vertex `0` to
the vertex `1`, and `d₀`, the edge from the vertex `1` to the vertex `2`. -/
theorem segalMap_one_apply_fst (x : X _⦋2⦌) :
    (SatisfiesSegalCondition.segalMap X 1 x).1.1 0 = (X.δ 2).hom x ∧
      (SatisfiesSegalCondition.segalMap X 1 x).1.1 1 = (X.δ 0).hom x :=
  ⟨congrArg (fun f : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ => (X.map f.op).hom x)
      SimplexCategory.mkOfSucc_zero_eq_δ,
    congrArg (fun f : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ => (X.map f.op).hom x)
      SimplexCategory.mkOfSucc_one_eq_δ⟩

/-- The space of chains of one arrow is the space of arrows `X_1`. -/
def chainSpaceZeroHomeomorph : SatisfiesSegalCondition.ChainSpace X 0 ≃ₜ X _⦋1⦌ where
  toFun c := c.1.1 0
  invFun f := ⟨(fun _ => f, fun i => i.elim0), fun i => i.elim0⟩
  left_inv c := Subtype.ext (Prod.ext (funext fun i => by
    rw [Subsingleton.elim (α := Fin 1) i 0]) (funext fun i => i.elim0))
  right_inv _ := rfl
  continuous_toFun := (continuous_apply 0).comp (continuous_fst.comp continuous_subtype_val)
  continuous_invFun := Continuous.subtype_mk (Continuous.prodMk
    (continuous_pi fun _ => continuous_id) (continuous_pi fun i => i.elim0)) _

/-- The first Segal map is the identification of `X_1` with the space of chains of one
arrow. -/
theorem segalMap_zero_eq :
    SatisfiesSegalCondition.segalMap X 0 = ((chainSpaceZeroHomeomorph X).symm : C(_, _)) := by
  refine ContinuousMap.ext fun x => Subtype.ext (Prod.ext (funext fun i => ?_)
    (funext fun i : Fin 0 => i.elim0))
  rw [Subsingleton.elim (α := Fin 1) i 0]
  change (X.map (SimplexCategory.mkOfSucc (0 : Fin 1)).op).hom x = x
  rw [SimplexCategory.mkOfSucc_eq_id]
  simp

/-- The first Segal map of every simplicial space is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_segalMap_zero :
    (SatisfiesSegalCondition.segalMap X 0).IsWeakHomotopyEquiv := by
  rw [segalMap_zero_eq]
  exact Homeomorph.isWeakHomotopyEquiv _

/-- The Segal condition is a condition on the Segal maps of the levels `n ≥ 2`. -/
theorem satisfiesSegalCondition_iff_forall_succ :
    SatisfiesSegalCondition X ↔
      ∀ m : ℕ, (SatisfiesSegalCondition.segalMap X (m + 1)).IsWeakHomotopyEquiv :=
  ⟨fun h m => h (m + 1), fun h m => by
    cases m with
    | zero => exact isWeakHomotopyEquiv_segalMap_zero X
    | succ m => exact h m⟩

end SegalMaps

/-! ### The spaces of chains as iterated homotopy fibre products -/

section IteratedPullback

variable (X : SimplicialObject TopCat.{u}) (m : ℕ)

/-- The space of chains of `m + 2` arrows is the homotopy fibre product, in the sense of
`ContinuousMap.HomotopyPullback`, of the space of chains of `m + 1` arrows and the space of
arrows over the space of objects, along the target of the last arrow of a chain and the source
of an arrow: a chain of `m + 2` arrows is its last path, its first `m + 1` arrows with the
paths between them, and its last arrow. -/
theorem chainSpaceSuccHomeomorph_apply (c : SatisfiesSegalCondition.ChainSpace X (m + 1)) :
    (chainSpaceSuccHomeomorph X m c).1.1 = c.1.2 (Fin.last m) ∧
      (chainSpaceSuccHomeomorph X m c).1.2.2 = c.1.1 (Fin.last (m + 1)) ∧
      (∀ i : Fin (m + 1), (chainSpaceSuccHomeomorph X m c).1.2.1.1.1 i = c.1.1 i.castSucc) ∧
      ∀ i : Fin m, (chainSpaceSuccHomeomorph X m c).1.2.1.1.2 i = c.1.2 i.castSucc :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- The map along which the homotopy fibre product is formed takes a chain to the target of
its last arrow. -/
theorem lastTarget_apply (c : SatisfiesSegalCondition.ChainSpace X m) :
    lastTarget X m c = SatisfiesSegalCondition.target X (c.1.1 (Fin.last m)) :=
  rfl

end IteratedPullback

/-! ### Constant simplicial spaces -/

section Constant

/-- The constant simplicial space on any space `T` is a Segal space: a chain of points of `T`
joined by paths can be shrunk, path by path, to the constant chain at its first point. -/
theorem satisfiesSegalCondition_const (T : Type u) [TopologicalSpace T] :
    SatisfiesSegalCondition ((SimplicialObject.const TopCat.{u}).obj (TopCat.of T)) := by
  intro m
  induction m with
  | zero => exact isWeakHomotopyEquiv_segalMap_zero _
  | succ m ih => exact isWeakHomotopyEquiv_segalMap_const_succ m ih

/-- The constant simplicial space on the unit interval is a Segal space. -/
theorem satisfiesSegalCondition_const_unitInterval :
    SatisfiesSegalCondition ((SimplicialObject.const TopCat.{0}).obj (TopCat.of I)) :=
  satisfiesSegalCondition_const I

/-- The constant simplicial space on the discrete space with two points is a Segal space. -/
theorem satisfiesSegalCondition_const_bool :
    SatisfiesSegalCondition ((SimplicialObject.const TopCat.{0}).obj (TopCat.of Bool)) :=
  satisfiesSegalCondition_const Bool

/-- The second Segal map of the constant simplicial space on the unit interval is not
surjective: the two arrows of the chain of a simplex are the same point of the interval, while
the chain that joins the arrow `0` to the arrow `1` by the identity path has two different
arrows.  So the target of a Segal map is a homotopy fibre product, which is larger than the
strict one, and a Segal map that is a weak homotopy equivalence need not be a bijection. -/
theorem not_surjective_segalMap_const_unitInterval :
    ¬ Function.Surjective
      (SatisfiesSegalCondition.segalMap
        ((SimplicialObject.const TopCat.{0}).obj (TopCat.of I)) 1) := by
  intro h
  obtain ⟨x, hx⟩ := h ⟨((![0, 1] : Fin 2 → I), fun _ => ContinuousMap.id I), fun i =>
    ⟨by rw [Subsingleton.elim i 0]; rfl, by rw [Subsingleton.elim i 0]; rfl⟩⟩
  have h₀ : @Eq I x 0 := congrFun (congrArg (fun c => c.1.1) hx) 0
  have h₁ : @Eq I x 1 := congrFun (congrArg (fun c => c.1.1) hx) 1
  exact zero_ne_one (α := I) (h₀.symm.trans h₁)

end Constant

/-! ### Discrete levels -/

section Discrete

variable (Y : SSet.{u})

/-- Put the discrete topology on every level of a simplicial set `Y`.  The simplicial space so
obtained is a Segal space exactly when `Y` is strict Segal in the sense of Mathlib: each
simplex is determined by its spine, and each path of edges is the spine of a simplex. -/
theorem satisfiesSegalCondition_comp_discrete_iff :
    SatisfiesSegalCondition (Y ⋙ TopCat.discrete) ↔ Y.IsStrictSegal := by
  constructor
  · intro h
    refine ⟨fun n => ?_⟩
    cases n with
    | zero => exact spine_zero_bijective Y
    | succ m => exact (isWeakHomotopyEquiv_segalMap_comp_discrete_iff Y m).1 (h m)
  · intro h m
    exact (isWeakHomotopyEquiv_segalMap_comp_discrete_iff Y m).2 (h.segal (m + 1))

/-- The nerve of a category, with the discrete topology on its levels, is a Segal space. -/
theorem satisfiesSegalCondition_nerve_comp_discrete (C : Type u) [SmallCategory C] :
    SatisfiesSegalCondition (nerve C ⋙ TopCat.discrete) :=
  (satisfiesSegalCondition_comp_discrete_iff _).2 inferInstance

/-- The inner horn `Λ[2, 1]`, two composable arrows without a composite, is not a Segal space
when its levels are given the discrete topology. -/
theorem not_satisfiesSegalCondition_horn_comp_discrete :
    ¬ SatisfiesSegalCondition ((Λ[2, 1] : SSet.{u}) ⋙ TopCat.discrete) :=
  fun h => not_isStrictSegal_horn_two_one ((satisfiesSegalCondition_comp_discrete_iff _).1 h)

/-- On simplicial sets, the Segal condition for simplicial topological spaces with discrete
levels agrees with the one for simplicial spaces modelled by simplicial sets. -/
theorem satisfiesSegalCondition_comp_discrete_iff_isSegalSpace :
    SatisfiesSegalCondition (Y ⋙ TopCat.discrete) ↔
      IsSegalSpace (Y ⋙ SimplicialObject.const (Type u)) :=
  (satisfiesSegalCondition_comp_discrete_iff Y).trans (isSegalSpace_comp_discrete_iff Y).symm

end Discrete

/-! ### Strict fibre products -/

section Strict

/-- The strict Segal map takes a simplex to the arrows of its chain. -/
theorem strictSegalMapTop_apply (X : SimplicialObject TopCat.{u}) (m : ℕ) (x : X _⦋m + 1⦌)
    (i : Fin (m + 1)) :
    (strictSegalMapTop X m x).1 i = (X.map (SimplexCategory.mkOfSucc i).op).hom x :=
  rfl

/-- When the space of objects `X_0` is discrete, the homotopy fibre products are the strict
ones: the condition holds exactly when the strict Segal maps, into the strict fibre products
`X_1 ×_{X_0} ⋯ ×_{X_0} X_1`, are weak homotopy equivalences. -/
theorem satisfiesSegalCondition_iff_strictSegalMapTop_of_discrete (X : SimplicialObject TopCat.{u})
    [DiscreteTopology (X _⦋0⦌)] :
    SatisfiesSegalCondition X ↔ ∀ m : ℕ, (strictSegalMapTop X m).IsWeakHomotopyEquiv :=
  forall_congr' fun m => isWeakHomotopyEquiv_segalMap_iff_strictSegalMapTop X m

/-- Without a condition on the space of objects the strict fibre products are not enough: the
nerve of the topological category with the unit interval as its space of objects and one arrow
from `0` to `1` beside the identities has homeomorphisms as its strict Segal maps, and is not
a Segal space. -/
theorem exists_isHomeomorph_strictSegalMapTop_and_not_satisfiesSegalCondition :
    ∃ X : SimplicialObject TopCat.{0},
      (∀ m : ℕ, IsHomeomorph (strictSegalMapTop X m)) ∧ ¬ SatisfiesSegalCondition X :=
  ⟨CategoryTheory.SimplicialObject.arrowChains, isHomeomorph_strictSegalMapTop_arrowChains,
    not_satisfiesSegalCondition_arrowChains⟩

end Strict

/-! ### Δ-generated levels -/

section DeltaGenerated

open Topology

variable (X : SimplicialObject TopCat.{u})

/-- The Segal map of level `m + 1` of a simplicial space with Δ-generated levels, as a map into
the Δ-generated replacement of the space of chains: the set of chains with the topology
coinduced by the continuous maps from Euclidean spaces, which is the homotopy fibre product
formed among Δ-generated spaces. -/
def deltaSegalMap [∀ n : SimplexCategoryᵒᵖ, DeltaGeneratedSpace (X.obj n)] (m : ℕ) :
    C(X _⦋m + 1⦌, WithGeneratedByTopology (fun n : ℕ => Fin n → ℝ)
      (SatisfiesSegalCondition.ChainSpace X m)) :=
  DeltaGeneratedSpace.liftMap (SatisfiesSegalCondition.segalMap X m)

/-- For a simplicial space with Δ-generated levels the Segal condition does not depend on
whether the homotopy fibre products are formed among all spaces or among Δ-generated spaces:
it holds exactly when the Segal maps into the Δ-generated replacements of the spaces of chains
are weak homotopy equivalences. -/
theorem satisfiesSegalCondition_iff_deltaSegalMap
    [∀ n : SimplexCategoryᵒᵖ, DeltaGeneratedSpace (X.obj n)] :
    SatisfiesSegalCondition X ↔ ∀ m : ℕ, (deltaSegalMap X m).IsWeakHomotopyEquiv :=
  forall_congr' fun m =>
    ⟨fun h => WeakHomotopyEquivSanity.of_comp_left
        (DeltaGeneratedSpace.isWeakHomotopyEquiv_counitMap
          (Y := SatisfiesSegalCondition.ChainSpace X m)) (f := deltaSegalMap X m) h,
      fun h => WeakHomotopyEquivSanity.comp
        (DeltaGeneratedSpace.isWeakHomotopyEquiv_counitMap
          (Y := SatisfiesSegalCondition.ChainSpace X m)) h⟩

/-- The levels of a simplicial set with the discrete topology are Δ-generated. -/
instance deltaGeneratedSpace_comp_discrete (Y : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    DeltaGeneratedSpace ((Y ⋙ TopCat.discrete).obj n) :=
  DeltaGeneratedSpace.of_discreteTopology _

/-- The nerve of a category with the discrete topology on its levels is a Segal space with
Δ-generated levels, and its Segal maps into the homotopy fibre products formed among
Δ-generated spaces are weak homotopy equivalences. -/
theorem isWeakHomotopyEquiv_deltaSegalMap_nerve_comp_discrete (C : Type u) [SmallCategory C]
    (m : ℕ) : (deltaSegalMap (nerve C ⋙ TopCat.discrete) m).IsWeakHomotopyEquiv :=
  (satisfiesSegalCondition_iff_deltaSegalMap _).1
    (satisfiesSegalCondition_nerve_comp_discrete C) m

/-- The condition agrees, for every simplicial space, with
`CategoryTheory.SimplicialObject.IsSegalSpace`, the Segal condition of the complete Segal
spaces of this library, in which the Segal maps are replaced by their Δ-generated
coreflections and these are asked to be weak equivalences of Δ-generated spaces. -/
theorem satisfiesSegalCondition_iff_isSegalSpace :
    SatisfiesSegalCondition X ↔ X.IsSegalSpace :=
  forall_congr' fun m => isWeakHomotopyEquiv_segalMap_iff X m

end DeltaGenerated

end HigherCat

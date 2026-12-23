/-
Tests for actions of a topological group on the core of a higher category.
-/
import Canon.AlgebraicTopology.Quasicategory.CoreAction
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.OrderSpaceAntisymm
import Canon.Lemmas.HigherCat.PointCompletion
import Canon.Lemmas.HigherCat.ToConstGamma
import Canon.Lemmas.Quasicategory.TwoPointCoreBar
import Canon.Lemmas.Quasicategory.TwoPointCoreDiscrete
import Canon.Lemmas.Quasicategory.TwoPointCoreSign
import Canon.Lemmas.Topology.BarCone
import Canon.Lemmas.Topology.BarPair
import Canon.Lemmas.Topology.BarSign
import Canon.Lemmas.Topology.HomotopyAutContractible
import Canon.Lemmas.Topology.IntervalAut
import Canon.Lemmas.Topology.IntervalFlow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests for actions of a topological group on the core of a higher category

The actions of `G` on the core of a higher category `C` are the maps `BG → BAut(X)` for the
space `X = C^×`, the maps `SSet.GroupActionOnCore.OnSpace G X` (`eq_groupActionOnSpace_core`). Most
tests are stated for a space `X` given as a simplicial set, called a core below, and so they
hold for the core of every higher category.

* Higher categories: a Kan complex `K` is an `(∞, n)`-category for every `n`, and its core is
  `K`; on the core of the point a group has one action; the group `{1, -1}` acts on the core
  of the `(∞, n)`-category with two objects by the swap, an action that is not homotopic to
  the trivial action; the walking arrow is an `(∞, 1)`-category, its core is the space of its
  two objects, and `{1, -1}` acts on that core by exchanging them, again not trivially.
* Every group has the trivial action on every core, and on the core with one point no other;
  an action of the trivial group is a point of `BAut(C^×)`, these actions form a
  path-connected space, and any two are homotopic; the image of an action is connected.
* A continuous homomorphism `ρ : G → Aut(C^×)` gives the action `Bρ`, the only one with the
  values `|ρ g₁, …, ρ gₙ; t|` on the points `|g₁, …, gₙ; t|` of `BG`; a strict continuous
  action of `G` on the space `C^×` gives one through `g ↦ (x ↦ g • x)`. Actions restrict along
  continuous homomorphisms of groups.
* Isomorphic cores have the same actions, and for a category the actions on the core of its
  nerve are the actions on the nerve of its groupoid of isomorphisms.
* Example: the group `{1, -1}`, the orthogonal group in dimension one, acts on the core of the
  discrete category with two objects by the swap. This is not the trivial action, as a
  continuous function on `BAut(C^×)` shows, and it is not homotopic to the trivial action: the
  loop of `-1` in `BG` goes to a loop of `BAut(C^×)` that is not null-homotopic.
* Loops: an action sends the loop of the unit of `G` to a constant loop and the loop of a
  product `g h` to a loop homotopic to the image of the loop of `g` followed by that of `h`.
* The topologies of `G` and of `Aut(C^×)` enter. An action of a path-connected group, such as
  the circle, sends the loop of every group element to a null-homotopic loop, which the swap
  action of the discrete group `{1, -1}` does not; and the action of a homomorphism `ρ` sends
  the loop of `g` to a null-homotopic loop as soon as `ρ g` is joined to the identity by a path
  of self-equivalences.
* Example with a group that is not discrete: the real line acts on the realisation of the
  `1`-simplex, an interval, by a flow that fixes the two ends. The action is not trivial, and
  it sends the loop of every time to a null-homotopic loop.
* Self-equivalences, not only homeomorphisms: the group `{1, -1}` acts on the same interval by
  the flip, which exchanges the two ends. This action is not trivial, and it sends the loop of
  `-1` to a null-homotopic loop, because the flip is joined to the identity by a path of
  self-equivalences; on this contractible core every action of a homomorphism does so.
* An action sees only the homotopy type of the core: on a core whose space is contractible the
  actions of a group are all homotopic to the trivial action and form a path-connected space.
  So the flip action is homotopic to the trivial action, which the swap action is not: the
  actions of `{1, -1}` on the core with two points do not form a path-connected space.
* What fails: a function `BG → BAut(C^×)` with a disconnected image is not an action. An
  action need not keep base points.
* The models beneath: the classifying space is path-connected, a point for the trivial group
  and not for `{1, -1}`; the loop of `-1` in the classifying space of `{1, -1}` is not
  null-homotopic, while every loop of an element of a path-connected monoid is, and the loops
  of two self-equivalences joined by a path are homotopic; the self-equivalences of the core
  with two points contain the swap and do not contain a constant map, and their sign is a
  continuous homomorphism to `{1, -1}`.
-/

universe u

namespace SSet.GroupActionOnCore

open Simplicial Monoid

open Monoid.classifyingSpace Monoid.BarSimplex

section General

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : SSet.{u})

/-! ### The trivial action, and what every action satisfies -/

/-- The trivial action: the constant map at the base point of `BAut(C^×)`. -/
noncomputable def trivial : SSet.GroupActionOnCore.OnSpace G X :=
  ContinuousMap.const _ base

/-- Every topological group acts on every core, by the trivial action. -/
theorem nonempty : Nonempty (SSet.GroupActionOnCore.OnSpace G X) :=
  ⟨trivial G X⟩

/-- On the core with one point every topological group has exactly one action: the only
self-map of a point is the identity, and the classifying space of the trivial monoid is a
point. -/
theorem unique_of_point : Nonempty (Unique (SSet.GroupActionOnCore.OnSpace G (Δ[0] : SSet.{u}))) :=
  ⟨{ default := trivial G _
     uniq := fun _ => ContinuousMap.ext fun _ => Subsingleton.elim _ _ }⟩

/-- The space of actions of the trivial group on a core is path-connected: such an action is
a point of `BAut(C^×)`, and the classifying space of a monoid is path-connected. -/
theorem pathConnectedSpace_of_trivial_group :
    PathConnectedSpace (SSet.GroupActionOnCore.OnSpace PUnit.{u + 1} X) := by
  have hp : ∀ p : Monoid.classifyingSpace PUnit.{u + 1}, p = base :=
    fun p => Subsingleton.elim _ _
  refine ⟨⟨trivial _ X⟩, fun a b => ?_⟩
  obtain ⟨γ⟩ := PathConnectedSpace.joined (a base) (b base)
  exact ⟨{  toFun := fun t => ContinuousMap.const _ (γ t)
            continuous_toFun := ContinuousMap.continuous_const'.comp γ.continuous
            source' := DFunLike.ext _ _ fun p => by rw [hp p]; exact γ.source
            target' := DFunLike.ext _ _ fun p => by rw [hp p]; exact γ.target }⟩

/-- An action of the trivial group on a core is a point of `BAut(C^×)`: its value at the one
point of the classifying space of the trivial group. -/
noncomputable def trivialGroupEquiv :
    SSet.GroupActionOnCore.OnSpace PUnit.{u + 1} X ≃
      Monoid.classifyingSpace (ContinuousMap.HomotopyAut (SSet.toTop.obj X)) where
  toFun a := a base
  invFun p := ContinuousMap.const _ p
  left_inv a := DFunLike.ext _ _ fun q => congrArg a (Subsingleton.elim base q)
  right_inv _ := rfl

/-- The point of the trivial action of the trivial group is the base point. -/
theorem trivialGroupEquiv_trivial : trivialGroupEquiv X (trivial PUnit.{u + 1} X) = base :=
  rfl

/-- Any two actions of the trivial group on a core are homotopic maps. -/
theorem homotopic_of_trivial_group (a b : SSet.GroupActionOnCore.OnSpace PUnit.{u + 1} X) :
    ContinuousMap.Homotopic a b := by
  have hp : ∀ p : Monoid.classifyingSpace PUnit.{u + 1}, p = base :=
    fun p => Subsingleton.elim _ _
  obtain ⟨γ⟩ := PathConnectedSpace.joined (a base) (b base)
  exact ⟨{  toFun := fun q => γ q.1
            continuous_toFun := γ.continuous.comp continuous_fst
            map_zero_left := fun p => by rw [hp p]; exact γ.source
            map_one_left := fun p => by rw [hp p]; exact γ.target }⟩

/-- An action sees only the homotopy type of the core. If the space of the core is
contractible, as for a point or for the interval `|Δ[1]|`, the actions of every group form a
path-connected space: `Aut(C^×)` holds every self-equivalence up to homotopy, among them the
constant maps, and so its classifying space contracts. The classifying space of the
homeomorphisms of an interval does not. -/
theorem pathConnectedSpace_of_contractibleSpace [ContractibleSpace (SSet.toTop.obj X)] :
    PathConnectedSpace (SSet.GroupActionOnCore.OnSpace G X) := by
  obtain ⟨z, hz⟩ := ContinuousMap.HomotopyAut.exists_mul_eq_self (SSet.toTop.obj X)
  exact pathConnectedSpace_continuousMap_of_mul_eq hz _

/-- On a core whose space is contractible every action is homotopic to the trivial action. -/
theorem homotopic_trivial_of_contractibleSpace [ContractibleSpace (SSet.toTop.obj X)]
    (a : SSet.GroupActionOnCore.OnSpace G X) : ContinuousMap.Homotopic (trivial G X) a := by
  obtain ⟨z, hz⟩ := ContinuousMap.HomotopyAut.exists_mul_eq_self (SSet.toTop.obj X)
  exact homotopic_const_of_mul_eq hz a

/-- The image of an action is connected, since `BG` is: an action of a discrete group is not
an arbitrary family of points of `BAut(C^×)`, one for each group element. -/
theorem isPreconnected_range (a : SSet.GroupActionOnCore.OnSpace G X) :
    IsPreconnected (Set.range a) :=
  _root_.isPreconnected_range a.continuous

end General

section Constructions

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : SSet.{u}}

/-! ### Actions from homomorphisms to `Aut(C^×)` and from strict actions -/

/-- The action of a continuous homomorphism `ρ : G → Aut(C^×)`: the map `Bρ` of classifying
spaces. -/
noncomputable def ofMonoidHom (ρ : G →* ContinuousMap.HomotopyAut (SSet.toTop.obj X))
    (hρ : Continuous ρ) : SSet.GroupActionOnCore.OnSpace G X :=
  (Monoid.classifyingSpaceMap ρ hρ).hom

/-- A continuous homomorphism `ρ : G → Aut(C^×)` gives exactly one action that sends the point
`|g₁, …, gₙ; t|` of `BG` to the point `|ρ g₁, …, ρ gₙ; t|` of `BAut(C^×)`. -/
theorem existsUnique_apply_cell (ρ : G →* ContinuousMap.HomotopyAut (SSet.toTop.obj X))
    (hρ : Continuous ρ) :
    ∃! a : SSet.GroupActionOnCore.OnSpace G X, ∀ (n : ℕ) (x : BarSimplex G n)
      (t : SimplexCategory.toTop.{u}.obj ⦋n⦌), a (cell x t) = cell (push ρ x) t :=
  ⟨ofMonoidHom ρ hρ, fun _ x t => classifyingSpaceMap_cell ρ hρ x t, fun b hb =>
    ContinuousMap.ext fun p => by
      obtain ⟨n, x, t, rfl⟩ := exists_cell p
      exact (hb n x t).trans (classifyingSpaceMap_cell ρ hρ x t).symm⟩

/-- The action of `ρ` sends the edge of a group element `g` to the edge of `ρ g`. -/
theorem ofMonoidHom_cell_single (ρ : G →* ContinuousMap.HomotopyAut (SSet.toTop.obj X))
    (hρ : Continuous ρ) (g : G) (t : SimplexCategory.toTop.{u}.obj ⦋1⦌) :
    ofMonoidHom ρ hρ (cell (single g) t) = cell (single (ρ g)) t :=
  (classifyingSpaceMap_cell ρ hρ _ t).trans (by rw [push_single])

/-- The action of the trivial homomorphism is the trivial action. -/
theorem ofMonoidHom_one (h : Continuous (1 : G →* ContinuousMap.HomotopyAut (SSet.toTop.obj X))) :
    ofMonoidHom 1 h = trivial G X :=
  ContinuousMap.ext fun p => classifyingSpaceMap_one h p

/-- A continuous action of `G` on the space `C^×` in the strict sense, by homeomorphisms, gives
an action in the sense of the source: that of the homomorphism `g ↦ (x ↦ g • x)`. -/
noncomputable def ofAction (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : SSet.{u}) [MulAction G (SSet.toTop.obj X)] [ContinuousSMul G (SSet.toTop.obj X)] :
    SSet.GroupActionOnCore.OnSpace G X :=
  ofMonoidHom (ContinuousMap.HomotopyAut.ofAction G _)
    (ContinuousMap.HomotopyAut.continuous_ofAction G _)

/-- The action of a strict action sends the edge of `g` to the edge of a self-equivalence
whose underlying map is `x ↦ g • x`. -/
theorem ofAction_cell_single [MulAction G (SSet.toTop.obj X)]
    [ContinuousSMul G (SSet.toTop.obj X)] (g : G) (t : SimplexCategory.toTop.{u}.obj ⦋1⦌) :
    ∃ f : ContinuousMap.HomotopyAut (SSet.toTop.obj X), (∀ x, f.1 x = g • x) ∧
      ofAction G X (cell (single g) t) = cell (single f) t :=
  ⟨ContinuousMap.HomotopyAut.ofAction G _ g, fun _ => rfl, ofMonoidHom_cell_single _ _ g t⟩

/-! ### Restriction along a homomorphism of groups -/

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The restriction of an action of `G` along a continuous homomorphism `φ : H → G`: the
composite with `Bφ`. -/
noncomputable def restrict (φ : H →* G) (hφ : Continuous φ)
    (a : SSet.GroupActionOnCore.OnSpace G X) : SSet.GroupActionOnCore.OnSpace H X :=
  a.comp (Monoid.classifyingSpaceMap φ hφ).hom

/-- Restricting the action of a homomorphism `ρ` along `φ` gives the action of `ρ ∘ φ`. -/
theorem restrict_ofMonoidHom (φ : H →* G) (hφ : Continuous φ)
    (ρ : G →* ContinuousMap.HomotopyAut (SSet.toTop.obj X)) (hρ : Continuous ρ) :
    restrict φ hφ (ofMonoidHom ρ hρ) = ofMonoidHom (ρ.comp φ) (hρ.comp hφ) :=
  (congrArg TopCat.Hom.hom (Monoid.classifyingSpaceMap_comp φ ρ hφ hρ)).symm

/-- Restricting along the identity changes nothing. -/
theorem restrict_id (a : SSet.GroupActionOnCore.OnSpace G X) :
    restrict (MonoidHom.id G) continuous_id a = a := by
  unfold restrict
  rw [Monoid.classifyingSpaceMap_id]
  exact ContinuousMap.comp_id a

/-- The trivial action restricts to the trivial action. -/
theorem restrict_trivial (φ : H →* G) (hφ : Continuous φ) :
    restrict φ hφ (trivial G X) = trivial H X :=
  rfl

/-! ### Isomorphic cores, and the core of a nerve -/

variable {Y : SSet.{u}}

/-- The homeomorphism of realisations of an isomorphism of simplicial sets. -/
noncomputable def realisationHomeo (e : X ≅ Y) : SSet.toTop.obj X ≃ₜ SSet.toTop.obj Y :=
  TopCat.homeoOfIso (SSet.toTop.mapIso e)

/-- Isomorphic cores have the same actions: an isomorphism `e` conjugates the
self-equivalences, and the map of classifying spaces carries actions over. -/
noncomputable def congr (e : X ≅ Y) :
    SSet.GroupActionOnCore.OnSpace G X ≃ SSet.GroupActionOnCore.OnSpace G Y where
  toFun a := (Monoid.classifyingSpaceMap
    (ContinuousMap.HomotopyAut.conj (realisationHomeo e)).toMonoidHom
    (ContinuousMap.HomotopyAut.continuous_conj _)).hom.comp a
  invFun b := (Monoid.classifyingSpaceMap
    (ContinuousMap.HomotopyAut.conj (realisationHomeo e)).symm.toMonoidHom
    (ContinuousMap.HomotopyAut.continuous_conj_symm _)).hom.comp b
  left_inv a := ContinuousMap.ext fun p => classifyingSpaceMap_symm_apply
    (ContinuousMap.HomotopyAut.conj (realisationHomeo e))
    (ContinuousMap.HomotopyAut.continuous_conj _)
    (ContinuousMap.HomotopyAut.continuous_conj_symm _) (a p)
  right_inv b := ContinuousMap.ext fun p => classifyingSpaceMap_symm_apply
    (ContinuousMap.HomotopyAut.conj (realisationHomeo e)).symm
    (ContinuousMap.HomotopyAut.continuous_conj_symm _)
    (ContinuousMap.HomotopyAut.continuous_conj _) (b p)

/-- The trivial action corresponds to the trivial action. -/
theorem congr_trivial (e : X ≅ Y) : congr e (trivial G X) = trivial G Y :=
  ContinuousMap.ext fun _ => classifyingSpaceMap_base
    (ContinuousMap.HomotopyAut.conj (realisationHomeo e)).toMonoidHom
    (ContinuousMap.HomotopyAut.continuous_conj _)

/-- The action of a homomorphism `ρ` corresponds to the action of the homomorphism
`g ↦ |e| ∘ ρ g ∘ |e|⁻¹`. -/
theorem congr_ofMonoidHom (e : X ≅ Y)
    (ρ : G →* ContinuousMap.HomotopyAut (SSet.toTop.obj X)) (hρ : Continuous ρ) :
    congr e (ofMonoidHom ρ hρ) =
      ofMonoidHom ((ContinuousMap.HomotopyAut.conj (realisationHomeo e)).toMonoidHom.comp ρ)
        ((ContinuousMap.HomotopyAut.continuous_conj _).comp hρ) :=
  (congrArg TopCat.Hom.hom (Monoid.classifyingSpaceMap_comp ρ
    (ContinuousMap.HomotopyAut.conj (realisationHomeo e)).toMonoidHom hρ
    (ContinuousMap.HomotopyAut.continuous_conj _))).symm

/-- For a category `D`, seen as a higher category through its nerve, the core of the nerve is
the nerve of the groupoid of isomorphisms of `D`, and the actions on the one are the actions on
the other. -/
noncomputable def nerveCore (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (D : Type u) [CategoryTheory.SmallCategory D] :
    SSet.GroupActionOnCore.OnSpace G (SSet.coherentCore (CategoryTheory.nerve D)).toSSet ≃
      SSet.GroupActionOnCore.OnSpace G (CategoryTheory.nerve (CategoryTheory.Core D)) :=
  congr (SSet.coherentCoreNerve.iso D)

end Constructions

section Loops

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : SSet.{u}}

/-! ### The loops of the group elements, and the topology of the group -/

/-- An action turns the multiplication of the group into the composition of loops: the loop
of a product `g h` goes to a loop homotopic to the image of the loop of `g` followed by the
image of the loop of `h`, the `2`-simplex of `(g, h)` in `BG` filling the triangle. -/
theorem map_edge_mul_homotopic (a : SSet.GroupActionOnCore.OnSpace G X) (g h : G) :
    ((edge (g * h)).map a.continuous).Homotopic
      (((edge g).map a.continuous).trans ((edge h).map a.continuous)) := by
  have key := (edge_mul_homotopic g h).map (show C(_, _) from a)
  rwa [Path.map_trans] at key

/-- The loop of the unit of the group goes to a constant loop. -/
theorem map_edge_one (a : SSet.GroupActionOnCore.OnSpace G X) :
    (edge (1 : G)).map a.continuous = Path.refl (a base) := by
  rw [edge_one]
  rfl

/-- The topology of the group enters. An action of a path-connected group sends the loop of
every group element `g`, the edge of `g` in `BG`, to a null-homotopic loop of `BAut(C^×)`:
a path from `g` to the unit contracts the edge. -/
theorem map_edge_homotopic_refl_of_pathConnectedSpace [PathConnectedSpace G]
    (a : SSet.GroupActionOnCore.OnSpace G X) (g : G) :
    ((edge g).map a.continuous).Homotopic (Path.refl (a base)) :=
  (edge_homotopic_refl g).map (show C(_, _) from a)

/-- Example: every action of the circle group on a core sends the loop of every element of the
circle to a null-homotopic loop. -/
theorem map_edge_homotopic_refl_circle (X : SSet.{0}) (a : SSet.GroupActionOnCore.OnSpace Circle X)
    (z : Circle) : ((edge z).map a.continuous).Homotopic (Path.refl (a base)) :=
  map_edge_homotopic_refl_of_pathConnectedSpace a z

/-- The topology of the self-equivalences enters. If the self-equivalence `ρ g` of a group
element is joined to the identity by a path in `Aut(C^×)`, that is, is homotopic to the
identity through self-equivalences, then the action of `ρ` sends the loop of `g` to a
null-homotopic loop. -/
theorem ofMonoidHom_map_edge_homotopic_refl
    (ρ : G →* ContinuousMap.HomotopyAut (SSet.toTop.obj X)) (hρ : Continuous ρ) (g : G)
    (h : Joined (ρ g) 1) :
    ((edge g).map (ofMonoidHom ρ hρ).continuous).Homotopic
      (Path.refl (ofMonoidHom ρ hρ base)) := by
  obtain ⟨F⟩ := edge_one (M := ContinuousMap.HomotopyAut (SSet.toTop.obj X)) ▸
    edge_homotopic_of_joined h
  have hb : ofMonoidHom ρ hρ base = base := classifyingSpaceMap_base ρ hρ
  exact ⟨{  toFun := F
            continuous_toFun := F.continuous
            map_zero_left := fun r =>
              (F.apply_zero r).trans (classifyingSpaceMap_edge ρ hρ g r).symm
            map_one_left := fun r => (F.apply_one r).trans hb.symm
            prop' := fun s r hr => by
              rcases hr with rfl | rfl
              · exact (F.source s).trans (hb.symm.trans (congrArg _ (edge g).source.symm))
              · exact (F.target s).trans (hb.symm.trans (congrArg _ (edge g).target.symm)) }⟩

end Loops

section TwoPoints

open SSet.twoPointCore

/-! ### The swap of the core with two points -/

/-- The action of the group `{1, -1}` of units of the integers, the orthogonal group in
dimension one, on the core of the discrete category with two objects: `-1` swaps the two
objects. -/
noncomputable def swapAction : SSet.GroupActionOnCore.OnSpace ℤˣ SSet.twoPointCore :=
  ofMonoidHom (Int.unitsHom swapAut swapAut_mul_self) continuous_of_discreteTopology

/-- The swap action sends the edge of `-1` to the edge of the swap, a self-equivalence that
exchanges the two points of the core. -/
theorem swapAction_cell_single (t : SimplexCategory.toTop.{0}.obj ⦋1⦌) :
    swapAction (cell (single (-1)) t) = cell (single swapAut) t ∧
      swapAut.1 (pt 0) = pt 1 ∧ swapAut.1 (pt 1) = pt 0 ∧ pt 0 ≠ pt 1 :=
  ⟨(ofMonoidHom_cell_single _ _ _ t).trans (by rw [Int.unitsHom_neg_one]),
    (swapTop_pt 0).trans (by rw [Equiv.swap_apply_left]),
    (swapTop_pt 1).trans (by rw [Equiv.swap_apply_right]),
    fun h => absurd ((sep_pt 0).symm.trans ((congrArg sep h).trans (sep_pt 1))) (by decide)⟩

/-- The swap action is not the trivial action: at the middle of the edge of `-1` a continuous
real function on `BAut(C^×)` takes the value `1 / 2` on the first and `0` on the second. -/
theorem swapAction_ne_trivial :
    weight sepReal (swapAction Int.unitsEdgeMid) = 1 / 2 ∧
      weight sepReal (trivial ℤˣ SSet.twoPointCore Int.unitsEdgeMid) = 0 ∧
      swapAction ≠ trivial ℤˣ SSet.twoPointCore := by
  have h1 : weight sepReal (swapAction Int.unitsEdgeMid) = 1 / 2 :=
    (congrArg (weight sepReal) (swapAction_cell_single mid).1).trans weight_sepReal_swapEdgeMid
  have h2 : weight sepReal (trivial ℤˣ SSet.twoPointCore Int.unitsEdgeMid) = 0 :=
    weight_sepReal_base
  refine ⟨h1, h2, fun h => ?_⟩
  rw [h, h2] at h1
  norm_num at h1

/-- The swap action restricts to the trivial action of the trivial group. -/
theorem restrict_swapAction (h : Continuous (1 : PUnit.{1} →* ℤˣ)) :
    restrict 1 h swapAction = trivial PUnit.{1} SSet.twoPointCore :=
  (restrict_ofMonoidHom 1 h _ _).trans (ofMonoidHom_one _)

/-- The swap action is not homotopic to the trivial action, nor to any constant map: the sign
of a self-equivalence of the core with two points is a continuous homomorphism from
`Aut(C^×)` to `{1, -1}`, and it pulls a covering of `B{1, -1}` with two sheets back to
`BAut(C^×)`, along which the loop of the swap does not lift to a loop. With all self-maps in
place of the self-equivalences this would fail, a constant map contracting the loop. -/
theorem swapAction_not_homotopic_trivial :
    ¬ ContinuousMap.Homotopic swapAction (trivial ℤˣ SSet.twoPointCore) :=
  not_homotopic_const_of_sign signHom continuous_signHom swapAction (-1) swapAut
    (fun _ => (swapAction_cell_single _).1) signHom_swapAut base

/-- The actions of `{1, -1}` on the core with two points do not form a path-connected space:
no path of actions joins the swap action to the trivial action, since along such a path the
loop of the swap would become constant. On a core whose space is contractible the actions do
form a path-connected space. -/
theorem not_pathConnectedSpace_twoPointCore :
    ¬ PathConnectedSpace (SSet.GroupActionOnCore.OnSpace ℤˣ SSet.twoPointCore) := by
  intro H
  obtain ⟨γ⟩ := H.joined swapAction (trivial ℤˣ SSet.twoPointCore)
  have hγ : Continuous fun s : unitInterval =>
      (show C(_, _) from γ s).comp (edge (-1 : ℤˣ)).toContinuousMap :=
    (ContinuousMap.continuous_precomp _).comp γ.continuous
  have h := sign_eq_one_of_homotopy_const signHom continuous_signHom swapAut
    ⟨fun q : unitInterval × unitInterval =>
      ((show C(_, _) from γ q.1).comp (edge (-1 : ℤˣ)).toContinuousMap) q.2,
      (hγ.comp continuous_fst).eval continuous_snd⟩
    (fun r => by
      show (show C(_, _) from γ 0) (edge (-1 : ℤˣ) r) = _
      rw [γ.source]
      exact (swapAction_cell_single _).1)
    (fun s => by
      show (show C(_, _) from γ s) (edge (-1 : ℤˣ) 0) = (show C(_, _) from γ s) (edge (-1 : ℤˣ) 1)
      rw [(edge (-1 : ℤˣ)).source, (edge (-1 : ℤˣ)).target])
    (fun r => by
      show (show C(_, _) from γ 1) (edge (-1 : ℤˣ) r) = (show C(_, _) from γ 1) (edge (-1 : ℤˣ) 0)
      rw [γ.target]
      rfl)
  rw [signHom_swapAut] at h
  exact absurd h (by decide)

/-- The monodromy of the swap action: the loop of `-1` in `BG` goes to a loop of `BAut(C^×)`
that is not null-homotopic, unlike the loops of an action of a path-connected group. -/
theorem swapAction_map_edge_not_homotopic_refl :
    ¬ ((edge (-1 : ℤˣ)).map swapAction.continuous).Homotopic (Path.refl (swapAction base)) := by
  rintro ⟨F⟩
  have h := sign_eq_one_of_homotopy_const signHom continuous_signHom swapAut F.toContinuousMap
    (fun r => (F.apply_zero r).trans (swapAction_cell_single _).1)
    (fun s => (F.source s).trans (F.target s).symm)
    (fun r => (F.apply_one r).trans (F.apply_one 0).symm)
  rw [signHom_swapAut] at h
  exact absurd h (by decide)

/-- The monodromy of an action on the core with two points sees whether a group element
exchanges the two points: if the action of a homomorphism `ρ` sends the loop of `g` to a
null-homotopic loop, then `ρ g` keeps the two components. -/
theorem sep_eq_zero_of_map_edge_homotopic_refl {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G]
    (ρ : G →* ContinuousMap.HomotopyAut (SSet.toTop.obj SSet.twoPointCore)) (hρ : Continuous ρ)
    (g : G)
    (h : ((edge g).map (ofMonoidHom ρ hρ).continuous).Homotopic
      (Path.refl (ofMonoidHom ρ hρ base))) :
    sep ((ρ g).1 (pt 0)) = 0 := by
  obtain ⟨F⟩ := h
  have h1 := sign_eq_one_of_homotopy_const signHom continuous_signHom (ρ g) F.toContinuousMap
    (fun r => (F.apply_zero r).trans (classifyingSpaceMap_edge ρ hρ g r))
    (fun s => (F.source s).trans (F.target s).symm)
    (fun r => (F.apply_one r).trans (F.apply_one 0).symm)
  rw [signHom_apply] at h1
  exact by_contra fun h0 => absurd ((if_neg h0).symm.trans h1) (by decide)

/-- A map of spaces, with no base point kept: an action need not send the base point of `BG`
to the base point of `BAut(C^×)`. -/
theorem exists_apply_base_ne_base :
    ∃ a : SSet.GroupActionOnCore.OnSpace ℤˣ SSet.twoPointCore, a base ≠ base :=
  ⟨ContinuousMap.const _ swapEdgeMid, swapEdgeMid_ne_base⟩

/-- What fails: the function on `BG` that sends the base point to the base point of
`BAut(C^×)` and every other point to the middle of the edge of the swap is not an action of
the units of the integers on the core with two points. -/
theorem exists_function_ne_action :
    ∃ f : Monoid.classifyingSpace ℤˣ → Monoid.classifyingSpace
        (ContinuousMap.HomotopyAut (SSet.toTop.obj SSet.twoPointCore)),
      ∀ a : SSet.GroupActionOnCore.OnSpace ℤˣ SSet.twoPointCore, ⇑a ≠ f := by
  classical
  refine ⟨fun p => if p = base then base else swapEdgeMid, fun a h => ?_⟩
  refine not_isPreconnected_pair (s := Set.range a) ⟨base, ?_⟩ ⟨Int.unitsEdgeMid, ?_⟩ ?_
    (isPreconnected_range ℤˣ SSet.twoPointCore a)
  · rw [h]
    exact if_pos rfl
  · rw [h]
    exact if_neg Int.unitsEdgeMid_ne_base
  · rintro _ ⟨p, rfl⟩
    rw [h]
    by_cases hp : p = base
    · exact Or.inl (if_pos hp)
    · exact Or.inr (if_neg hp)

end TwoPoints

section Flow

open unitInterval

/-! ### A group that is not discrete: the flow of the real line on an interval -/

/-- The homeomorphism from the unit interval to the realisation of the `1`-simplex. -/
noncomputable def intervalHomeo : unitInterval ≃ₜ SSet.toTop.obj (Δ[1] : SSet.{0}) :=
  ((SimplexCategory.toTopHomeo ⦋1⦌).trans stdSimplexHomeomorphUnitInterval).symm

/-- Example with a group that is not discrete. The additive group of the real numbers, written
multiplicatively, acts on the realisation of the `1`-simplex, an interval, by the flow
`s • r = eˢ r / (1 - r + eˢ r)`, which fixes the two ends: a strict continuous action by
homeomorphisms, and so a map `BG → BAut`. The `1`-simplex is not a Kan complex; its
realisation is a space, contractible like the core of the point, on which the maps
`BG → BAut` are tested. -/
noncomputable def flowAction :
    SSet.GroupActionOnCore.OnSpace (Multiplicative ℝ) (Δ[1] : SSet.{0}) :=
  ofMonoidHom ((ContinuousMap.HomotopyAut.conj intervalHomeo).toMonoidHom.comp flowHom)
    ((ContinuousMap.HomotopyAut.continuous_conj _).comp continuous_flowHom)

/-- The flow action sends the edge of the time `s` to the edge of the self-equivalence
`r ↦ eˢ r / (1 - r + eˢ r)` of the interval. -/
theorem flowAction_cell_single (g : Multiplicative ℝ)
    (t : SimplexCategory.toTop.{0}.obj ⦋1⦌) :
    ∃ f : ContinuousMap.HomotopyAut (SSet.toTop.obj (Δ[1] : SSet.{0})),
      (∀ r : unitInterval, ((intervalHomeo.symm (f.1 (intervalHomeo r)) : unitInterval) : ℝ) =
        Real.exp (Multiplicative.toAdd g) * r /
          (1 - r + Real.exp (Multiplicative.toAdd g) * r)) ∧
      flowAction (cell (single g) t) = cell (single f) t :=
  ⟨ContinuousMap.HomotopyAut.conj intervalHomeo (flowHom g), fun r => by
    rw [ContinuousMap.HomotopyAut.conj_apply, intervalHomeo.symm_apply_apply,
      intervalHomeo.symm_apply_apply]
    exact flowHom_apply g r, ofMonoidHom_cell_single _ _ g t⟩

/-- The flow action is not the trivial action: for every time `s ≠ 0` the middle of the edge
of `s` does not go to the base point. -/
theorem flowAction_ne_trivial (g : Multiplicative ℝ) (hg : g ≠ 1) :
    flowAction (cell (single g) mid) ≠ base ∧
      flowAction ≠ trivial (Multiplicative ℝ) (Δ[1] : SSet.{0}) := by
  let r₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let φ : C(ContinuousMap.HomotopyAut (SSet.toTop.obj (Δ[1] : SSet.{0})), ℝ) :=
    ⟨fun f => ((intervalHomeo.symm (f.1 (intervalHomeo r₀)) : unitInterval) : ℝ),
      continuous_subtype_val.comp (intervalHomeo.symm.continuous.comp
        (ContinuousMap.HomotopyAut.continuous_eval (intervalHomeo r₀)))⟩
  have h1 : φ 1 = 1 / 2 := by
    show ((intervalHomeo.symm (intervalHomeo r₀) : unitInterval) : ℝ) = 1 / 2
    rw [intervalHomeo.symm_apply_apply]
  obtain ⟨f, hf, hcell⟩ := flowAction_cell_single g mid
  have h2 : φ f ≠ 1 / 2 := fun h => by
    have h3 : Real.exp (Multiplicative.toAdd g) * (1 / 2) /
        (1 - 1 / 2 + Real.exp (Multiplicative.toAdd g) * (1 / 2)) = 1 / 2 :=
      (hf r₀).symm.trans h
    have hpos := Real.exp_pos (Multiplicative.toAdd g)
    rw [div_eq_iff (by positivity)] at h3
    have h4 : Real.exp (Multiplicative.toAdd g) = 1 := by linarith
    exact hg (Real.exp_eq_one_iff _ |>.1 h4)
  have key : flowAction (cell (single g) mid) ≠ base := fun h => by
    have h5 := congrArg (weight φ) (hcell.symm.trans h)
    rw [weight_cell_single_mid, weight_base, h1] at h5
    exact h2 (by linarith)
  exact ⟨key, fun h => key (by rw [h]; rfl)⟩

/-- The real line is path-connected, so the flow action sends the loop of every time to a
null-homotopic loop: a non-trivial action of a group that is not discrete has no monodromy
around the edges, unlike the swap action of `{1, -1}`. -/
theorem flowAction_map_edge_homotopic_refl (g : Multiplicative ℝ) :
    ((edge g).map flowAction.continuous).Homotopic (Path.refl (flowAction base)) :=
  haveI : PathConnectedSpace (Multiplicative ℝ) :=
    Multiplicative.ofAdd.surjective.pathConnectedSpace continuous_ofAdd
  map_edge_homotopic_refl_of_pathConnectedSpace flowAction g

/-! ### Self-equivalences, not only homeomorphisms: the flip of an interval -/

/-- The self-equivalences of the realisation of the `1`-simplex form a path-connected monoid:
the interval is contractible, every continuous self-map of it is a self-equivalence, and the
straight-line homotopy joins it to the identity. -/
theorem pathConnectedSpace_homotopyAut_interval :
    PathConnectedSpace (ContinuousMap.HomotopyAut (SSet.toTop.obj (Δ[1] : SSet.{0}))) :=
  (ContinuousMap.HomotopyAut.conj intervalHomeo).surjective.pathConnectedSpace
    (ContinuousMap.HomotopyAut.continuous_conj _)

/-- On the contractible space `|Δ[1]|` the action of every homomorphism `ρ : G → Aut(C^×)`
sends the loop of every group element to a null-homotopic loop, because `Aut(C^×)` consists of
homotopy equivalences and is path-connected. -/
theorem ofMonoidHom_map_edge_homotopic_refl_interval {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G]
    (ρ : G →* ContinuousMap.HomotopyAut (SSet.toTop.obj (Δ[1] : SSet.{0}))) (hρ : Continuous ρ)
    (g : G) :
    ((edge g).map (ofMonoidHom ρ hρ).continuous).Homotopic
      (Path.refl (ofMonoidHom ρ hρ base)) :=
  haveI := pathConnectedSpace_homotopyAut_interval
  ofMonoidHom_map_edge_homotopic_refl ρ hρ g (PathConnectedSpace.joined _ _)

/-- The flip of the interval `|Δ[1]|`, `r ↦ 1 - r`, as a self-equivalence. -/
noncomputable def flipInterval : ContinuousMap.HomotopyAut (SSet.toTop.obj (Δ[1] : SSet.{0})) :=
  ContinuousMap.HomotopyAut.conj intervalHomeo flipAut

/-- The group `{1, -1}` acts on the interval `|Δ[1]|` by the flip `r ↦ 1 - r`, which exchanges
the two ends. -/
noncomputable def flipAction : SSet.GroupActionOnCore.OnSpace ℤˣ (Δ[1] : SSet.{0}) :=
  ofMonoidHom (Int.unitsHom flipInterval (by
    unfold flipInterval
    rw [← map_mul, flipAut_mul_self, map_one])) continuous_of_discreteTopology

/-- The flip action sends the edge of `-1` to the edge of the flip `r ↦ 1 - r`. -/
theorem flipAction_cell_single (t : SimplexCategory.toTop.{0}.obj ⦋1⦌) :
    (∀ r : unitInterval,
        intervalHomeo.symm (flipInterval.1 (intervalHomeo r)) = unitInterval.symm r) ∧
      flipAction (cell (single (-1)) t) = cell (single flipInterval) t :=
  ⟨fun r => by
    unfold flipInterval
    rw [ContinuousMap.HomotopyAut.conj_apply, intervalHomeo.symm_apply_apply,
      intervalHomeo.symm_apply_apply]
    rfl, (ofMonoidHom_cell_single _ _ _ t).trans (by rw [Int.unitsHom_neg_one])⟩

/-- The flip action is not the trivial action. -/
theorem flipAction_ne_trivial :
    flipAction (cell (single (-1)) mid) ≠ base ∧
      flipAction ≠ trivial ℤˣ (Δ[1] : SSet.{0}) := by
  let φ : C(ContinuousMap.HomotopyAut (SSet.toTop.obj (Δ[1] : SSet.{0})), ℝ) :=
    ⟨fun f => ((intervalHomeo.symm (f.1 (intervalHomeo 0)) : unitInterval) : ℝ),
      continuous_subtype_val.comp (intervalHomeo.symm.continuous.comp
        (ContinuousMap.HomotopyAut.continuous_eval (intervalHomeo 0)))⟩
  have h1 : φ 1 = 0 := by
    show ((intervalHomeo.symm (intervalHomeo 0) : unitInterval) : ℝ) = 0
    rw [intervalHomeo.symm_apply_apply]
    rfl
  have h2 : φ flipInterval = 1 := by
    show ((intervalHomeo.symm (flipInterval.1 (intervalHomeo 0)) : unitInterval) : ℝ) = 1
    rw [(flipAction_cell_single mid).1 0, unitInterval.symm_zero]
    rfl
  have key : flipAction (cell (single (-1)) mid) ≠ base := fun h => by
    have h5 := congrArg (weight φ) ((flipAction_cell_single mid).2.symm.trans h)
    rw [weight_cell_single_mid, weight_base, h1, h2] at h5
    norm_num at h5
  exact ⟨key, fun h => key (by rw [h]; rfl)⟩

/-- Self-equivalences, not only homeomorphisms up to isotopy. The flip of the interval
exchanges the two ends, and yet the flip action sends the loop of `-1` to a null-homotopic
loop: the flip is joined to the identity by a path of self-equivalences, the straight-line
homotopy, though by no path of homeomorphisms. Compare the swap of the core with two points,
whose loop is not null-homotopic. -/
theorem flipAction_map_edge_homotopic_refl :
    ((edge (-1 : ℤˣ)).map flipAction.continuous).Homotopic (Path.refl (flipAction base)) :=
  ofMonoidHom_map_edge_homotopic_refl_interval _ _ _

/-- The interval `|Δ[1]|` is contractible. So the flip action, which is not the trivial action,
is homotopic to it and joined to it by a path of actions, while the swap action on the core
with two points is not homotopic to the trivial one: the two actions move the two ends of an
interval and the two points of a discrete core in the same way, and differ because the first
space is contractible. -/
theorem flipAction_homotopic_trivial :
    ContinuousMap.Homotopic (trivial ℤˣ (Δ[1] : SSet.{0})) flipAction ∧
      Joined (trivial ℤˣ (Δ[1] : SSet.{0})) flipAction :=
  haveI : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  haveI : ContractibleSpace (SSet.toTop.obj (Δ[1] : SSet.{0})) :=
    intervalHomeo.symm.contractibleSpace
  ⟨homotopic_trivial_of_contractibleSpace _ _ flipAction,
    (pathConnectedSpace_of_contractibleSpace ℤˣ (Δ[1] : SSet.{0})).joined _ _⟩

end Flow

section HigherCategories

open HigherCat CategoryTheory

/-! ### Higher categories and their cores -/

section

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The tests of this file are stated for the maps `BG → BAut(X)` of a space `X`, given as a
simplicial set. The actions of `G` on the core of a higher category `C` are these maps for the
core `X = C^×`, the space of objects of `C`: each test holds for the core of every higher
category. -/
theorem eq_groupActionOnSpace_core {n : ℕ}
    (C : ObjectProperty.FullSubcategory (IsInftyNCategory.{u} (n := n))) :
    SSet.GroupActionOnCore G C = SSet.GroupActionOnCore.OnSpace G C.obj.core :=
  rfl

/-- Every topological group acts on the core of every higher category. -/
theorem nonempty_core {n : ℕ}
    (C : ObjectProperty.FullSubcategory (IsInftyNCategory.{u} (n := n))) :
    Nonempty (SSet.GroupActionOnCore G C) :=
  nonempty G C.obj.core

/-- An ∞-groupoid as a higher category: a Kan complex `K`, as the n-uple simplicial space
constant at `K`, is an `(∞, n)`-category, for every `n`. -/
noncomputable def ofKan (n : ℕ) (K : SSet.{u}) [SSet.KanComplex K] :
    ObjectProperty.FullSubcategory (IsInftyNCategory.{u} (n := n)) :=
  ⟨NUpleSimplicialSpace.const n K, isCompleteNFoldSegal_const_of_kanComplex n K⟩

/-- The core of an ∞-groupoid is the ∞-groupoid: the actions of `G` on the core of the
`(∞, n)`-category of a Kan complex `K` are the maps `BG → BAut(K)`, whatever `n` is. -/
theorem groupActionOnCore_ofKan (n : ℕ) (K : SSet.{u}) [SSet.KanComplex K] :
    SSet.GroupActionOnCore G (ofKan n K) = SSet.GroupActionOnCore.OnSpace G K :=
  rfl

/-- The point as an `(∞, n)`-category. -/
noncomputable def pointCategory (n : ℕ) :
    ObjectProperty.FullSubcategory (IsInftyNCategory.{u} (n := n)) :=
  ⟨NUpleSimplicialSpace.const n (Δ[0] : SSet.{u}), isCompleteNFoldSegal_const_point n⟩

/-- On the core of the point every topological group has exactly one action. -/
theorem unique_pointCategory (n : ℕ) :
    Nonempty (Unique (SSet.GroupActionOnCore G (pointCategory.{u} n))) :=
  unique_of_point G

end

/-- The ∞-groupoid with two points as an `(∞, n)`-category: the n-uple simplicial space
constant at the core of the discrete category with two objects, a discrete simplicial set. -/
noncomputable def twoPointCategory (n : ℕ) :
    ObjectProperty.FullSubcategory (IsInftyNCategory.{0} (n := n)) :=
  ⟨NUpleSimplicialSpace.const n SSet.twoPointCore,
    IsCompleteNFoldSegal.of_iso ((Functor.const _).mapIso SSet.twoPointCore.discreteIso.symm)
      (isCompleteNFoldSegal_const_of_kanComplex n (discrete.obj (Fin 2)))⟩

/-- The group `{1, -1}` acts on the core of the `(∞, n)`-category with two objects and no
other morphisms by the swap of the two objects. -/
noncomputable def swapActionCore (n : ℕ) : SSet.GroupActionOnCore ℤˣ (twoPointCategory n) :=
  swapAction

/-- A higher category with a non-trivial action on its core, for every `n`: the swap action of
`{1, -1}` on the core of the `(∞, n)`-category with two objects is not the trivial action and
is not homotopic to it, and the actions of `{1, -1}` on this core do not form a path-connected
space. -/
theorem swapActionCore_not_homotopic_trivial (n : ℕ) :
    swapActionCore n ≠ trivial ℤˣ (twoPointCategory n).obj.core ∧
      ¬ ContinuousMap.Homotopic (swapActionCore n) (trivial ℤˣ (twoPointCategory n).obj.core) ∧
      ¬ PathConnectedSpace (SSet.GroupActionOnCore ℤˣ (twoPointCategory n)) :=
  ⟨swapAction_ne_trivial.2.2, swapAction_not_homotopic_trivial,
    not_pathConnectedSpace_twoPointCore⟩

/-- The walking arrow `0 → 1` as an `(∞, 1)`-category: the nerve of the order `{0 < 1}`, with
discrete levels. -/
noncomputable def arrowCategory : ObjectProperty.FullSubcategory (IsInftyNCategory.{0} (n := 1)) :=
  ⟨NUpleSimplicialSpace.ofSimplicial.obj (orderSpace (Fin 2)),
    (NUpleSimplicialSpace.isCompleteNFoldSegal_ofSimplicial_iff _).2
      ((isCompleteSegalSpace_orderSpace_iff _).2 fun _ _ => le_antisymm)⟩

/-- The core of the walking arrow is the space of its two objects: the arrow `0 → 1` is not
invertible and is left out, and the core is the discrete simplicial set on the two vertices of
the nerve, isomorphic to the core of the discrete category with two objects. -/
noncomputable def arrowCoreIso : SSet.twoPointCore ≅ arrowCategory.obj.core :=
  SSet.twoPointCore.discreteIso ≪≫ discrete.mapIso (Equiv.toIso
    { toFun := orderNerve.vertex
      invFun := orderNerve.pt
      left_inv := fun _ => rfl
      right_inv := orderNerve.vertex_pt })

/-- The group `{1, -1}` acts on the core of the walking arrow by exchanging its two objects. -/
noncomputable def arrowSwapAction : SSet.GroupActionOnCore ℤˣ arrowCategory :=
  congr arrowCoreIso swapAction

/-- A higher category that is not an ∞-groupoid, with a non-trivial action on its core: the
action of `{1, -1}` that exchanges the two objects of the walking arrow is not the trivial
action and is not homotopic to it. -/
theorem arrowSwapAction_not_homotopic_trivial :
    arrowSwapAction ≠ trivial ℤˣ arrowCategory.obj.core ∧
      ¬ ContinuousMap.Homotopic arrowSwapAction (trivial ℤˣ arrowCategory.obj.core) := by
  have ht : (congr arrowCoreIso).symm (trivial ℤˣ arrowCategory.obj.core) =
      trivial ℤˣ SSet.twoPointCore :=
    (Equiv.symm_apply_eq _).2 (congr_trivial arrowCoreIso).symm
  refine ⟨fun h => swapAction_ne_trivial.2.2
    ((congr arrowCoreIso).injective (h.trans (congr_trivial arrowCoreIso).symm)), fun h => ?_⟩
  have h2 : ContinuousMap.Homotopic ((congr arrowCoreIso).symm arrowSwapAction)
      ((congr arrowCoreIso).symm (trivial ℤˣ arrowCategory.obj.core)) :=
    ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl _) h
  rw [ht] at h2
  exact swapAction_not_homotopic_trivial
    ((congrArg (fun a => ContinuousMap.Homotopic a (trivial ℤˣ SSet.twoPointCore))
      ((congr arrowCoreIso).symm_apply_apply swapAction)).mp h2)

end HigherCategories

section Models

open SSet.twoPointCore

/-! ### The classifying spaces and the self-equivalences beneath -/

/-- The classifying space of a monoid with a topology is path-connected. -/
theorem classifyingSpace_pathConnected (M : Type u) [Monoid M] [TopologicalSpace M] :
    PathConnectedSpace (Monoid.classifyingSpace M) :=
  inferInstance

/-- The classifying space of the trivial group is a point, and that of the group `{1, -1}` is
not. -/
theorem classifyingSpace_point_iff :
    Subsingleton (Monoid.classifyingSpace PUnit.{u + 1}) ∧
      ¬ Subsingleton (Monoid.classifyingSpace ℤˣ) :=
  ⟨inferInstance, fun _ => Int.unitsEdgeMid_ne_base (Subsingleton.elim _ _)⟩

/-- The fundamental group of the classifying space sees the group: the loop of `-1` in the
classifying space of the discrete group `{1, -1}` is not null-homotopic, while the loop of
every element of a path-connected monoid is, and the loops of two elements joined by a path are
homotopic. -/
theorem classifyingSpace_edge_homotopic :
    ¬ (edge (-1 : ℤˣ)).Homotopic (Path.refl base) ∧
      (∀ (M : Type u) [Monoid M] [TopologicalSpace M] [PathConnectedSpace M] (m : M),
        (edge m).Homotopic (Path.refl base)) ∧
      ∀ (M : Type u) [Monoid M] [TopologicalSpace M] (m m' : M), Joined m m' →
        (edge m).Homotopic (edge m') :=
  ⟨fun h => absurd
      (sign_eq_one_of_edge_homotopic_refl (MonoidHom.id ℤˣ) continuous_id (-1) h) (by decide),
    fun _ _ _ _ m => edge_homotopic_refl m, fun _ _ _ _ _ h => edge_homotopic_of_joined h⟩

/-- The sign of a self-equivalence of the core with two points, `1` if it keeps the two
components and `-1` if it exchanges them, is a continuous homomorphism from `Aut(C^×)` to
`{1, -1}` with the value `-1` on the swap. -/
theorem homotopyAut_sign :
    ∃ χ : ContinuousMap.HomotopyAut (SSet.toTop.obj SSet.twoPointCore) →* ℤˣ,
      Continuous χ ∧ χ swapAut = -1 ∧
        ∀ f, χ f = 1 ↔ SSet.twoPointCore.sep (f.1 (pt 0)) = 0 :=
  ⟨signHom, continuous_signHom, signHom_swapAut, fun f => by
    rw [signHom_apply]
    exact ⟨fun h => by_contra fun h0 => absurd ((if_neg h0).symm.trans h) (by decide),
      fun h => if_pos h⟩⟩

/-- The self-equivalences of a point are trivial; those of the core with two points contain
the swap, which is not the identity and whose square is. -/
theorem homotopyAut_examples :
    Subsingleton (ContinuousMap.HomotopyAut (SSet.toTop.obj (Δ[0] : SSet.{u}))) ∧
      swapAut ≠ 1 ∧ swapAut * swapAut = 1 :=
  ⟨inferInstance, swapAut_ne_one, swapAut_mul_self⟩

/-- Self-equivalences, not all self-maps: the constant map of the core with two points at its
first point is not a self-equivalence. -/
theorem homotopyAut_not_const :
    ¬ ∃ f : ContinuousMap.HomotopyAut (SSet.toTop.obj SSet.twoPointCore),
      ∀ x, f.1 x = pt 0 := by
  rintro ⟨f, hf⟩
  obtain ⟨e, he⟩ := f.2
  obtain ⟨F⟩ := e.left_inv
  have key : ∀ a : Fin 2, sep (e.invFun (pt 0)) = a := fun a => by
    have hc : Continuous fun t : unitInterval => sep (F (t, pt a)) :=
      sep.hom.continuous.comp
        (F.continuous.comp (Continuous.prodMk continuous_id continuous_const))
    have h := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
    simp only [ContinuousMap.Homotopy.apply_zero, ContinuousMap.Homotopy.apply_one,
      ContinuousMap.comp_apply, ContinuousMap.id_apply] at h
    have h2 : e.toFun (pt a) = pt 0 := by rw [he]; exact hf (pt a)
    rw [h2, sep_pt] at h
    exact h
  exact absurd ((key 0).symm.trans (key 1)) (by decide)

/-- For a locally compact space the self-equivalences are a topological monoid. -/
theorem homotopyAut_continuousMul (T : Type u) [TopologicalSpace T] [LocallyCompactSpace T] :
    ContinuousMul (ContinuousMap.HomotopyAut T) :=
  inferInstance

end Models

end SSet.GroupActionOnCore

/-
The homotopy colimits of the restrictions of a cube-shaped homotopy coherent diagram.
-/
import Canon.Lemmas.Burnside.RealizationMap
import Canon.Lemmas.HomotopyCoherent.RestrictMap
import Canon.Lemmas.Topology.Collapse

/-!
# Restrictions of a diagram on the cube and their homotopy colimits

Let `G` be a homotopy coherent diagram of pointed spaces on the cube category `2^n`.  For a
convex set `S` of vertices the restriction of `G` to `S` is again a diagram on the cube, and
its extension to `2^n_+` has a homotopy colimit, the *part of the realisation over `S`*.  The
strict maps between the restrictions induce maps between these homotopy colimits: inclusions
of the parts over subsets that no morphism leaves, and collapses onto the parts over subsets
that no morphism enters.  A family of maps of the spaces of two diagrams that is strict on a
convex set induces a map of the parts over this set, compatibly with the inclusions and the
collapses.

The diagram `G` *has cofibre sequences* when, for every convex set `S` and every subset `T` of
`S` that no morphism leaves inside `S`, the inclusion of the part over `T` in the part over `S`
is an embedding with cofibred range, and the map to the part over the complement of `T` in `S`
is a collapse of this range.

## Main definitions

* `Burnside.CubePlus.restrictHocolim G S hS`: the part of the realisation over `S`.
* `Burnside.CubePlus.restrictHocolimMap G hS hU h`: the map from the part over `S` to the part
  over `U`.
* `Burnside.CubePlus.restrictHocolimOfStrictMap φ hS`: the map of the parts over `S` induced
  by a family of maps of the spaces of two diagrams that is strict on `S`.
* `Burnside.CubePlus.HasCofibreSequences G`: the parts of the realisation form cofibre
  sequences.
-/

universe w

open CategoryTheory HomotopyCoherentDiagram Topology

namespace HomotopyCoherentDiagram.Hocolim

variable {C : Type*} [Category C] {X X' : C → Type*} [∀ c, TopologicalSpace (X c)]
  [∀ c, TopologicalSpace (X' c)] {pt : ∀ c, X c} {pt' : ∀ c, X' c}
  {F : HomotopyCoherentDiagram X pt} {G : HomotopyCoherentDiagram X' pt'}

/-- Two strict maps with the same maps of the spaces induce the same map of the homotopy
colimits. -/
theorem map_eq_of_toFun_eq {φ ψ : StrictMap F G} (h : ∀ c a, φ.toFun c a = ψ.toFun c a)
    (z : (Hocolim F).right) : map φ z = map ψ z := by
  induction z using induction_on F with
  | base => rfl
  | mk p t a => exact congrArg (mk G p t) (h _ a)

/-- A strict map all of whose maps are constant induces the constant map of the homotopy
colimits. -/
theorem map_eq_pt_of_toFun_eq_pt {φ : StrictMap F G} (h : ∀ c a, φ.toFun c a = pt' c)
    (z : (Hocolim F).right) : map φ z = (Hocolim G).pt := by
  induction z using induction_on F with
  | base => rfl
  | mk p t a =>
    rw [map_mk, h]
    exact mk_base G p t

/-- The homotopy colimit of a diagram of spaces with at most one point is a point. -/
theorem subsingleton_of_forall_subsingleton (F : HomotopyCoherentDiagram X pt)
    (h : ∀ c, Subsingleton (X c)) : Subsingleton (Hocolim F).right := by
  refine ⟨fun z z' => ?_⟩
  have key : ∀ z : (Hocolim F).right, z = (Hocolim F).pt := by
    intro z
    induction z using induction_on F with
    | base => rfl
    | mk p t a =>
      rw [(h _).elim a (pt _)]
      exact mk_base F p t
  rw [key z, key z']

end HomotopyCoherentDiagram.Hocolim

namespace Burnside

namespace CubePlus

variable {n : ℕ} {X : Cube n → Type w} [∀ v, TopologicalSpace (X v)] {base : ∀ v, X v}
  (G : HomotopyCoherentDiagram X base)

/-- The part of the realisation of a diagram `G` on the cube over a convex set `S` of vertices:
the homotopy colimit of the extension to `2^n_+` of the restriction of `G` to `S`. -/
noncomputable abbrev restrictHocolim (S : Set (Cube n)) (hS : IsConvex S) : PointedTopCat.{w} :=
  Hocolim (extend (G.restrict S hS))

/-- The map from the part of the realisation over `S` to the part over `U`, for two convex sets
such that every morphism from `S` to `U` starts in `U` and ends in `S`. -/
noncomputable def restrictHocolimMap {S U : Set (Cube n)} (hS : IsConvex S) (hU : IsConvex U)
    (h : IsRestrictable S U) :
    C((restrictHocolim G S hS).right, (restrictHocolim G U hU).right) :=
  Hocolim.map (extendStrictMap (G.restrictTo hS hU h))

/-- The maps between the parts of the realisation keep the base points. -/
@[simp]
theorem restrictHocolimMap_pt {S U : Set (Cube n)} (hS : IsConvex S) (hU : IsConvex U)
    (h : IsRestrictable S U) :
    restrictHocolimMap G hS hU h (restrictHocolim G S hS).pt = (restrictHocolim G U hU).pt :=
  rfl

/-- The maps between the parts of the realisation compose, if the middle set contains the
common part of the outer ones. -/
theorem restrictHocolimMap_restrictHocolimMap {S M U : Set (Cube n)} (hS : IsConvex S)
    (hM : IsConvex M) (hU : IsConvex U) (hSM : IsRestrictable S M) (hMU : IsRestrictable M U)
    (hSU : IsRestrictable S U) (hsub : S ∩ U ⊆ M) (z : (restrictHocolim G S hS).right) :
    restrictHocolimMap G hM hU hMU (restrictHocolimMap G hS hM hSM z) =
      restrictHocolimMap G hS hU hSU z := by
  change Hocolim.map _ (Hocolim.map _ z) = Hocolim.map _ z
  rw [← ContinuousMap.comp_apply, ← Hocolim.map_comp]
  refine Hocolim.map_eq_of_toFun_eq (fun x a => ?_) z
  cases x with
  | vertex v => exact restrictToFun_restrictToFun hsub v a
  | star => rfl

/-- The map from a part of the realisation to itself is the identity. -/
theorem restrictHocolimMap_self {S : Set (Cube n)} (hS : IsConvex S) (h : IsRestrictable S S)
    (z : (restrictHocolim G S hS).right) : restrictHocolimMap G hS hS h z = z := by
  have h1 : restrictHocolimMap G hS hS h z =
      Hocolim.map (StrictMap.id (extend (G.restrict S hS))) z := by
    refine Hocolim.map_eq_of_toFun_eq (fun x a => ?_) z
    cases x with
    | vertex v => exact restrictToFun_self S v a
    | star => rfl
  rw [h1, Hocolim.map_id]
  rfl

/-- The map between the parts of the realisation over two sets without a common vertex is
constant. -/
theorem restrictHocolimMap_of_disjoint {S U : Set (Cube n)} (hS : IsConvex S) (hU : IsConvex U)
    (h : IsRestrictable S U) (hd : Disjoint S U) (z : (restrictHocolim G S hS).right) :
    restrictHocolimMap G hS hU h z = (restrictHocolim G U hU).pt := by
  refine Hocolim.map_eq_pt_of_toFun_eq_pt (fun x a => ?_) z
  cases x with
  | vertex v => exact restrictToFun_of_disjoint hd v a
  | star => rfl

/-- The part of the realisation over the empty set of vertices is a point. -/
theorem subsingleton_restrictHocolim_empty (hS : IsConvex (∅ : Set (Cube n))) :
    Subsingleton (restrictHocolim G ∅ hS).right := by
  refine Hocolim.subsingleton_of_forall_subsingleton _ fun x => ?_
  cases x with
  | vertex v =>
    exact ⟨fun a b => (RestrictSpace.eq_pt_of_notMem (Set.notMem_empty v) a).trans
      (RestrictSpace.eq_pt_of_notMem (Set.notMem_empty v) b).symm⟩
  | star => exact inferInstanceAs (Subsingleton PUnit)

/-- Two ways from the part of the realisation over `S` to the part over `U`, through the parts
over `M` and over `M'`, agree when `M` and `M'` contain the same vertices of the common part of
`S` and `U`. -/
theorem restrictHocolimMap_comm {S M M' U : Set (Cube n)} (hS : IsConvex S) (hM : IsConvex M)
    (hM' : IsConvex M') (hU : IsConvex U) (hSM : IsRestrictable S M) (hMU : IsRestrictable M U)
    (hSM' : IsRestrictable S M') (hM'U : IsRestrictable M' U)
    (h : ∀ c, c ∈ S → c ∈ U → (c ∈ M ↔ c ∈ M')) (z : (restrictHocolim G S hS).right) :
    restrictHocolimMap G hM hU hMU (restrictHocolimMap G hS hM hSM z) =
      restrictHocolimMap G hM' hU hM'U (restrictHocolimMap G hS hM' hSM' z) := by
  change Hocolim.map _ (Hocolim.map _ z) = Hocolim.map _ (Hocolim.map _ z)
  rw [← ContinuousMap.comp_apply, ← Hocolim.map_comp, ← ContinuousMap.comp_apply,
    ← Hocolim.map_comp]
  refine Hocolim.map_eq_of_toFun_eq (fun x a => ?_) z
  cases x with
  | vertex v => exact restrictToFun_restrictToFun_comm h v a
  | star => rfl

section StrictMapOn

variable {X' : Cube n → Type w} [∀ v, TopologicalSpace (X' v)] {base' : ∀ v, X' v}
  {G} {G' : HomotopyCoherentDiagram X' base'}

/-- The map of the parts of the realisations over a convex set `S` induced by a family of maps
of the spaces of two diagrams on the cube that is strict on `S`. -/
noncomputable def restrictHocolimOfStrictMap {S : Set (Cube n)} (φ : StrictMapOn S G G')
    (hS : IsConvex S) : C((restrictHocolim G S hS).right, (restrictHocolim G' S hS).right) :=
  Hocolim.map (extendStrictMap (φ.restrict hS))

/-- The map induced by a strict map on a set keeps the base points. -/
@[simp]
theorem restrictHocolimOfStrictMap_pt {S : Set (Cube n)} (φ : StrictMapOn S G G')
    (hS : IsConvex S) :
    restrictHocolimOfStrictMap φ hS (restrictHocolim G S hS).pt = (restrictHocolim G' S hS).pt :=
  rfl

/-- The maps induced by a strict map on a set `M` commute with the maps between the parts of
the realisations over two subsets of `M`. -/
theorem restrictHocolimOfStrictMap_restrictHocolimMap {M S U : Set (Cube n)}
    (φ : StrictMapOn M G G') (hSM : S ⊆ M) (hUM : U ⊆ M) (hS : IsConvex S) (hU : IsConvex U)
    (h : IsRestrictable S U) (z : (restrictHocolim G S hS).right) :
    restrictHocolimOfStrictMap (φ.mono hUM) hU (restrictHocolimMap G hS hU h z) =
      restrictHocolimMap G' hS hU h (restrictHocolimOfStrictMap (φ.mono hSM) hS z) := by
  change Hocolim.map _ (Hocolim.map _ z) = Hocolim.map _ (Hocolim.map _ z)
  rw [← ContinuousMap.comp_apply, ← Hocolim.map_comp, ← ContinuousMap.comp_apply,
    ← Hocolim.map_comp]
  refine Hocolim.map_eq_of_toFun_eq (fun x a => ?_) z
  cases x with
  | vertex v => exact φ.restrict_toFun_restrictToFun hSM hUM hS hU v a
  | star => rfl

/-- The map induced by a family that is the composite, at the vertices of the set, of two
strict maps on the set is the composite of the induced maps. -/
theorem restrictHocolimOfStrictMap_comp {X'' : Cube n → Type w} [∀ v, TopologicalSpace (X'' v)]
    {base'' : ∀ v, X'' v} {G'' : HomotopyCoherentDiagram X'' base''} {S : Set (Cube n)}
    (ψ : StrictMapOn S G' G'') (φ : StrictMapOn S G G') (χ : StrictMapOn S G G'')
    (hS : IsConvex S) (h : ∀ v ∈ S, ∀ a, χ.toFun v a = ψ.toFun v (φ.toFun v a))
    (z : (restrictHocolim G S hS).right) :
    restrictHocolimOfStrictMap χ hS z =
      restrictHocolimOfStrictMap ψ hS (restrictHocolimOfStrictMap φ hS z) := by
  change Hocolim.map _ z = Hocolim.map _ (Hocolim.map _ z)
  rw [← ContinuousMap.comp_apply, ← Hocolim.map_comp]
  refine Hocolim.map_eq_of_toFun_eq (fun x a => ?_) z
  cases x with
  | vertex v =>
    refine Subtype.ext ?_
    change χ.toFun v a.1 = ψ.toFun v (φ.toFun v a.1)
    by_cases hv : v ∈ S
    · exact h v hv a.1
    · rw [a.2.resolve_left hv, φ.map_pt, ψ.map_pt, χ.map_pt]
  | star => rfl

/-- The map induced by a family of maps from the spaces of a diagram to themselves that is the
identity at the vertices of the set is the identity. -/
theorem restrictHocolimOfStrictMap_of_eq_self {S : Set (Cube n)} (φ : StrictMapOn S G G)
    (hS : IsConvex S) (h : ∀ v ∈ S, ∀ a, φ.toFun v a = a) (z : (restrictHocolim G S hS).right) :
    restrictHocolimOfStrictMap φ hS z = z := by
  have h1 : restrictHocolimOfStrictMap φ hS z =
      Hocolim.map (StrictMap.id (extend (G.restrict S hS))) z := by
    refine Hocolim.map_eq_of_toFun_eq (fun x a => ?_) z
    cases x with
    | vertex v =>
      refine Subtype.ext ?_
      change φ.toFun v a.1 = a.1
      by_cases hv : v ∈ S
      · exact h v hv a.1
      · rw [a.2.resolve_left hv, φ.map_pt]
    | star => rfl
  rw [h1, Hocolim.map_id]
  rfl

end StrictMapOn

/-- The diagram `G` on the cube **has cofibre sequences**: for all convex sets `T`, `S` and `U`
of vertices such that `T` is a subset of `S` that no morphism leaves inside `S` and `U` is the
complement of `T` in `S`, the map from the part of the realisation over `T` to the part over
`S` is an embedding with cofibred range, and the map from the part over `S` to the part over
`U` is a collapse of this range. -/
def HasCofibreSequences : Prop :=
  ∀ (T S U : Set (Cube n)) (hT : IsConvex T) (hS : IsConvex S) (hU : IsConvex U)
    (hTS : IsRestrictable T S) (hSU : IsRestrictable S U), T ⊆ S → U = S \ T →
    IsEmbedding (restrictHocolimMap G hT hS hTS) ∧
      Cofibred (Set.range (restrictHocolimMap G hT hS hTS)) ∧
      IsCollapse (Set.range (restrictHocolimMap G hT hS hTS)) (restrictHocolimMap G hS hU hSU)

end CubePlus

end Burnside

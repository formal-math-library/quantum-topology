/-
Maps between the restrictions of a spatial refinement to convex families of subsets.
-/
import Canon.Lemmas.Burnside.RealizationMap
import Canon.Lemmas.Burnside.RefinementRestrict
import Canon.Lemmas.Burnside.RefinementTransport

/-!
# Maps between the restrictions of a spatial refinement

For two subsets `Q` and `P` of a set of labels, the wedge of the spheres of `Q` maps to the
wedge of the spheres of `P`: the spheres of `Q ∩ P` go to themselves and the other spheres to
the base point. This map is the inclusion of a subwedge when `Q ⊆ P` and the collapse of a
subwedge when `P ⊆ Q`.

Let `R` be a spatial refinement of a diagram `F` in the Burnside category and let `Q` and `P`
be convex families of subsets of the sets of `F`. If no element of a correspondence of `F`
goes from `Q ∖ P` to `Q ∩ P` or from `Q ∩ P` to `P ∖ Q`, these maps of wedges commute with the
disjoint box maps of the two restrictions of `R`, so they form a strict map of the homotopy
coherent diagrams. For `Q ≤ P` the condition says that `Q` is closed forwards in `P`, and the
strict map is the inclusion of a subdiagram; for `P ≤ Q` it says that `P` is closed backwards
in `Q`, and the strict map is the collapse onto a quotient diagram.

The restriction of a spatial refinement of a diagram on the cube to the family of all the
elements has the same realisation as the refinement.

## Main definitions

* `BoxMap.Wedge.subsetMap Q P`: the map `⋁_{x ∈ Q} S^k → ⋁_{x ∈ P} S^k`.
* `Burnside.SpatialRefinement.restrictStrictMap R hQ hP h₁ h₂`: the strict map from the diagram
  of the restriction of `R` to `Q` to that of its restriction to `P`.
* `Burnside.SpatialRefinement.restrictUnivHomeomorph R h`: the homeomorphism of the realisation
  of the restriction of `R` to the family of all the elements with the realisation of `R`.

## Main results

* `Burnside.subsetMap_induced_restrictConfig`: the maps of wedges commute with the disjoint
  box maps of the restricted collections of little boxes.
* `BoxMap.Wedge.subsetMap_eq_base_iff_mem_range`, `BoxMap.Wedge.subsetMap_eq_subsetMap`: the
  map of wedges collapses exactly the spheres outside `P`, and it is injective elsewhere.
* `Burnside.SpatialRefinement.restrict_univ_realization_stablyEquivalent`: the restriction to
  the family of all the elements has a stably homotopy equivalent realisation.
-/

universe v₁ u₁ u

open CategoryTheory Bicategory BoxMap HomotopyCoherentDiagram

namespace BoxMap

namespace Wedge

variable {k : ℕ} {X : Type u}

/-- The map `⋁_{x ∈ Q} S^k → ⋁_{x ∈ P} S^k` of the wedges of spheres of two subsets `Q` and `P`
of a set of labels: the sphere of an element of `Q` that lies in `P` goes identically to the
sphere of this element, and the sphere of an element of `Q` outside `P` goes to the base
point. It is the inclusion of a subwedge when `Q ⊆ P`, and the collapse of a subwedge when
`P ⊆ Q`. -/
noncomputable def subsetMap (Q P : Set X) : Wedge {x // x ∈ Q} k → Wedge {x // x ∈ P} k :=
  Quot.lift
    (fun a : (Σ _ : {x // x ∈ Q}, Fin k → unitInterval) ⊕ PUnit.{u+1} =>
      Sum.elim
        (fun q => open Classical in
          if h : q.1.1 ∈ P then Wedge.mk ⟨q.1.1, h⟩ q.2 else (Wedge.base : Wedge {x // x ∈ P} k))
        (fun _ => (Wedge.base : Wedge {x // x ∈ P} k)) a)
    (by
      have key : ∀ (x : {x // x ∈ Q}) (p : Fin k → unitInterval), (∃ j, p j = 0 ∨ p j = 1) →
          (open Classical in
            if h : x.1 ∈ P then Wedge.mk ⟨x.1, h⟩ p else (Wedge.base : Wedge {x // x ∈ P} k)) =
            Wedge.base := by
        intro x p hp
        split_ifs with h
        · exact Wedge.mk_eq_base _ hp
        · rfl
      rintro (⟨x, p⟩ | _) (⟨y, q⟩ | _) ⟨h₁, h₂⟩
      · exact (key x p h₁).trans (key y q h₂).symm
      · exact key x p h₁
      · exact (key y q h₂).symm
      · rfl)

/-- The map of the wedges of two subsets `Q` and `P` is the identity on the sphere of an
element of `Q` that lies in `P`. -/
theorem subsetMap_mk_of_mem (Q : Set X) {P : Set X} (x : {x // x ∈ Q}) (h : x.1 ∈ P)
    (p : Fin k → unitInterval) : subsetMap Q P (Wedge.mk x p) = Wedge.mk ⟨x.1, h⟩ p :=
  dif_pos h

/-- The map of the wedges of two subsets `Q` and `P` sends the sphere of an element of `Q`
outside `P` to the base point. -/
theorem subsetMap_mk_of_notMem (Q : Set X) {P : Set X} (x : {x // x ∈ Q}) (h : x.1 ∉ P)
    (p : Fin k → unitInterval) : subsetMap Q P (Wedge.mk x p) = Wedge.base :=
  dif_neg h

/-- The map of the wedges of two subsets is continuous. -/
theorem continuous_subsetMap (Q P : Set X) : Continuous (subsetMap (k := k) Q P) := by
  refine continuous_quot_lift _ (continuous_sum_dom.2 ⟨?_, continuous_const⟩)
  refine continuous_sigma fun x => ?_
  by_cases h : x.1 ∈ P
  · exact (Wedge.continuous_mk (⟨x.1, h⟩ : {x // x ∈ P})).congr
      fun p => (subsetMap_mk_of_mem Q x h p).symm
  · exact (continuous_const (y := (Wedge.base : Wedge {x // x ∈ P} k))).congr
      fun p => (subsetMap_mk_of_notMem Q x h p).symm

/-- For `Q ⊆ P` the map of the wedges of the two subsets is the map induced by the
inclusion. -/
theorem subsetMap_eq_map {Q P : Set X} (h : Q ⊆ P) (z : Wedge {x // x ∈ Q} k) :
    subsetMap Q P z = Wedge.map (Set.inclusion h) z := by
  induction z using Wedge.ind with
  | hbase => rfl
  | hmk x p => exact subsetMap_mk_of_mem Q x (h x.2) p

/-- A point of the wedge of `Q` that the map to the wedge of `P` does not send to the base
point is the image of its image under the map back. -/
theorem subsetMap_subsetMap_of_ne_base (Q P : Set X) {z : Wedge {x // x ∈ Q} k}
    (hz : subsetMap Q P z ≠ Wedge.base) : subsetMap P Q (subsetMap Q P z) = z := by
  induction z using Wedge.ind with
  | hbase => exact absurd rfl hz
  | hmk x p =>
    by_cases h : x.1 ∈ P
    · rw [subsetMap_mk_of_mem Q x h p]
      exact subsetMap_mk_of_mem P ⟨x.1, h⟩ x.2 p
    · exact absurd (subsetMap_mk_of_notMem Q x h p) hz

/-- For `Q ⊆ P`, the collapse of the wedge of `P` onto the wedge of `Q` is a retraction of
the inclusion of the wedge of `Q`. -/
theorem subsetMap_subsetMap_of_subset {Q P : Set X} (h : Q ⊆ P) (z : Wedge {x // x ∈ Q} k) :
    subsetMap P Q (subsetMap Q P z) = z := by
  induction z using Wedge.ind with
  | hbase => rfl
  | hmk x p =>
    rw [subsetMap_mk_of_mem Q x (h x.2) p]
    exact subsetMap_mk_of_mem P ⟨x.1, h x.2⟩ x.2 p

/-- For `Q ⊆ P` the map from the wedge of `Q` to the wedge of `P` is injective. -/
theorem subsetMap_injective {Q P : Set X} (h : Q ⊆ P) :
    Function.Injective (subsetMap (k := k) Q P) :=
  Function.LeftInverse.injective (subsetMap_subsetMap_of_subset h)

/-- For `P ⊆ Q` the map from the wedge of `Q` to the wedge of `P` is surjective. -/
theorem subsetMap_surjective {Q P : Set X} (h : P ⊆ Q) :
    Function.Surjective (subsetMap (k := k) Q P) :=
  Function.RightInverse.surjective (subsetMap_subsetMap_of_subset h)

/-- Two points of the wedge of `Q` with the same image in the wedge of `P` are equal, or both
go to the base point. -/
theorem subsetMap_eq_subsetMap (Q P : Set X) {z z' : Wedge {x // x ∈ Q} k}
    (h : subsetMap Q P z = subsetMap Q P z') :
    z = z' ∨ (subsetMap Q P z = Wedge.base ∧ subsetMap Q P z' = Wedge.base) := by
  by_cases hz : subsetMap Q P z = Wedge.base
  · exact Or.inr ⟨hz, h.symm.trans hz⟩
  · refine Or.inl ?_
    rw [← subsetMap_subsetMap_of_ne_base Q P hz, h,
      subsetMap_subsetMap_of_ne_base Q P fun hz' => hz (h.trans hz')]

/-- The points of the wedge of `Q` that go to the base point of the wedge of `P` are the base
point and the points of the spheres of the elements outside `P`. -/
theorem subsetMap_eq_base_iff (Q P : Set X) (z : Wedge {x // x ∈ Q} k) :
    subsetMap Q P z = Wedge.base ↔
      z = Wedge.base ∨ ∃ x : {x // x ∈ Q}, x.1 ∉ P ∧ ∃ p, z = Wedge.mk x p := by
  induction z using Wedge.ind with
  | hbase => exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  | hmk x p =>
    by_cases h : x.1 ∈ P
    · rw [subsetMap_mk_of_mem Q x h p, mk_eq_base_iff]
      refine ⟨fun hp => Or.inl (mk_eq_base x hp), ?_⟩
      rintro (h0 | ⟨y, hy, q, hq⟩)
      · exact (mk_eq_base_iff x p).1 h0
      · rcases (mk_eq_mk_iff x y p q).1 hq with ⟨rfl, -⟩ | ⟨hp, -⟩
        · exact absurd h hy
        · exact hp
    · rw [subsetMap_mk_of_notMem Q x h p]
      exact ⟨fun _ => Or.inr ⟨x, h, p, rfl⟩, fun _ => rfl⟩

/-- For `S ⊆ Q`, the image of the wedge of `S` in the wedge of `Q` consists of the base point
and of the points of the spheres of the elements of `S`. -/
theorem mem_range_subsetMap {S Q : Set X} (h : S ⊆ Q) (z : Wedge {x // x ∈ Q} k) :
    z ∈ Set.range (subsetMap (k := k) S Q) ↔
      z = Wedge.base ∨ ∃ x : {x // x ∈ Q}, x.1 ∈ S ∧ ∃ p, z = Wedge.mk x p := by
  constructor
  · rintro ⟨w, rfl⟩
    induction w using Wedge.ind with
    | hbase => exact Or.inl rfl
    | hmk x p => exact Or.inr ⟨⟨x.1, h x.2⟩, x.2, p, subsetMap_mk_of_mem S x (h x.2) p⟩
  · rintro (rfl | ⟨x, hx, p, rfl⟩)
    · exact ⟨Wedge.base, rfl⟩
    · exact ⟨Wedge.mk ⟨x.1, hx⟩ p, subsetMap_mk_of_mem S ⟨x.1, hx⟩ x.2 p⟩

/-- **The kernel of the collapse of a subwedge is the subwedge**: if `S` is the set of the
elements of `Q` outside `P`, the points of the wedge of `Q` that go to the base point of the
wedge of `P` are the points of the image of the wedge of `S`. -/
theorem subsetMap_eq_base_iff_mem_range {S Q P : Set X} (hS : S ⊆ Q)
    (hSP : ∀ x ∈ Q, x ∈ S ↔ x ∉ P) (z : Wedge {x // x ∈ Q} k) :
    subsetMap Q P z = Wedge.base ↔ z ∈ Set.range (subsetMap (k := k) S Q) :=
  (subsetMap_eq_base_iff Q P z).trans ((mem_range_subsetMap hS z).trans
    (or_congr Iff.rfl (exists_congr fun x => and_congr (hSP x.1 x.2) Iff.rfl))).symm

end Wedge

end BoxMap

namespace Burnside

section Config

variable {k : ℕ} {X Y : FiniteSet.{u}} {A : X ⟶ Y} (e : Config k A.source)

/-- The disjoint box map of a restricted collection of little boxes at a point of the open
box of a label with source in `P` and target in `P'`. -/
theorem induced_restrictConfig_mk_of_mem (P : Set X.carrier) (P' : Set Y.carrier)
    (a : A.carrier) (hs : A.source a ∈ P) (ht : A.target a ∈ P') (p : Fin k → unitInterval)
    (hp : ∀ j, e.lower a j < p j ∧ (p j : ℝ) < e.upper a j) :
    induced (A.restrict P P').source (A.restrict P P').target (restrictConfig P P' e)
        (Wedge.mk ⟨A.source a, hs⟩ p) =
      Wedge.mk ⟨A.target a, ht⟩ (rescale (e.lower a, e.upper a) p) :=
  induced_mk_of_mem (A.restrict P P').source (A.restrict P P').target (restrictConfig P P' e)
    ⟨a, hs, ht⟩ p hp

/-- The disjoint box map of a restricted collection of little boxes sends to the base point a
point outside the open boxes of the labels with target in `P'`. -/
theorem induced_restrictConfig_mk_of_forall_not (P : Set X.carrier) (P' : Set Y.carrier)
    (x : {x // x ∈ P}) (p : Fin k → unitInterval)
    (h : ∀ a, A.source a = x.1 → A.target a ∈ P' →
      ¬ ∀ j, e.lower a j < p j ∧ (p j : ℝ) < e.upper a j) :
    induced (A.restrict P P').source (A.restrict P P').target (restrictConfig P P' e)
        (Wedge.mk x p) = Wedge.base :=
  induced_mk_of_forall_not (A.restrict P P').source (A.restrict P P').target
    (restrictConfig P P' e) x p fun a ha hp => h a.1 (congrArg Subtype.val ha) a.2.2 hp

/-- **The maps of the wedges of subsets commute with the disjoint box maps of the restricted
collections of little boxes.** Let `e` be a collection of little boxes labelled by a
correspondence `A` from `X` to `Y`, and let `Q, P ⊆ X` and `Q', P' ⊆ Y`. If every element of
`A` from `Q` to `Q' ∩ P'` has its source in `P`, and every element of `A` from `Q ∩ P` to `P'`
has its target in `Q'`, the disjoint box map of the boxes from `Q` to `Q'` followed by the map
to the wedge of `P'` is the map to the wedge of `P` followed by the disjoint box map of the
boxes from `P` to `P'`. -/
theorem subsetMap_induced_restrictConfig (Q P : Set X.carrier) (Q' P' : Set Y.carrier)
    (h₁ : ∀ a, A.source a ∈ Q → A.target a ∈ Q' → A.target a ∈ P' → A.source a ∈ P)
    (h₂ : ∀ a, A.source a ∈ Q → A.source a ∈ P → A.target a ∈ P' → A.target a ∈ Q')
    (z : Wedge {x // x ∈ Q} k) :
    Wedge.subsetMap Q' P' (induced (A.restrict Q Q').source (A.restrict Q Q').target
        (restrictConfig Q Q' e) z) =
      induced (A.restrict P P').source (A.restrict P P').target (restrictConfig P P' e)
        (Wedge.subsetMap Q P z) := by
  induction z using Wedge.ind with
  | hbase => rfl
  | hmk x p =>
    obtain ⟨x, hxQ⟩ := x
    have hright : (∀ a, A.source a = x → A.target a ∈ P' → x ∈ P →
        ¬ ∀ j, e.lower a j < p j ∧ (p j : ℝ) < e.upper a j) →
        induced (A.restrict P P').source (A.restrict P P').target (restrictConfig P P' e)
          (Wedge.subsetMap Q P (Wedge.mk ⟨x, hxQ⟩ p)) = Wedge.base := by
      intro h
      by_cases hxP : x ∈ P
      · exact (congrArg _ (Wedge.subsetMap_mk_of_mem Q ⟨x, hxQ⟩ hxP p)).trans
          (induced_restrictConfig_mk_of_forall_not e P P' ⟨x, hxP⟩ p
            fun a ha ht => h a ha ht hxP)
      · exact congrArg (induced (A.restrict P P').source (A.restrict P P').target
          (restrictConfig P P' e)) (Wedge.subsetMap_mk_of_notMem Q ⟨x, hxQ⟩ hxP p)
    by_cases hex : ∃ a, A.source a = x ∧ ∀ j, e.lower a j < p j ∧ (p j : ℝ) < e.upper a j
    · obtain ⟨a, rfl, hp⟩ := hex
      have huniq : ∀ b, A.source b = A.source a →
          (∀ j, e.lower b j < p j ∧ (p j : ℝ) < e.upper b j) → b = a := fun b hb hpb =>
        Config.eq_of_mem_Icc A.source e hb (p := fun j => (p j : ℝ))
          ⟨fun j => (hpb j).1.le, fun j => (hpb j).2.le⟩
          ⟨fun j => (hp j).1.le, fun j => (hp j).2.le⟩
      by_cases hQ' : A.target a ∈ Q'
      · refine (congrArg (Wedge.subsetMap Q' P')
          (induced_restrictConfig_mk_of_mem e Q Q' a hxQ hQ' p hp)).trans ?_
        by_cases hP' : A.target a ∈ P'
        · have hxP := h₁ a hxQ hQ' hP'
          exact (Wedge.subsetMap_mk_of_mem Q' ⟨A.target a, hQ'⟩ hP' _).trans
            ((induced_restrictConfig_mk_of_mem e P P' a hxP hP' p hp).symm.trans
              (congrArg (induced (A.restrict P P').source (A.restrict P P').target
                (restrictConfig P P' e))
                (Wedge.subsetMap_mk_of_mem Q ⟨A.source a, hxQ⟩ hxP p).symm))
        · refine (Wedge.subsetMap_mk_of_notMem Q' ⟨A.target a, hQ'⟩ hP' _).trans
            (hright fun b hb hbP' _ hpb => hP' ?_).symm
          rw [← huniq b hb hpb]
          exact hbP'
      · refine (congrArg (Wedge.subsetMap Q' P')
          (induced_restrictConfig_mk_of_forall_not e Q Q' ⟨A.source a, hxQ⟩ p
            fun b hb hbQ' hpb => hQ' (huniq b hb hpb ▸ hbQ'))).trans
          (hright fun b hb hbP' hxP hpb => hQ' ?_).symm
        have hba := huniq b hb hpb
        rw [hba] at hbP'
        exact h₂ a hxQ hxP hbP'
    · exact (congrArg (Wedge.subsetMap Q' P')
        (induced_restrictConfig_mk_of_forall_not e Q Q' ⟨x, hxQ⟩ p
          fun a ha _ hp => hex ⟨a, ha, hp⟩)).trans
        (hright fun a ha _ _ hp => hex ⟨a, ha, hp⟩).symm

end Config

variable {C : Type u₁} [Category.{v₁} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}}

/-- The family of all the elements of the sets of a diagram in the Burnside category is
convex. -/
theorem isConvexFamily_univ : IsConvexFamily F fun _ => Set.univ :=
  fun _ _ _ _ _ _ _ _ _ _ => trivial

namespace SpatialRefinement

section StrictMap

variable {k : ℕ} {Q P : ∀ c : C, Set (F.obj ⟨c⟩).carrier} (R : SpatialRefinement F k)

/-- **The strict map between the restrictions of a spatial refinement to two convex
families.** Let `Q` and `P` be convex families of subsets of the sets of a diagram `F` such
that every element of a correspondence of `F` from `Q` to `Q ∩ P` has its source in `P`, and
every element from `Q ∩ P` to `P` has its target in `Q`. The maps of the wedges of spheres of
`Q` to those of `P` form a strict map from the homotopy coherent diagram of the restriction of
a spatial refinement of `F` to `Q` to that of its restriction to `P`.

For `Q ≤ P` the first condition holds, the second one says that `Q` is closed forwards in `P`,
and the strict map is the inclusion of a subdiagram. For `P ≤ Q` the second condition holds,
the first one says that `P` is closed backwards in `Q`, and the strict map is the collapse onto
a quotient diagram. -/
noncomputable def restrictStrictMap (hQ : IsConvexFamily F Q) (hP : IsConvexFamily F P)
    (h₁ : ∀ ⦃x y : C⦄ (f : x ⟶ y) (a : (F.map f.toLoc).carrier),
      (F.map f.toLoc).source a ∈ Q x → (F.map f.toLoc).target a ∈ Q y →
      (F.map f.toLoc).target a ∈ P y → (F.map f.toLoc).source a ∈ P x)
    (h₂ : ∀ ⦃x y : C⦄ (f : x ⟶ y) (a : (F.map f.toLoc).carrier),
      (F.map f.toLoc).source a ∈ Q x → (F.map f.toLoc).source a ∈ P x →
      (F.map f.toLoc).target a ∈ P y → (F.map f.toLoc).target a ∈ Q y) :
    StrictMap (R.restrict hQ).diagram (R.restrict hP).diagram where
  toFun c := ⟨Wedge.subsetMap (Q c) (P c), Wedge.continuous_subsetMap (Q c) (P c)⟩
  map_pt _ := rfl
  map_map p t a :=
    (subsetMap_induced_restrictConfig (R.boxes p t) _ _ _ _ (h₁ (composePath p))
      (h₂ (composePath p)) a).symm

end StrictMap

section Univ

variable {n k : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}
  (R : SpatialRefinement F k) (h : IsConvexFamily F fun _ => Set.univ)

/-- The homeomorphism of the wedge of the spheres of all the elements of a set, seen as a
subset of itself, with the wedge of the spheres of the set. -/
def univHomeomorph (X : Type u) (k : ℕ) : Wedge {x : X // x ∈ Set.univ} k ≃ₜ Wedge X k :=
  Wedge.homeomorphOfEquiv (Equiv.subtypeUnivEquiv fun x => Set.mem_univ x)

/-- **The restriction of a spatial refinement to the family of all the elements has the same
realisation**: the homeomorphism of the spaces of the realisations induced by the
identifications of the wedges of spheres. -/
noncomputable def restrictUnivHomeomorph :
    (R.restrict h).realization.space.right ≃ₜ R.realization.space.right :=
  (R.restrict h).realizationHomeomorph R (fun v => univHomeomorph (F.obj ⟨v⟩).carrier k)
    (fun _ => rfl) fun {v w} p t a => by
      rw [R.map_eq]
      exact (map_induced_reindex _ _ (F.map (composePath p).toLoc).source
        (F.map (composePath p).toLoc).target (R.boxes p t)
        (Equiv.subtypeUnivEquiv fun a => ⟨Set.mem_univ _, Set.mem_univ _⟩)
        (Equiv.subtypeUnivEquiv fun x => Set.mem_univ x)
        (Equiv.subtypeUnivEquiv fun x => Set.mem_univ x) (fun _ => rfl) (fun _ => rfl) a).symm

/-- The homeomorphism of the realisation of the restriction to the family of all the elements
with the realisation of the refinement keeps the base points. -/
theorem restrictUnivHomeomorph_pt :
    R.restrictUnivHomeomorph h (R.restrict h).realization.space.pt = R.realization.space.pt :=
  rfl

/-- **The restriction of a spatial refinement to the family of all the elements has a stably
homotopy equivalent realisation.** -/
theorem restrict_univ_realization_stablyEquivalent :
    (R.restrict h).realization.StablyEquivalent R.realization :=
  Topology.FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv rfl
    (ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph (R.restrictUnivHomeomorph h)
      (R.restrictUnivHomeomorph_pt h))

end Univ

end SpatialRefinement

end Burnside

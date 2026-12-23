/-
Sub-wedges of a wedge of spheres are cofibred.
-/
import Canon.Lemmas.BoxMap.Continuity
import Canon.Lemmas.BoxMap.WedgeMap
import Canon.Lemmas.Topology.CofibredCube
import Canon.Lemmas.Topology.Collapse

/-!
# Sub-wedges are cofibred

The wedge `⋁_{x ∈ X} S^k` is the collapse of the boundaries of the boxes, and of the added
point, in the disjoint union of the unit boxes `B_x` and a point.  For a subset `P` of `X`, the
spheres of the labels in `P` together with the base point are therefore the image of a cofibred
subset of the disjoint union: the whole box for a label in `P`, the boundary of the box for
every other label, and the added point.  Hence this sub-wedge is cofibred in the wedge, and so
is the image of the map of wedges induced by a map of the sets of labels.

## Main results

* `Topology.Cofibred.sum`: the disjoint union of two cofibred subsets.
* `BoxMap.Wedge.isCollapse_quot_mk`: the wedge is the collapse of the collapsed points.
* `BoxMap.Wedge.cofibred_setOf_eq_base_or`: the sub-wedge of a set of labels is cofibred.
* `BoxMap.Wedge.cofibred_singleton_base`: the base point of a wedge is cofibred.
* `BoxMap.Wedge.range_map`, `BoxMap.Wedge.cofibred_range_map`: the image of the map induced by
  a map of labels is the sub-wedge of its range, and it is cofibred.
-/

universe u v

open unitInterval Set Topology

namespace Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Disjoint unions of two spaces.**  Cofibred subsets `A` of `X` and `B` of `Y` form a
cofibred subset of the disjoint union of `X` and `Y`. -/
theorem Cofibred.sum {A : Set X} {B : Set Y} (hA : Cofibred A) (hB : Cofibred B) :
    Cofibred (Sum.inl '' A ∪ Sum.inr '' B : Set (X ⊕ Y)) := by
  obtain ⟨u, h, h0, hfix, hu, hmem⟩ := hA
  obtain ⟨u', h', h0', hfix', hu', hmem'⟩ := hB
  refine ⟨⟨Sum.elim u u', continuous_sum_dom.2 ⟨u.continuous, u'.continuous⟩⟩,
    ⟨fun p => Sum.map h h' (Homeomorph.sumProdDistrib p),
      (h.continuous.sumMap h'.continuous).comp (Homeomorph.sumProdDistrib).continuous⟩,
    ?_, ?_, ?_, ?_⟩
  · rintro (x | y)
    · exact congrArg Sum.inl (h0 x)
    · exact congrArg Sum.inr (h0' y)
  · rintro _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) t
    · exact congrArg Sum.inl (hfix a ha t)
    · exact congrArg Sum.inr (hfix' b hb t)
  · rintro (x | y)
    · refine (hu x).trans ⟨fun hx => Or.inl ⟨x, hx, rfl⟩, ?_⟩
      rintro (⟨a, ha, hax⟩ | ⟨b, -, hbx⟩)
      · rwa [← Sum.inl.inj hax]
      · exact absurd hbx Sum.inr_ne_inl
    · refine (hu' y).trans ⟨fun hy => Or.inr ⟨y, hy, rfl⟩, ?_⟩
      rintro (⟨a, -, hay⟩ | ⟨b, hb, hby⟩)
      · exact absurd hay Sum.inl_ne_inr
      · rwa [← Sum.inr.inj hby]
  · rintro (x | y) t hlt
    · exact Or.inl ⟨h (x, t), hmem x t hlt, rfl⟩
    · exact Or.inr ⟨h' (y, t), hmem' y t hlt, rfl⟩

end Topology

namespace BoxMap

namespace Wedge

variable {X : Type u} {Y : Type v} {k : ℕ}

/-- The quotient map from the disjoint union of the boxes and the added point onto the wedge of
spheres is a collapse of the set of collapsed points: the added point and the boundaries of the
boxes. -/
theorem isCollapse_quot_mk :
    IsCollapse {z : (Σ _ : X, Fin k → unitInterval) ⊕ PUnit.{u+1} | Collapsed z}
      (Quot.mk _ : _ → Wedge X k) :=
  ⟨isQuotientMap_quot_mk, fun a b => quot_mk_eq_iff a b⟩

/-- Every point of a wedge of spheres is the base point or a point of a box. -/
theorem eq_base_or_eq_mk (z : Wedge X k) : z = base ∨ ∃ x p, z = mk x p := by
  induction z using Quot.ind with
  | mk a =>
    rcases a with ⟨x, p⟩ | _
    · exact Or.inr ⟨x, p, rfl⟩
    · exact Or.inl rfl

/-- **Sub-wedges are cofibred.**  For a set `P` of labels, the base point together with the
spheres of the labels in `P` is a cofibred subset of the wedge of spheres. -/
theorem cofibred_setOf_eq_base_or (P : Set X) :
    Cofibred {z : Wedge X k | z = base ∨ ∃ x ∈ P, ∃ p, z = mk x p} := by
  classical
  -- The boxes of the labels in `P`, the boundaries of the other boxes, and the added point.
  let S : X → Set (Fin k → unitInterval) := fun x =>
    if x ∈ P then univ else {t | ∃ i, t i = 0 ∨ t i = 1}
  have hS : ∀ x, Cofibred (S x) := fun x => by
    by_cases hx : x ∈ P
    · simpa only [S, if_pos hx] using cofibred_univ
    · simpa only [S, if_neg hx] using cofibred_cubeBoundary k
  have hB : Cofibred (Sum.inl '' {q : Σ _ : X, Fin k → unitInterval | q.2 ∈ S q.1} ∪
      Sum.inr '' (univ : Set PUnit.{u+1})) := (Cofibred.sigma hS).sum cofibred_univ
  have hsub : {z : (Σ _ : X, Fin k → unitInterval) ⊕ PUnit.{u+1} | Collapsed z} ⊆
      Sum.inl '' {q : Σ _ : X, Fin k → unitInterval | q.2 ∈ S q.1} ∪
        Sum.inr '' (univ : Set PUnit.{u+1}) := by
    rintro (⟨x, p⟩ | a) hz
    · refine Or.inl ⟨⟨x, p⟩, ?_, rfl⟩
      change p ∈ S x
      by_cases hx : x ∈ P
      · simp only [S, if_pos hx, mem_univ]
      · rw [show S x = {t | ∃ i, t i = 0 ∨ t i = 1} from if_neg hx]
        exact hz
    · exact Or.inr ⟨a, mem_univ a, rfl⟩
  have hcof := hB.image_of_isCollapse hsub (isCollapse_quot_mk (X := X) (k := k))
  have e : {z : Wedge X k | z = base ∨ ∃ x ∈ P, ∃ p, z = mk x p} =
      (Quot.mk _ : _ → Wedge X k) ''
        (Sum.inl '' {q : Σ _ : X, Fin k → unitInterval | q.2 ∈ S q.1} ∪
          Sum.inr '' (univ : Set PUnit.{u+1})) := by
    ext z
    constructor
    · rintro (rfl | ⟨x, hx, p, rfl⟩)
      · exact ⟨Sum.inr PUnit.unit, Or.inr ⟨PUnit.unit, mem_univ _, rfl⟩, rfl⟩
      · refine ⟨Sum.inl ⟨x, p⟩, Or.inl ⟨⟨x, p⟩, ?_, rfl⟩, rfl⟩
        change p ∈ S x
        simp only [S, if_pos hx, mem_univ]
    · rintro ⟨_, ⟨⟨x, p⟩, hq, rfl⟩ | ⟨a, -, rfl⟩, rfl⟩
      · replace hq : p ∈ S x := hq
        by_cases hx : x ∈ P
        · exact Or.inr ⟨x, hx, p, rfl⟩
        · rw [show S x = {t | ∃ i, t i = 0 ∨ t i = 1} from if_neg hx] at hq
          exact Or.inl ((mk_eq_base_iff x p).2 hq)
      · exact Or.inl rfl
  rw [e]
  exact hcof

/-- The base point of a wedge of spheres is a cofibred subset: the wedge is well pointed. -/
theorem cofibred_singleton_base : Cofibred ({base} : Set (Wedge X k)) := by
  have e : ({base} : Set (Wedge X k)) = {z | z = base ∨ ∃ x ∈ (∅ : Set X), ∃ p, z = mk x p} := by
    ext z
    exact ⟨fun hz => Or.inl hz, fun hz => hz.elim id fun ⟨_, hx, _⟩ => absurd hx (notMem_empty _)⟩
  rw [e]
  exact cofibred_setOf_eq_base_or ∅

/-- The image of the map of wedges induced by a map `f` of the sets of labels is the base point
together with the spheres of the labels in the range of `f`. -/
theorem range_map (f : X → Y) :
    range (map f : Wedge X k → Wedge Y k) =
      {z | z = base ∨ ∃ y ∈ range f, ∃ p, z = mk y p} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    rcases eq_base_or_eq_mk w with rfl | ⟨x, p, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨f x, mem_range_self x, p, rfl⟩
  · rintro (rfl | ⟨_, ⟨x, rfl⟩, p, rfl⟩)
    · exact ⟨base, rfl⟩
    · exact ⟨mk x p, rfl⟩

/-- The image of the map of wedges induced by a map of the sets of labels is cofibred. -/
theorem cofibred_range_map (f : X → Y) : Cofibred (range (map f : Wedge X k → Wedge Y k)) := by
  rw [range_map]
  exact cofibred_setOf_eq_base_or (range f)

end Wedge

end BoxMap

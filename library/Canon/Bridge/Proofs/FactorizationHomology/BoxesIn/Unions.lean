import Canon.Bridge.Proofs.InfinityCat.ChainColimit.Cones
import Canon.Lemmas.FactorizationHomology.BoxOperad.BoxesIn
import Mathlib.Order.UpperLower.Basic
import Mathlib.Topology.Sets.Opens

/-!
# Unions of disjoint boxes

A finite family of disjoint boxes of a set `L` has an open union, and refining the family shrinks
it. So a diagram on the open subsets of `ℝⁿ` may be the colimit, at every open, of its values at the
unions of disjoint boxes of `L` inside, and it may have codescent for the families of opens in which
each finite subset lies in a member.

## Main definitions

* `FactorizationHomology.IsBoxBasis L`: smaller boxes belong to `L`, and boxes of `L` cover `ℝⁿ`.
* `FactorizationHomology.BoxesIn.span`, `FactorizationHomology.BoxesIn.spanFunctor`
* `FactorizationHomology.BoxesIn.IsExtendedFromBoxes`
* `FactorizationHomology.BoxesIn.HasWeissCodescent`
-/

universe u

open CategoryTheory MonoidalCategory Limits Simplicial Opposite TopologicalSpace Set

namespace FactorizationHomology

variable {n : ℕ}

/-- A set of boxes is a *basis* if it contains all boxes in its boxes and every point lies in one of
them. -/
structure IsBoxBasis (L : Set (RnBox n)) : Prop where
  lower : IsLowerSet L
  exists_mem : ∀ x, ∃ b ∈ L, x ∈ b.set

variable {L : Set (RnBox n)}

/-- The boxes of a basis inside a set are closed under smaller boxes. -/
theorem IsBoxBasis.lower_inside (hL : IsBoxBasis L) (U : Set (Fin n → ℝ)) :
    IsLowerSet (boxesInside L U) :=
  fun _ _ h hb => ⟨hL.lower h hb.1, (RnBox.set_mono h).trans hb.2⟩

/-- Around every point of an open set there is a box of a basis inside it. -/
theorem IsBoxBasis.exists_mem_inside (hL : IsBoxBasis L) {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {x : Fin n → ℝ} (hx : x ∈ U) : ∃ b ∈ boxesInside L U, b.center = x := by
  obtain ⟨b, hb, hxb⟩ := hL.exists_mem x
  obtain ⟨c, hc, hsub⟩ := RnBox.exists_mem_subset (b.isOpen_set.inter hU) ⟨hxb, hx⟩
  exact ⟨c, ⟨hL.lower (RnBox.set_subset_iff.1 (hsub.trans inter_subset_left)) hb,
    hsub.trans inter_subset_right⟩, hc⟩

/-- The common boxes of two bases form a basis. -/
theorem IsBoxBasis.inter (hL : IsBoxBasis L) {L' : Set (RnBox n)} (hL' : IsBoxBasis L') :
    IsBoxBasis (L ∩ L') where
  lower := hL.lower.inter hL'.lower
  exists_mem x := by
    obtain ⟨c, hc, hx⟩ := hL'.exists_mem x
    obtain ⟨b, hb, rfl⟩ := hL.exists_mem_inside c.isOpen_set hx
    exact ⟨b, ⟨hb.1, hL'.lower (RnBox.set_subset_iff.1 hb.2) hc⟩, b.center_mem⟩

namespace BoxesIn

/-- The union of a family of boxes. -/
def span (s : BoxesIn L) : Opens (Fin n → ℝ) :=
  ⟨⋃ a, (s.tuple.box a).set, isOpen_iUnion fun a => (s.tuple.box a).isOpen_set⟩

/-- The union of a family of boxes inside a set lies in it. -/
theorem span_le (U : Opens (Fin n → ℝ)) (s : BoxesIn (boxesInside L U)) : span s ≤ U :=
  iUnion_subset fun a => (s.mem a).2

/-- Refining a family shrinks its union. -/
theorem span_mono {s t : BoxesIn L} (h : s ≤ t) : span s ≤ span t :=
  iUnion_subset fun a => (RnBox.set_mono (le_index h a)).trans
    (subset_iUnion (fun b => (t.tuple.box b).set) _)

/-- A family whose union lies in that of another refines it, boxes being connected. -/
theorem le_of_span_le {s t : BoxesIn L} (h : span s ≤ span t) : s ≤ t := fun a => by
  have hsub : (s.tuple.box a).set ⊆ ⋃ b, (t.tuple.box b).set :=
    (subset_iUnion (fun a' => (s.tuple.box a').set) a).trans h
  obtain ⟨b, hb⟩ := mem_iUnion.1 (hsub (s.tuple.box a).center_mem)
  refine ⟨b, RnBox.set_subset_iff.1 ?_⟩
  refine (s.tuple.box a).isPreconnected_set.subset_left_of_subset_union
    (v := ⋃ b' ∈ ({b}ᶜ : Set _), (t.tuple.box b').set) (RnBox.isOpen_set _)
    (isOpen_biUnion fun b' _ => RnBox.isOpen_set _) ?_ ?_
    ⟨_, (s.tuple.box a).center_mem, hb⟩
  · exact disjoint_iUnion₂_right.2 fun b' hb' => t.disjoint (Ne.symm hb')
  · intro x hx
    obtain ⟨b', hb'⟩ := mem_iUnion.1 (hsub hx)
    by_cases e : b' = b
    · exact Or.inl (e ▸ hb')
    · exact Or.inr (mem_biUnion (mem_compl_singleton_iff.2 e) hb')

/-- The unions as a functor to open subsets. -/
def spanFunctor (L : Set (RnBox n)) : BoxesIn L ⥤ Opens (Fin n → ℝ) :=
  Monotone.functor (f := span) fun _ _ h => span_mono h

variable {Y : SSet.{u}}

variable (L) in
/-- A diagram on open subsets is extended from the boxes of `L` if at each open it is the colimit of
its values at the unions of the families of disjoint boxes of `L` inside. -/
def IsExtendedFromBoxes (G : SSet.uliftFunctor.{u, 0}.obj (nerve (Opens (Fin n → ℝ))) ⟶ Y) :
    Prop :=
  ∀ U : Opens (Fin n → ℝ), SSet.IsColimitCylinder
    (Canon.coneCylinder G (spanFunctor (boxesInside L U)) fun s => span_le U s)
    (Canon.valueAt G U)

/-- A diagram on open subsets has Weiss codescent if at each open `U` it is the colimit over the
opens contained in members of any family inside `U` with each finite subset of `U` in a member. -/
def HasWeissCodescent (G : SSet.uliftFunctor.{u, 0}.obj (nerve (Opens (Fin n → ℝ))) ⟶ Y) : Prop :=
  ∀ (U : Opens (Fin n → ℝ)) (S : Set (Opens (Fin n → ℝ))) (hS : ∀ W ∈ S, W ≤ U),
    (∀ F : Set (Fin n → ℝ), F.Finite → F ⊆ U → ∃ W ∈ S, F ⊆ W) →
    SSet.IsColimitCylinder
      (Canon.coneCylinder G (Subtype.mono_coe fun W => ∃ W' ∈ S, W ≤ W').functor
        (d := U) fun W => W.2.elim fun W' h => h.2.trans (hS W' h.1))
      (Canon.valueAt G U)

end BoxesIn

end FactorizationHomology

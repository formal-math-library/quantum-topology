/-
The number of faces of a surface under a lifted triangulation.
-/
import Canon.FareySet.IdealTriangulation
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The number of faces under a lifted triangulation

Let a labelling of the pairs of cusps be the lift of an ideal triangulation of a space glued
from `n` ideal triangles, through a map `π` of the corners of the lifted faces onto the corners
of the `n` faces, in the sense of the clauses of `FareySet.IdealTriangulation.HasCornerMap`.
The corner map identifies two lifted corners exactly when an element of the group maps one to
the other, and it reaches every corner of every face.  So the corners of the lifted faces form
`3 n` orbits of the group: the number of faces is read on the lift, whichever triangulated space
is taken.

## Main results

* `Set.ncard_image_eq_of_forall_eq_iff`: two maps which identify the same points of a set have
  images of the same size.
* `FareySet.ncard_corner_orbits_of_corner_map`: there are `3 n` corners modulo the group.
-/

/-- Two maps which identify the same pairs of points of a set have images of that set with the
same number of elements. -/
theorem Set.ncard_image_eq_of_forall_eq_iff {α β γ : Type*} {s : Set α} {f : α → β} {g : α → γ}
    (h : ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ g a = g b) : (f '' s).ncard = (g '' s).ncard := by
  refine Set.ncard_congr (fun b hb => g hb.choose) (fun b hb => ⟨_, hb.choose_spec.1, rfl⟩) ?_ ?_
  · intro b b' hb hb' hg
    have hf := (h _ hb.choose_spec.1 _ hb'.choose_spec.1).2 hg
    rwa [hb.choose_spec.2, hb'.choose_spec.2] at hf
  · rintro c ⟨a, ha, rfl⟩
    have hb : f a ∈ f '' s := ⟨a, ha, rfl⟩
    exact ⟨f a, hb, (h _ hb.choose_spec.1 _ ha).1 hb.choose_spec.2⟩

namespace FareySet

open IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {n : ℕ}

/-- The corners of the lifted faces modulo the group are as many as the corners of the faces of
a triangulated space of which the labelling is the lift: three for each of its `n` faces. -/
theorem ncard_corner_orbits_of_corner_map {label : Sym2 C → Option ι}
    (π : C × C × C → Fin n × Fin 3)
    (h3 : ∀ c : Fin n × Fin 3, ∃ v x y : C, IsCorner label v x y ∧ π (v, x, y) = c)
    (h4 : ∀ v x y v' x' y' : C, IsCorner label v x y → IsCorner label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y'))) :
    ((fun p : C × C × C => Quotient.mk (MulAction.orbitRel G (C × C × C)) p) ''
      {p | IsCorner label p.1 p.2.1 p.2.2}).ncard = 3 * n := by
  have himg : π '' {p | IsCorner label p.1 p.2.1 p.2.2} = Set.univ := by
    refine Set.eq_univ_of_forall fun c => ?_
    obtain ⟨v, x, y, hc, rfl⟩ := h3 c
    exact ⟨(v, x, y), hc, rfl⟩
  have hcard : ((fun p : C × C × C => Quotient.mk (MulAction.orbitRel G (C × C × C)) p) ''
      {p | IsCorner label p.1 p.2.1 p.2.2}).ncard =
        (π '' {p | IsCorner label p.1 p.2.1 p.2.2}).ncard := by
    refine Set.ncard_image_eq_of_forall_eq_iff ?_
    rintro ⟨v, x, y⟩ hp ⟨v', x', y'⟩ hp'
    rw [h4 v x y v' x' y' hp hp', eq_comm, Quotient.eq]
    exact Iff.rfl
  rw [hcard, himg, Set.ncard_univ, Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_comm]

end FareySet

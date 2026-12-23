/-
Branchings of a triangulation as orientations of its edges.
-/
import Canon.QuantumHyperbolic.DTriangulation
import Mathlib.Data.Fintype.Card

/-!
# Branchings as orientations of the edges

A branching is printed as a direction for every edge of a triangulation which in each tetrahedron
runs from the smaller to the larger of two vertices for some order of the four; equivalently, no
triangle is an oriented cycle.  `QuantumHyperbolic.IsBranching` is a condition on the orders.  The
two agree: `existsUnique_isBranching_iff` gives, for directions of the edges that respect the
gluing, exactly one branching in that sense if no triangle is an oriented cycle, and none
otherwise, and `isOrientation_of_isBranching` goes back.
-/

open TuraevViro QuantumHyperbolic

namespace Checks.EdgeOrientations

variable {W : Type*} [TopologicalSpace W] (T : GluedTetrahedra W)

/-- A direction for every edge of a triangulation: `o t a b` says that the edge of the tetrahedron
`t` between its vertices `a` and `b` points from `a` to `b`.  Every edge has exactly one direction,
and edges that are glued have the same one. -/
structure IsOrientation (o : T.Tet → Fin 4 → Fin 4 → Prop) : Prop where
  irrefl : ∀ t a, ¬ o t a a
  swap : ∀ t a b, a ≠ b → (o t b a ↔ ¬ o t a b)
  glue : ∀ (f : T.Face) (a b : Fin 4), a ≠ (T.side (f, false)).2 → b ≠ (T.side (f, false)).2 →
    (o (T.side (f, true)).1 (T.perm f a) (T.perm f b) ↔ o (T.side (f, false)).1 a b)

variable {T}

/-- A relation on the four vertices that relates any two of them in exactly one direction and has
no oriented triangle is the order given by exactly one numbering. -/
theorem existsUnique_rank {r : Fin 4 → Fin 4 → Prop} (hi : ∀ a, ¬ r a a)
    (hs : ∀ a b, a ≠ b → (r b a ↔ ¬ r a b)) (hc : ∀ a b c, ¬ (r a b ∧ r b c ∧ r c a)) :
    ∃! p : Equiv.Perm (Fin 4), ∀ a b, r a b ↔ p a < p b := by
  classical
  have ht : ∀ {a b c}, r a b → r b c → r a c := by
    intro a b c hab hbc
    by_contra hac
    by_cases h : a = c
    · subst h
      exact (hs a b fun h => hi a (h ▸ hab)).1 hbc hab
    · exact hc a b c ⟨hab, hbc, (hs a c h).2 hac⟩
  let s : Fin 4 → Finset (Fin 4) := fun a => Finset.univ.filter fun b => r b a
  have hs' : ∀ a b, b ∈ s a ↔ r b a := fun a b => by simp [s]
  have hlt : ∀ a, (s a).card < 4 := fun a =>
    (Finset.card_lt_univ_of_notMem fun h => hi a ((hs' a a).1 h)).trans_eq (Fintype.card_fin 4)
  let f : Fin 4 → Fin 4 := fun a => ⟨(s a).card, hlt a⟩
  have hf : ∀ {a b}, r a b → f a < f b := fun {a b} hab =>
    Finset.card_lt_card ⟨fun c hc => (hs' b c).2 (ht ((hs' a c).1 hc) hab), fun h =>
      hi a ((hs' a a).1 (h ((hs' b a).2 hab)))⟩
  have hf' : ∀ a b, r a b ↔ f a < f b := fun a b =>
    ⟨hf, fun h => by
      by_contra hab
      rcases eq_or_ne a b with rfl | hne
      · exact lt_irrefl _ h
      · exact lt_asymm h (hf ((hs a b hne).2 hab))⟩
  have hinj : Function.Injective f := fun a b h => by
    by_contra hne
    by_cases hab : r a b
    · exact absurd h (hf hab).ne
    · exact absurd h (hf ((hs a b hne).2 hab)).ne'
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), hf', fun p hp => ?_⟩
  refine Equiv.ext fun a => Fin.ext ?_
  have : (s a).card = (Finset.Iio (p a)).card :=
    Finset.card_bij (fun b _ => p b) (fun b hb => Finset.mem_Iio.2 ((hp b a).1 ((hs' a b).1 hb)))
      (fun _ _ _ _ h => p.injective h) fun c hc =>
        ⟨p.symm c, (hs' a _).2 ((hp _ a).2 (by simpa using hc)), by simp⟩
  rw [Fin.card_Iio] at this
  exact this.symm

/-- A branching directs every edge from its smaller to its larger end. -/
theorem isOrientation_of_isBranching {rank : T.Tet → Equiv.Perm (Fin 4)}
    (h : IsBranching T rank) : IsOrientation T fun t a b => rank t a < rank t b where
  irrefl t a := lt_irrefl _
  swap t a b hab := by
    rw [not_lt]
    exact ⟨le_of_lt, fun h => h.lt_of_ne fun h => hab ((rank t).injective h).symm⟩
  glue f a b ha hb := h f a b ha hb

/-- Directions of the edges of a triangulation are those of a branching, and then of exactly one,
if and only if the boundary of no triangle is an oriented cycle. -/
theorem existsUnique_isBranching_iff {o : T.Tet → Fin 4 → Fin 4 → Prop}
    (ho : IsOrientation T o) :
    (∃! rank : T.Tet → Equiv.Perm (Fin 4),
        IsBranching T rank ∧ ∀ t a b, o t a b ↔ rank t a < rank t b) ↔
      ∀ t a b c, ¬ (o t a b ∧ o t b c ∧ o t c a) := by
  constructor
  · rintro ⟨rank, ⟨-, h⟩, -⟩ t a b c ⟨hab, hbc, hca⟩
    exact lt_irrefl _ ((((h t a b).1 hab).trans ((h t b c).1 hbc)).trans ((h t c a).1 hca))
  · intro hc
    choose rank h h' using fun t => existsUnique_rank (ho.irrefl t) (ho.swap t) (hc t)
    refine ⟨rank, ⟨fun f a b ha hb => ?_, h⟩, fun p hp => funext fun t => h' t _ (hp.2 t)⟩
    rw [← h, ← h]
    exact ho.glue f a b ha hb

/-- In each tetrahedron exactly `j` edges point to the vertex in the place `j`, so there is one
source and one sink. -/
theorem card_incoming (p : Equiv.Perm (Fin 4)) (a : Fin 4) :
    (Finset.univ.filter fun b => p b < p a).card = p a := by
  have : (Finset.univ.filter fun b => p b < p a).card = (Finset.Iio (p a)).card :=
    Finset.card_bij (fun b _ => p b) (fun b hb => by simpa using hb)
      (fun _ _ _ _ h => p.injective h) fun c hc => ⟨p.symm c, by simpa using hc, by simp⟩
  rw [this, Fin.card_Iio]

end Checks.EdgeOrientations

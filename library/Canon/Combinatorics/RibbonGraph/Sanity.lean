import Canon.Combinatorics.RibbonGraph
import Canon.CombinatorialMap.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.List

namespace Combinatorics.RibbonGraph.Sanity

variable {V H : Type*} [Finite V] [Finite H]

/-- The half-edges come in pairs, the two ends of an edge: their number is even. -/
theorem even_card (G : RibbonGraph V H) : Even (Nat.card H) := by
  classical
  have := Fintype.ofFinite H
  have h2 : (Function.Involutive.toPerm G.flip G.flip_flip) ^ 2 = 1 :=
    Equiv.ext fun h ↦ G.flip_flip h
  have hs : (Function.Involutive.toPerm G.flip G.flip_flip).support = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun h ↦ Equiv.Perm.mem_support.2 (G.flip_ne h)
  have hd := Equiv.Perm.two_dvd_card_support h2
  rw [hs, Finset.card_univ] at hd
  rw [Nat.card_eq_fintype_card]
  exact (even_iff_two_dvd).2 hd

/-- No graph has three half-edges. -/
theorem isEmpty_fin_three : IsEmpty (RibbonGraph V (Fin 3)) :=
  ⟨fun G ↦ by
    have h := even_card G
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
    exact absurd h (by decide)⟩

/-- The cyclic order at a vertex: starting from a half-edge `h`, the successor map runs once
through the half-edges at the vertex of `h` and returns to `h`; its period at `h` is the number
of half-edges at that vertex. -/
theorem minimalPeriod_next (G : RibbonGraph V H) (h : H) :
    Function.minimalPeriod G.next h = Nat.card {h' // G.vert h' = G.vert h} := by
  classical
  have := Fintype.ofFinite H
  have hp : 0 < Function.minimalPeriod G.next h := by
    obtain ⟨n, hn⟩ := G.exists_pow_next_eq (G.next h) h (G.vert_next h)
    refine Function.IsPeriodicPt.minimalPeriod_pos (Nat.succ_pos n) ?_
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply,
      Equiv.Perm.iterate_eq_pow]
    exact hn
  have himg : (Finset.univ.filter fun h' ↦ G.vert h' = G.vert h) =
      (Finset.range (Function.minimalPeriod G.next h)).image fun n ↦ G.next^[n] h := by
    ext h'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro e
      obtain ⟨n, hn⟩ := G.exists_pow_next_eq h h' e.symm
      refine ⟨n % Function.minimalPeriod G.next h, Nat.mod_lt _ hp, ?_⟩
      rw [Function.iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow]
      exact hn
    · rintro ⟨n, -, rfl⟩
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', G.vert_next, ih]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, himg, Finset.card_image_of_injOn,
    Finset.card_range]
  intro a ha b hb hab
  exact Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 ha) (Finset.mem_range.1 hb)
    hab

/-- A half-edge is its own successor exactly when it is the only half-edge at its vertex. -/
theorem next_eq_self_iff (G : RibbonGraph V H) (h : H) :
    G.next h = h ↔ ∀ h', G.vert h' = G.vert h → h' = h := by
  constructor
  · intro e h' e'
    obtain ⟨n, rfl⟩ := G.exists_pow_next_eq h h' e'.symm
    rw [← Equiv.Perm.iterate_eq_pow]
    exact Function.iterate_fixed e n
  · intro e
    exact e _ (G.vert_next h)

/-- A graph without edges: one vertex, which is isolated. -/
theorem nonempty_unit_empty : Nonempty (RibbonGraph Unit Empty) :=
  ⟨{ vert := fun _ ↦ ()
     flip := id
     flip_flip := fun h ↦ h.elim
     flip_ne := fun h ↦ h.elim
     next := 1
     vert_next := fun h ↦ h.elim
     exists_pow_next_eq := fun h ↦ h.elim }⟩

/-- One vertex with one loop: the loop has two half-edges at the vertex, exchanged by `flip`,
and there is one cyclic order on two half-edges, so this graph is a ribbon graph in one way. -/
theorem flip_next_of_unit_fin_two (G : RibbonGraph Unit (Fin 2)) :
    G.flip = Equiv.swap 0 1 ∧ G.next = Equiv.swap 0 1 := by
  have key : ∀ f : Fin 2 → Fin 2, (∀ h, f h ≠ h) → f = Equiv.swap 0 1 := by decide
  have key' : ∀ h : Fin 2, Equiv.swap 0 1 h ≠ h := by decide
  exact ⟨key _ G.flip_ne, Equiv.ext fun h ↦ congrFun (key _ fun h e ↦
    key' h ((next_eq_self_iff G h).1 e _ rfl)) h⟩

/-- Two vertices joined by three edges, the theta graph, with the half-edges `(i, 0)`, `(i, 1)`,
`(i, 2)` at the vertex `i` in this cyclic order. -/
def theta : RibbonGraph (Fin 2) (Fin 2 × Fin 3) where
  vert := Prod.fst
  flip := fun p ↦ (p.1 + 1, p.2)
  flip_flip := by decide
  flip_ne := by decide
  next := Equiv.prodCongr (Equiv.refl _) (finRotate 3)
  vert_next := by decide
  exists_pow_next_eq := fun h h' e ↦ ⟨(h'.2 - h.2).val, by revert h h'; decide⟩

/-- Multiple edges are allowed: there is a ribbon graph with two vertices and three edges, each
joining the two vertices. -/
theorem exists_theta :
    ∃ G : RibbonGraph (Fin 2) (Fin 2 × Fin 3), ∀ h, G.vert h = h.1 ∧ G.vert (G.flip h) ≠ h.1 :=
  ⟨theta, by decide⟩

/-- One vertex with two loops `{0, 1}` and `{2, 3}`, whose half-edges follow each other in the
order `0, 1, 2, 3`: the two ends of each loop are neighbours. -/
def eightPlanar : RibbonGraph Unit (Fin 4) where
  vert := fun _ ↦ ()
  flip := fun h ↦ Equiv.swap (0 : Fin 4) 1 (Equiv.swap 2 3 h)
  flip_flip := by decide
  flip_ne := by decide
  next := finRotate 4
  vert_next := fun _ ↦ rfl
  exists_pow_next_eq := fun h h' _ ↦ ⟨(h' - h).val, by revert h h'; decide⟩

/-- The same vertex and loops with the half-edges in the order `0, 2, 1, 3`: the ends of the two
loops alternate. -/
def eightTorus : RibbonGraph Unit (Fin 4) where
  vert := fun _ ↦ ()
  flip := fun h ↦ Equiv.swap (0 : Fin 4) 1 (Equiv.swap 2 3 h)
  flip_flip := by decide
  flip_ne := by decide
  next := List.formPerm [0, 2, 1, 3]
  vert_next := fun _ ↦ rfl
  exists_pow_next_eq := fun h h' _ ↦ by
    have key : ∀ h h' : Fin 4, ∃ n, n < 4 ∧ ((List.formPerm [0, 2, 1, 3] : Equiv.Perm (Fin 4)) ^ n) h = h' := by
      decide
    obtain ⟨n, -, hn⟩ := key h h'
    exact ⟨n, hn⟩

/-- The cyclic order is a datum: the two ribbon graphs on one vertex with two loops have the
same graph, and they differ. Going along an edge and then to the next half-edge, the first has
the closed paths `1`, `3` and `0, 2`: three faces, a sphere with three holes. In the second this
walk passes through all four half-edges before it closes: one face, a torus with one hole. -/
theorem eight_faces :
    eightPlanar.vert = eightTorus.vert ∧ eightPlanar.flip = eightTorus.flip ∧
      (∀ h, eightPlanar.next (eightPlanar.flip h) = h ↔ h = 1 ∨ h = 3) ∧
      ∀ h : Fin 4, ∀ n, n < 4 → 0 < n →
        (fun x ↦ eightTorus.next (eightTorus.flip x))^[n] h ≠ h :=
  ⟨rfl, rfl, by decide, by decide⟩

/-- Every combinatorial map of the library, a cell decomposition of a closed oriented surface
given by darts, is a ribbon graph with the same vertices, half-edges, edges and cyclic orders. -/
theorem exists_of_combinatorialMap {D E F : Type*} [Finite D] (M : CombinatorialMapB D V E F) :
    ∃ G : RibbonGraph V D, G.vert = M.vert ∧ G.flip = M.flip ∧ G.next = M.rot :=
  ⟨{ vert := M.vert
     flip := M.flip
     flip_flip := M.flip_flip
     flip_ne := M.flip_ne
     next := M.rot
     vert_next := fun _ ↦ (M.vert_eq_iff _ _).2
       (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))
     exists_pow_next_eq := fun d d' e ↦ ((M.vert_eq_iff d d').1 e).exists_nat_pow_eq }, rfl, rfl, rfl⟩

/-- Conversely a ribbon graph without isolated vertices is a combinatorial map of the library,
with the same vertices, half-edges and cyclic orders: its edges are the pairs `{h, flip h}` and
its faces the closed paths of `next⁻¹ ∘ flip`. -/
theorem exists_combinatorialMap.{u, v} {V : Type u} {H : Type v} [Finite V] [Finite H]
    (G : RibbonGraph V H) (hV : Function.Surjective G.vert) :
    ∃ (E F : Type v) (M : CombinatorialMapB H V E F),
      M.vert = G.vert ∧ ⇑M.flip = G.flip ∧ M.rot = G.next := by
  have hpow : ∀ (n : ℕ) (d : H), G.vert ((G.next ^ n) d) = G.vert d := by
    intro n
    induction n with
    | zero => intro d; rfl
    | succ n ih => intro d; rw [pow_succ', Equiv.Perm.mul_apply, G.vert_next, ih]
  have hσ : ∀ (n : ℕ) (d : H), ((Function.Involutive.toPerm G.flip G.flip_flip) ^ n) d = d ∨
      ((Function.Involutive.toPerm G.flip G.flip_flip) ^ n) d = G.flip d := by
    intro n
    induction n with
    | zero => intro d; exact Or.inl rfl
    | succ n ih =>
      intro d
      rw [pow_succ, Equiv.Perm.mul_apply]
      rcases ih (G.flip d) with h | h
      · exact Or.inr h
      · exact Or.inl (h.trans (G.flip_flip d))
  let σ : Equiv.Perm H := Function.Involutive.toPerm G.flip G.flip_flip
  let M : CombinatorialMapB H V (Quotient (Equiv.Perm.SameCycle.setoid σ))
      (Quotient (Equiv.Perm.SameCycle.setoid (G.next⁻¹ * σ))) :=
    { rot := G.next
      flip := σ
      vert := G.vert
      edge := Quotient.mk _
      face := Quotient.mk _
      flip_flip := G.flip_flip
      flip_ne := G.flip_ne
      vert_surjective := hV
      edge_surjective := Quotient.mk_surjective
      face_surjective := Quotient.mk_surjective
      vert_eq_iff := fun d d' ↦ ⟨fun e ↦ by
        obtain ⟨n, hn⟩ := G.exists_pow_next_eq d d' e
        exact ⟨n, by rw [zpow_natCast]; exact hn⟩, fun e ↦ by
        obtain ⟨n, rfl⟩ := e.exists_nat_pow_eq
        exact (hpow n d).symm⟩
      edge_eq_iff := fun d d' ↦ Quotient.eq.trans ⟨fun (e : σ.SameCycle d d') ↦ by
        obtain ⟨n, rfl⟩ := e.exists_nat_pow_eq
        exact hσ n d, fun e ↦ by
        rcases e with rfl | rfl
        · exact Equiv.Perm.SameCycle.refl _ _
        · exact ⟨1, by rw [zpow_one]⟩⟩
      face_eq_iff := fun d d' ↦ Quotient.eq }
  refine ⟨_, _, M, ?_⟩
  exact ⟨rfl, rfl, rfl⟩

end Combinatorics.RibbonGraph.Sanity

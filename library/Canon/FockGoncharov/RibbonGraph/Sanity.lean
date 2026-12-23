import Canon.FockGoncharov.RibbonGraph
import Canon.CombinatorialMap.Basic
import Canon.Lemmas.FockGoncharov.Cycles
import Canon.Lemmas.FurtherNotions.FockGoncharov.CyclicOrders
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.FinCases

/-!
# Tests for trivalent ribbon graphs

The examples are the two ribbon structures on the theta graph (the spines of the once-punctured
torus and of the sphere with three punctures), the dumbbell graph (two loops joined by a bridge,
another spine of the sphere with three punctures), the tetrahedron drawn in the plane (a spine of
the sphere with four punctures), and two disjoint theta graphs. A finite trivalent ribbon graph
is shown to be a combinatorial map whose faces are its holes, and the genus of the examples is
computed there.
-/

namespace FockGoncharov

namespace RibbonGraphSanity

open TrivalentRibbonGraph

section General

variable {E : Type*} (Γ : TrivalentRibbonGraph E)

/-- The rotation at the vertices has order three. -/
theorem rot_pow_three : Γ.rot ^ 3 = 1 :=
  Equiv.ext fun d => Γ.rot_rot_rot d

/-- The three edge ends at a vertex are pairwise different. -/
theorem rot_rot_ne (d : E × Bool) : Γ.rot (Γ.rot d) ≠ d := fun h =>
  Γ.rot_ne d (by
    have h3 := Γ.rot_rot_rot d
    rw [h] at h3
    exact h3)

/-- The edge ends at the vertex of `d` are exactly `d`, `rot d` and `rot (rot d)`. -/
theorem sameCycle_rot_iff (d d' : E × Bool) :
    Γ.rot.SameCycle d d' ↔ d' = d ∨ d' = Γ.rot d ∨ d' = Γ.rot (Γ.rot d) := by
  constructor
  · rintro ⟨i, rfl⟩
    have key : ∀ n : ℕ, (Γ.rot ^ n) d = d ∨ (Γ.rot ^ n) d = Γ.rot d ∨
        (Γ.rot ^ n) d = Γ.rot (Γ.rot d) := by
      intro n
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with h | h | h
        · exact Or.inr (Or.inl (by rw [h]))
        · exact Or.inr (Or.inr (by rw [h]))
        · exact Or.inl (by rw [h, Γ.rot_rot_rot])
    have h3 : Γ.rot ^ (3 : ℤ) = 1 := by
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, rot_pow_three Γ]
    have hmod : Γ.rot ^ i = Γ.rot ^ (i % 3).toNat := by
      have hi : i = (i % 3).toNat + 3 * (i / 3) := by
        have := Int.emod_add_mul_ediv i 3
        have h0 : 0 ≤ i % 3 := Int.emod_nonneg i (by norm_num)
        rw [Int.toNat_of_nonneg h0]
        omega
      conv_lhs => rw [hi]
      rw [zpow_add, zpow_mul, h3, one_zpow, mul_one, zpow_natCast]
    rw [hmod]
    exact key _
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- Every vertex has valence three: the cycle of the rotation through an edge end has exactly
three elements. -/
theorem ncard_vertex (d : E × Bool) : {d' | Γ.rot.SameCycle d d'}.ncard = 3 := by
  classical
  have h : {d' | Γ.rot.SameCycle d d'} = {d, Γ.rot d, Γ.rot (Γ.rot d)} := by
    ext d'
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact sameCycle_rot_iff Γ d d'
  rw [h]
  exact Set.ncard_eq_three.mpr ⟨d, Γ.rot d, Γ.rot (Γ.rot d), (Γ.rot_ne d).symm,
    (rot_rot_ne Γ d).symm, (Γ.rot_ne (Γ.rot d)).symm, rfl⟩

/-- A finite trivalent ribbon graph has `3 n` edges and `2 n` vertices for some `n`: the number
of its edges is divisible by three. -/
theorem three_dvd_card [Fintype E] (Γ : TrivalentRibbonGraph E) : 3 ∣ Fintype.card E := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := Equiv.Perm.card_compl_support_modEq (p := 3) (n := 1) (σ := Γ.rot)
    (by rw [pow_one]; exact rot_pow_three Γ)
  have h0 : Γ.rot.supportᶜ.card = 0 := by
    rw [Finset.card_eq_zero, Finset.compl_eq_empty_iff, Finset.eq_univ_iff_forall]
    exact fun d => Equiv.Perm.mem_support.mpr (Γ.rot_ne d)
  rw [h0, Fintype.card_prod, Fintype.card_bool] at h
  have h3 : 3 ∣ Fintype.card E * 2 := (Nat.modEq_zero_iff_dvd).mp h.symm
  exact (Nat.Coprime.dvd_mul_right (by decide)).mp h3

/-- A finite trivalent ribbon graph with `V` vertices has `3 V / 2` edges, so the Euler
characteristic `V - E` of the graph, and of its surface, is `- E / 3`. -/
theorem two_mul_card_edges [Finite E] (Γ : TrivalentRibbonGraph E) :
    2 * Nat.card E = 3 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid Γ.rot)) := by
  have hbij : Function.Bijective
      (fun x : Quotient (Equiv.Perm.SameCycle.setoid Γ.rot) × Fin 3 =>
        (Γ.rot ^ x.2.1) x.1.out) := by
    constructor
    · rintro ⟨v, i⟩ ⟨w, j⟩ h
      simp only at h
      have hvw : v = w := by
        rw [← Quotient.out_eq v, ← Quotient.out_eq w]
        refine Quotient.sound ?_
        have h1 : Γ.rot.SameCycle v.out ((Γ.rot ^ i.1) v.out) := ⟨i.1, by rw [zpow_natCast]⟩
        have h2 : Γ.rot.SameCycle w.out ((Γ.rot ^ j.1) w.out) := ⟨j.1, by rw [zpow_natCast]⟩
        rw [h] at h1
        exact h1.trans h2.symm
      subst hvw
      have hij : i = j := by
        have h0 := Γ.rot_ne v.out
        have h1 := rot_rot_ne Γ v.out
        have h2 := Γ.rot_ne (Γ.rot v.out)
        fin_cases i <;> fin_cases j <;>
          simp_all [pow_succ, Equiv.Perm.mul_apply, eq_comm]
      rw [hij]
    · intro d
      have hd : Γ.rot.SameCycle (Quotient.mk (Equiv.Perm.SameCycle.setoid Γ.rot) d).out d :=
        @Quotient.exact _ (Equiv.Perm.SameCycle.setoid Γ.rot) _ _ (Quotient.out_eq _)
      rcases (sameCycle_rot_iff Γ _ d).mp hd with h | h | h
      · exact ⟨(_, 0), h.symm⟩
      · exact ⟨(_, 1), h.symm⟩
      · exact ⟨(_, 2), h.symm⟩
  have h := Nat.card_eq_of_bijective _ hbij
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool] at h
  omega

/-- There is no trivalent ribbon graph with exactly one edge. -/
theorem isEmpty_fin_one : IsEmpty (TrivalentRibbonGraph (Fin 1)) :=
  ⟨fun Γ => absurd (three_dvd_card Γ) (by decide)⟩

/-- There is no trivalent ribbon graph with exactly two edges. -/
theorem isEmpty_fin_two : IsEmpty (TrivalentRibbonGraph (Fin 2)) :=
  ⟨fun Γ => absurd (three_dvd_card Γ) (by decide)⟩

/-- The other end of the other end of an edge is the first end. -/
theorem otherEnd_otherEnd (d : E × Bool) : otherEnd (otherEnd d) = d := by
  obtain ⟨e, b⟩ := d
  cases b <;> rfl

/-- The two ends of an edge are different. -/
theorem otherEnd_ne (d : E × Bool) : otherEnd d ≠ d := by
  obtain ⟨e, b⟩ := d
  cases b <;> simp [otherEnd]

/-- The rotation of a trivalent ribbon graph is not the identity: a vertex with a single edge
end is excluded. -/
theorem rot_ne_one [Nonempty E] : Γ.rot ≠ 1 := fun h =>
  Γ.rot_ne (Classical.arbitrary (E × Bool)) (by rw [h]; rfl)

/-- The rotation of a trivalent ribbon graph is not the exchange of the two ends of the edges: a
rotation of order two, with vertices of valence two, is excluded. -/
theorem rot_ne_otherEnd [Nonempty E] : Γ.rot ≠ otherEnd := fun h => by
  have h3 := Γ.rot_rot_rot (Classical.arbitrary (E × Bool))
  rw [h, otherEnd_otherEnd] at h3
  exact otherEnd_ne _ h3

/-- A path turns left at a vertex when it arrives along the edge end that comes next, in the
cyclic order, after the end along which it leaves. -/
theorem rot_left (d : E × Bool) : Γ.rot (Γ.left d) = otherEnd d := by
  simp [TrivalentRibbonGraph.left]

/-- A path turns right at a vertex when it leaves along the edge end that comes next after the
end along which it arrives. -/
theorem right_apply (d : E × Bool) : Γ.right d = Γ.rot (otherEnd d) :=
  rfl

/-- The left turn leads to the same hole. -/
theorem hole_left (d : E × Bool) : Γ.hole (Γ.left d) = Γ.hole d :=
  Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩)

/-- Two oriented edges have the same hole on their left exactly when a path of left turns leads
from one to the other. -/
theorem hole_eq_iff (d d' : E × Bool) : Γ.hole d = Γ.hole d' ↔ Γ.left.SameCycle d d' :=
  Quotient.eq

/-- On a finite graph the hole on the left of an oriented edge `d` is the face path of `d`, the
closed path `d, Γ.left d, Γ.left (Γ.left d), …` that turns left at every vertex and ends as soon
as it starts to repeat itself: the path returns to `d` after some `n > 0` steps and not before,
and the oriented edges with the hole of `d` on their left are exactly its `n` terms. -/
theorem exists_facePath [Finite E] (d : E × Bool) :
    ∃ n : ℕ, 0 < n ∧ (Γ.left ^ n) d = d ∧ (∀ i, 0 < i → i < n → (Γ.left ^ i) d ≠ d) ∧
      ∀ d', Γ.hole d' = Γ.hole d ↔ ∃ i < n, d' = (Γ.left ^ i) d := by
  have hper : d ∈ Function.periodicPts Γ.left := by
    refine ⟨orderOf Γ.left, orderOf_pos _, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
    rfl
  have hpos := Function.minimalPeriod_pos_of_mem_periodicPts hper
  refine ⟨Function.minimalPeriod Γ.left d, hpos, ?_, ?_, ?_⟩
  · rw [← Equiv.Perm.iterate_eq_pow]
    exact Function.isPeriodicPt_minimalPeriod Γ.left d
  · intro i hi hlt h
    refine Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod hi.ne' hlt ?_
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow]
    exact h
  · intro d'
    rw [hole_eq_iff]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := h.symm.exists_nat_pow_eq
      refine ⟨i % Function.minimalPeriod Γ.left d, Nat.mod_lt _ hpos, ?_⟩
      rw [← hi, ← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow,
        Function.iterate_mod_minimalPeriod_eq]
    · rintro ⟨i, -, rfl⟩
      exact ⟨-(i : ℤ), by simp⟩

/-- Every hole has an oriented edge on its boundary. -/
theorem hole_surjective : Function.Surjective Γ.hole :=
  Quotient.mk_surjective

/-- Running along an edge and back, turning right, gives back the rotation: the right turn is
the left turn of the mirror image. -/
theorem right_eq_inv_left_conj : Γ.right = otherEnd * Γ.left⁻¹ * otherEnd := by
  ext d : 1
  simp [TrivalentRibbonGraph.right, TrivalentRibbonGraph.left, otherEnd]

end General

section FiniteGraphs

universe u

variable {E V : Type*}

/-- The ribbon graphs of the source are finite; here they are those with finitely many edges: a
trivalent ribbon graph has finitely many vertices exactly when it has finitely many edges. -/
theorem finite_vertices_iff (Γ : TrivalentRibbonGraph E) :
    Finite (Quotient (Equiv.Perm.SameCycle.setoid Γ.rot)) ↔ Finite E :=
  FurtherNotions.FockGoncharov.finite_vertices_iff Γ

/-- **The definition of the source, one way.** Take a finite graph with the edges `E`, the vertices
`V` and the end `d` of an edge at the vertex `vertex d`, three ends at each vertex, and choose a
cyclic order of the ends at each vertex. Exactly one trivalent ribbon graph has these cyclic
orders: its rotation sends each end to the next one at the same vertex. -/
theorem existsUnique_of_finite_graph [Finite E] [Finite V] (vertex : E × Bool → V)
    [∀ v, CircularOrder {d // vertex d = v}] (h : ∀ v, Nat.card {d // vertex d = v} = 3) :
    ∃! Γ : TrivalentRibbonGraph E, ∀ d, ∃ (h₁ : vertex (Γ.rot d) = vertex d)
      (h₂ : vertex (Γ.rot (Γ.rot d)) = vertex d),
      sbtw (⟨d, rfl⟩ : {d' // vertex d' = vertex d}) ⟨Γ.rot d, h₁⟩ ⟨Γ.rot (Γ.rot d), h₂⟩ :=
  FurtherNotions.FockGoncharov.existsUnique_of_circularOrder vertex h

/-- **The definition of the source, the other way.** Every trivalent ribbon graph with finitely many
edges comes from a finite graph with a cyclic order of the three edge ends at each vertex. -/
theorem exists_finite_graph {E : Type u} [Finite E] (Γ : TrivalentRibbonGraph E) :
    ∃ (V : Type u) (_ : Finite V) (vertex : E × Bool → V)
      (_ : ∀ v, CircularOrder {d // vertex d = v}), (∀ v, Nat.card {d // vertex d = v} = 3) ∧
        ∀ d, ∃ (h₁ : vertex (Γ.rot d) = vertex d) (h₂ : vertex (Γ.rot (Γ.rot d)) = vertex d),
          sbtw (⟨d, rfl⟩ : {d' // vertex d' = vertex d}) ⟨Γ.rot d, h₁⟩ ⟨Γ.rot (Γ.rot d), h₂⟩ :=
  ⟨_, inferInstance, Quotient.mk (Equiv.Perm.SameCycle.setoid Γ.rot),
    FurtherNotions.FockGoncharov.exists_circularOrder Γ⟩

end FiniteGraphs

section Counting

/-- With a function on the edge ends that is unchanged by the left turn and separates the cycles
of the left turn, two oriented edges have the same hole on their left exactly when the function
takes the same value on them. -/
theorem hole_eq_iff_of_invariant {E : Type*} (Γ : TrivalentRibbonGraph E) {n : ℕ}
    (f : E × Bool → Fin n) (hf : ∀ d, f (Γ.left d) = f d)
    (hinj : ∀ a b, f a = f b → ∃ m : ℕ, (Γ.left ^ m) a = b) (d d' : E × Bool) :
    Γ.hole d = Γ.hole d' ↔ f d = f d' := by
  rw [hole_eq_iff]
  refine ⟨apply_eq_of_sameCycle hf, fun h => ?_⟩
  obtain ⟨m, hm⟩ := hinj d d' h
  exact ⟨m, by rw [zpow_natCast]; exact hm⟩

end Counting

section Examples

/-- The theta graph on the torus: three edges `0, 1, 2` joining two vertices, with the same
cyclic order `0, 1, 2` of the edges at both vertices. The ends `(e, false)` are at one vertex
and the ends `(e, true)` at the other. -/
def torus : TrivalentRibbonGraph (Fin 3) where
  rot :=
    { toFun := fun d => (d.1 + 1, d.2)
      invFun := fun d => (d.1 - 1, d.2)
      left_inv := by decide
      right_inv := by decide }
  rot_rot_rot := by decide
  rot_ne := by decide

/-- The theta graph in the plane: three edges `0, 1, 2` joining two vertices, with the cyclic
order `0, 1, 2` at the vertex of the ends `(e, false)` and the opposite cyclic order `0, 2, 1`
at the vertex of the ends `(e, true)`. -/
def pants : TrivalentRibbonGraph (Fin 3) where
  rot :=
    { toFun := fun d => if d.2 then (d.1 - 1, true) else (d.1 + 1, false)
      invFun := fun d => if d.2 then (d.1 + 1, true) else (d.1 - 1, false)
      left_inv := by decide
      right_inv := by decide }
  rot_rot_rot := by decide
  rot_ne := by decide

/-- The rotation of the dumbbell graph: the edges `0` and `2` are loops and the edge `1` joins
their vertices. The ends at the two vertices are, counterclockwise, `(0, false), (0, true),
(1, false)` and `(2, false), (2, true), (1, true)`. -/
def dumbbellRot : Fin 3 × Bool → Fin 3 × Bool
  | (0, false) => (0, true)
  | (0, true) => (1, false)
  | (1, false) => (0, false)
  | (2, false) => (2, true)
  | (2, true) => (1, true)
  | (1, true) => (2, false)

/-- The dumbbell graph in the plane: two loops joined by a bridge. -/
def dumbbell : TrivalentRibbonGraph (Fin 3) where
  rot :=
    { toFun := dumbbellRot
      invFun := fun d => dumbbellRot (dumbbellRot d)
      left_inv := by decide
      right_inv := by decide }
  rot_rot_rot := by decide
  rot_ne := by decide

/-- The rotation of the tetrahedron graph drawn in the plane: a central vertex joined by the
edges `0, 1, 2` to the corners `1, 2, 3` of a triangle, which lie counterclockwise around it; the
edges `3, 4, 5` are the sides from corner `1` to `2`, from `2` to `3` and from `3` to `1`. The
end `(e, false)` is at the first named vertex of the edge `e` and `(e, true)` at the second.
The ends at the four vertices are, counterclockwise, `(0, false), (1, false), (2, false)` at the
centre, `(3, false), (0, true), (5, true)` at corner `1`, `(4, false), (1, true), (3, true)` at
corner `2` and `(5, false), (2, true), (4, true)` at corner `3`. -/
def tetrahedronRot : Fin 6 × Bool → Fin 6 × Bool
  | (0, false) => (1, false)
  | (1, false) => (2, false)
  | (2, false) => (0, false)
  | (3, false) => (0, true)
  | (0, true) => (5, true)
  | (5, true) => (3, false)
  | (4, false) => (1, true)
  | (1, true) => (3, true)
  | (3, true) => (4, false)
  | (5, false) => (2, true)
  | (2, true) => (4, true)
  | (4, true) => (5, false)

/-- The tetrahedron graph drawn in the plane. -/
def tetrahedron : TrivalentRibbonGraph (Fin 6) where
  rot :=
    { toFun := tetrahedronRot
      invFun := fun d => tetrahedronRot (tetrahedronRot d)
      left_inv := by decide
      right_inv := by decide }
  rot_rot_rot := by decide
  rot_ne := by decide

/-- The face of the plane to the left of each oriented edge of the tetrahedron graph: `0, 1, 2`
are the triangles with the corners `1 2`, `2 3`, `3 1` and the centre, and `3` is the outer
face. -/
def tetrahedronFace : Fin 6 × Bool → Fin 4
  | (0, false) => 0
  | (1, false) => 1
  | (2, false) => 2
  | (3, false) => 0
  | (4, false) => 1
  | (5, false) => 2
  | (0, true) => 2
  | (1, true) => 0
  | (2, true) => 1
  | (3, true) => 3
  | (4, true) => 3
  | (5, true) => 3

/-- The rotation of two disjoint theta graphs on the edges `0, 1, 2` and `3, 4, 5`. -/
def twoThetasRot : Fin 6 × Bool → Fin 6 × Bool
  | (0, b) => (1, b)
  | (1, b) => (2, b)
  | (2, b) => (0, b)
  | (3, b) => (4, b)
  | (4, b) => (5, b)
  | (5, b) => (3, b)

/-- Two disjoint copies of the theta graph on the torus. -/
def twoThetas : TrivalentRibbonGraph (Fin 6) where
  rot :=
    { toFun := twoThetasRot
      invFun := fun d => twoThetasRot (twoThetasRot d)
      left_inv := by decide
      right_inv := by decide }
  rot_rot_rot := by decide
  rot_ne := by decide

/-- The punctured torus has one face path: the theta graph on the torus has exactly one hole. -/
theorem torus_card_hole : Nat.card torus.Hole = 1 :=
  card_quotient_sameCycle torus.left (fun _ => 0) (fun _ => rfl)
    (fun _ => ⟨(0, false), Subsingleton.elim _ _⟩)
    (fun a b _ => by
      have h : ∀ a b : Fin 3 × Bool, ∃ m, m < 6 ∧ (torus.left ^ m) a = b := by decide
      obtain ⟨m, -, hm⟩ := h a b
      exact ⟨m, hm⟩)

/-- The face path of the torus graph runs along every edge twice, once in each direction: it
returns to its first oriented edge after six steps and not before. -/
theorem torus_left_pow (d : Fin 3 × Bool) :
    (torus.left ^ 6) d = d ∧ ∀ m, m < 6 → 0 < m → (torus.left ^ m) d ≠ d := by
  revert d
  decide

/-- The theta graph in the plane has three holes. -/
theorem pants_card_hole : Nat.card pants.Hole = 3 :=
  card_quotient_sameCycle pants.left (fun d => if d.2 then d.1 - 1 else d.1) (by decide)
    (by decide)
    (fun a b hab => by
      have h : ∀ a b : Fin 3 × Bool,
          (if a.2 then a.1 - 1 else a.1) = (if b.2 then b.1 - 1 else b.1) →
          ∃ m, m < 2 ∧ (pants.left ^ m) a = b := by decide
      obtain ⟨m, -, hm⟩ := h a b hab
      exact ⟨m, hm⟩)

/-- Each hole of the theta graph in the plane has two sides. -/
theorem pants_left_left (d : Fin 3 × Bool) : pants.left (pants.left d) = d ∧ pants.left d ≠ d := by
  revert d
  decide

/-- The dumbbell graph has three holes. -/
theorem dumbbell_card_hole : Nat.card dumbbell.Hole = 3 :=
  card_quotient_sameCycle dumbbell.left
    (fun d => if d = (0, false) then 0 else if d = (2, false) then 2 else 1) (by decide)
    (by decide)
    (fun a b hab => by
      have h : ∀ a b : Fin 3 × Bool,
          (if a = (0, false) then (0 : Fin 3) else if a = (2, false) then 2 else 1) =
            (if b = (0, false) then (0 : Fin 3) else if b = (2, false) then 2 else 1) →
          ∃ m, m < 4 ∧ (dumbbell.left ^ m) a = b := by decide
      obtain ⟨m, -, hm⟩ := h a b hab
      exact ⟨m, hm⟩)

/-- The hole inside a loop of the dumbbell graph has one side. -/
theorem dumbbell_left_loop : dumbbell.left (0, false) = (0, false) := by
  decide

/-- The left turn keeps the face of the tetrahedron graph. -/
theorem tetrahedron_left_invariant (d : Fin 6 × Bool) :
    tetrahedronFace (tetrahedron.left d) = tetrahedronFace d := by
  revert d
  decide

/-- Two oriented edges of the tetrahedron graph on the same face are joined by left turns. -/
theorem tetrahedron_left_separated (a b : Fin 6 × Bool)
    (h : tetrahedronFace a = tetrahedronFace b) : ∃ m : ℕ, (tetrahedron.left ^ m) a = b := by
  have h' : ∀ a b : Fin 6 × Bool, tetrahedronFace a = tetrahedronFace b →
      ∃ m, m < 3 ∧ (tetrahedron.left ^ m) a = b := by decide
  obtain ⟨m, -, hm⟩ := h' a b h
  exact ⟨m, hm⟩

/-- The tetrahedron graph has four holes, the four faces of the tetrahedron. -/
theorem tetrahedron_card_hole : Nat.card tetrahedron.Hole = 4 :=
  card_quotient_sameCycle tetrahedron.left tetrahedronFace tetrahedron_left_invariant
    (by decide) tetrahedron_left_separated

/-- The holes of the tetrahedron graph are the faces of the plane: two oriented edges have the
same hole on their left exactly when the same face of the drawing is on their left. -/
theorem tetrahedron_hole_eq_iff (d d' : Fin 6 × Bool) :
    tetrahedron.hole d = tetrahedron.hole d' ↔ tetrahedronFace d = tetrahedronFace d' :=
  hole_eq_iff_of_invariant tetrahedron tetrahedronFace tetrahedron_left_invariant
    tetrahedron_left_separated d d'

/-- The side of the tetrahedron from corner `1` to corner `2` has the triangle with the centre
on its left, as has the edge from corner `2` to the centre: the hole of an oriented edge is on
its left. -/
theorem tetrahedron_hole_side : tetrahedron.hole (3, false) = tetrahedron.hole (1, true) :=
  (tetrahedron_hole_eq_iff _ _).mpr (by decide)

/-- Two consecutive sides of the outer triangle, run through counterclockwise, have different
holes on their left, while run through clockwise they both have the outer face on their left. -/
theorem tetrahedron_hole_outer : tetrahedron.hole (3, false) ≠ tetrahedron.hole (4, false) ∧
    tetrahedron.hole (3, true) = tetrahedron.hole (4, true) :=
  ⟨fun h => absurd ((tetrahedron_hole_eq_iff _ _).mp h) (by decide),
    (tetrahedron_hole_eq_iff _ _).mpr (by decide)⟩

end Examples

section Connected

variable {E : Type*} (Γ : TrivalentRibbonGraph E)

/-- Passing to the next end at a vertex and to the other end of an edge can be undone by more
such steps. -/
theorem reach_symm {d d' : E × Bool}
    (h : Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ b = otherEnd a) d d') :
    Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ b = otherEnd a) d' d := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    refine Relation.ReflTransGen.trans ?_ ih
    rcases hbc with rfl | rfl
    · have h1 : Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ b = otherEnd a) (Γ.rot b)
          (Γ.rot (Γ.rot b)) := Relation.ReflTransGen.single (Or.inl rfl)
      exact h1.tail (Or.inl (Γ.rot_rot_rot b).symm)
    · exact Relation.ReflTransGen.single (Or.inr (otherEnd_otherEnd b).symm)

/-- An edge end that can be reached stays reachable after rotations at its vertex. -/
theorem reach_rot_pow (n : ℕ) {d d' : E × Bool}
    (h : Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ b = otherEnd a) d d') :
    Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ b = otherEnd a) d ((Γ.rot ^ n) d') := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.tail (Or.inl (by rw [pow_succ', Equiv.Perm.mul_apply]))

/-- An edge end that can be reached stays reachable after passing to the other end of its edge.
-/
theorem reach_otherEnd_pow (n : ℕ) {d d' : E × Bool}
    (h : Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ b = otherEnd a) d d') :
    Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ b = otherEnd a) d ((otherEnd ^ n) d') := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.tail (Or.inr (by rw [pow_succ', Equiv.Perm.mul_apply]))

/-- A graph is connected when every edge end lies at the vertex of one end `d₀` or at a vertex
joined to it by an edge. -/
theorem isConnected_of_near (d₀ : E × Bool)
    (h : ∀ d, ∃ i j ε : ℕ, (Γ.rot ^ j) ((otherEnd ^ ε) ((Γ.rot ^ i) d₀)) = d) :
    Γ.IsConnected := by
  have key : ∀ d, Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ b = otherEnd a) d₀ d := by
    intro d
    obtain ⟨i, j, ε, rfl⟩ := h d
    exact reach_rot_pow Γ j (reach_otherEnd_pow Γ ε (reach_rot_pow Γ i Relation.ReflTransGen.refl))
  exact ⟨⟨d₀.1⟩, fun d d' => (reach_symm Γ (key d)).trans (key d')⟩

/-- In a connected graph a set of edge ends that is closed under passing to the next end at a
vertex and to the other end of an edge contains all edge ends or none. -/
theorem IsConnected.forall_of_closed (hΓ : Γ.IsConnected) (P : E × Bool → Prop)
    (hrot : ∀ d, P d → P (Γ.rot d)) (hend : ∀ d, P d → P (otherEnd d)) (d d' : E × Bool)
    (hd : P d) : P d' := by
  have h := hΓ.2 d d'
  induction h with
  | refl => exact hd
  | tail _ hbc ih =>
    rcases hbc with rfl | rfl
    · exact hrot _ ih
    · exact hend _ ih

/-- Connectedness says that there is an edge end and that the group generated by the rotation
and the exchange of the two ends of the edges acts transitively on the edge ends. -/
theorem isConnected_iff_closure :
    Γ.IsConnected ↔ Nonempty (E × Bool) ∧
      ∀ d d' : E × Bool, ∃ s ∈ Subgroup.closure {Γ.rot, otherEnd}, s d = d' := by
  constructor
  · intro hΓ
    refine ⟨hΓ.1.map fun e => (e, false), fun d d' => ?_⟩
    have h := hΓ.2 d d'
    induction h with
    | refl => exact ⟨1, Subgroup.one_mem _, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨s, hs, rfl⟩ := ih
      rcases hbc with rfl | rfl
      · exact ⟨Γ.rot * s, Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) hs, rfl⟩
      · exact ⟨otherEnd * s, Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) hs, rfl⟩
  · intro h
    refine ⟨h.1.map Prod.fst, fun d d' => ?_⟩
    obtain ⟨s, hs, rfl⟩ := h.2 d d'
    have key : ∀ d : E × Bool,
        Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ b = otherEnd a) d (s d) := by
      induction hs using Subgroup.closure_induction with
      | mem x hx =>
        intro d
        rcases hx with rfl | rfl
        · exact Relation.ReflTransGen.single (Or.inl rfl)
        · exact Relation.ReflTransGen.single (Or.inr rfl)
      | one => exact fun d => Relation.ReflTransGen.refl
      | mul x y _ _ hx hy => exact fun d => (hy d).trans (hx (y d))
      | inv x _ hx =>
        intro d
        have h1 := reach_symm Γ (hx (x⁻¹ d))
        rwa [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
    exact key d

/-- The graph without edges is not connected. -/
theorem not_isConnected_of_isEmpty [IsEmpty E] : ¬ Γ.IsConnected :=
  fun h => h.1.elim isEmptyElim

/-- The theta graph of the once-punctured torus is connected. -/
theorem torus_isConnected : torus.IsConnected := by
  refine isConnected_of_near torus (0, false) fun d => ?_
  have h : ∀ d : Fin 3 × Bool, ∃ i, i < 3 ∧ ∃ j, j < 3 ∧ ∃ ε, ε < 2 ∧
      (torus.rot ^ j) ((otherEnd ^ ε) ((torus.rot ^ i) (0, false))) = d := by decide
  obtain ⟨i, -, j, -, ε, -, h⟩ := h d
  exact ⟨i, j, ε, h⟩

/-- The theta graph in the plane is connected. -/
theorem pants_isConnected : pants.IsConnected := by
  refine isConnected_of_near pants (0, false) fun d => ?_
  have h : ∀ d : Fin 3 × Bool, ∃ i, i < 3 ∧ ∃ j, j < 3 ∧ ∃ ε, ε < 2 ∧
      (pants.rot ^ j) ((otherEnd ^ ε) ((pants.rot ^ i) (0, false))) = d := by decide
  obtain ⟨i, -, j, -, ε, -, h⟩ := h d
  exact ⟨i, j, ε, h⟩

/-- The dumbbell graph is connected. -/
theorem dumbbell_isConnected : dumbbell.IsConnected := by
  refine isConnected_of_near dumbbell (1, false) fun d => ?_
  have h : ∀ d : Fin 3 × Bool, ∃ i, i < 3 ∧ ∃ j, j < 3 ∧ ∃ ε, ε < 2 ∧
      (dumbbell.rot ^ j) ((otherEnd ^ ε) ((dumbbell.rot ^ i) (1, false))) = d := by decide
  obtain ⟨i, -, j, -, ε, -, h⟩ := h d
  exact ⟨i, j, ε, h⟩

/-- The tetrahedron graph is connected. -/
theorem tetrahedron_isConnected : tetrahedron.IsConnected := by
  refine isConnected_of_near tetrahedron (0, false) fun d => ?_
  have h : ∀ d : Fin 6 × Bool, ∃ i, i < 3 ∧ ∃ j, j < 3 ∧ ∃ ε, ε < 2 ∧
      (tetrahedron.rot ^ j) ((otherEnd ^ ε) ((tetrahedron.rot ^ i) (0, false))) = d := by decide
  obtain ⟨i, -, j, -, ε, -, h⟩ := h d
  exact ⟨i, j, ε, h⟩

/-- Two disjoint theta graphs are not connected: no path leads from the edge `0` to the
edge `3`. -/
theorem not_twoThetas_isConnected : ¬ twoThetas.IsConnected := fun h =>
  absurd (IsConnected.forall_of_closed twoThetas h (fun d => d.1 < 3) (by decide) (by decide)
    (0, false) (3, false) (by decide)) (by decide)

end Connected

section CombinatorialMapLink

variable {E : Type*}

/-- A finite trivalent ribbon graph, seen as a combinatorial map: the darts are the edge ends,
the vertices are the cycles of the rotation, and the faces are the holes. -/
def toCombinatorialMapB [Finite E] (Γ : TrivalentRibbonGraph E) :
    CombinatorialMapB (E × Bool) (Quotient (Equiv.Perm.SameCycle.setoid Γ.rot)) E Γ.Hole where
  rot := Γ.rot
  flip := otherEnd
  vert := Quotient.mk _
  edge := Prod.fst
  face := Γ.hole
  flip_flip := otherEnd_otherEnd
  flip_ne := otherEnd_ne
  vert_surjective := Quotient.mk_surjective
  edge_surjective e := ⟨(e, false), rfl⟩
  face_surjective := hole_surjective Γ
  vert_eq_iff _ _ := Quotient.eq
  edge_eq_iff d d' := by
    obtain ⟨e, b⟩ := d
    obtain ⟨e', b'⟩ := d'
    cases b <;> cases b' <;> simp [otherEnd, eq_comm]
  face_eq_iff d d' := hole_eq_iff Γ d d'

/-- The genus of the surface of a finite connected trivalent ribbon graph is read off the
numbers of its vertices, edges and holes. -/
theorem hasGenus_of_card [Finite E] (Γ : TrivalentRibbonGraph E) (hΓ : Γ.IsConnected) (g : ℕ)
    (h : (Nat.card (Quotient (Equiv.Perm.SameCycle.setoid Γ.rot)) : ℤ) - Nat.card E +
      Nat.card Γ.Hole = 2 - 2 * g) :
    (toCombinatorialMapB Γ).HasGenus g :=
  ⟨((isConnected_iff_closure Γ).mp hΓ).1, ((isConnected_iff_closure Γ).mp hΓ).2, h⟩

/-- The theta graph on the torus has two vertices. -/
theorem torus_card_vertices :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid torus.rot)) = 2 :=
  card_quotient_sameCycle torus.rot (fun d => if d.2 then 1 else 0) (by decide) (by decide)
    (fun a b hab => by
      have h : ∀ a b : Fin 3 × Bool,
          (if a.2 then (1 : Fin 2) else 0) = (if b.2 then (1 : Fin 2) else 0) →
          ∃ m, m < 3 ∧ (torus.rot ^ m) a = b := by decide
      obtain ⟨m, -, hm⟩ := h a b hab
      exact ⟨m, hm⟩)

/-- The surface of the theta graph on the torus is the torus with one puncture: it has genus
one and one hole. -/
theorem torus_hasGenus : (toCombinatorialMapB torus).HasGenus 1 :=
  hasGenus_of_card torus torus_isConnected 1 (by
    rw [torus_card_vertices, torus_card_hole, Nat.card_fin]
    norm_num)

/-- The theta graph in the plane has two vertices. -/
theorem pants_card_vertices :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid pants.rot)) = 2 :=
  card_quotient_sameCycle pants.rot (fun d => if d.2 then 1 else 0) (by decide) (by decide)
    (fun a b hab => by
      have h : ∀ a b : Fin 3 × Bool,
          (if a.2 then (1 : Fin 2) else 0) = (if b.2 then (1 : Fin 2) else 0) →
          ∃ m, m < 3 ∧ (pants.rot ^ m) a = b := by decide
      obtain ⟨m, -, hm⟩ := h a b hab
      exact ⟨m, hm⟩)

/-- The surface of the theta graph in the plane is the sphere with three punctures. -/
theorem pants_hasGenus : (toCombinatorialMapB pants).HasGenus 0 :=
  hasGenus_of_card pants pants_isConnected 0 (by
    rw [pants_card_vertices, pants_card_hole, Nat.card_fin]
    norm_num)

/-- The vertex of each edge end of the tetrahedron graph: `0` is the centre. -/
def tetrahedronVertex : Fin 6 × Bool → Fin 4
  | (0, false) => 0
  | (1, false) => 0
  | (2, false) => 0
  | (3, false) => 1
  | (0, true) => 1
  | (5, true) => 1
  | (4, false) => 2
  | (1, true) => 2
  | (3, true) => 2
  | (5, false) => 3
  | (2, true) => 3
  | (4, true) => 3

/-- The tetrahedron graph has four vertices. -/
theorem tetrahedron_card_vertices :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid tetrahedron.rot)) = 4 :=
  card_quotient_sameCycle tetrahedron.rot tetrahedronVertex (by decide) (by decide)
    (fun a b hab => by
      have h : ∀ a b : Fin 6 × Bool, tetrahedronVertex a = tetrahedronVertex b →
          ∃ m, m < 3 ∧ (tetrahedron.rot ^ m) a = b := by decide
      obtain ⟨m, -, hm⟩ := h a b hab
      exact ⟨m, hm⟩)

/-- The surface of the tetrahedron graph is the sphere with four punctures. -/
theorem tetrahedron_hasGenus : (toCombinatorialMapB tetrahedron).HasGenus 0 :=
  hasGenus_of_card tetrahedron tetrahedron_isConnected 0 (by
    rw [tetrahedron_card_vertices, tetrahedron_card_hole, Nat.card_fin]
    norm_num)

end CombinatorialMapLink

end RibbonGraphSanity

end FockGoncharov

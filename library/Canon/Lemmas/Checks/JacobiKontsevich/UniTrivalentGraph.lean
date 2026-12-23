/-
Oriented uni-trivalent graphs, given by vertices and edges.
-/
import Canon.Jacobi.Diagram
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Uni-trivalent graphs by their vertices and edges

A uni-trivalent graph is a graph each vertex of which has one or three edges, counted with their
multiplicity, and it is oriented by a cyclic order of the edges at every trivalent vertex.
`Jacobi.Diagram` records such a graph by the matching of its half-edges. This file gives graphs by
their vertices and edges and proves that the two descriptions agree.

## Main results

* `Checks.UniTrivalentGraph.exists_diagram`: every finite oriented uni-trivalent graph is a diagram.
* `Checks.UniTrivalentGraph.exists_orientedGraph`: every diagram is an oriented uni-trivalent graph.
-/

open Jacobi

namespace Checks.UniTrivalentGraph

/-- An oriented uni-trivalent graph with vertices `P` and edges `E`, which may be loops or
multiple: `vertex (e, 0)` and `vertex (e, 1)` are the ends of the edge `e`, every vertex has one or
three ends of edges, and `next` runs through those at a vertex in their cyclic order. -/
structure OrientedGraph (P E : Type*) where
  /-- The vertex at an end of an edge. -/
  vertex : E × Fin 2 → P
  /-- Every vertex is univalent or trivalent. -/
  card_ends : ∀ p, Nat.card {x // vertex x = p} = 1 ∨ Nat.card {x // vertex x = p} = 3
  /-- The next end of an edge at the same vertex. -/
  next : Equiv.Perm (E × Fin 2)
  /-- The ends at one vertex are permuted cyclically. -/
  sameCycle_iff : ∀ x y, next.SameCycle x y ↔ vertex x = vertex y

/-- The vertex of a half-edge. -/
def vertexOf {V L : Type*} : HalfEdge V L → V ⊕ L :=
  Sum.map Prod.fst id

/-- The next half-edge at the same vertex. -/
def rotate {V L : Type*} : Equiv.Perm (HalfEdge V L) :=
  ((Equiv.refl V).prodCongr (Equiv.addRight 1)).sumCongr (Equiv.refl L)

/-- The graph `G` and the diagram `D` are the same, with the vertices and the half-edges matched
by `f` and `e`: the ends of an edge, and the cyclic order at each vertex, correspond. -/
structure IsSame {P E V L : Type*} (G : OrientedGraph P E) (D : Diagram V L) (f : P ≃ V ⊕ L)
    (e : E × Fin 2 ≃ HalfEdge V L) : Prop where
  vertex : ∀ x, f (G.vertex x) = vertexOf (e x)
  pair : ∀ a, D.pair (e (a, 0)) = e (a, 1)
  next : ∀ x, e (G.next x) = rotate (e x)

section Diagram

universe u v

variable {P : Type u} {E : Type v} (G : OrientedGraph P E)

/-- The cyclic order at a vertex returns after as many steps as the vertex has ends of edges. -/
theorem period_next (x : E × Fin 2) :
    MulAction.period G.next x = Nat.card {y // G.vertex y = G.vertex x} := by
  have h : MulAction.orbit (Subgroup.zpowers G.next) x = {y | G.vertex y = G.vertex x} := by
    ext y
    rw [Set.mem_ofPred_eq, eq_comm, ← G.sameCycle_iff]
    constructor
    · rintro ⟨⟨_, n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨⟨_, n, rfl⟩, rfl⟩
  have h' := Nat.card_congr (MulAction.orbitZPowersEquiv G.next x)
  rw [h, Nat.card_zmod] at h'
  exact h'.symm

/-- Every vertex has an end of an edge. -/
theorem exists_vertex_eq (p : P) : ∃ x, G.vertex x = p := by
  by_contra! h
  have : IsEmpty {x // G.vertex x = p} := ⟨fun x => h x.1 x.2⟩
  have := G.card_ends p
  simp at this

/-- The ends at the vertex of `x` are `x`, the next one, and so on. -/
theorem exists_pow_eq {n : ℕ} [NeZero n] {x y : E × Fin 2} (hn : MulAction.period G.next x = n)
    (h : G.vertex x = G.vertex y) : ∃ i : Fin n, (G.next ^ (i : ℕ)) x = y := by
  obtain ⟨k, hk⟩ := (G.sameCycle_iff x y).2 h
  have h0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (NeZero.ne n)
  refine ⟨⟨(k % n).toNat, by have := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < n); omega⟩, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k h0), ← hn, ← Equiv.Perm.smul_def,
    MulAction.zpow_mod_period_smul, Equiv.Perm.smul_def, hk]

/-- These ends are different. -/
theorem pow_injective {n : ℕ} {x : E × Fin 2} (hn : MulAction.period G.next x = n) :
    Function.Injective fun i : Fin n => (G.next ^ (i : ℕ)) x := by
  intro i j h
  have h' : G.next ^ ((i : ℤ) - j) • x = x := by
    rw [sub_eq_neg_add, zpow_add, mul_smul, zpow_neg, inv_smul_eq_iff, zpow_natCast, zpow_natCast]
    exact h
  rw [MulAction.zpow_smul_eq_iff_period_dvd, hn] at h'
  exact Fin.ext (by
    have h1 := Int.eq_zero_of_abs_lt_dvd h' (by rw [abs_lt]; omega)
    omega)

/-- Every finite oriented uni-trivalent graph is a diagram. -/
theorem exists_diagram [Finite P] : ∃ (V L : Type u) (D : Diagram V L) (f : P ≃ V ⊕ L)
    (e : E × Fin 2 ≃ HalfEdge V L), IsSame G D f e := by
  classical
  choose b hb using exists_vertex_eq G
  let T : P → Prop := fun p => Nat.card {x // G.vertex x = p} = 3
  have hT {p : P} (h : T p) : MulAction.period G.next (b p) = 3 := by
    rw [period_next, hb, h]
  have hT' {p : P} (h : ¬ T p) : MulAction.period G.next (b p) = 1 := by
    rw [period_next, hb, (G.card_ends p).resolve_right h]
  have hv (n : ℕ) (x : E × Fin 2) : G.vertex ((G.next ^ n) x) = G.vertex x :=
    ((G.sameCycle_iff _ _).1 ⟨n, rfl⟩).symm
  let g : HalfEdge {p // T p} {p // ¬ T p} → E × Fin 2 :=
    Sum.elim (fun v => (G.next ^ (v.2 : ℕ)) (b v.1)) fun l => b l
  let f : P ≃ {p // T p} ⊕ {p // ¬ T p} := (Equiv.sumCompl T).symm
  have hf (x) : f (G.vertex (g x)) = vertexOf x := by
    rw [Equiv.symm_apply_eq]
    rcases x with ⟨v, i⟩ | l
    · exact (hv _ _).trans (hb _)
    · exact hb _
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      have h' := hf x
      rw [h, hf] at h'
      rcases x with ⟨v, i⟩ | l <;> rcases y with ⟨w, j⟩ | m
      · obtain rfl : w = v := Sum.inl_injective h'
        have := pow_injective G (hT w.2) h
        simp_all
      · exact absurd h' Sum.inr_ne_inl
      · exact absurd h' Sum.inl_ne_inr
      · exact congrArg Sum.inr (Sum.inr_injective h').symm
    · intro y
      by_cases h : T (G.vertex y)
      · obtain ⟨i, hi⟩ := exists_pow_eq G (hT h) (hb (G.vertex y))
        exact ⟨Sum.inl (⟨_, h⟩, i), hi⟩
      · obtain ⟨i, hi⟩ := exists_pow_eq G (hT' h) (hb (G.vertex y))
        rw [Subsingleton.elim i 0] at hi
        exact ⟨Sum.inr ⟨_, h⟩, hi⟩
  let e : E × Fin 2 ≃ HalfEdge {p // T p} {p // ¬ T p} := (Equiv.ofBijective g hg).symm
  let s : Equiv.Perm (E × Fin 2) := (Equiv.refl E).prodCongr (Equiv.swap 0 1)
  have hs (y : E × Fin 2) : s y ≠ y := by
    rcases y with ⟨a, i⟩
    fin_cases i <;> simp [s]
  have hss (y : E × Fin 2) : s (s y) = y := by
    rcases y with ⟨a, i⟩
    fin_cases i <;> simp [s]
  have he (x) : e (g x) = x := (Equiv.ofBijective g hg).symm_apply_apply x
  refine ⟨_, _, ⟨(e.symm.trans s).trans e, fun x => by simp [hss], fun x h => ?_⟩, f, e,
    fun x => ?_, fun a => by simp [s], fun x => ?_⟩
  · exact hs (e.symm x) (e.eq_symm_apply.2 h)
  · obtain ⟨x, rfl⟩ := hg.2 x
    rw [hf, he]
  · obtain ⟨x, rfl⟩ := hg.2 x
    rw [he, ← e.eq_symm_apply]
    change G.next (g x) = g (rotate x)
    rcases x with ⟨v, i⟩ | l
    · have h3 : (G.next ^ 3) (b v) = b v := by
        have := MulAction.pow_period_smul G.next (b v)
        rwa [hT v.2] at this
      change (G.next * G.next ^ (i : ℕ)) (b v) = (G.next ^ ((i + 1 : Fin 3) : ℕ)) (b v)
      rw [← pow_succ']
      fin_cases i
      · rfl
      · rfl
      · exact h3
    · have := MulAction.pow_period_smul G.next (b l)
      rwa [hT' l.2, pow_one] at this

end Diagram

section OrientedGraph

universe u

variable {V L : Type u}

/-- The cyclic order runs through the half-edges at a vertex. -/
theorem sameCycle_rotate_iff (x y : HalfEdge V L) :
    rotate.SameCycle x y ↔ vertexOf x = vertexOf y := by
  have hv (z : HalfEdge V L) : vertexOf (rotate z) = vertexOf z := by
    rcases z with ⟨v, i⟩ | l <;> rfl
  constructor
  · rintro ⟨n, rfl⟩
    induction n using Int.induction_on generalizing x with
    | zero => rfl
    | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ← ih, hv]
    | pred n ih =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ← ih, ← hv (rotate⁻¹ x)]
      exact congrArg vertexOf (rotate.apply_symm_apply x).symm
  · intro h
    rcases x with ⟨v, i⟩ | l <;> rcases y with ⟨w, j⟩ | m
    · obtain rfl : v = w := Sum.inl_injective h
      obtain rfl | rfl | rfl : j = i ∨ j = i + 1 ∨ j = i + 1 + 1 := by
        clear h
        revert i j
        decide
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · obtain rfl : l = m := Sum.inr_injective h
      exact Equiv.Perm.SameCycle.refl _ _

/-- A vertex of a diagram has one or three half-edges. -/
theorem card_vertexOf (p : V ⊕ L) :
    Nat.card {x : HalfEdge V L // vertexOf x = p} = 1 ∨
      Nat.card {x : HalfEdge V L // vertexOf x = p} = 3 := by
  rcases p with v | l
  · right
    have h : Function.Bijective fun i : Fin 3 =>
        (⟨Sum.inl (v, i), rfl⟩ : {x : HalfEdge V L // vertexOf x = Sum.inl v}) := by
      constructor
      · intro i j h
        exact congrArg Prod.snd (Sum.inl_injective (congrArg Subtype.val h))
      · rintro ⟨⟨w, i⟩ | m, h⟩
        · obtain rfl : w = v := Sum.inl_injective h
          exact ⟨i, rfl⟩
        · exact absurd h Sum.inr_ne_inl
    rw [← Nat.card_eq_of_bijective _ h, Nat.card_fin]
  · left
    have : Unique {x : HalfEdge V L // vertexOf x = Sum.inr l} :=
      ⟨⟨⟨Sum.inr l, rfl⟩⟩, by
        rintro ⟨⟨w, i⟩ | m, h⟩
        · exact absurd h Sum.inl_ne_inr
        · obtain rfl : m = l := Sum.inr_injective h
          rfl⟩
    exact Nat.card_unique

/-- Every diagram is an oriented uni-trivalent graph. -/
theorem exists_orientedGraph (D : Diagram V L) : ∃ (E : Type u) (G : OrientedGraph (V ⊕ L) E)
    (e : E × Fin 2 ≃ HalfEdge V L), IsSame G D (Equiv.refl _) e := by
  let r : Setoid (HalfEdge V L) :=
    { r x y := x = y ∨ x = D.pair y
      iseqv := ⟨fun _ => .inl rfl, fun h => h.imp Eq.symm fun h => by rw [h, D.pair_pair],
        fun {x y z} h h' => by
          rcases h with rfl | rfl
          · exact h'
          · rcases h' with rfl | rfl
            · exact .inr rfl
            · exact .inl (D.pair_pair _)⟩ }
  let g : Quotient r × Fin 2 → HalfEdge V L := fun x => ![x.1.out, D.pair x.1.out] x.2
  have hr (x) : (Quotient.mk r (g x)) = x.1 := by
    rcases x with ⟨a, i⟩
    refine Eq.trans (Quotient.sound ?_) a.out_eq
    fin_cases i
    · exact .inl rfl
    · exact .inr rfl
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      have h' := hr x
      rw [h, hr y] at h'
      rcases x with ⟨a, i⟩
      rcases y with ⟨b, j⟩
      obtain rfl : b = a := h'
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd h.symm (D.pair_ne _)
      · exact absurd h (D.pair_ne _)
      · rfl
    · intro x
      rcases Quotient.exact (Quotient.mk r x).out_eq with h | h
      · exact ⟨(Quotient.mk r x, 0), h⟩
      · exact ⟨(Quotient.mk r x, 1), (congrArg D.pair h).trans (D.pair_pair x)⟩
  let e := Equiv.ofBijective g hg
  refine ⟨Quotient r, ⟨vertexOf ∘ e, fun p => ?_, e.symm.permCongrHom rotate, fun x y => ?_⟩, e,
    fun x => rfl, fun a => rfl, fun x => by simp⟩
  · rw [Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl :
      {x // (vertexOf ∘ e) x = p} ≃ {x // vertexOf x = p})]
    exact card_vertexOf p
  · refine Iff.trans (exists_congr fun n => ?_) (sameCycle_rotate_iff (e x) (e y))
    rw [← map_zpow]
    exact e.symm_apply_eq

end OrientedGraph

end Checks.UniTrivalentGraph

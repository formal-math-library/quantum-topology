/-
Connected graphs with two-ended edges.
-/
import Canon.Lemmas.Combinatorics.GraphSum.SetPartition
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Connected graphs with two-ended edges

A graph whose edges have two ends is connected from an edge exactly when any two vertices are
joined by a path and every vertex is on an edge.  This does not depend on the order of the ends,
and it bounds the number of vertices by one more than the number of edges.

## Main results

* `GraphSum.isConnectedFrom_iff`: connectedness by paths.
* `GraphSum.IsConnectedFrom.card_le_succ`: the bound on the vertices.
* `GraphSum.map_connectedSum`: homomorphisms pass through the sums over connected graphs.
-/

noncomputable section

open Finset

namespace GraphSum

variable {E V : Type*}

/-- **Connected from an edge** means joined by paths, with every vertex on an edge. -/
theorem isConnectedFrom_iff (f : E → Bool → V) (i : E) :
    IsConnectedFrom f i ↔
      (∀ v w, Relation.EqvGen (fun a b => ∃ e, f e false = a ∧ f e true = b) v w) ∧
        ∀ v, ∃ e b, f e b = v := by
  set R : V → V → Prop := fun a b => ∃ e, f e false = a ∧ f e true = b with hR
  have hedge : ∀ e b c, Relation.EqvGen R (f e b) (f e c) := fun e b c => by
    cases b <;> cases c
    · exact .refl _
    · exact .rel _ _ ⟨e, rfl, rfl⟩
    · exact .symm _ _ (.rel _ _ ⟨e, rfl, rfl⟩)
    · exact .refl _
  refine ⟨fun h => ⟨fun v w => ?_, fun v => ?_⟩, fun ⟨h, h'⟩ S hc hi => ?_⟩
  · have hu := h {x | Relation.EqvGen R (f i false) x}
      (fun e b c hb => .trans _ _ _ hb (hedge e b c)) fun b => hedge i false b
    exact .trans _ _ _ (.symm _ _ (Set.eq_univ_iff_forall.1 hu v)) (Set.eq_univ_iff_forall.1 hu w)
  · exact Set.eq_univ_iff_forall.1 (h {x | ∃ e b, f e b = x} (fun e _ c _ => ⟨e, c, rfl⟩)
      fun b => ⟨i, b, rfl⟩) v
  · refine Set.eq_univ_of_forall fun v => ?_
    have key : ∀ a b, Relation.EqvGen R a b → (a ∈ S ↔ b ∈ S) := fun a b hab => by
      induction hab with
      | rel a b hab =>
        obtain ⟨e, rfl, rfl⟩ := hab
        exact ⟨hc e false true, hc e true false⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (key _ v (h _ v)).1 (hi false)

/-- Exchanging the ends of some edges preserves connectedness. -/
theorem isConnectedFrom_xor (f : E → Bool → V) (o : E → Bool) (i : E) :
    IsConnectedFrom (fun e b => f e (b ^^ o e)) i ↔ IsConnectedFrom f i := by
  have hclosed : ∀ S : Set V, IsClosedSet (fun e b => f e (b ^^ o e)) S ↔ IsClosedSet f S :=
    fun S => ⟨fun h e b c hb => by simpa using h e (b ^^ o e) (c ^^ o e) (by simpa using hb),
      fun h e b c hb => h e _ _ hb⟩
  have hends : ∀ S : Set V, (∀ b, f i (b ^^ o i) ∈ S) ↔ ∀ b, f i b ∈ S :=
    fun S => ⟨fun h b => by simpa using h (b ^^ o i), fun h b => h _⟩
  simp only [IsConnectedFrom, hclosed, hends]

/-- **A connected graph has at most one vertex more than edges.** -/
theorem IsConnectedFrom.card_le_succ [Fintype E] [Fintype V] {f : E → Bool → V} {i : E}
    (h : IsConnectedFrom f i) : Fintype.card V ≤ Fintype.card E + 1 := by
  obtain ⟨hconn, -⟩ := (isConnectedFrom_iff f i).1 h
  set R : V → V → Prop := fun a b => ∃ e, f e false = a ∧ f e true = b with hR
  have hreach : ∀ a b, Relation.EqvGen R a b → (SimpleGraph.fromRel R).Reachable a b := fun a b hab => by
    induction hab with
    | rel a b hab =>
      rcases eq_or_ne a b with rfl | hne
      · rfl
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj R a b).2 ⟨hne, Or.inl hab⟩)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have : Nonempty V := ⟨f i false⟩
  have hG : (SimpleGraph.fromRel R).Connected := ⟨fun a b => hreach a b (hconn a b)⟩
  refine Nat.card_eq_fintype_card.symm.le.trans (hG.card_vert_le_card_edgeSet_add_one.trans ?_)
  refine Nat.add_le_add_right ?_ 1
  have hsub : (SimpleGraph.fromRel R).edgeSet ⊆ Set.range fun e => s(f e false, f e true) := by
    intro z hz
    induction z using Sym2.ind with
    | h a b =>
      rcases ((SimpleGraph.fromRel_adj R a b).1 hz).2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      · exact ⟨e, rfl⟩
      · exact ⟨e, Sym2.eq_swap⟩
  exact ((Nat.card_mono (Set.finite_range _) hsub).trans (Finite.card_range_le _)).trans
    Nat.card_eq_fintype_card.le

/-- Homomorphisms pass through the sums over connected graphs. -/
theorem map_connectedSum {R R' A B : Type*} [CommRing R] [Algebra ℚ R] [CommRing R']
    [Algebra ℚ R'] [Fintype E] [Fintype B] (g : R →+* R') (φ : Multiset A → R) (i : E)
    (w : E → B → A) : g (connectedSum φ i w) = connectedSum (fun M => g (φ M)) i w := by
  classical
  simp only [connectedSum, labelledConnectedSum, weight, map_sum, map_mul, map_prod, invFactorial]
  refine sum_congr rfl fun a _ => congrArg (· * _) ?_
  exact RingHom.congr_fun (RingHom.ext_rat (g.comp (algebraMap ℚ R)) (algebraMap ℚ R')) _

end GraphSum

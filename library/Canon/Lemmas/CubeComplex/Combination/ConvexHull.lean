/-
Quasiconvex subgroups are convex cocompact.
-/
import Canon.Lemmas.CubeComplex.Agol.Inputs
import Canon.Lemmas.CubeComplex.Filling.PrepareCores

/-!
# Hulls of quasiconvex sets of vertices

In a locally finite halfspace system with finitely many orbits of vertices, let a set contain,
within `K`, whatever is between two of its points. A hyperplane separating a vertex of its hull
from a nearest point `s` of the set separates `s` from a vertex within `K` of it, by a median, so
the hull stays boundedly near the set. Hence in a word-hyperbolic group acting properly and
cofinitely every quasiconvex subgroup is convex cocompact (Haglund).

## Main results

* `CubeComplex.HalfspaceSystem.exists_dist_le_of_mem_hull`: the hull stays near.
* `CubeComplex.Agol.isConvexCocompact_of_isQuasiconvex`: quasiconvex subgroups act cofinitely on
  convex sets.
-/

open MulAction SimpleGraph

namespace CubeComplex.HalfspaceSystem

variable {G V P : Type*} [Group G] [MulAction G V] [MulAction G P] {X : HalfspaceSystem V P}

/-- The hull of a quasiconvex set of vertices is near the set. -/
theorem exists_dist_le_of_mem_hull [Finite (orbitRel.Quotient G V)] [Nonempty V]
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite) (K : ℕ) :
    ∃ M, ∀ S : Set V, S.Nonempty →
      (∀ s ∈ S, ∀ t ∈ S, ∀ m, X.Between s m t → ∃ x ∈ S, X.graph.dist m x ≤ K) →
      ∀ u ∈ X.hull S, ∃ s ∈ S, X.graph.dist u s ≤ M := by
  classical
  obtain ⟨N, hN⟩ := (Set.finite_range fun o : orbitRel.Quotient G V =>
    {w | X.graph.dist o.out w ≤ K}.ncard).bddAbove
  refine ⟨N * K, fun S hne hS u hu => ?_⟩
  have hex : ∃ n, ∃ s ∈ S, X.graph.dist u s = n := ⟨_, hne.some, hne.some_mem, rfl⟩
  obtain ⟨s, hs, hd⟩ := Nat.find_spec hex
  refine ⟨s, hs, ?_⟩
  set B := (finite_setOf_dist_le hnext s K).toFinset with hB
  have hBcard : B.card ≤ N := by
    obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G V) s)
    simp only at hg
    refine le_trans ?_ (hN ⟨⟦s⟧, rfl⟩)
    rw [hB, ← Set.ncard_eq_toFinset_card _ (finite_setOf_dist_le hnext s K),
      ← Set.ncard_image_of_injective _ (MulAction.injective g)]
    refine Set.ncard_le_ncard ?_ (finite_setOf_dist_le hnext _ K)
    rintro _ ⟨x, hx, rfl⟩
    rw [Set.mem_ofPred_eq, ← hg, dist_smul hstep]
    exact hx
  rw [dist_eq_ncard]
  calc {p | X.side p u ≠ X.side p s}.ncard
      ≤ (B.biUnion fun x => (X.finite_separating x s).toFinset).card := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard (fun p hp => ?_) (Finset.finite_toSet _)
        obtain ⟨t, ht, htp⟩ : ∃ t ∈ S, X.side p t = X.side p u := by
          by_contra hno
          refine hp (hu p (X.side p s) fun t ht => ?_)
          by_contra hne'
          refine hno ⟨t, ht, ?_⟩
          rw [Set.mem_ofPred_eq] at hp
          revert hp hne'
          cases X.side p t <;> cases X.side p u <;> cases X.side p s <;> simp
        obtain ⟨m, hus, hst, hut⟩ := exists_median (X := X) u s t
        obtain ⟨x, hx, hmx⟩ := hS s hs t ht m hst
        have h₁ := hus.dist_add
        have h₂ : X.graph.dist u s ≤ X.graph.dist u x := hd.le.trans (Nat.find_le ⟨x, hx, rfl⟩)
        have h₃ := (connected_graph (X := X)).dist_triangle (u := u) (v := m) (w := x)
        have hms : X.graph.dist s m ≤ K := by rw [X.graph.dist_comm]; omega
        refine Finset.mem_biUnion.2 ⟨m, by simpa [hB] using hms, ?_⟩
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        rw [hut p htp.symm]
        exact hp
    _ ≤ ∑ x ∈ B, (X.finite_separating x s).toFinset.card := Finset.card_biUnion_le
    _ ≤ B.card • K := Finset.sum_le_card_nsmul _ _ _ fun x hx => by
        rw [← Set.ncard_eq_toFinset_card _ (X.finite_separating x s), ← dist_eq_ncard,
          SimpleGraph.dist_comm]
        simpa [hB] using hx
    _ ≤ N * K := by rw [smul_eq_mul]; exact Nat.mul_le_mul_right K hBcard

end CubeComplex.HalfspaceSystem

namespace CubeComplex.Agol

open HalfspaceSystem

universe u

variable {G V P : Type u} [Group G] [MulAction G V] [MulAction G P] {X : HalfspaceSystem V P}

/-- In a word-hyperbolic group acting properly and cofinitely, quasiconvex subgroups are convex
cocompact. -/
theorem isConvexCocompact_of_isQuasiconvex [Finite (orbitRel.Quotient G V)] [Nonempty V]
    (hG : Group.IsWordHyperbolic G)
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) {H : Subgroup G} {S : Set G}
    (hS : S.Finite) (hSg : Subgroup.closure S = ⊤) (hH : H.IsQuasiconvex S) :
    IsConvexCocompact X H := by
  obtain ⟨o⟩ := ‹Nonempty V›
  obtain ⟨D, hD⟩ := exists_cobounded (G := G) hstep o
  have hnear : ∀ (a b : G) (p : X.graph.Walk (a • o) (b • o)),
      p.length = X.graph.dist (a • o) (b • o) →
      ∀ v ∈ p.support, ∃ g : G, X.graph.dist v (g • o) ≤ D := fun _ _ _ _ v _ => hD v
  obtain ⟨L, C, hLC⟩ := Group.exists_orbit_comparison connected_graph (graph_adj_smul hstep) o
    hnear (finite_setOf_dist_smul_le hnext hstab o) hS hSg
  obtain ⟨κ, hκ⟩ := hH.exists_near_image hG hS hSg connected_graph (fun g => g • o) (L := L)
    (C := C) (D := D) (fun a b => (hLC a b).1) (fun a b => (hLC a b).2) hnear
  obtain ⟨M, hM⟩ := exists_dist_le_of_mem_hull (G := G) hstep hnext κ
  set A : Set V := (fun h : H => (h : G) • o) '' Set.univ with hA
  have hAne : A.Nonempty := ⟨_, 1, trivial, rfl⟩
  have hAqc : ∀ s ∈ A, ∀ t ∈ A, ∀ m, X.Between s m t → ∃ x ∈ A, X.graph.dist m x ≤ κ := by
    rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ m hm
    obtain ⟨p₁, hp₁⟩ := (connected_graph (X := X)).exists_walk_length_eq_dist ((a : G) • o) m
    obtain ⟨p₂, hp₂⟩ := (connected_graph (X := X)).exists_walk_length_eq_dist m ((b : G) • o)
    obtain ⟨h, hh, hd⟩ := hκ a a.2 b b.2 (p₁.append p₂)
      (by rw [Walk.length_append, hp₁, hp₂, hm.dist_add]) m
      (Walk.mem_support_append_iff _ _ |>.2 (Or.inl p₁.end_mem_support))
    exact ⟨_, ⟨⟨h, hh⟩, trivial, rfl⟩, hd⟩
  refine ⟨X.hull A, hAne.mono (subset_hull _), fun g hg v hv =>
      smul_mem_hull hstep g hAne ?_ hv, isConvex_iff.1 (isConvex_hull _),
    {w | X.graph.dist o w ≤ M}, finite_setOf_dist_le hnext o M, fun v hv => ?_⟩
  · rintro _ ⟨h, -, rfl⟩
    exact ⟨⟨g * h, H.mul_mem hg h.2⟩, trivial, mul_smul g (h : G) o⟩
  obtain ⟨_, ⟨h, -, rfl⟩, hd⟩ := hM A hAne hAqc v hv
  refine ⟨(h : G)⁻¹, H.inv_mem h.2, ?_⟩
  rw [Set.mem_ofPred_eq, ← dist_smul hstep (h : G), smul_inv_smul, SimpleGraph.dist_comm]
  exact hd

end CubeComplex.Agol

/-
Hyperplane stabilisers in hyperbolic groups acting on median graphs.
-/
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Carrier
import Canon.Lemmas.GroupTheory.Quasiconvex.Height
import Canon.Lemmas.GroupTheory.Quasiconvex.Orbit
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Actions on halfspace systems

Let a group act on a locally finite halfspace system with finite vertex stabilisers and finitely
many orbits of vertices. The stabiliser of a hyperplane has finitely many orbits on its carrier,
which is convex. If the group is word-hyperbolic, the stabilisers of hyperplanes are quasiconvex
subgroups.
-/

open MulAction

namespace CubeComplex.HalfspaceSystem

variable {G V P : Type*} [Group G] [MulAction G V] [MulAction G P] {X : HalfspaceSystem V P}

/-- The action preserves the graph. -/
theorem graph_adj_smul (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (g : G) (v w : V) (h : X.graph.Adj v w) : X.graph.Adj (g • v) (g • w) :=
  Exists.elim h fun p hp => ⟨g • p, hstep g hp⟩

omit [MulAction G P] in
/-- Finite vertex stabilisers and local finiteness make the orbit maps proper. -/
theorem finite_setOf_dist_smul_le [Nonempty V] (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) (o : V) (n : ℕ) :
    {g : G | X.graph.dist o (g • o) ≤ n}.Finite := by
  refine ((finite_setOf_dist_le hnext o n).biUnion
    fun w _ => (?_ : {g : G | g • o = w}.Finite)).subset fun g hg =>
      Set.mem_iUnion₂.2 ⟨g • o, hg, rfl⟩
  rcases Set.eq_empty_or_nonempty {g : G | g • o = w} with h | ⟨g₀, hg₀⟩
  · rw [h]; exact Set.finite_empty
  refine ((hstab o).image (g₀ * ·)).subset fun g hg => ⟨g₀⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
  rw [SetLike.mem_coe, mem_stabilizer_iff, mul_smul, hg, ← hg₀, inv_smul_smul]

/-- With finitely many orbits every vertex is a bounded distance from each orbit. -/
theorem exists_cobounded [Finite (orbitRel.Quotient G V)] [Nonempty V]
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w)) (o : V) :
    ∃ D : ℕ, ∀ v, ∃ g : G, X.graph.dist v (g • o) ≤ D := by
  obtain ⟨D, hD⟩ := (Set.finite_range fun ω : orbitRel.Quotient G V =>
    X.graph.dist ω.out o).bddAbove
  refine ⟨D, fun v => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : G, g • (⟦v⟧ : orbitRel.Quotient G V).out = v := by
    obtain ⟨g, hg⟩ := (orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G V) v))
    exact ⟨g⁻¹, by simp only at hg; rw [← hg, inv_smul_smul]⟩
  refine ⟨g, ?_⟩
  have h := (connected_graph (X := X)).dist_map_le (connected_graph (X := X)) (g • ·) (B := 1)
    (fun a b h => (SimpleGraph.dist_eq_one_iff_adj.2 (graph_adj_smul hstep g a b h)).le)
    (⟦v⟧ : orbitRel.Quotient G V).out o
  simp only [hg, one_mul] at h
  exact h.trans (hD ⟨_, rfl⟩)

/-- The stabiliser of a hyperplane has finitely many orbits on the vertices next to it. -/
theorem exists_finite_carrier_orbits [Finite (orbitRel.Quotient G V)]
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite) (p : P) :
    ∃ T : Set V, T.Finite ∧ ∀ v, (∃ w, X.Step v p w) →
      ∃ h ∈ stabilizer G p, ∃ t ∈ T, v = h • t := by
  classical
  let g₀ : P → G := fun q => if hq : ∃ g : G, g • q = p then hq.choose else 1
  refine ⟨⋃ ω : orbitRel.Quotient G V,
      (fun q => g₀ q • ω.out) '' {q | ∃ w, X.Step ω.out q w},
    Set.finite_iUnion fun ω => (hnext ω.out).image _, fun v ⟨w, hw⟩ => ?_⟩
  obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G V) v)
  simp only at hg
  set q := g • p with hq
  have hex : ∃ f : G, f • q = p := ⟨g⁻¹, by rw [hq, inv_smul_smul]⟩
  have hg₀ : g₀ q • q = p := by simp only [g₀, dif_pos hex]; exact hex.choose_spec
  refine ⟨g⁻¹ * (g₀ q)⁻¹, ?_, g₀ q • g • v,
    Set.mem_iUnion.2 ⟨⟦v⟧, q, ?_, by simp only [hg]⟩, by simp [mul_smul]⟩
  · rw [mem_stabilizer_iff, mul_smul]
    conv_lhs => rw [← hg₀]
    rw [inv_smul_smul, hq, inv_smul_smul]
  · exact ⟨g • w, by rw [← hg]; exact hstep g hw⟩

/-- In a word-hyperbolic group acting properly and cocompactly on a median graph the stabilisers
of hyperplanes are quasiconvex. -/
theorem isQuasiconvex_stabilizer [Finite (orbitRel.Quotient G V)]
    (hG : Group.IsWordHyperbolic G)
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) {p : P}
    (hp : ∃ v w, X.Step v p w) {S : Set G} (hS : S.Finite) (hSg : Subgroup.closure S = ⊤) :
    (stabilizer G p).IsQuasiconvex S := by
  obtain ⟨o, o', ho⟩ := hp
  have : Nonempty V := ⟨o⟩
  obtain ⟨D, hD⟩ := exists_cobounded (G := G) hstep o
  obtain ⟨T, hT, hTp⟩ := exists_finite_carrier_orbits (G := G) hstep hnext p
  obtain ⟨κ, hκ⟩ := (hT.image fun t => X.graph.dist t o).bddAbove
  refine Subgroup.IsQuasiconvex.of_near_orbit hG hS hSg connected_graph (graph_adj_smul hstep) o
    (fun _ _ _ _ v _ => hD v) (finite_setOf_dist_smul_le hnext hstab o) (κ := κ)
    fun a ha b hb => ?_
  obtain ⟨q, hq⟩ := (connected_graph (X := X)).exists_walk_length_eq_dist (a • o) (b • o)
  refine ⟨q, hq, fun v hv => ?_⟩
  have ha' : X.Step (a • o) p (a • o') := mem_stabilizer_iff.1 ha ▸ hstep a ho
  have hb' : X.Step (b • o) p (b • o') := mem_stabilizer_iff.1 hb ▸ hstep b ho
  obtain ⟨h, hh, t, ht, rfl⟩ := hTp v (exists_step_of_mem_support ha' hb' q hq hv)
  refine ⟨h, hh, ?_⟩
  have h' := (connected_graph (X := X)).dist_map_le (connected_graph (X := X)) (h • ·) (B := 1)
    (fun a b e => (SimpleGraph.dist_eq_one_iff_adj.2 (graph_adj_smul hstep h a b e)).le) t o
  simp only [one_mul] at h'
  exact h'.trans (hκ ⟨t, ht, rfl⟩)

end CubeComplex.HalfspaceSystem

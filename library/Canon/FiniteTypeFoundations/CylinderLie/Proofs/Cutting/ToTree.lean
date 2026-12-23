/-
A surgery of degree k is one along a tree clasper with k nodes.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.OfSucc
import Canon.Lemmas.Clasper.PairOfPants

/-!
# Tree claspers suffice

In the interior piece of a surgery of degree `k` the edges which close cycles are cut, with the
gluing unchanged outside a compact part of the piece; so the same cobordism is a result of
surgery along a tree clasper with `k` nodes in the same piece.

Route: the cut of an edge, read over star charts, with the surgery in the piece pushed into the
cobordism; a tree is recognised by counting the ends of its edges.

## Main results

* `FiniteTypeFoundations.Cobordism.IsYkSurgery.exists_tree`
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

namespace Cutting

open Canon Canon.Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J 1 M]
  {o : ManifoldOrientation J M}

/-- A tree without disk-leaves has one edge more than twice its nodes. -/
theorem numEdges_eq_of_isTree {G : Canon.GraphClasper o} (ht : G.IsTree) (ha : G.IsAllowable) :
    G.numEdges = 2 * G.numNodes + 1 := by
  classical
  have h := Fintype.card_congr G.endEquiv
  rw [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  have hv : ∀ v, Fintype.card (Fin (G.kind v).numEnds) =
      1 + if G.kind v = .node then 2 else 0 := fun v => by
    have := ha.1 v
    rw [Fintype.card_fin]
    rcases hk : G.kind v <;> simp_all [Constituent.numEnds]
  rw [Finset.sum_congr rfl fun v _ => hv v, Finset.sum_add_distrib, Finset.sum_ite,
    Finset.sum_const, Finset.sum_const, Finset.sum_const_zero, Finset.card_univ,
    Fintype.card_fin, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at h
  have h2 := ht.2
  simp only [Canon.GraphClasper.numNodes, smul_eq_mul] at h ⊢
  omega

end Cutting

/-- **Tree claspers suffice**: a surgery of degree `k` is one along a tree clasper with `k` nodes
in an interior piece. -/
theorem Cobordism.IsYkSurgery.exists_tree {g f k : ℕ} {M N : Cobordism g f} (hk : 1 ≤ k)
    (h : M.IsYkSurgery k N) :
    ∃ (P : Cobordism.InteriorPiece M)
      (G : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
      IsConnected G.carrier ∧ G.IsAllowable ∧ G.numNodes = k ∧
        G.numEdges + 1 = G.numLeaves + G.numNodes ∧
        ∃ (U : Set P.space.carrier) (κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier),
          G.IsSurgeryTube U κ ∧ M.IsSurgeryAlong P κ N := by
  obtain ⟨P, G, hc, ha, hn, U, κ, hκ, hN⟩ := h
  obtain ⟨τ, Q, hl, hagree, hQc, hQa, hQn, hto⟩ := Cutting.exists_otherClasper hc ha hκ
  have : Nonempty (Fin G.numEdges × Bool) := by
    obtain ⟨ends, -⟩ := hκ
    exact ⟨ends (.inr (.inr (⟨0, by omega⟩, 0)))⟩
  obtain ⟨W', _, _, _, _, o', σ, ψ, hg⟩ := Cutting.exists_open_gluing hl
  obtain ⟨ρ, σ₁, ψ₁, hρ, hg₁, hψ₁⟩ :=
    hto (o' := Manifold.Orientation.ofOther o') hg
  obtain ⟨T, ρ₂, σ₂, ψ₂, hT, hTa, hTn, hρ₂, hg₂, hψ₂⟩ :=
    Cutting.exists_isTree_gluing hQc hQa hρ hg₁
  obtain ⟨G', U', τ', σ₃, ψ₃, hc', ha', hn', he', hU', hg₃, hψ₃⟩ :=
    Cutting.exists_starClasper_gluing hT.1 hTa hρ₂ hg₂
  refine ⟨P, G', hc', ha', by omega, ?_, U', _, hU',
    Cobordism.IsSurgeryAlong.of_eventuallyEq hg hg₃ (hψ₃.trans (hψ₂.trans hψ₁)) hagree
      (fun _ _ _ _ => rfl) hN⟩
  have h2 := G'.two_mul_numEdges_eq
  have h3 := Cutting.numEdges_eq_of_isTree hT hTa
  have h4 := ha'.1
  omega

end FiniteTypeFoundations

end

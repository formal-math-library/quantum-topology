/-
Surgery on null claspers is surgery on null Y-graphs.
-/
import Canon.Knot.NullType.Witnesses.LoopYGraph
import Canon.Lemmas.Combinatorics.SubsetSums
import Canon.Lemmas.FurtherNotions.NullClaspers.Telescope
import Canon.Lemmas.FurtherNotions.NullFission.LeafLoops
import Canon.Lemmas.FurtherNotions.NullFission.Part

/-!
# Null claspers and null Y-graphs

The surgery on a connected null clasper is one on a null Y-graph near it.  So a function of the
knots in integral homology spheres which vanishes on the alternating sums of `n` disjoint null
Y-graphs also vanishes on those of `n` disjoint null claspers, and on those of `n + 1` null
Y-graphs.

## Main results

* `StatementNotions.NullType.sum_eq_zero_of_isNullClasper`
* `StatementNotions.NullType.vanishesOnYGraphs_succ`
-/

open Set Metric Clasper
open FurtherTheory.NullMove FurtherNotions.NullClaspers FurtherNotions.NullFission
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.NullType

/-- The alternating sum of `n + 1` null Y-graphs is the difference of two alternating sums of `n` of
them, one for the knot and one for the result of surgery on the last Y-graph.  So a function which
vanishes on those of `n` null Y-graphs vanishes on those of `n + 1`. -/
theorem vanishesOnYGraphs_succ {V : Type*} [AddCommGroup V] {n : ℕ} {f : SpherePair → V}
    (hf : VanishesOnYGraphs n f) : VanishesOnYGraphs (n + 1) f := by
  intro x G y hG hd hy
  rw [Finset.sum_finset_fin_succ]
  have h1 := hf x (fun i => G i.castSucc) (fun I => y (I.map Fin.castSuccEmb)) (fun i => hG _)
    (fun i j hij => hd ((Fin.castSucc_injective n).ne hij))
    fun I => isNullSurgeryResult_comp Fin.castSuccEmb (hy _)
  obtain ⟨N, K₁, C, hN, hC, hdC, h⟩ := exists_baseChange x.1.2 hG hd (J := {Fin.last n})
    (a := Fin.castSuccEmb) fun i => by simp
  have h2 := hf ⟨⟨N, hN⟩, K₁⟩ C (fun I => y (insert (Fin.last n) (I.map Fin.castSuccEmb))) hC hdC
    fun I => (h I _ _).2 (by rw [← Finset.insert_eq]; exact hy _)
  have h3 : ∀ I : Finset (Fin n), (insert (Fin.last n) (I.map Fin.castSuccEmb)).card = I.card + 1 :=
    fun I => by rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
  simp only [Finset.card_map, h3, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, h1, h2,
    neg_zero, add_zero]

section Fission

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1}
  [PathConnectedSpace K.complement]

/-- **A connected null clasper gives the same surgery as a null Y-graph** near it. -/
theorem exists_yGraph_of_isConnected {G : GraphClasper o K.carrier} (hG : G.IsNullClasper K)
    (hc : IsConnected G.carrier) {U : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M}
    (hκ : G.IsSurgeryTube U κ) :
    ∃ (C : GraphClasper o K.carrier) (V : Set M) (θ : Fin C.numEdges × Bool → ℝ × ℂ → M),
      IsNullFission K U κ (fun _ : Fin 1 => C) (fun _ => V) fun _ => θ := by
  obtain ⟨C, V, θ, hn, -, hCc, hC, hθ, hV, hr⟩ := exists_oneNode hG hc hκ
  obtain hY | hl := isYGraph_or_numLeaves_eq_one hCc hC.1.1 hn
  · exact ⟨C, V, θ, hr.isNullFission hY hC hθ hV⟩
  · obtain ⟨C', V', θ', hY, hC', hθ', hV', hr'⟩ := exists_yGraph_of_loop hC hCc hn hl hθ
    exact ⟨C', V', θ', (hr.trans hr' hV).isNullFission hY hC' hθ' (hV'.trans hV)⟩

/-- A null clasper splits into null Y-graphs, one for each of the connected claspers of which it is
made. -/
theorem exists_isNullFission {n : ℕ} :
    ∀ {G : GraphClasper o K.carrier}, G.numNodes = n → G.IsAllowable →
      (∀ l (g : C(Circle, K.complement)), (∀ z, (g z : M) ∈ G.leaf l) → loopClass ℤ g = 0) →
      ∀ {U : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M}, G.IsSurgeryTube U κ →
        ∃ (m : ℕ) (S : Fin m → GraphClasper o K.carrier) (V : Fin m → Set M)
          (θ : ∀ v, Fin (S v).numEdges × Bool → ℝ × ℂ → M), (0 < n → 0 < m) ∧
          IsNullFission K U κ S V θ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G hn ha hnull U κ hκ
    rcases n.eq_zero_or_pos with rfl | hpos
    · have : IsEmpty (Fin G.numEdges × Bool) := ⟨fun x => (ha.numNodes_pos
        ((G.edge_nonempty x.1).mono (G.edge_subset_carrier x.1))).ne' hn⟩
      exact ⟨0, isEmptyElim, isEmptyElim, isEmptyElim, id, .of_isEmpty⟩
    · obtain ⟨C₁, C₂, U₁, U₂, e, hs, hc, ha₁, ha₂, hl₁, hl₂, hT₁, hT₂, hU, rfl⟩ :=
        exists_connected_part ha (hn ▸ hpos) hκ
      have hn₁ := ha₁.numNodes_pos hc.nonempty
      obtain ⟨S₁, V₁, θ₁, h₁⟩ := exists_yGraph_of_isConnected
        (isNullClasper_iff_forall_mem_leaf.2 ⟨ha₁, hn₁, fun l g hg =>
          (hl₁ l).elim fun l' h => hnull l' g (h ▸ hg)⟩) hc hT₁
      obtain ⟨m, S₂, V₂, θ₂, -, h₂⟩ := ih C₂.numNodes (by omega) rfl ha₂
        (fun l g hg => (hl₂ l).elim fun l' h => hnull l' g (h ▸ hg)) hT₂
      exact ⟨1 + m, _, _, _, fun _ => by omega, ((h₁.sum h₂ hU fun x q hq => hT₂.apply_mem x q.1
        (mem_closedBall_zero_iff.1 hq.2)).of_equiv e (Sum.rec (fun _ => rfl) fun _ => rfl)).comp
          finSumFinEquiv.symm⟩

end Fission

/-- **Null claspers of any shape.**  A function of the knots in integral homology spheres which
vanishes on the alternating sums of `n` disjoint null Y-graphs vanishes on those of `n` disjoint
null claspers. -/
theorem sum_eq_zero_of_isNullClasper {V : Type*} [AddCommGroup V] {n : ℕ} {f : SpherePair → V}
    (hf : VanishesOnYGraphs n f) {Y : BordismB.ClosedOrientedManifold 3}
    (hY : Manifold3.IsIntegralHomologySphere (𝓡 3) Y.carrier) {K : Knot.Link (𝓡 3) Y.carrier 1}
    {G : Fin n → GraphClasper Y.orientation K.carrier} (hG : ∀ i, (G i).IsNullClasper K)
    (hd : Pairwise fun i j => Disjoint (G i).carrier (G j).carrier)
    {P : Finset (Fin n) → {M : BordismB.ClosedOrientedManifold 3 //
      Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier}}
    {L : ∀ I, Knot.Link (𝓡 3) (P I).1.carrier 1}
    (hL : ∀ I, IsNullSurgeryResult K G I (P I).1.orientation (L I)) :
    ∑ I : Finset (Fin n), (-1 : ℤ) ^ I.card • f ⟨P I, L I⟩ = 0 := by
  have := hY.2.2.2.2.1
  have : LocallyPathConnectedSpace Y.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y.carrier
  have : PathConnectedSpace Y.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨T⟩ := K.nonempty_tube_of_compactSpace Y.orientation
  have : PathConnectedSpace K.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_complement_of_tube T)
  obtain ⟨U, κ, hκ, hU, hK⟩ := exists_systems (G := G) (I := Finset.univ)
    (fun i _ j _ hij => hd hij) fun i _ => disjoint_carrier (hG i).1.1
  have hκ' : ∀ i, (G i).IsSurgeryTube _ _ := fun i => hκ ⟨i, Finset.mem_univ i⟩
  choose m C W θ hm hr using fun i =>
    exists_isNullFission rfl (hG i).1 (isNullClasper_iff_forall_mem_leaf.1 (hG i)).2.2 (hκ' i)
  have : ∀ i, Nonempty (Fin (m i)) := fun i => ⟨⟨0, hm i (hG i).2.1⟩⟩
  exact sum_eq_zero_of_isNullFission hf hY hκ' (fun i j hij => hU fun h => hij (Subtype.mk.inj h))
    (fun i => hK _) hr hL

end StatementNotions.NullType

end

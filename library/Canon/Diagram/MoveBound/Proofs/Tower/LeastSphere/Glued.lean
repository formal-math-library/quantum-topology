/-
Gluing the two layers over a flow in the pattern of a sphere.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.LeastSphere.Layering

/-!
# The glued layers of the pattern of a sphere

Two layers of such a pattern, glued straight, or folded with a turn taken out, give such a pattern
again, with as many points on each edge as the two regions have, less those taken out.

## Main results

* `LowDimensionalTopology.Tower.IsOddSphere.straight`
* `LowDimensionalTopology.Tower.IsOddSphere.exists_unfolded`
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern

namespace LowDimensionalTopology.Tower

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}
  {μ ν : Finset (Finset V)} {L : P.Layering}

/-- An edge lies in a tetrahedron. -/
theorem exists_mem_tetsAt {e : Finset V} (he : e ∈ K.edges) : ∃ s, s ∈ K.tetsAt e :=
  let ⟨s, hs, hes, _⟩ := K.mem_edges.1 he
  ⟨s, Finset.mem_filter.2 ⟨hs, hes⟩⟩

/-- A pattern with no more points than such a pattern and its double, and of the same parity on the
edges as two complementary regions, is one too when it is acyclic. -/
theorem IsOddSphere.of_regionCount (h : IsOddSphere P μ ν) (hμ : ∀ e ∈ μ, e ∈ K.edges)
    (hL : L.IsComplementary {μ}) {Q : K.Pattern} (hQ : Q.IsAcyclic) (k : Finset V → Finset V → ℕ)
    (hcount : ∀ e, ∀ s ∈ K.tetsAt e,
      Q.count e + 2 * k s e = L.regionCount 0 s e + L.regionCount 1 s e) :
    IsOddSphere Q μ ν := by
  classical
  have hzero : ∀ e, ∀ s ∈ K.tetsAt e, P.count e = 0 → Q.count e = 0 := fun e s hs h0 => by
    have hle : ∀ c, L.regionCount c s e ≤ P.count e := fun c =>
      Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => h.1)
    have := hcount e s hs
    have := hle 0
    have := hle 1
    omega
  refine ⟨hQ, fun e he => ?_, fun e he => ?_, ?_⟩
  · obtain ⟨F, hF, hFb⟩ := he
    obtain ⟨s, hs⟩ := tetsAt_nonempty hFb.1
    exact hzero e s (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1,
      (Finset.mem_filter.1 hF).2.trans (Finset.mem_filter.1 hs).2⟩) (h.closed e ⟨F, hF, hFb⟩)
  · by_cases hE : e ∈ K.edges
    · obtain ⟨s, hs⟩ := exists_mem_tetsAt hE
      exact hzero e s hs (h.avoids e he)
    · exact Finset.card_eq_zero.2
        (Finset.filter_eq_empty_iff.2 fun x hx hxe => hE (hxe ▸ Q.mem_edges x hx))
  · choose! t ht using fun e (he : e ∈ μ) => exists_mem_tetsAt (hμ e he)
    have hodd := hL.odd_regionCount (Finset.mem_singleton_self μ) ht
    rw [Finset.sum_congr rfl fun e he => (hcount e _ (ht e he)).symm, Finset.sum_add_distrib,
      ← countOn_eq_sum_count, ← Finset.mul_sum, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, add_zero] at hodd
    exact hodd

/-- The layers glued straight. -/
theorem IsOddSphere.straight (h : IsOddSphere P μ ν) (hμ : ∀ e ∈ μ, e ∈ K.edges)
    (hL : L.IsComplementary {μ}) (hS : L.IsStraight) : IsOddSphere (L.straight hS) μ ν :=
  h.of_regionCount hμ hL (hS.isAcyclic h.isAcyclic fun _ => ⟨0, h.frontier_region_eq L 0⟩)
    (fun _ _ => 0) fun e s hs => by
      rw [L.count_straight hS hs]
      rfl

/-- A fold with complementary regions has a turn. -/
theorem IsOddSphere.exists_turn (hμ : ∀ e ∈ μ, e ∈ K.edges)
    (hc : P.IsConnected) (hF : L.IsFold) (hL : L.IsComplementary {μ}) :
    ∃ g ∈ P.nodes L.flow, ∃ F ∈ K.trianglesAt g.1.1, L.flow F g = 0 ∧
      ¬ L.IsIn 0 F (L.node 0 g) := by
  classical
  by_contra hno
  push Not at hno
  choose! t ht using fun e (he : e ∈ μ) => exists_mem_tetsAt (hμ e he)
  -- off its lift a region holds every point, on it both regions agree
  suffices key : ∀ c, ∀ e ∈ μ, P.edgeTotal (L.region c) (t e) e + (P.count e : ZMod 2) =
      ({g ∈ P.nodes L.flow | g.1.1 = e ∧ L.region 0 (t e) (L.node 0 g) = 0}.card : ZMod 2) by
    have h0 : ∑ e ∈ μ, P.edgeTotal (L.region 0 + L.region 1) (t e) e = 0 :=
      Finset.sum_eq_zero fun e he => by
        rw [show P.edgeTotal (L.region 0 + L.region 1) (t e) e =
          P.edgeTotal (L.region 0) (t e) e + P.edgeTotal (L.region 1) (t e) e from
            Finset.sum_add_distrib]
        have h₀ := key 0 e he
        rw [← key 1 e he] at h₀
        rw [add_right_cancel h₀]
        exact CharTwo.add_self_eq_zero _
    exact zero_ne_one (h0.symm.trans (hL μ (Finset.mem_singleton_self μ) t ht))
  intro c e he
  rw [Finset.filter_congr fun g hg => and_congr_right fun hge => by
    rw [← hF.region_eq hg (hge.symm ▸ ht e he) c]]
  rw [edgeTotal, count, ← nsmul_one, ← Finset.sum_const, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun x _ => ((by decide : ∀ a : ZMod 2,
    a + 1 = if a = 0 then 1 else 0) (L.region c (t e) x)), Finset.sum_boole, Finset.filter_filter]
  refine congrArg Nat.cast (Finset.card_bij (fun g _ => L.node c g) (fun g hg => ?_)
    (fun g hg k hk => L.node_inj (Finset.mem_filter.1 hg).1 (Finset.mem_filter.1 hk).1)
    fun x hx => ?_).symm
  · obtain ⟨hg, hge, h0⟩ := Finset.mem_filter.1 hg
    obtain ⟨hp, he'⟩ := liftPoint_spec (u := L.lift) (Finset.mem_filter.1 hg).1 c
    exact Finset.mem_filter.2 ⟨hp, he'.trans hge, h0⟩
  · obtain ⟨hx, hxe, h0⟩ := Finset.mem_filter.1 hx
    by_contra hn
    refine one_ne_zero ((hF.region_eq_one_of_no_turn hc hno c hx (hxe.symm ▸ ht e he)
      fun g hg hgx => hn ⟨g, Finset.mem_filter.2 ⟨hg, ?_, hgx.symm ▸ h0⟩, hgx⟩).symm.trans h0)
    exact (((liftPoint_spec (u := L.lift) (Finset.mem_filter.1 hg).1 c).2.symm.trans
      (congrArg Prod.fst hgx))).trans hxe

/-- The folded layers less the turns. -/
theorem IsOddSphere.exists_unfolded (h : IsOddSphere P μ ν) (hμ : ∀ e ∈ μ, e ∈ K.edges)
    (hc : P.IsConnected) (hF : L.IsFold) (hL : L.IsComplementary {μ}) :
    ∃ Q : K.Pattern, IsOddSphere Q μ ν ∧ ∀ e, ∀ s ∈ K.tetsAt e,
      Q.count e + 2 * {g ∈ P.nodes L.flow | g.1.1 = e ∧ L.region 0 s (L.node 0 g) ≠ 0}.card =
        L.regionCount 0 s e + L.regionCount 1 s e := by
  classical
  obtain ⟨g, hg, G, hG, -, hin⟩ := IsOddSphere.exists_turn hμ hc hF hL
  obtain ⟨Q, hQ, hcount⟩ := hF.exists_deleted (hF.isAcyclic_fold h.isAcyclic
    (fun _ => ⟨0, h.frontier_region_eq L 0⟩) fun g hg hb =>
      absurd hb (h.not_isBoundaryEdge (Finset.mem_filter.1 hg).1)) hg hG hin
  have hform : ∀ e, ∀ s ∈ K.tetsAt e,
      Q.count e + 2 * {g ∈ P.nodes L.flow | g.1.1 = e ∧ L.region 0 s (L.node 0 g) ≠ 0}.card =
        L.regionCount 0 s e + L.regionCount 1 s e := by
    intro e s hs
    have hsum := hcount e
    rw [hF.count_fold, L.card_supp 0 hs, L.card_supp 1 hs,
      Finset.filter_congr (p := fun g => g.1.1 = e ∧ L.region 1 s (L.node 1 g) = 0) fun g hg =>
        and_congr_right fun he => by rw [hF.region_eq hg (he.symm ▸ hs) 1],
      ← Finset.card_filter_add_card_filter_not (s := {g ∈ P.nodes L.flow | g.1.1 = e})
        (fun g => L.region 0 s (L.node 0 g) = 0), Finset.filter_filter, Finset.filter_filter]
      at hsum
    unfold Layering.regionCount
    simp only [ne_eq] at hsum ⊢
    omega
  exact ⟨Q, h.of_regionCount hμ hL hQ _ hform, hform⟩

end LowDimensionalTopology.Tower

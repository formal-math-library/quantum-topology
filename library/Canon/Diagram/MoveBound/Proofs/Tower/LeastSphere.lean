/-
A lightest odd sphere has vertex coordinates.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.LeastSphere.Euler
import Canon.Diagram.MoveBound.Proofs.Tower.LeastSphere.Glued

/-!
# A vertex sphere

In an oriented exact pseudo-manifold of tetrahedra, if some pattern of spheres in the interior off
given edges has oddly many points on others, then the lightest with the most uneven spread is
reduced and connected, and its coordinates are a primitive vertex of the admissible coordinates.
No exchange of patches of surfaces is needed: the two lifts of a flow of least support split the
pattern evenly.

## Main results

* `LowDimensionalTopology.Tower.exists_vertex_sphere`
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern

namespace LowDimensionalTopology.Tower

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P Q Q' : K.Pattern}
  {μ ν : Finset (Finset V)}

/-- An odd sphere of least weight, and among those one of greatest sum of squares of the numbers of
points on the edges. -/
def IsLeastSphere (P : K.Pattern) (μ ν : Finset (Finset V)) : Prop :=
  IsOddSphere P μ ν ∧ ∀ Q : K.Pattern, IsOddSphere Q μ ν → P.weight ≤ Q.weight ∧
    (Q.weight = P.weight → ∑ e ∈ K.edges, Q.count e ^ 2 ≤ ∑ e ∈ K.edges, P.count e ^ 2)

/-- If an odd sphere exists then a least one does. -/
theorem exists_isLeastSphere (h : ∃ P : K.Pattern, IsOddSphere P μ ν) :
    ∃ P : K.Pattern, IsLeastSphere P μ ν := by
  classical
  have hw : ∃ n, ∃ Q : K.Pattern, IsOddSphere Q μ ν ∧ Q.weight = n :=
    let ⟨Q, hQ⟩ := h; ⟨_, Q, hQ, rfl⟩
  obtain ⟨Q₀, hQ₀, hQ₀w⟩ := Nat.find_spec hw
  let spread (Q : K.Pattern) := ∑ e ∈ K.edges, Q.count e ^ 2
  have hle : ∀ Q : K.Pattern, spread Q ≤ K.edges.card * Q.weight ^ 2 := fun Q => by
    rw [← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun e _ =>
      Nat.pow_le_pow_left (Finset.card_filter_le _ _) 2
  let p (n : ℕ) : Prop := ∃ Q : K.Pattern, IsOddSphere Q μ ν ∧ Q.weight = Nat.find hw ∧ spread Q = n
  obtain ⟨P, hP, hPw, hPs⟩ : p (Nat.findGreatest p (K.edges.card * Nat.find hw ^ 2)) :=
    Nat.findGreatest_spec (m := spread Q₀) (hQ₀w ▸ hle Q₀) ⟨Q₀, hQ₀, hQ₀w, rfl⟩
  refine ⟨P, hP, fun Q hQ => ⟨hPw.le.trans (Nat.find_min' hw ⟨Q, hQ, rfl⟩), fun he => ?_⟩⟩
  exact (Nat.le_findGreatest (P := p) (m := spread Q) ((he.trans hPw) ▸ hle Q)
    ⟨Q, hQ, he.trans hPw, rfl⟩).trans hPs.ge

/-- An odd sphere with no more points on each edge than a least one has as many. -/
theorem IsLeastSphere.count_eq_of_le (h : IsLeastSphere P μ ν) (hQ : IsOddSphere Q μ ν)
    (hle : ∀ e ∈ K.edges, Q.count e ≤ P.count e) : ∀ e ∈ K.edges, Q.count e = P.count e := by
  refine (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) ?_)
  rw [← card_pts_eq_sum_count, ← card_pts_eq_sum_count]
  exact (h.2 Q hQ).1

/-- Two odd spheres which with some extra pairs share twice the points of a least one each have as
many on every edge, and there are no extra pairs. -/
theorem IsLeastSphere.count_eq_of_pair (h : IsLeastSphere P μ ν) (hQ : IsOddSphere Q μ ν)
    (hQ' : IsOddSphere Q' μ ν) (k : Finset V → ℕ)
    (hsum : ∀ e ∈ K.edges, Q.count e + Q'.count e + 2 * k e = 2 * P.count e) :
    ∀ e ∈ K.edges, k e = 0 ∧ Q.count e = P.count e := by
  have htot : Q.weight + Q'.weight + 2 * ∑ e ∈ K.edges, k e = 2 * P.weight := by
    simp only [weight, card_pts_eq_sum_count, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hsum
  obtain ⟨h₁, h₁'⟩ := h.2 Q hQ
  obtain ⟨h₂, h₂'⟩ := h.2 Q' hQ'
  have hk : ∀ e ∈ K.edges, k e = 0 :=
    Finset.sum_eq_zero_iff.1 (by omega : ∑ e ∈ K.edges, k e = 0)
  have hle : ∀ e ∈ K.edges, 2 * P.count e ^ 2 ≤ Q.count e ^ 2 + Q'.count e ^ 2 := fun e he => by
    nlinarith [hsum e he, hk e he, sq_nonneg ((Q.count e : ℤ) - Q'.count e)]
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 <| le_antisymm (Finset.sum_le_sum hle) <| by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, two_mul]
    exact add_le_add (h₁' (by omega)) (h₂' (by omega))
  refine fun e he => ⟨hk e he, ?_⟩
  have hs := hsum e he
  rw [hk e he] at hs
  have h' := heq e he
  rcases Nat.lt_trichotomy (Q.count e) (Q'.count e) with hlt | hlt | hlt <;> nlinarith

/-- A least odd sphere is reduced. -/
theorem IsLeastSphere.isReduced (h : IsLeastSphere P μ ν) (hK : K.IsPseudoManifold) :
    P.IsReduced := by
  by_contra hred
  obtain ⟨Q, -, hQa, -, hlt, hcount⟩ := exists_isReduced hK h.1.isAcyclic
  have hzero : ∀ e, P.count e = 0 → Q.count e = 0 := fun e h0 => by
    obtain ⟨k, hk⟩ := hcount {e}
    simp only [countOn_eq_sum_count, Finset.sum_singleton] at hk
    omega
  refine absurd (h.2 Q ⟨hQa, fun e he => hzero e (h.1.closed e he),
    fun e he => hzero e (h.1.avoids e he), ?_⟩).1 (hlt hred).not_ge
  · obtain ⟨k, hk⟩ := hcount μ
    have := h.1.odd
    rwa [← hk, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at this

/-- A least odd sphere is connected. -/
theorem IsLeastSphere.isConnected (h : IsLeastSphere P μ ν) : P.IsConnected := by
  classical
  obtain ⟨z₀, hz₀⟩ : P.pts.Nonempty := Finset.card_pos.1 <| Nat.pos_of_ne_zero fun e => by
    have hle : P.countOn μ ≤ P.pts.card := Finset.card_filter_le _ _
    simpa [Nat.le_zero.1 (e ▸ hle)] using h.1.odd
  refine ⟨⟨z₀, hz₀⟩, fun f hf => ?_⟩
  let S (a : ZMod 2) := {z ∈ P.pts | f z = a}
  have hcl : ∀ a F x, P.IsIncidence F x → x ∈ S a → P.partner F x ∈ S a := fun a F x hi hx =>
    Finset.mem_filter.2 ⟨hi.partner.2.1, (hf F x hi).trans (Finset.mem_filter.1 hx).2⟩
  let part (a : ZMod 2) := P.ofClosed (S a) (Finset.filter_subset _ _) (hcl a)
  have hsplit : (part 0).countOn μ + (part 1).countOn μ = P.countOn μ := by
    show ({z ∈ S 0 | z.1 ∈ μ}).card + ({z ∈ S 1 | z.1 ∈ μ}).card = _
    rw [countOn, ← Finset.card_union_of_disjoint]
    · refine congrArg Finset.card (Finset.ext fun z => ?_)
      have := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (f z)
      simp only [S, Finset.mem_union, Finset.mem_filter]
      tauto
    · simp only [Finset.disjoint_left, S, Finset.mem_filter]
      exact fun z h₀ h₁ => zero_ne_one (h₀.1.2.symm.trans h₁.1.2)
  obtain ⟨a, ha⟩ : ∃ a, ((part a).countOn μ : ZMod 2) = 1 := by
    have h' := h.1.odd
    rw [← hsplit, Nat.cast_add] at h'
    exact ((by decide : ∀ a b : ZMod 2, a + b = 1 → a = 1 ∨ b = 1) _ _ h').elim (⟨0, ·⟩) (⟨1, ·⟩)
  have hle : ∀ e, (part a).count e ≤ P.count e := fun e =>
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  have heq := h.count_eq_of_le ⟨h.1.isAcyclic.ofClosed,
    fun e he => Nat.le_zero.1 ((hle e).trans (h.1.closed e he).le),
    fun e he => Nat.le_zero.1 ((hle e).trans (h.1.avoids e he).le), ha⟩ fun e _ => hle e
  have hfull : S a = P.pts := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) <| by
    show P.pts.card ≤ (part a).pts.card
    rw [card_pts_eq_sum_count, card_pts_eq_sum_count, Finset.sum_congr rfl heq]
  intro x hx y hy
  rw [← hfull] at hx hy
  exact (Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm

/-- The two lifts of a flow of least support of a least odd sphere bound regions that share out
the points of every edge. -/
theorem IsLeastSphere.exists_even_regions (h : IsLeastSphere P μ ν) (hK : K.IsPseudoManifold)
    {ε : Finset V → ZMod 2} (hε : K.IsOrientation ε) (hex : K.IsExact)
    (hμ : ∀ e ∈ μ, e ∈ K.edges)
    {z : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2} (hz : P.IsMinimalFlow z) :
    ∃ X ∈ P.regions, ∃ Y ∈ P.regions,
      (∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
        P.frontier X F x + P.frontier Y F x = P.sides z F x) ∧
      ∀ s ∈ K.tets, ∀ e ⊆ s, e.card = 2 →
        {x ∈ P.pts | x.1 = e ∧ X s x = 1}.card + {x ∈ P.pts | x.1 = e ∧ Y s x = 1}.card =
          P.count e := by
  classical
  have hc := h.isConnected
  obtain ⟨L, rfl, hL, hpair⟩ := h.1.exists_layering hK hε hex hμ (h.isReduced hK) hc hz
  suffices hcount : ∀ e ∈ K.edges, ∀ s ∈ K.tetsAt e,
      L.regionCount 0 s e + L.regionCount 1 s e = P.count e by
    refine ⟨L.region 0, L.region_mem, L.region 1, L.region_mem, fun F x hi hb => ?_,
      fun s hs e hes he2 => ?_⟩
    · rw [L.frontier_region hi hb, L.frontier_region hi hb, ← sides_eq_add]
    · rw [← hcount e (K.mem_edges.2 ⟨s, hs, hes, he2⟩) s (Finset.mem_filter.2 ⟨hs, hes⟩)]
      simp only [Layering.regionCount, (by decide : ∀ a : ZMod 2, a ≠ 0 ↔ a = 1)]
  rcases L.isStraight_or_isFold with hS | hF
  · intro e he s hs
    refine (L.count_straight hS hs).symm.trans ?_
    have hQ := h.1.straight hμ hL hS
    rcases hpair with ⟨L', hz', hu', hL', hreg⟩ | hd
    · have hS' : L'.IsStraight := fun g hg v hv => by
        rw [hz'] at hg
        rw [Layering.region_node_compl hu' hreg 0 hg hv,
          Layering.region_node_compl hu' hreg 1 hg hv]
        exact (by decide : ∀ a b : ZMod 2, a + b = 1 → a + 1 + (b + 1) = 1) _ _ (hS g hg v hv)
      refine (h.count_eq_of_pair hQ (h.1.straight hμ hL' hS') (fun _ => 0) (fun e' he' => ?_)
        e he).2
      obtain ⟨v, hv⟩ := exists_mem_tetsAt he'
      have h₀ := Layering.regionCount_add_compl hreg 0 hv
      have h₁ := Layering.regionCount_add_compl hreg 1 hv
      rw [L.count_straight hS hv, L'.count_straight hS' hv]
      unfold Layering.regionCount at h₀ h₁
      omega
    · refine h.count_eq_of_le hQ (fun e' he' => ?_) e he
      obtain ⟨v, hv⟩ := exists_mem_tetsAt he'
      exact (L.count_straight hS hv).trans_le (Layering.regionCount_add_le hd v e')
  · -- a fold gives a lighter one
    exfalso
    obtain ⟨g₀, hg₀⟩ := L.isMinimalFlow.nodes_nonempty
    have hg₀e : g₀.1.1 ∈ K.edges := P.mem_edges _ (gap_spec (Finset.mem_filter.1 hg₀).1).1
    obtain ⟨Q, hQ, hQc⟩ := h.1.exists_unfolded hμ hc hF hL
    rcases hpair with ⟨L', hz', hu', hL', hreg⟩ | hd
    · have hF' : L'.IsFold := fun g hg v hv => by
        rw [hz'] at hg
        rw [Layering.region_node_compl hu' hreg 0 hg hv,
          Layering.region_node_compl hu' hreg 1 hg hv]
        exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a + 1 + (b + 1) = 0) _ _ (hF g hg v hv)
      obtain ⟨Q', hQ', hQc'⟩ := h.1.exists_unfolded hμ hc hF' hL'
      refine absurd (h.count_eq_of_pair hQ hQ'
        (fun e => {g ∈ P.nodes L.flow | g.1.1 = e}.card) (fun e he => ?_) _ hg₀e).1
        (Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨hg₀, rfl⟩))
      obtain ⟨v, hv⟩ := exists_mem_tetsAt he
      have a := hQc e v hv
      have b := hQc' e v hv
      have h₀ := Layering.regionCount_add_compl hreg 0 hv
      have h₁ := Layering.regionCount_add_compl hreg 1 hv
      rw [show {g ∈ P.nodes L'.flow | g.1.1 = e ∧ L'.region 0 v (L'.node 0 g) ≠ 0} =
          {g ∈ P.nodes L.flow | g.1.1 = e ∧ ¬ L.region 0 v (L.node 0 g) ≠ 0} from by
        rw [hz']
        refine Finset.filter_congr fun g hg => and_congr_right fun hge => ?_
        rw [Layering.region_node_compl hu' hreg 0 hg (hge.symm ▸ hv)]
        exact (by decide : ∀ r : ZMod 2, r + 1 ≠ 0 ↔ ¬ r ≠ 0) _] at b
      rw [← Finset.card_filter_add_card_filter_not (s := {g ∈ P.nodes L.flow | g.1.1 = e})
        (fun g => L.region 0 v (L.node 0 g) ≠ 0), Finset.filter_filter, Finset.filter_filter]
      omega
    · obtain ⟨F, hne'⟩ := (mem_nodes L.isMinimalFlow.1).1 hg₀
      obtain ⟨v, hv, h1⟩ := L.isIn_node (c := 0) hne'
      have hv' : v ∈ K.tetsAt g₀.1.1 := Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv).1,
        (Finset.mem_filter.1 (mem_trianglesAt_of_ne_zero L.isMinimalFlow.1 hne')).2.trans
          (Finset.mem_filter.1 hv).2⟩
      have heq := h.count_eq_of_le hQ (fun e he => by
        obtain ⟨w, hw⟩ := exists_mem_tetsAt he
        have := hQc e w hw
        have := Layering.regionCount_add_le hd w e
        omega) _ hg₀e
      have := hQc _ v hv'
      have := Layering.regionCount_add_le hd v g₀.1.1
      have : 0 < {g ∈ P.nodes L.flow | g.1.1 = g₀.1.1 ∧ L.region 0 v (L.node 0 g) ≠ 0}.card :=
        Finset.card_pos.2 ⟨g₀, Finset.mem_filter.2 ⟨hg₀, rfl, h1⟩⟩
      omega

/-- **A vertex sphere.**  If some odd sphere exists, then one is reduced and connected with a
primitive vertex as coordinates. -/
theorem exists_vertex_sphere (hK : K.IsPseudoManifold) {ε : Finset V → ZMod 2}
    (hε : K.IsOrientation ε) (hex : K.IsExact) (hμ : ∀ e ∈ μ, e ∈ K.edges)
    (h : ∃ P : K.Pattern, IsOddSphere P μ ν) :
    ∃ P : K.Pattern, IsOddSphere P μ ν ∧ P.IsReduced ∧ P.IsConnected ∧
      K.IsVertexVector P.coord ∧ K.IsPrimitive P.coord := by
  obtain ⟨P, hP⟩ := exists_isLeastSphere h
  have hR := hP.isReduced hK
  have hc := hP.isConnected
  refine ⟨P, hP.1, hR, hc,
    hR.isVertexVector_coord hK hc fun z hz => hP.exists_even_regions hK hε hex hμ hz,
    isPrimitive_coord_of_odd hK hR hc hP.1.isAcyclic hμ ?_⟩
  exact (ZMod.natCast_eq_one_iff_odd).1 hP.1.odd

end LowDimensionalTopology.Tower

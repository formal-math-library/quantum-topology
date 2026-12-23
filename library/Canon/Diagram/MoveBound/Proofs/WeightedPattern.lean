/-
Patterns of least weighted length and the vertex coordinates that they give.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Key

/-!
# Lightest essential patterns

Lackenby's bound needs spanning discs of an arc presentation which first meet the binding circle as
little as possible and are vertices of the normal coordinates.  On patterns this is a weight on
the edges: among the essential patterns one of least weighted number of points, and among those one
with the most uneven distribution over the edges, is reduced and connected, and its coordinates are
a primitive vertex of the admissible cone.  The plain weight is the case of weights one, treated in
`Canon.TetraComplex.exists_vertex_isEssential`; the regions over a flow of least support are those
of that proof.

## Main results

* `LowDimensionalTopology.exists_isLightest`: a lightest essential pattern exists.
* `LowDimensionalTopology.exists_lightest_isVertexVector`: one with primitive vertex coordinates exists.
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern

namespace LowDimensionalTopology

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P Q Q' : K.Pattern}
  {M U : Finset (Finset (Finset V))} {w : Finset V → ℕ}

/-- The number of points of a pattern, each counted with the weight of its edge. -/
def edgeWeighted (w : Finset V → ℕ) (P : K.Pattern) : ℕ :=
  ∑ e ∈ K.edges, w e * P.count e

/-- An essential pattern of least weighted number of points and, among those, with the greatest sum
of squares of the numbers of points on the edges. -/
def IsLightest (w : Finset V → ℕ) (P : K.Pattern) (M U : Finset (Finset (Finset V))) : Prop :=
  P.IsEssential M U ∧ ∀ Q : K.Pattern, Q.IsEssential M U →
    edgeWeighted w P ≤ edgeWeighted w Q ∧ (edgeWeighted w Q = edgeWeighted w P →
      ∑ e ∈ K.edges, Q.count e ^ 2 ≤ ∑ e ∈ K.edges, P.count e ^ 2)

/-- With positive weights the number of points on an edge is at most the weighted total. -/
theorem count_le_edgeWeighted (hw : ∀ e ∈ K.edges, 0 < w e) (P : K.Pattern) {e : Finset V}
    (he : e ∈ K.edges) : P.count e ≤ edgeWeighted w P :=
  (Nat.le_mul_of_pos_left _ (hw e he)).trans
    (Finset.single_le_sum (f := fun e => w e * P.count e) (fun _ _ => Nat.zero_le _) he)

/-- If an essential pattern exists, then so does a lightest one. -/
theorem exists_isLightest (hw : ∀ e ∈ K.edges, 0 < w e)
    (h : ∃ P : K.Pattern, P.IsEssential M U) : ∃ P : K.Pattern, IsLightest w P M U := by
  classical
  have hex : ∃ n, ∃ Q : K.Pattern, Q.IsEssential M U ∧ edgeWeighted w Q = n :=
    let ⟨Q, hQ⟩ := h; ⟨_, Q, hQ, rfl⟩
  let p (n : ℕ) : Prop := ∃ Q : K.Pattern, Q.IsEssential M U ∧
    edgeWeighted w Q = Nat.find hex ∧ ∑ e ∈ K.edges, Q.count e ^ 2 = n
  have hp : ∀ {n}, p n → n ≤ K.edges.card * Nat.find hex ^ 2 := by
    rintro n ⟨Q, -, hQ, rfl⟩
    rw [← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun e he =>
      Nat.pow_le_pow_left (hQ ▸ count_le_edgeWeighted hw Q he) 2
  obtain ⟨Q₀, hQ₀, hQ₀w⟩ := Nat.find_spec hex
  have hp₀ : p _ := ⟨Q₀, hQ₀, hQ₀w, rfl⟩
  obtain ⟨P, hP, hPw, hPs⟩ : p (Nat.findGreatest p (K.edges.card * Nat.find hex ^ 2)) :=
    Nat.findGreatest_spec (hp hp₀) hp₀
  refine ⟨P, hP, fun Q hQ => ⟨hPw.le.trans (Nat.find_min' hex ⟨Q, hQ, rfl⟩), fun he => ?_⟩⟩
  have hpQ : p (∑ e ∈ K.edges, Q.count e ^ 2) := ⟨Q, hQ, he.trans hPw, rfl⟩
  exact hPs ▸ Nat.le_findGreatest (hp hpQ) hpQ

/-- An essential pattern with no more points on any edge than a lightest one has as many on
each. -/
theorem IsLightest.count_eq_of_le (h : IsLightest w P M U) (hw : ∀ e ∈ K.edges, 0 < w e)
    (hQ : Q.IsEssential M U) (hle : ∀ e ∈ K.edges, Q.count e ≤ P.count e) :
    ∀ e ∈ K.edges, Q.count e = P.count e := by
  have hmul : ∀ e ∈ K.edges, w e * Q.count e ≤ w e * P.count e := fun e he =>
    Nat.mul_le_mul le_rfl (hle e he)
  have heq := (Finset.sum_eq_sum_iff_of_le hmul).1
    (le_antisymm (Finset.sum_le_sum hmul) (h.2 Q hQ).1)
  exact fun e he => Nat.eq_of_mul_eq_mul_left (hw e he) (heq e he)

/-- Two essential patterns which, after some points have been added in pairs, share twice the
points of a lightest one: no point was added, and the first has as many points on each edge as the
lightest one. -/
theorem IsLightest.count_eq_of_pair (h : IsLightest w P M U) (hw : ∀ e ∈ K.edges, 0 < w e)
    (hQ : Q.IsEssential M U) (hQ' : Q'.IsEssential M U) (k : Finset V → ℕ)
    (hsum : ∀ e ∈ K.edges, Q.count e + Q'.count e + 2 * k e = 2 * P.count e) :
    ∀ e ∈ K.edges, k e = 0 ∧ Q.count e = P.count e := by
  have htot : edgeWeighted w Q + edgeWeighted w Q' + 2 * ∑ e ∈ K.edges, w e * k e =
      2 * edgeWeighted w P := by
    simp only [edgeWeighted, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    linear_combination (w e) * hsum e he
  obtain ⟨h₁, h₁'⟩ := h.2 Q hQ
  obtain ⟨h₂, h₂'⟩ := h.2 Q' hQ'
  have hk : ∀ e ∈ K.edges, k e = 0 := fun e he => by
    have hz := (Finset.sum_eq_zero_iff (f := fun e => w e * k e)).1
      (by omega : ∑ e ∈ K.edges, w e * k e = 0) e he
    exact (Nat.mul_eq_zero.1 hz).resolve_left (hw e he).ne'
  -- the sum of squares is strictly convex, so the even split is the only most uneven one
  have hle : ∀ e ∈ K.edges, 2 * P.count e ^ 2 ≤ Q.count e ^ 2 + Q'.count e ^ 2 := fun e he => by
    nlinarith [hsum e he, hk e he, sq_nonneg ((Q.count e : ℤ) - Q'.count e)]
  have hsq : ∑ e ∈ K.edges, 2 * P.count e ^ 2 =
      ∑ e ∈ K.edges, (Q.count e ^ 2 + Q'.count e ^ 2) := by
    refine le_antisymm (Finset.sum_le_sum hle) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, two_mul]
    exact add_le_add (h₁' (by omega)) (h₂' (by omega))
  refine fun e he => ⟨hk e he, ?_⟩
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 hsq e he
  have hs := hsum e he
  rw [hk e he] at hs
  rcases Nat.lt_trichotomy (Q.count e) (Q'.count e) with hlt | heq' | hlt
  · nlinarith
  · omega
  · nlinarith

/-- A lightest essential pattern is reduced: removing two neighbours on one curve would make it
lighter. -/
theorem IsLightest.isReduced (h : IsLightest w P M U) (hw : ∀ e ∈ K.edges, 0 < w e)
    (hK : K.IsPseudoManifold) : P.IsReduced := by
  by_contra hred
  obtain ⟨Q, -, hQa, -, hlt, hcount⟩ := exists_isReduced hK h.1.isAcyclic
  have hQ : Q.IsEssential M U := by
    refine ⟨hQa, fun μ hμ => ?_, fun μ hμ hU => ?_⟩
    · obtain ⟨k, hk⟩ := hcount μ
      have := h.1.odd μ hμ
      rwa [← hk, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at this
    · obtain ⟨k, hk⟩ := hcount μ
      have := h.1.single μ hμ hU
      omega
  have hle : ∀ e ∈ K.edges, Q.count e ≤ P.count e := fun e _ => by
    obtain ⟨k, hk⟩ := hcount {e}
    simp only [countOn_eq_sum_count, Finset.sum_singleton] at hk
    omega
  have heq := h.count_eq_of_le hw hQ hle
  refine (hlt hred).ne ?_
  rw [weight, weight, card_pts_eq_sum_count, card_pts_eq_sum_count]
  exact Finset.sum_congr rfl heq

/-- A lightest essential pattern is connected. -/
theorem IsLightest.isConnected (h : IsLightest w P M U) (hw : ∀ e ∈ K.edges, 0 < w e)
    (hM : K.HasEqualParity M) (hne : M.Nonempty) : P.IsConnected := by
  classical
  obtain ⟨μ₀, hμ₀⟩ := hne
  obtain ⟨z₀, hz₀, -⟩ := h.1.exists_mem hμ₀
  refine ⟨⟨z₀, hz₀⟩, fun f hf => ?_⟩
  let S (a : ZMod 2) := {z ∈ P.pts | f z = a}
  have hcl : ∀ a F x, P.IsIncidence F x → x ∈ S a → P.partner F x ∈ S a := fun a F x hi hx =>
    Finset.mem_filter.2 ⟨hi.partner.2.1, (hf F x hi).trans (Finset.mem_filter.1 hx).2⟩
  let part (a : ZMod 2) := P.ofClosed (S a) (Finset.filter_subset _ _) (hcl a)
  -- the part that is odd on one meridian is odd on all, so it is everything
  have hsplit : (part 0).countOn μ₀ + (part 1).countOn μ₀ = P.countOn μ₀ := by
    show ({z ∈ S 0 | z.1 ∈ μ₀}).card + ({z ∈ S 1 | z.1 ∈ μ₀}).card = _
    rw [countOn, ← Finset.card_filter_add_card_filter_not
      (s := {z ∈ P.pts | z.1 ∈ μ₀}) (fun z => f z = 0)]
    congr 1 <;> refine congrArg Finset.card (Finset.ext fun z => ?_)
    · simp only [S, Finset.mem_filter]
      tauto
    · simp only [S, Finset.mem_filter, (by decide : ∀ b : ZMod 2, b = 1 ↔ ¬ b = 0)]
      tauto
  obtain ⟨a, ha⟩ : ∃ a, ((part a).countOn μ₀ : ZMod 2) = 1 := by
    have h₁ := h.1.odd μ₀ hμ₀
    rw [← hsplit, Nat.cast_add] at h₁
    exact ((by decide : ∀ a b : ZMod 2, a + b = 1 → a = 1 ∨ b = 1) _ _ h₁).elim
      (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  have hsub : S a ⊆ P.pts := Finset.filter_subset _ _
  have hodd : ∀ μ ∈ M, ((part a).countOn μ : ZMod 2) = 1 := fun μ hμ => by
    have e := hM.sum_eq (fun e => ((part a).count e : ZMod 2))
      (fun F hF => sum_count_ofClosed hsub (hcl a) hF) μ hμ μ₀ hμ₀
    rwa [← Nat.cast_sum, ← Nat.cast_sum, ← countOn_eq_sum_count, ← countOn_eq_sum_count, ha] at e
  have hone : ∀ μ ∈ M, μ ∈ U → (part a).countOn μ = 1 := fun μ hμ hU => by
    refine le_antisymm (h.1.single μ hμ hU ▸ Finset.card_le_card
      (Finset.filter_subset_filter _ hsub)) (Nat.pos_of_ne_zero fun e => ?_)
    simpa [e] using hodd μ hμ
  have heq := h.count_eq_of_le hw ⟨h.1.isAcyclic.ofClosed, hodd, hone⟩
    fun e _ => Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  have hfull : S a = P.pts := Finset.eq_of_subset_of_card_le hsub <| le_of_eq <| by
    show P.pts.card = (part a).pts.card
    rw [card_pts_eq_sum_count, card_pts_eq_sum_count]
    exact (Finset.sum_congr rfl heq).symm
  intro x hx y hy
  rw [← hfull] at hx hy
  exact (Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm

/-- The two lifts of a flow of least support of a lightest essential pattern bound regions which
share out the points of every edge. -/
theorem IsLightest.exists_even_regions (h : IsLightest w P M U) (hw : ∀ e ∈ K.edges, 0 < w e)
    (hK : K.IsPseudoManifold) {ε : Finset V → ZMod 2} (hε : K.IsOrientation ε) (hex : K.IsExact)
    (hM : K.HasEqualParity M) (hne : M.Nonempty)
    {z : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2} (hz : P.IsMinimalFlow z) :
    ∃ X ∈ P.regions, ∃ Y ∈ P.regions,
      (∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
        P.frontier X F x + P.frontier Y F x = P.sides z F x) ∧
      ∀ s ∈ K.tets, ∀ e ⊆ s, e.card = 2 →
        {x ∈ P.pts | x.1 = e ∧ X s x = 1}.card + {x ∈ P.pts | x.1 = e ∧ Y s x = 1}.card =
          P.count e := by
  classical
  have hc := h.isConnected hw hM hne
  obtain ⟨L, rfl, hL, hpair⟩ := h.1.exists_layering hK hε hex hM hne (h.isReduced hw hK) hc hz
  have tet : ∀ e ∈ K.edges, ∃ s, s ∈ K.tetsAt e := fun e he =>
    let ⟨s, hs, hes, _⟩ := K.mem_edges.1 he; ⟨s, Finset.mem_filter.2 ⟨hs, hes⟩⟩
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
    have hQ := hS.isEssential h.1 hM hne hc hL
    rcases hpair with ⟨L', hz', hu', hL', hreg⟩ | hd
    · have hS' : L'.IsStraight := fun g hg v hv => by
        rw [hz'] at hg
        rw [Layering.region_node_compl hu' hreg 0 hg hv,
          Layering.region_node_compl hu' hreg 1 hg hv]
        exact (by decide : ∀ a b : ZMod 2, a + b = 1 → a + 1 + (b + 1) = 1) _ _ (hS g hg v hv)
      refine (h.count_eq_of_pair hw hQ (hS'.isEssential h.1 hM hne hc hL') (fun _ => 0)
        (fun e' he' => ?_) e he).2
      obtain ⟨v, hv⟩ := tet e' he'
      have h₀ := Layering.regionCount_add_compl hreg 0 hv
      have h₁ := Layering.regionCount_add_compl hreg 1 hv
      rw [L.count_straight hS hv, L'.count_straight hS' hv]
      unfold Layering.regionCount at h₀ h₁
      omega
    · refine h.count_eq_of_le hw hQ (fun e' he' => ?_) e he
      obtain ⟨v, hv⟩ := tet e' he'
      exact (L.count_straight hS hv).trans_le (Layering.regionCount_add_le hd v e')
  · -- a fold gives a lighter pattern, as a turn of its band can be removed
    exfalso
    obtain ⟨g₀, hg₀⟩ := L.isMinimalFlow.nodes_nonempty
    have hg₀e : g₀.1.1 ∈ K.edges := P.mem_edges _ (gap_spec (Finset.mem_filter.1 hg₀).1).1
    obtain ⟨Q, hQ, hQc⟩ := hF.exists_essential h.1 hM hne hc hL
    rcases hpair with ⟨L', hz', hu', hL', hreg⟩ | hd
    · have hF' : L'.IsFold := fun g hg v hv => by
        rw [hz'] at hg
        rw [Layering.region_node_compl hu' hreg 0 hg hv,
          Layering.region_node_compl hu' hreg 1 hg hv]
        exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a + 1 + (b + 1) = 0) _ _ (hF g hg v hv)
      obtain ⟨Q', hQ', hQc'⟩ := hF'.exists_essential h.1 hM hne hc hL'
      refine absurd ((h.count_eq_of_pair hw hQ hQ'
        (fun e => {g ∈ P.nodes L.flow | g.1.1 = e}.card) (fun e he => ?_) _ hg₀e).1)
        (Finset.card_pos.2 (show {g ∈ P.nodes L.flow | g.1.1 = g₀.1.1}.Nonempty from
          ⟨g₀, Finset.mem_filter.2 ⟨hg₀, rfl⟩⟩)).ne'
      obtain ⟨v, hv⟩ := tet e he
      have a := hQc e v hv
      have b := hQc' e v hv
      have h₀ := Layering.regionCount_add_compl hreg 0 hv
      have h₁ := Layering.regionCount_add_compl hreg 1 hv
      have hflip : {g ∈ P.nodes L'.flow | g.1.1 = e ∧ L'.region 0 v (L'.node 0 g) ≠ 0} =
          {g ∈ P.nodes L.flow | g.1.1 = e ∧ ¬ L.region 0 v (L.node 0 g) ≠ 0} := by
        rw [hz']
        refine Finset.filter_congr fun g hg => and_congr_right fun hge => ?_
        rw [Layering.region_node_compl hu' hreg 0 hg (hge.symm ▸ hv)]
        generalize L.region 0 v (L.node 0 g) = r
        revert r
        decide
      rw [hflip] at b
      rw [← Finset.card_filter_add_card_filter_not (s := {g ∈ P.nodes L.flow | g.1.1 = e})
        (fun g => L.region 0 v (L.node 0 g) ≠ 0), Finset.filter_filter, Finset.filter_filter]
      omega
    · obtain ⟨F, hne'⟩ := (mem_nodes L.isMinimalFlow.1).1 hg₀
      obtain ⟨v, hv, h1⟩ := L.isIn_node (c := 0) hne'
      have hv' : v ∈ K.tetsAt g₀.1.1 := Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv).1,
        (Finset.mem_filter.1 (mem_trianglesAt_of_ne_zero L.isMinimalFlow.1 hne')).2.trans
          (Finset.mem_filter.1 hv).2⟩
      have heq := h.count_eq_of_le hw hQ (fun e he => by
        obtain ⟨u, hu⟩ := tet e he
        have := hQc e u hu
        have := Layering.regionCount_add_le hd u e
        omega) _ hg₀e
      have := hQc _ v hv'
      have := Layering.regionCount_add_le hd v g₀.1.1
      have : 0 < {g ∈ P.nodes L.flow | g.1.1 = g₀.1.1 ∧ L.region 0 v (L.node 0 g) ≠ 0}.card :=
        Finset.card_pos.2 ⟨g₀, Finset.mem_filter.2 ⟨hg₀, rfl, h1⟩⟩
      omega

/-- If an essential pattern exists, then some lightest one is reduced and connected and has a
primitive vertex of the admissible cone as its coordinates. -/
theorem exists_lightest_isVertexVector (hw : ∀ e ∈ K.edges, 0 < w e) (hK : K.IsPseudoManifold)
    {ε : Finset V → ZMod 2} (hε : K.IsOrientation ε) (hex : K.IsExact)
    (hM : K.HasEqualParity M) (hne : M.Nonempty) (h : ∃ P : K.Pattern, P.IsEssential M U) :
    ∃ P : K.Pattern, IsLightest w P M U ∧ P.IsReduced ∧ P.IsConnected ∧
      K.IsVertexVector P.coord ∧ K.IsPrimitive P.coord := by
  obtain ⟨P, hP⟩ := exists_isLightest hw h
  have hR := hP.isReduced hw hK
  have hc := hP.isConnected hw hM hne
  refine ⟨P, hP, hR, hc, hR.isVertexVector_coord hK hc fun z hz =>
    hP.exists_even_regions hw hK hε hex hM hne hz, hR.isPrimitive_coord hK hc.1 ?_⟩
  exact (hc.isAcyclic_iff_eulerChar_eq_one hK (hP.1.exists_boundary_incidence hM hne)).1
    hP.1.isAcyclic

end LowDimensionalTopology

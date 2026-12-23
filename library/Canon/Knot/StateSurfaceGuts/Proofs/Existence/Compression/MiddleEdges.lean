/-
The faces in the middle part of a ball split along a bigon.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.Traces

/-!
# The faces in the middle part

In the middle part each edge of the old disc has a face of its own, apart from the two edges of
the bigon, which share one; the edges of a new disc lie in the faces of the old edges that it
follows.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsBigonSplit.component_middle_eq_iff`.
* `SkeinStructure.Guts.DiscSystem.IsBigonSplit.fst_mem_component`.
-/

open Set Metric Topology Filter TopManifold
open scoped Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m} {i : Fin m}
  {b : Bool} {j j' : Fin (D.sides i)} {c ε : ℝ} {τ : ℂ → X}
  {s s' : closedBall (0 : ℂ) 1 × ℝ → X} {M O O' : Set X}

/-- A band lies over the old slab and the face of the bigon. -/
theorem IsBigonDisc.mem_range_union_edgeFace (h : IsBigonDisc D i b j j' c ε τ) {w : ℂ}
    (hw : bandLevel ε w ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    τ w ∈ range (D.slab i) ∪ D.edgeFace i b j := by
  have h2 := norm_lt_two_of_bandLevel_le h.pos hw.2
  rcases le_or_gt 1 ‖w‖ with h1 | h1
  · exact Or.inl (h.collar w h1 h2.1.le ▸ mem_range_self _)
  · refine Or.inr (h.strip w h2.1.le ?_)
    have hlo := ((le_bandLevel_iff h.pos).1 hw.1).resolve_left
      (by rw [bandRadius]; norm_num; linarith)
    have hhi := ((bandLevel_le_iff h.pos).1 hw.2).2
    have hε := h.pos
    rw [bandHeight] at hlo hhi
    rw [abs_le]
    constructor <;> nlinarith

/-- The middle of an edge on the side is in the slab piece of the edge. -/
theorem side_edgePoint_mem_edgePiece (hc : 0 < c) (l : Fin (D.sides i)) :
    D.side i b (D.edgePoint i l) ∈ middleEdgePiece D i b c l := by
  refine ⟨(D.edgePoint i l, 1), ⟨edgePoint_mem_edgeArc i l, le_rfl, ?_⟩, by simp [side]⟩
  norm_num [bandRadius]
  linarith

/-- The middles of the two edges of the bigon are in the strip. -/
theorem IsBigonDisc.side_edgePoint_mem_stripPiece (h : IsBigonDisc D i b j j' c ε τ)
    (hne : j ≠ j') :
    D.side i b (D.edgePoint i j) ∈ stripPiece τ ε ∧
      D.side i b (D.edgePoint i j') ∈ stripPiece τ ε := by
  have hH : 0 ≤ bandHeight ε (1 / 4) := by rw [bandHeight]; nlinarith [h.pos]
  refine ⟨⟨2, ⟨by simp, by simpa using hH⟩, ?_⟩, ⟨-2, ⟨by simp, by simpa using hH⟩, ?_⟩⟩
  · rw [h.collar 2 (by simp) (by simp), show (2 : ℂ) = ((2 : ℝ) : ℂ) * 1 by simp,
      bigonRim_ofReal_mul two_pos, bigonRim_one]
    simp [side]
  · rw [h.collar (-2) (by simp) (by simp), show (-2 : ℂ) = ((2 : ℝ) : ℂ) * -1 by simp,
      bigonRim_ofReal_mul two_pos, bigonRim_neg_one hne]
    simp [side]

/-- Counting edges round the rim. -/
theorem rimPoint_add_mod {k n : ℕ} (hk : 0 < k) (r : ℝ) :
    rimPoint (π * (2 * (n : ℝ) + r) / k) = rimPoint (π * (2 * ((n % k : ℕ) : ℝ) + r) / k) := by
  rw [rimPoint_eq_rimPoint_iff]
  refine ⟨(n / k : ℕ), ?_⟩
  have h : (k : ℝ) * ((n / k : ℕ) : ℝ) + ((n % k : ℕ) : ℝ) = n := by
    exact_mod_cast Nat.div_add_mod n k
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  rw [Int.cast_natCast]
  field_simp
  linarith

/-- Away from the segment a band lies in the collar, over the rim from the first edge on. -/
theorem IsBigonDisc.turnedCurve_eq_slab (h : IsBigonDisc D i b j j' c ε τ) (hne : j ≠ j') {u : ℝ}
    (hu : u ∈ Icc (-1 / 2 : ℝ) (1 / 2)) {r : ℝ} (hr : r ∈ Icc 1 (2 * (edgeSteps j j' : ℝ))) :
    τ (turnedCurve ε (edgeSteps j j') ((rimPoint (π * r / edgeSteps j j') : ℂ), u)) =
      D.slab i (rimPoint (π * (2 * (j : ℕ) + r) / D.sides i),
        height b * (1 + (2 - bandRadius u) * c)) := by
  obtain ⟨hd, hεd⟩ := h.small' hne
  set d := edgeSteps j j' with hdd
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  set θ := π * r / d with hθ
  have hπ := Real.pi_pos
  have hθm : θ ∈ Icc (π / d) (2 * π) := by
    rw [hθ]
    constructor
    · gcongr
      nlinarith [hr.1]
    · rw [div_le_iff₀ hd']
      nlinarith [hr.2]
  rw [show ((rimPoint θ : closedBall (0 : ℂ) 1) : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) from
    Circle.coe_exp θ, turnedCurve_exp hd h.pos hεd hu hθm]
  set φ := θ / 2 - π / (4 * d) with hφ
  have hφ0 : 0 ≤ φ ∧ φ ≤ π := by
    rw [hφ, show π / (4 * (d : ℝ)) = π / d / 4 by field_simp]
    constructor <;> linarith [hθm.1, hθm.2, div_pos hπ hd']
  rw [show ((θ / 2 - π / (4 * d) : ℝ) : ℂ) = (φ : ℂ) from rfl]
  have hR : 1 ≤ bandRadius u ∧ bandRadius u ≤ 2 := by
    rw [bandRadius]
    constructor <;> linarith [hu.1, hu.2]
  have hn : ‖(bandRadius u : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ = bandRadius u := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one,
      Real.norm_of_nonneg (by linarith)]
  rw [h.collar _ (by rw [hn]; linarith) (by rw [hn]; linarith), hn,
    bigonRim_ofReal_mul (by linarith), bigonRim_exp hφ0.1 hφ0.2, ← hdd]
  congr 2
  have hk : (D.sides i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 j.pos.ne'
  refine congrArg rimPoint ?_
  rw [hφ, hθ]
  field_simp
  ring

/-- The first edge of a new disc is in the segment of its band. -/
theorem IsBigonDisc.turnedCurve_first (h : IsBigonDisc D i b j j' c ε τ) (hne : j ≠ j') {u : ℝ}
    (hu : u ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    let w := turnedCurve ε (edgeSteps j j')
      ((rimPoint (π * (1 / 2) / edgeSteps j j') : ℂ), u)
    w.im = bandHeight ε u ∧ ‖w‖ ≤ bandRadius u := by
  obtain ⟨hd, hεd⟩ := h.small' hne
  set d := edgeSteps j j'
  set θ := π * (1 / 2) / (d : ℝ) with hθ
  have h1 : ((rimPoint θ : closedBall (0 : ℂ) 1) : ℂ) * bandTurn d = 1 := by
    rw [show ((rimPoint θ : closedBall (0 : ℂ) 1) : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) from
      Circle.coe_exp θ, bandTurn, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      show θ + -(π / (2 * d)) = 0 by rw [hθ]; field_simp; ring]
    simp
  obtain ⟨hη, -, -⟩ := bandAngle_spec hd h.pos hεd hu
  intro w
  rcases bandCurve_cases hd h.pos hεd (norm_one (α := ℂ)) hu with ⟨-, hi, hn⟩ | ⟨hn, -⟩
  · simp only [w, turnedCurve, h1]
    exact ⟨hi, hn⟩
  · exact absurd (by rw [Complex.arg_one, abs_zero]; linarith) hn

namespace IsBigonSplit

variable (hs : IsBigonSplit D i b j j' ε τ s s' M O O') (h : IsBigonDisc D i b j j' c ε τ)
  (hne : j ≠ j') (hX : IsPared P)
include hs h hne hX

/-- Each point of `P` in the middle is joined to the middle of an edge of the old disc. -/
theorem exists_edge_middle {x : X} (hx : x ∈ P ∩ M) :
    ∃ l, x ∈ connectedComponentIn (P ∩ M) (D.side i b (D.edgePoint i l)) := by
  have := hX.t2Space
  have e := hs.inter_middle_eq h hne hX
  rw [e] at hx ⊢
  rcases hx with hx | hx
  · obtain ⟨l, hl⟩ := mem_iUnion.1 hx
    exact ⟨l, (isClosed_isPreconnected_edgePiece c l).2.subset_connectedComponentIn
      (side_edgePoint_mem_edgePiece h.pos_c l)
      (subset_union_of_subset_left (subset_iUnion _ l) _) hl⟩
  · exact ⟨j, h.isClosed_isPreconnected_stripPiece.2.subset_connectedComponentIn
      (h.side_edgePoint_mem_stripPiece hne).1 subset_union_right hx⟩

/-- In the middle two edges have one face when they are equal or those of the bigon. -/
theorem component_middle_eq_iff (l l' : Fin (D.sides i)) :
    connectedComponentIn (P ∩ M) (D.side i b (D.edgePoint i l)) =
        connectedComponentIn (P ∩ M) (D.side i b (D.edgePoint i l')) ↔
      l = l' ∨ (l = j ∧ l' = j') ∨ (l = j' ∧ l' = j) := by
  have := hX.t2Space
  have e := hs.inter_middle_eq h hne hX
  have hmem : ∀ l, D.side i b (D.edgePoint i l) ∈ P ∩ M := fun l =>
    e ▸ Or.inl (mem_iUnion.2 ⟨l, side_edgePoint_mem_edgePiece h.pos_c l⟩)
  -- an edge outside the bigon has a piece of its own
  have hown : ∀ l, l ≠ j → l ≠ j' →
      connectedComponentIn (P ∩ M) (D.side i b (D.edgePoint i l)) = middleEdgePiece D i b c l := by
    intro l hl hl'
    have hdisj : ∀ l', l' ≠ l → Disjoint (middleEdgePiece D i b c l) (middleEdgePiece D i b c l') := by
      intro l' hll
      refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqe⟩
      refine hll (eq_of_mem_edgeArc hq.1 ?_)
      dsimp only at hqe
      rw [(congrArg Prod.fst ((D.isOpenEmbedding_slab i).injective hqe) :)]
      exact hp.1
    have hstrip : Disjoint (middleEdgePiece D i b c l) (stripPiece τ ε) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨⟨z, t⟩, ⟨hz, ht1, ht2⟩, rfl⟩ ⟨w, ⟨hw, him⟩, hwe⟩
      have hc := h.pos_c
      norm_num [bandRadius] at ht2
      obtain ⟨v, hvn, hvr, hve⟩ := h.exists_collar_eq hne (edgeArc_subset_edges i l hz).1 (t := t)
        ⟨ht1, by linarith⟩
      have hq : (t - 1) / c ≤ 7 / 16 := by rw [div_le_iff₀ hc]; linarith
      have hq0 : 0 ≤ (t - 1) / c := div_nonneg (by linarith) hc.le
      have hvw : v = w := h.injOn (mem_closedBall_zero_iff.2 (by linarith))
        (mem_closedBall_zero_iff.2 hw) (hve.trans hwe.symm)
      subst hvw
      have := h.bigonRim_mem_edgeArc hne (by linarith) him
      rw [hvr] at this
      rcases this with h' | h'
      · exact hl (eq_of_mem_edgeArc hz h')
      · exact hl' (eq_of_mem_edgeArc hz h')
    obtain ⟨hc1, hp1⟩ := isClosed_isPreconnected_edgePiece (D := D) (b := b) c l
    have hL : IsClosed ((⋃ l' ∈ {l' | l' ≠ l}, middleEdgePiece D i b c l') ∪ stripPiece τ ε) :=
      ((Set.toFinite _).isClosed_biUnion fun l' _ => (isClosed_isPreconnected_edgePiece c l').1
        ).union h.isClosed_isPreconnected_stripPiece.1
    have hsub : middleEdgePiece D i b c l ⊆ P ∩ M :=
      e ▸ subset_union_of_subset_left (subset_iUnion _ l) _
    refine connectedComponentIn_eq_piece hsub hp1 hc1 ?_ (side_edgePoint_mem_edgePiece h.pos_c l)
    intro y hy
    have hyL : y ∉ (⋃ l' ∈ {l' | l' ≠ l}, middleEdgePiece D i b c l') ∪ stripPiece τ ε := by
      rintro (hyL | hyL)
      · obtain ⟨l', hll, hl''⟩ := mem_iUnion₂.1 hyL
        exact disjoint_left.1 (hdisj l' hll) hy hl''
      · exact disjoint_left.1 hstrip hy hyL
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hL.isOpen_compl.mem_nhds hyL)] with x hx hxL
    rw [e] at hx
    rcases hx with hx | hx
    · obtain ⟨l', hl''⟩ := mem_iUnion.1 hx
      by_contra hne'
      exact hxL (Or.inl (mem_biUnion (fun h : l' = l => hne' (h ▸ hl'')) hl''))
    · exact absurd (Or.inr hx) hxL
  constructor
  · intro he
    have key : ∀ l l', connectedComponentIn (P ∩ M) (D.side i b (D.edgePoint i l)) =
        connectedComponentIn (P ∩ M) (D.side i b (D.edgePoint i l')) →
        l ≠ j → l ≠ j' → l = l' := by
      intro l l' he hl hl'
      have hin : D.side i b (D.edgePoint i l') ∈ middleEdgePiece D i b c l := by
        rw [← hown l hl hl', he]
        exact mem_connectedComponentIn (hmem l')
      obtain ⟨p, hp, hpe⟩ := hin
      refine eq_of_mem_edgeArc hp.1 ?_
      rw [show p.1 = D.edgePoint i l' from congrArg Prod.fst
        ((D.isOpenEmbedding_slab i).injective hpe)]
      exact edgePoint_mem_edgeArc i l'
    by_cases hl : l = j ∨ l = j'
    · by_cases hl' : l' = j ∨ l' = j'
      · rcases hl with rfl | rfl <;> rcases hl' with rfl | rfl <;> simp
      · push Not at hl'
        exact Or.inl (key l' l he.symm hl'.1 hl'.2).symm
    · push Not at hl
      exact Or.inl (key l l' he hl.1 hl.2)
  · have hjj : connectedComponentIn (P ∩ M) (D.side i b (D.edgePoint i j)) =
        connectedComponentIn (P ∩ M) (D.side i b (D.edgePoint i j')) :=
      connectedComponentIn_eq (h.isClosed_isPreconnected_stripPiece.2.subset_connectedComponentIn
        (h.side_edgePoint_mem_stripPiece hne).1 (e ▸ subset_union_right)
        (h.side_edgePoint_mem_stripPiece hne).2)
    rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [rfl, hjj, hjj.symm]

/-- An edge of a new disc lies in the face of the old edge that it follows. -/
theorem fst_mem_component (l : ℕ) (hl : l < edgeSteps j j') (l' : Fin (D.sides i))
    (hl' : (l' : ℕ) = ((j : ℕ) + l) % D.sides i) :
    s (rimPoint (π * (2 * (l : ℝ) + 1 / 2) / edgeSteps j j'), height (!b)) ∈
      connectedComponentIn (P ∩ M) (D.side i b (D.edgePoint i l')) := by
  have := hX.t2Space
  have e := hs.inter_middle_eq h hne hX
  obtain ⟨u, hu, hsu, hut⟩ := hs.rim_fst
    (rimPoint (π * (2 * (l : ℝ) + 1 / 2) / edgeSteps j j'), height (!b)) (norm_rimPoint _)
  obtain rfl : u = 1 / 4 := by
    rw [hut (by cases b <;> simp [height])]
    cases b <;> norm_num [height]
  rw [hsu]
  dsimp only
  rcases Nat.eq_zero_or_pos l with rfl | hlpos
  · obtain rfl : l' = j := Fin.ext (by simpa [Nat.mod_eq_of_lt j.isLt] using hl')
    rw [Nat.cast_zero, mul_zero, zero_add]
    obtain ⟨hi, hn⟩ := h.turnedCurve_first hne hu
    refine h.isClosed_isPreconnected_stripPiece.2.subset_connectedComponentIn
      (h.side_edgePoint_mem_stripPiece hne).1 (e ▸ subset_union_right)
      ⟨_, ⟨hn.trans (by norm_num [bandRadius]), ?_⟩, rfl⟩
    rw [hi, abs_of_nonneg (by rw [bandHeight]; nlinarith [h.pos])]
  · have h1 : (1 : ℝ) ≤ l := Nat.one_le_cast.2 hlpos
    have h2 : (l : ℝ) + 1 ≤ edgeSteps j j' := by exact_mod_cast hl
    rw [h.turnedCurve_eq_slab hne hu ⟨by linarith, by linarith⟩, ← add_assoc, ← mul_add,
      ← Nat.cast_add, rimPoint_add_mod j.pos, ← hl']
    have hc := h.pos_c
    exact (isClosed_isPreconnected_edgePiece c l').2.subset_connectedComponentIn
      (side_edgePoint_mem_edgePiece hc l')
      (e ▸ subset_union_of_subset_left (subset_iUnion _ l') _)
      ⟨(D.edgePoint i l', 1 + (2 - bandRadius (1 / 4)) * c),
        ⟨edgePoint_mem_edgeArc i l', by norm_num [bandRadius]; linarith, le_rfl⟩, rfl⟩

end IsBigonSplit

end SkeinStructure.Guts.DiscSystem

end

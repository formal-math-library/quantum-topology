/-
A compression along a bigon makes no monogon.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.NewSystem
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# No monogon after a compression

A gap beside a new disc is an old gap moved within the old slab, so it is not homotopic into `P`.
The two edges of a bigon are not neighbours: the straightened disc would carry the gap between
them into `P`.  So both new discs have two edges at least.

## Main results

* `SkeinStructure.Guts.DiscSystem.HasNoMonogon.not_homotopic_slab`.
* `SkeinStructure.Guts.DiscSystem.IsSplitSystem.hasNoMonogon`.
-/

open Set Metric Topology
open scoped Real unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- The rim points with a power in the upper half plane are on the edges. -/
theorem rimPoint_mem_edges {i : Fin m} {θ : ℝ} (n : ℕ)
    (h : θ * D.sides i - n * (2 * π) ∈ Icc 0 π) : rimPoint θ ∈ D.edges i := by
  refine ⟨norm_rimPoint θ, ?_⟩
  have e : ((rimPoint θ : closedBall (0 : ℂ) 1) : ℂ) ^ D.sides i =
      Circle.exp (θ * D.sides i - n * (2 * π)) := by
    simp only [rimPoint]
    rw [← Circle.coe_pow, ← Circle.exp_nsmul, nsmul_eq_mul, Circle.exp_eq_exp.2 ⟨(n : ℕ), ?_⟩]
    push_cast
    ring
  rw [e, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2

/-- A gap pushed along its slab is not homotopic into `P` either. -/
theorem HasNoMonogon.not_homotopic_slab (hN : D.HasNoMonogon) (i : Fin m) (b : Bool)
    (l : Fin (D.sides i)) {T : ℝ} {x y : X} (γ δ : Path x y)
    (hγ : ∀ t, γ t = D.slab i (D.gapArc i l t, height b * T)) (hδ : ∀ t, δ t ∈ P) :
    ¬ γ.Homotopic δ := by
  intro hom
  let Φ : C(ℝ × ℝ, X) :=
    ⟨fun p => D.slab i (rimPoint (π * (2 * (l : ℕ) + 1 + p.2) / D.sides i), height b * p.1),
      (D.isOpenEmbedding_slab i).continuous.comp
        ((continuous_rimPoint.comp (by fun_prop)).prodMk (by fun_prop))⟩
  have hΦ : ∀ (a : ℝ) (t : I), Φ (a, (t : ℝ)) = D.slab i (D.gapArc i l t, height b * a) :=
    fun a t => rfl
  obtain rfl : x = Φ (T, ((0 : I) : ℝ)) := γ.source.symm.trans ((hγ 0).trans (hΦ T 0).symm)
  obtain rfl : y = Φ (T, ((1 : I) : ℝ)) := γ.target.symm.trans ((hγ 1).trans (hΦ T 1).symm)
  -- straight paths in the parameters
  let g : Path ((T, ((0 : I) : ℝ)) : ℝ × ℝ) (T, ((1 : I) : ℝ)) :=
    ⟨⟨fun t => (T, (t : ℝ)), by fun_prop⟩, rfl, rfl⟩
  let g₀ : Path ((1, ((0 : I) : ℝ)) : ℝ × ℝ) (1, ((1 : I) : ℝ)) :=
    ⟨⟨fun t => (1, (t : ℝ)), by fun_prop⟩, rfl, rfl⟩
  let e : ∀ a : I, Path ((1, (a : ℝ)) : ℝ × ℝ) (T, (a : ℝ)) := fun a =>
    ⟨⟨fun t => ((1 - (t : ℝ)) * 1 + (t : ℝ) * T, (a : ℝ)), by fun_prop⟩, by simp, by simp⟩
  have hg : γ = g.map Φ.continuous := Path.ext (funext fun t => (hγ t).trans (hΦ T t).symm)
  have heP : ∀ a : I, D.gapArc i l a ∈ D.edges i →
      ∀ t, (e a).map Φ.continuous t ∈ P := fun a ha t =>
    (D.slab_mem_iff i (D.gapArc i l a, height b * ((1 - (t : ℝ)) * 1 + (t : ℝ) * T))).2 ha
  have hend : ∀ a : I, Φ (T, (a : ℝ)) ∈ P → D.gapArc i l a ∈ D.edges i := fun a ha =>
    (D.slab_mem_iff i (D.gapArc i l a, height b * T)).1 ha
  have h0 := hend 0 (δ.source ▸ hδ 0)
  have h1 := hend 1 (δ.target ▸ hδ 1)
  refine hN.not_homotopic i b l (g₀.map Φ.continuous)
    (((e 0).map Φ.continuous).trans (δ.trans ((e 1).map Φ.continuous).symm))
    (fun t => (hΦ 1 t).trans (by simp [side])) (fun t => ?_) ?_
  · have hr : range (((e 0).map Φ.continuous).trans (δ.trans ((e 1).map Φ.continuous).symm)) ⊆
        P := by
      rw [Path.trans_range, Path.trans_range, Path.symm_range]
      exact union_subset (range_subset_iff.2 (heP 0 h0))
        (union_subset (range_subset_iff.2 hδ) (range_subset_iff.2 (heP 1 h1)))
    exact hr (mem_range_self t)
  · have h := (SimplyConnectedSpace.paths_homotopic g₀ ((e 0).trans (g.trans (e 1).symm))).map Φ
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm, ← hg] at h
    exact h.trans ((Path.Homotopic.refl _).hcomp (hom.hcomp (Path.Homotopic.refl _)))

variable {i : Fin m} {b : Bool} {j j' : Fin (D.sides i)} {c ε : ℝ} {τ : ℂ → X}
  {s s' : closedBall (0 : ℂ) 1 × ℝ → X} {M O O' : Set X}

/-- The edges of a bigon are not neighbours, as there is no monogon. -/
theorem IsBigonDisc.two_le_edgeSteps (h : IsBigonDisc D i b j j' c ε τ) (hne : j ≠ j')
    (hN : D.HasNoMonogon) : 2 ≤ edgeSteps j j' := by
  obtain ⟨-, hpos, hj'⟩ := edgeSteps_add hne
  by_contra hlt
  have hd : edgeSteps j j' = 1 := by omega
  let w : ℝ → ℂ := fun φ => ((2 : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hn : ∀ φ, ‖w φ‖ = 2 := fun φ => by
    simp [w, Complex.norm_exp_ofReal_mul_I]
  have hval : ∀ φ ∈ Icc 0 π, τ (w φ) =
      D.side i b (rimPoint (π * (2 * (j : ℕ) + 1 / 2) / D.sides i + 2 * φ / D.sides i)) := by
    intro φ hφ
    rw [h.collar _ (by rw [hn]; norm_num) (hn φ).le, hn, bigonRim_ofReal_mul two_pos,
      bigonRim_exp hφ.1 hφ.2, hd]
    simp [side]
  -- paths in the straightened disc
  let τ' : C(closedBall (0 : ℂ) 2, X) := ⟨_, h.continuousOn.domRestrict⟩
  let pt : ℝ → closedBall (0 : ℂ) 2 := fun φ => ⟨w φ, mem_closedBall_zero_iff.2 (hn φ).le⟩
  have hpt : Continuous pt := Continuous.subtype_mk (by fun_prop) _
  let arc : ∀ a a' : ℝ, Path (pt a) (pt a') := fun a a' =>
    ⟨⟨fun t => pt ((1 - (t : ℝ)) * a + (t : ℝ) * a'), hpt.comp (by fun_prop)⟩, by simp, by simp⟩
  let sw : I → closedBall (0 : ℂ) 2 := fun t => ⟨((2 - 4 * (t : ℝ) : ℝ) : ℂ), by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [t.2.1, t.2.2]⟩
  let seg : Path (pt 0) (pt π) :=
    ⟨⟨sw, Continuous.subtype_mk (by fun_prop) _⟩,
      Subtype.ext (show ((2 - 4 * ((0 : I) : ℝ) : ℝ) : ℂ) = w 0 by simp [w]),
      Subtype.ext (show ((2 - 4 * ((1 : I) : ℝ) : ℝ) : ℂ) = w π by
        simp [w, Complex.exp_pi_mul_I]; norm_num)⟩
  have hπ := Real.pi_pos
  have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
  have hedge : ∀ φ ∈ Icc 0 π, (φ ≤ π / 4 ∨ 3 * π / 4 ≤ φ) → τ (w φ) ∈ P := by
    intro φ hφ hor
    rw [hval φ hφ]
    refine (side_mem b ?_).1
    rcases hor with hle | hle
    · refine rimPoint_mem_edges (j : ℕ) ?_
      field_simp
      constructor <;> linarith [hφ.1]
    · refine rimPoint_mem_edges ((j : ℕ) + 1) ?_
      push_cast
      field_simp
      constructor <;> linarith [hφ.2]
  have hmem : ∀ a a' : ℝ, a ∈ Icc 0 π → a' ∈ Icc 0 π →
      ((a ≤ π / 4 ∧ a' ≤ π / 4) ∨ (3 * π / 4 ≤ a ∧ 3 * π / 4 ≤ a')) →
      ∀ t, (arc a a').map τ'.continuous t ∈ P := by
    intro a a' ha ha' hor t
    have h0 := t.2.1
    have h1 := t.2.2
    refine hedge ((1 - (t : ℝ)) * a + (t : ℝ) * a') ((convex_Icc 0 π).segment_subset ha ha'
      ⟨1 - (t : ℝ), t, by linarith, h0, by ring, by simp⟩) (hor.imp (fun h => ?_) fun h => ?_)
    · nlinarith [h.1, h.2]
    · nlinarith [h.1, h.2]
  have hseg : ∀ t, seg.map τ'.continuous t ∈ P := fun t =>
    (connectedComponentIn_subset _ _ (h.strip ((2 - 4 * (t : ℝ) : ℝ) : ℂ) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [t.2.1, t.2.2]) (by simpa using h.pos.le))).1
  let γ := (arc (π / 4) (3 * π / 4)).map τ'.continuous
  refine hN.not_homotopic i b j γ
    ((((arc (π / 4) 0).map τ'.continuous).trans (seg.map τ'.continuous)).trans
      ((arc π (3 * π / 4)).map τ'.continuous)) (fun t => ?_) (fun t => ?_) ?_
  · show τ (w ((1 - (t : ℝ)) * (π / 4) + (t : ℝ) * (3 * π / 4))) = _
    rw [hval _ ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩]
    congr 1
    show rimPoint _ = rimPoint (π * (2 * (j : ℕ) + 1 + (t : ℝ)) / D.sides i)
    congr 1
    field_simp
    ring
  · have hr : range ((((arc (π / 4) 0).map τ'.continuous).trans (seg.map τ'.continuous)).trans
        ((arc π (3 * π / 4)).map τ'.continuous)) ⊆ P := by
      rw [Path.trans_range, Path.trans_range]
      refine union_subset (union_subset (range_subset_iff.2 (hmem _ _ ?_ ?_ ?_))
        (range_subset_iff.2 hseg)) (range_subset_iff.2 (hmem _ _ ?_ ?_ ?_))
      all_goals first
        | exact ⟨by linarith, by linarith⟩
        | exact Or.inl ⟨le_rfl, by linarith⟩
        | exact Or.inr ⟨by linarith, le_rfl⟩
    exact hr (mem_range_self t)
  · have : ContractibleSpace (closedBall (0 : ℂ) 2) :=
      (convex_closedBall 0 2).contractibleSpace ⟨0, by simp⟩
    rw [← Path.map_trans, ← Path.map_trans]
    exact (SimplyConnectedSpace.paths_homotopic _ _).map τ'

/-- Beside a new disc a gap is an old gap in the old slab. -/
theorem IsBigonSplit.exists_gap_fst (hs : IsBigonSplit D i b j j' ε τ s s' M O O')
    (h : IsBigonDisc D i b j j' c ε τ) (hne : j ≠ j') (l : ℕ) (hl : l < edgeSteps j j')
    (a : Bool) :
    ∃ T, ∀ t : I, s (rimPoint (π * (2 * (l : ℝ) + 1 + (t : ℝ)) / edgeSteps j j'),
        height a) =
      D.slab i (D.gapArc i ⟨((j : ℕ) + l) % D.sides i, Nat.mod_lt _ j.pos⟩ t, height b * T) := by
  have hv : height (!b) * height a / 4 ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    cases a <;> cases b <;> norm_num [height]
  refine ⟨1 + (2 - bandRadius (height (!b) * height a / 4)) * c, fun t => ?_⟩
  obtain ⟨u, hu, hsu, hut⟩ := hs.rim_fst
    (rimPoint (π * (2 * (l : ℝ) + 1 + (t : ℝ)) / edgeSteps j j'), height a) (norm_rimPoint _)
  obtain rfl : u = height (!b) * height a / 4 := hut (by cases a <;> norm_num [height])
  rw [hsu]
  dsimp only
  have h2 : (l : ℝ) + 1 ≤ edgeSteps j j' := by exact_mod_cast hl
  rw [h.turnedCurve_eq_slab hne hv ⟨by linarith [(l.cast_nonneg : (0 : ℝ) ≤ l), t.2.1],
    by linarith [t.2.2]⟩]
  congr 2
  rw [show 2 * ((j : ℕ) : ℝ) + (2 * (l : ℝ) + 1 + (t : ℝ)) =
    2 * (((j : ℕ) + l : ℕ) : ℝ) + (1 + (t : ℝ)) by push_cast; ring,
    rimPoint_add_mod j.pos, ← add_assoc]
  rfl

/-- **A compression makes no monogon.** -/
theorem IsSplitSystem.hasNoMonogon {D' : DiscSystem P (m + 1)}
    (hD : IsSplitSystem D i j j' s s' D') (hs : IsBigonSplit D i b j j' ε τ s s' M O O')
    (h : IsBigonDisc D i b j j' c ε τ) (hne : j ≠ j')
    (hface : D.edgeFace i b j = D.edgeFace i b j') (hN : D.HasNoMonogon) : D'.HasNoMonogon := by
  have h' := h.neg hne hface
  have hgap : ∀ (a : Fin (m + 1)) (e : Fin (D'.sides a)) (t : I), D'.gapArc a e t =
      rimPoint (π * (2 * ((e : ℕ) : ℝ) + 1 + (t : ℝ)) / D'.sides a) := fun a e t => rfl
  constructor
  · intro a
    induction a using Fin.lastCases with
    | last => rw [hD.sides_snd]; exact h'.two_le_edgeSteps hne.symm hN
    | cast l =>
      rcases eq_or_ne l i with rfl | hl
      · rw [hD.sides_fst]; exact h.two_le_edgeSteps hne hN
      · rw [hD.sides_old l hl]; exact hN.two_le_sides l
  · intro a c' e x y γ δ hγ hδ
    induction a using Fin.lastCases with
    | last =>
      obtain ⟨T, hTe⟩ := hs.swap.exists_gap_fst h' hne.symm e
        (e.2.trans_eq hD.sides_snd) c'
      refine hN.not_homotopic_slab i b ⟨((j' : ℕ) + e) % D.sides i, Nat.mod_lt _ j.pos⟩ (T := T)
        γ δ (fun t => ?_) hδ
      rw [hγ t, hD.side_snd, hgap, show (D'.sides (Fin.last m) : ℝ) = edgeSteps j' j by
        rw [hD.sides_snd], hTe t]
    | cast l =>
      rcases eq_or_ne l i with rfl | hl
      · obtain ⟨T, hTe⟩ := hs.exists_gap_fst h hne e (e.2.trans_eq hD.sides_fst) c'
        refine hN.not_homotopic_slab l b ⟨((j : ℕ) + e) % D.sides l, Nat.mod_lt _ j.pos⟩ (T := T)
          γ δ (fun t => ?_) hδ
        rw [hγ t, hD.side_fst, hgap, show (D'.sides l.castSucc : ℝ) = edgeSteps j j' by
          rw [hD.sides_fst], hTe t]
      · refine hN.not_homotopic l c' ⟨e, e.2.trans_eq (hD.sides_old l hl)⟩ γ δ (fun t => ?_) hδ
        rw [hγ t, hD.side_old hl]
        refine congrArg (D.side l c') ?_
        rw [hgap, show (D'.sides l.castSucc : ℝ) = D.sides l by rw [hD.sides_old l hl]]
        rfl

end SkeinStructure.Guts.DiscSystem

end

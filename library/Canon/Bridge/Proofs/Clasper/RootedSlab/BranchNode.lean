/-
The isotopy at a node which squeezes two pictures of branches into the chart of the root.
-/
import Canon.Bridge.Proofs.Clasper.RootedSlab.BranchPicture
import Canon.Lemmas.Clasper.RootedSlab.NodeChart
import Canon.Lemmas.Clasper.RootedSlab.NodeRegions
import Canon.Lemmas.Clasper.RootedSlab.PlanarLift
import Canon.Lemmas.Clasper.RootedSlab.SideTree
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Clasper.TreeSurgery.Tame

/-!
# Squeezing at a node

Two pictures of branches at the places of one node combine, through the chart of the edge into the
node and an isotopy of the plane in a layer, into an isotopy supported beyond that edge.  It takes
the tubes of the whole branch and the lines through its disk-leaves to the squeezed position in
the chart of the root.

## Main results

* `Clasper.TreeSurgery.PlaceSystem.exists_branchTube_compact`: a moved tube sweeps a compact set.
* `Clasper.TreeSurgery.PlaceSystem.exists_nodeIsotopy`: the isotopy at a node.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology

namespace Clasper.TreeSurgery.PlaceSystem

open RootedSlab (band slotContent)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {ι V : Type*}
  {S : PlaceSystem o ι V}

/-- A solid torus moved into the chart of a place by an isotopy sweeps a compact set there, in
heights at most `95/100` if its open part does. -/
theorem exists_branchTube_compact {x y : ι} {Ψ : SupportedIsotopy I M} {τ : ℝ × ℂ → ℝ × ℂ}
    (hτ : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → τ (t, w) ∈ diskLeafDomain ∧
      Ψ.toFun 1 (S.chart y (stdTube (t, w))) = S.chart x (τ (t, w))) :
    ∃ K, IsCompact K ∧ (∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → τ (t, w) ∈ K) ∧
      (∀ q ∈ K, ∃ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 ∧ τ (t, w) = q) ∧
      ((∀ (t : ℝ) (w : ℂ), ‖w‖ < 1 → |(τ (t, w)).1| ≤ 95 / 100) →
        ∀ q ∈ K, |q.1| ≤ 95 / 100) := by
  set A : Set (ℝ × ℂ) := univ ×ˢ closedBall (0 : ℂ) 1 with hA
  set g : ℝ × ℂ → ℝ × ℂ :=
    fun p => invFunOn (S.chart x) diskLeafDomain (Ψ.toFun 1 (S.chart y (stdTube p))) with hg
  have hgτ : EqOn g τ A := fun p hp => by
    obtain ⟨h1, h2⟩ := hτ p.1 p.2 (by simpa using hp.2)
    rw [hg]
    simp only [Prod.mk.eta] at h1 h2 ⊢
    rw [h2]
    exact (S.injOn_chart x).leftInvOn_invFunOn h1
  have hstd : ∀ p ∈ A, stdTube p ∈ diskLeafDomain := fun p hp =>
    endCylinder_subset_diskLeafDomain
      (stdTube_mem_endCylinder p.1 ((show ‖p.2‖ ≤ 1 by simpa using hp.2).trans (by norm_num)))
  have hgc : ∀ p ∈ A, ContinuousAt g p := fun p hp => by
    obtain ⟨h1, h2⟩ := hτ p.1 p.2 (by simpa using hp.2)
    simp only [Prod.mk.eta] at h1 h2
    have hinv : ContinuousAt (invFunOn (S.chart x) diskLeafDomain) (S.chart x (τ p)) :=
      (SupportedIsotopy.contMDiffAt_invFunOn (I := I) (J := 𝓘(ℝ, ℝ × ℂ)) isOpen_diskLeafDomain
        (fun _ _ => BoundarylessManifold.isInteriorPoint) (S.contMDiffOn_chart x)
        (S.injOn_chart x) (fun q hq => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt
          (S.preservesAt_chart x q hq)) h1).continuousAt
    rw [← h2] at hinv
    have hchart : ContinuousAt (S.chart y) (stdTube p) :=
      ((S.contMDiffOn_chart y).contMDiffAt
        (isOpen_diskLeafDomain.mem_nhds (hstd p hp))).continuousAt
    have h3 : ContinuousAt (fun p => Ψ.toFun 1 (S.chart y (stdTube p))) p :=
      (Ψ.contMDiff 1).continuous.continuousAt.comp'
        (hchart.comp' contDiff_stdTube.continuous.continuousAt)
    exact ContinuousAt.comp' (f := fun p => Ψ.toFun 1 (S.chart y (stdTube p))) hinv h3
  have hgon : ContinuousOn g A := fun p hp => (hgc p hp).continuousWithinAt
  set K : Set (ℝ × ℂ) := g '' (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1) with hK
  refine ⟨K, (isCompact_Icc.prod (isCompact_closedBall 0 1)).image_of_continuousOn
    (hgon.mono (prod_mono (subset_univ _) subset_rfl)), fun t w hw => ?_, ?_, fun hlt => ?_⟩
  · have hw' : w ∈ closedBall (0 : ℂ) 1 := by simpa using hw
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    refine ⟨(t - ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi), w), ⟨⟨?_, ?_⟩, hw'⟩, ?_⟩
    · have := Int.floor_le (t / (2 * Real.pi))
      rw [le_div_iff₀ hpi] at this
      show 0 ≤ t - ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi)
      linarith
    · have := Int.lt_floor_add_one (t / (2 * Real.pi))
      rw [div_lt_iff₀ hpi] at this
      show t - ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi) ≤ 2 * Real.pi
      linarith
    · rw [← hgτ (show (t, w) ∈ A from ⟨mem_univ _, hw'⟩), hg]
      simp only [stdTube_congr (Real.cos_sub_int_mul_two_pi t _)
        (Real.sin_sub_int_mul_two_pi t _) w]
  · rintro q ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    exact ⟨t, w, by simpa using hw, (hgτ ⟨mem_univ _, hw⟩).symm⟩
  · rintro q ⟨p, hp, rfl⟩
    have hcl : p ∈ closure ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1) := by
      rw [closure_prod_eq, closure_univ, closure_ball (0 : ℂ) one_ne_zero]
      exact ⟨mem_univ _, hp.2⟩
    have hmem := (hgc p ⟨mem_univ _, hp.2⟩).continuousWithinAt.mem_closure_image hcl
    refine closure_minimal ?_ (isClosed_le continuous_fst.abs continuous_const) hmem
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    rw [mem_ofPred_eq, hgτ ⟨mem_univ _, ball_subset_closedBall hw⟩]
    exact hlt t w (by simpa using hw)

omit [CompleteSpace E] [IsManifold I ∞ M] in
/-- A point of the chart of a place at a constituent outside a side lies in the charts of that
side only in the overlap box of the edge into it. -/
theorem exists_overlap_of_mem_sideRegion {y w : ι} {q : ℝ × ℂ} (hy : S.con y ∉ S.side w)
    (hq : q ∈ diskLeafDomain) (h : S.chart y q ∈ S.sideRegion w) :
    S.con y = S.con w ∧ ∃ r ∈ stdOverlap, slotRot (S.slot y) q = slotRot (S.slot w) r := by
  obtain ⟨y', hy', q', hq', e⟩ := mem_iUnion₂.1 h
  obtain ⟨z, hz, hz', r, hr, e1, -⟩ := S.exists_edge_of_chart_eq (x := y) (y := y')
    (fun e0 => hy (by rw [e0]; exact hy')) hq hq' e.symm
  obtain rfl := eq_of_edge_into_side (x := w) (z := z) (by rw [hz]; exact hy)
    (by rw [hz']; exact hy')
  exact ⟨hz.symm, r, hr, e1⟩

omit [CompleteSpace E] [IsManifold I ∞ M] in
/-- The parts of the manifold beyond two edges at one constituent are disjoint. -/
theorem disjoint_sideRegion {a b : ι} (h : S.con a = S.con b) (hne : a ≠ b) :
    Disjoint (S.sideRegion a) (S.sideRegion b) := by
  refine disjoint_left.2 fun p ha hb => ?_
  obtain ⟨y, hy, q, hq, rfl⟩ := mem_iUnion₂.1 ha
  obtain ⟨e, -⟩ := exists_overlap_of_mem_sideRegion
    (disjoint_left.1 (disjoint_side h hne) hy) hq hb
  exact S.con_notMem_side a (show S.con a ∈ S.side a by rw [h, ← e]; exact hy)

variable [T2Space M]

/-- **The isotopy at a node.**  Two pictures of branches at the places `pl 1` and `pl 2` of the
node at the far end of the edge at `x`, a positive squeeze `σ` of the plane as at a node and its
isotopies combine to an isotopy supported beyond the edge at `x`.  It fixes the tube at `x`, takes
the tube at `pl 0` and the moved tubes of the branches to their flipped, turned and squeezed
places, and the lines of the chart of `x` in the heights less than `96/100` come from the lines of
that chart and from those of the branches. -/
theorem exists_nodeIsotopy {L : Set M} {F : ι → Finset ℂ}
    {x : ι} (hF : ∀ ζ ∈ F x, ‖ζ‖ < 1 / 2) (hfree : ∀ y, S.IsFree univ y ∨ F y = ∅)
    (hL : ∀ y, ∀ q ∈ diskLeafDomain, S.chart y q ∈ L ↔ q.2 ∈ F y)
    {pl : Fin 3 → ι} (h : S.IsNodePlaces pl) (h0 : pl 0 = S.partner x)
    {σ : ℂ → ℂ}
    (hσband : MapsTo σ RootedSlab.nodeContent band)
    (hσiso : ∀ C : Set ℂ, IsCompact C → C ⊆ RootedSlab.nodeContent →
      ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℂ) ℂ, ψ.support ⊆ RootedSlab.nodePlane ∧
        (∀ z : ℂ, z.re ≤ 306 / 100 → ψ.toFun 1 z = z) ∧ EqOn (ψ.toFun 1) σ C)
    [Finite ι]
    {τa : S.branch (pl 1) → ℝ × ℂ → ℝ × ℂ} {Za : Set ℂ} {Ψa : SupportedIsotopy I M}
    (hra : τa ⟨pl 1, S.self_mem_branch _⟩ = stdTube)
    (hba : ∀ y, y ≠ ⟨pl 1, S.self_mem_branch _⟩ →
      ∀ t (w : ℂ), ‖w‖ ≤ 1 → (τa y (t, w)).2 ∈ band)
    (hla : ∀ y t (w : ℂ), ‖w‖ < 1 → |(τa y (t, w)).1| ≤ 95 / 100)
    (hZa : Za.Finite) (hZab : Za ⊆ band) (hΨa : Ψa.support ⊆ S.sideRegion (pl 1))
    (hta : ∀ (y : S.branch (pl 1)) (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → τa y (t, w) ∈ diskLeafDomain ∧
      Ψa.toFun 1 (S.chart y (stdTube (t, w))) = S.chart (pl 1) (τa y (t, w)))
    (hca : ∀ q ∈ diskLeafDomain, |q.1| < 96 / 100 →
      (Ψa.invFun 1 (S.chart (pl 1) q) ∈ L ↔ q.2 ∈ Za ∪ (F (pl 1) : Set ℂ)))
    {τb : S.branch (pl 2) → ℝ × ℂ → ℝ × ℂ} {Zb : Set ℂ} {Ψb : SupportedIsotopy I M}
    (hrb : τb ⟨pl 2, S.self_mem_branch _⟩ = stdTube)
    (hbb : ∀ y, y ≠ ⟨pl 2, S.self_mem_branch _⟩ →
      ∀ t (w : ℂ), ‖w‖ ≤ 1 → (τb y (t, w)).2 ∈ band)
    (hlb : ∀ y t (w : ℂ), ‖w‖ < 1 → |(τb y (t, w)).1| ≤ 95 / 100)
    (hZb : Zb.Finite) (hZbb : Zb ⊆ band) (hΨb : Ψb.support ⊆ S.sideRegion (pl 2))
    (htb : ∀ (y : S.branch (pl 2)) (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → τb y (t, w) ∈ diskLeafDomain ∧
      Ψb.toFun 1 (S.chart y (stdTube (t, w))) = S.chart (pl 2) (τb y (t, w)))
    (hcb : ∀ q ∈ diskLeafDomain, |q.1| < 96 / 100 →
      (Ψb.invFun 1 (S.chart (pl 2) q) ∈ L ↔ q.2 ∈ Zb ∪ (F (pl 2) : Set ℂ))) :
    let G : Fin 3 → ℝ × ℂ → ℝ × ℂ := fun k p =>
      ((stdFlip (S.twist x) (slotRot k p)).1, σ (stdFlip (S.twist x) (slotRot k p)).2)
    ∃ Ψ : SupportedIsotopy I M, Ψ.support ⊆ S.sideRegion x ∧
      (∀ t (w : ℂ), ‖w‖ ≤ 1 → stdTube (t, w) ∈ diskLeafDomain ∧
        Ψ.toFun 1 (S.chart x (stdTube (t, w))) = S.chart x (stdTube (t, w))) ∧
      (∀ t (w : ℂ), ‖w‖ ≤ 1 → G 0 (stdTube (t, w)) ∈ diskLeafDomain ∧
        Ψ.toFun 1 (S.chart (pl 0) (stdTube (t, w))) = S.chart x (G 0 (stdTube (t, w)))) ∧
      (∀ (y : S.branch (pl 1)) t (w : ℂ), ‖w‖ ≤ 1 → G 1 (τa y (t, w)) ∈ diskLeafDomain ∧
        Ψ.toFun 1 (S.chart y (stdTube (t, w))) = S.chart x (G 1 (τa y (t, w)))) ∧
      (∀ (y : S.branch (pl 2)) t (w : ℂ), ‖w‖ ≤ 1 → G 2 (τb y (t, w)) ∈ diskLeafDomain ∧
        Ψ.toFun 1 (S.chart y (stdTube (t, w))) = S.chart x (G 2 (τb y (t, w)))) ∧
      ∀ q ∈ diskLeafDomain, |q.1| < 96 / 100 → (Ψ.invFun 1 (S.chart x q) ∈ L ↔
        q.2 ∈ σ '' ((fun u => (stdFlip (S.twist x) (0, u)).2) ''
          ((fun v => slotDir 1 * v) '' Za ∪ (fun v => slotDir 2 * v) '' Zb)) ∪ (F x : Set ℂ)) := by
  intro G
  set tw := S.twist x with htw
  set J := S.nodeEdgeChart x pl with hJ
  obtain ⟨hJs, hJi, hJp⟩ := nodeEdgeChart_spec (x := x) h h0
  -- the places of the notion
  have hcon : ∀ k, S.con (pl k) = S.con (S.partner x) := fun k => by rw [(h k).1, h0]
  have hside : ∀ k, S.con (pl k) ∈ S.side x := fun k =>
    (hcon k).symm ▸ Relation.ReflTransGen.refl
  have hinj : ∀ {j k}, pl j = pl k → j = k := fun {j k} e => by
    have := congrArg S.slot e
    rw [(h j).2, (h k).2] at this
    exact add_left_cancel this
  have hsub : ∀ k : Fin 3, k ≠ 0 → S.sideRegion (pl k) ⊆ S.sideRegion x := fun k hk =>
    biUnion_subset_biUnion_left fun y hy =>
      (S.side_subset (hcon k) fun e => hk (hinj (h0.symm ▸ e))).subset hy
  have hF0 : ∀ k, F (pl k) = ∅ := fun k => by
    refine (hfree (pl k)).resolve_left fun hk => ?_
    have hne : ∀ k : Fin 3, k + 1 ≠ k := by decide
    exact hne k (hinj (hk.2 _ (mem_univ _) ((hcon _).trans (hcon k).symm)))
  have hbox : ∀ {k j : Fin 3} {r : ℝ × ℂ}, r ∈ diskLeafDomain →
      S.chart (pl k) r ∈ S.sideRegion (pl j) →
      ∃ r₀ ∈ stdOverlap, slotRot k r = slotRot j r₀ := fun {k j r} hr hm => by
    obtain ⟨-, r₀, hr₀, e⟩ := exists_overlap_of_mem_sideRegion
      (by rw [(hcon k).trans (hcon j).symm]; exact S.con_notMem_side _) hr hm
    rw [(h k).2, (h j).2, ← slotRot_add, ← slotRot_add] at e
    exact ⟨r₀, hr₀, slotRot_injective _ e⟩
  have hchild : ∀ {k : Fin 3}, k ≠ 0 → ∀ {r : ℝ × ℂ}, r ∈ diskLeafDomain →
      S.chart x r ∉ S.sideRegion (pl k) := fun {k} hk r hr hm => by
    have hc : S.con x ∉ S.side (pl k) := fun hc => S.con_notMem_side x
      ((S.side_subset (hcon k) fun e => hk (hinj (h0.symm ▸ e))).subset hc)
    exact S.con_partner_ne x ((hcon k).symm.trans
      (exists_overlap_of_mem_sideRegion hc hr hm).1.symm)
  have hdab : Disjoint (S.sideRegion (pl 1)) (S.sideRegion (pl 2)) :=
    disjoint_sideRegion ((hcon 1).trans (hcon 2).symm) fun e => absurd (hinj e) (by decide)
  -- the chart of the edge and the node
  have hJx : ∀ q ∈ diskLeafDomain, J q = S.chart x q := fun q hq => if_pos hq
  have hflip : ∀ p ∈ nodeDomain, stdFlip tw p ∈ stdFlip false '' nodeDomain := fun p hp =>
    ⟨turn tw p, turn_mem_nodeDomain tw hp, (stdFlip_eq_turn tw p).symm⟩
  have hJk : ∀ k, ∀ r ∈ diskLeafDomain, J (stdFlip tw (slotRot k r)) = S.chart (pl k) r :=
    fun k r hr => by
    rw [hJ, nodeEdgeChart_of_mem_flip h h0
      (hflip _ (slotRot_mem_nodeDomain_of_mem_diskLeafDomain k hr)), ← htw,
      stdFlip_stdFlip, nodeChart_slotRot h k hr]
  -- the compact part of the contents
  choose Ka hKa hKam hKa' hKal using fun y =>
    exists_branchTube_compact (τ := τa y) (fun t w => hta y t w)
  choose Kb hKb hKbm hKb' hKbl using fun y =>
    exists_branchTube_compact (τ := τb y) (fun t w => htb y t w)
  have hroot : ∀ t (w : ℂ), ‖w‖ ≤ 1 → (stdTube (t, w)).2 ∈ closedBall (1 : ℂ) (206 / 100) := by
    intro t w hw
    rw [mem_closedBall, dist_eq_norm]
    linarith [(tubeRegion_bounds (stdTube_mem_tubeRegion t (hw.trans (by norm_num)))).2.2]
  have hinA : ∀ y q, q ∈ Ka y → q.2 ∈ closedBall (1 : ℂ) (21 / 10) ∪ band := by
    intro y q hq
    obtain ⟨t, w, hw, rfl⟩ := hKa' y q hq
    by_cases hy : y = ⟨pl 1, S.self_mem_branch _⟩
    · rw [hy, hra]
      exact Or.inl (closedBall_subset_closedBall (by norm_num) (hroot t w hw))
    · exact Or.inr (hba y hy t w hw)
  have hinB : ∀ y q, q ∈ Kb y → q.2 ∈ closedBall (1 : ℂ) (21 / 10) ∪ band := by
    intro y q hq
    obtain ⟨t, w, hw, rfl⟩ := hKb' y q hq
    by_cases hy : y = ⟨pl 2, S.self_mem_branch _⟩
    · rw [hy, hrb]
      exact Or.inl (closedBall_subset_closedBall (by norm_num) (hroot t w hw))
    · exact Or.inr (hbb y hy t w hw)
  set Sa : Set ℂ := (⋃ y, Prod.snd '' Ka y) ∪ Za with hSa
  set Sb : Set ℂ := (⋃ y, Prod.snd '' Kb y) ∪ Zb with hSb
  set C₀ : Set ℂ := closedBall (1 : ℂ) (206 / 100) ∪ (fun v => slotDir 1 * v) '' Sa ∪
    (fun v => slotDir 2 * v) '' Sb with hC₀
  set flipC : ℂ → ℂ := fun u => (stdFlip tw (0, u)).2 with hflipC
  have hflipc : Continuous flipC := by
    rw [hflipC]
    cases tw
    · exact continuous_const.sub continuous_id
    · exact continuous_const.sub Complex.continuous_conj
  have hC₀c : IsCompact C₀ := by
    have hc : ∀ k : Fin 3, Continuous fun v : ℂ => slotDir k * v := fun k =>
      continuous_const.mul continuous_id
    exact ((isCompact_closedBall _ _).union
      (((isCompact_iUnion fun y => (hKa y).image continuous_snd).union hZa.isCompact).image
        (hc 1))).union
      (((isCompact_iUnion fun y => (hKb y).image continuous_snd).union hZb.isCompact).image (hc 2))
  have hC₀s : C₀ ⊆ slotContent := by
    rintro u ((hu | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩)
    · exact Or.inl (closedBall_subset_closedBall (by norm_num) hu)
    · refine Or.inr (mem_iUnion₂.2 ⟨1, Or.inl rfl, v, ?_, rfl⟩)
      rcases hv with hv | hv
      · obtain ⟨y, q, hq, rfl⟩ := mem_iUnion.1 hv
        exact hinA y q hq
      · exact Or.inr (hZab hv)
    · refine Or.inr (mem_iUnion₂.2 ⟨2, Or.inr rfl, v, ?_, rfl⟩)
      rcases hv with hv | hv
      · obtain ⟨y, q, hq, rfl⟩ := mem_iUnion.1 hv
        exact hinB y q hq
      · exact Or.inr (hZbb hv)
  obtain ⟨ψ, hψs, hψid, hψσ⟩ := hσiso (flipC '' C₀) (hC₀c.image hflipc) (by
    rintro _ ⟨u, hu, rfl⟩
    exact RootedSlab.flip_mem_nodeContent tw (hC₀s hu))
  obtain ⟨Φ, hΦs, hΦh, hΦ⟩ := RootedSlab.exists_planarLift ψ
  have hΦsub : Φ.support ⊆ stdFlip false '' nodeDomain := by
    rw [hΦs]
    rintro ⟨r, z⟩ ⟨hr, hz⟩
    have hr1 : |r| < 1 := abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
    exact ⟨(r, 26 / 5 - z), RootedSlab.mem_nodeDomain_of_plane hr1 (hψs hz), by
      rw [stdFlip_false_apply, sub_sub_cancel]⟩
  have hΦdom : Φ.support ⊆ nodeEdgeDomain := hΦsub.trans subset_union_right
  obtain ⟨P, hPs, hP, hPi⟩ := Φ.exists_push (I := I) (j := J) (O := nodeEdgeDomain)
    isOpen_nodeEdgeDomain (fun _ _ => BoundarylessManifold.isInteriorPoint) hJs hJi
    (fun q hq => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hJp q hq).1) hΦdom
  have hPside : P.support ⊆ S.sideRegion x := by
    rw [hPs]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨k, hk⟩ := nodeChart_mem h (stdFlip_mem_nodeDomain tw (hΦsub hq))
    rw [hJ, nodeEdgeChart_of_mem_flip h h0 (hΦsub hq), ← htw]
    exact mem_iUnion₂.2 ⟨pl k, hside k, hk⟩
  have hmove : ∀ {k : Fin 3} {r : ℝ × ℂ}, r ∈ diskLeafDomain → |r.1| ≤ 95 / 100 →
      slotDir k * r.2 ∈ C₀ → G k r ∈ diskLeafDomain ∧
        P.toFun 1 (S.chart (pl k) r) = S.chart x (G k r) := by
    intro k r hr hr1 hC
    set q := stdFlip tw (slotRot k r) with hq
    have hq1 : |q.1| = |r.1| := RootedSlab.abs_stdFlip_fst tw (slotRot k r)
    have hq2 : q.2 = flipC (slotDir k * r.2) := RootedSlab.stdFlip_snd tw (slotRot k r)
    have hσq : σ q.2 ∈ band := by
      rw [hq2]
      exact hσband (RootedSlab.flip_mem_nodeContent tw (hC₀s hC))
    have hGD : G k r ∈ diskLeafDomain :=
      Or.inr ⟨show |q.1| < 1 by linarith, show (0 : ℝ) < (σ q.2).re by linarith [hσq.1],
        hσq.2.1, hσq.2.2⟩
    refine ⟨hGD, ?_⟩
    rw [← hJk k r hr, hP 1 _ (Or.inr (hflip _
      (slotRot_mem_nodeDomain_of_mem_diskLeafDomain k hr))), ← hJx _ hGD, ← hq,
      (hΦ 1 q.1 q.2 (by linarith)).1, hψσ (hq2 ▸ mem_image_of_mem flipC hC)]
  refine ⟨(Ψa.trans Ψb).trans P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact union_subset (union_subset (hΨa.trans (hsub 1 (by decide)))
      (hΨb.trans (hsub 2 (by decide)))) hPside
  · -- the tube of the root
    intro t w hw
    have hq := stdTube_mem_endCylinder t (hw.trans (by norm_num : (1 : ℝ) ≤ 21 / 20))
    have hqD := endCylinder_subset_diskLeafDomain hq
    refine ⟨hqD, ?_⟩
    show P.toFun 1 (Ψb.toFun 1 (Ψa.toFun 1 _)) = _
    rw [Ψa.fixed 1 _ fun hm => hchild (by decide) hqD (hΨa hm),
      Ψb.fixed 1 _ fun hm => hchild (by decide) hqD (hΨb hm), ← hJx _ hqD,
      hP 1 _ (Or.inl hqD), (hΦ 1 _ _ (hq.1.trans (by norm_num))).1, hψid]
    have hn : ‖(stdTube (t, w)).2 - 1‖ ≤ 206 / 100 := by
      have := hroot t w hw
      rwa [mem_closedBall, dist_eq_norm] at this
    have := (Complex.re_le_norm ((stdTube (t, w)).2 - 1)).trans hn
    simp only [Complex.sub_re, Complex.one_re] at this
    linarith
  · -- the tube at the node
    intro t w hw
    have hq := stdTube_mem_endCylinder t (hw.trans (by norm_num : (1 : ℝ) ≤ 21 / 20))
    have hqD := endCylinder_subset_diskLeafDomain hq
    have hfix : ∀ {j : Fin 3}, j ≠ 0 →
        S.chart (pl 0) (stdTube (t, w)) ∉ S.sideRegion (pl j) := fun {j} hj hm => by
      obtain ⟨r₀, hr₀, e⟩ := hbox hqD hm
      exact hj (RootedSlab.slot_eq_of_mem_overlap (Or.inl hq) hr₀ e).symm
    have hC : slotDir 0 * (stdTube (t, w)).2 ∈ C₀ := by
      rw [slotDir_zero, one_mul]
      exact Or.inl (Or.inl (hroot t w hw))
    obtain ⟨h1, h2⟩ := hmove hqD hq.1 hC
    refine ⟨h1, ?_⟩
    show P.toFun 1 (Ψb.toFun 1 (Ψa.toFun 1 _)) = _
    rw [Ψa.fixed 1 _ fun hm => hfix (by decide) (hΨa hm),
      Ψb.fixed 1 _ fun hm => hfix (by decide) (hΨb hm), h2]
  · -- the tubes of the first branch
    intro y t w hw
    obtain ⟨hD, he⟩ := hta y t w hw
    have hK := hKam y t w hw
    obtain ⟨h1, h2⟩ := hmove (k := 1) hD (hKal y (hla y) _ hK)
      (Or.inl (Or.inr ⟨_, Or.inl (mem_iUnion.2 ⟨y, _, hK, rfl⟩), rfl⟩))
    refine ⟨h1, ?_⟩
    show P.toFun 1 (Ψb.toFun 1 (Ψa.toFun 1 _)) = _
    have hcyl : τa y (t, w) ∈ endCylinder ∨ (τa y (t, w)).2 ∈ band := by
      by_cases hy : y = ⟨pl 1, S.self_mem_branch _⟩
      · rw [hy, hra]
        exact Or.inl (stdTube_mem_endCylinder t (hw.trans (by norm_num)))
      · exact Or.inr (hba y hy t w hw)
    rw [he, Ψb.fixed 1 _ fun hm => ?_, h2]
    obtain ⟨r₀, hr₀, e⟩ := hbox hD (hΨb hm)
    exact absurd (RootedSlab.slot_eq_of_mem_overlap hcyl hr₀ e) (by decide)
  · -- the tubes of the second branch
    intro y t w hw
    obtain ⟨hD, he⟩ := htb y t w hw
    have hK := hKbm y t w hw
    obtain ⟨h1, h2⟩ := hmove (k := 2) hD (hKbl y (hlb y) _ hK)
      (Or.inr ⟨_, Or.inl (mem_iUnion.2 ⟨y, _, hK, rfl⟩), rfl⟩)
    refine ⟨h1, ?_⟩
    show P.toFun 1 (Ψb.toFun 1 (Ψa.toFun 1 _)) = _
    have hq := stdTube_mem_endCylinder t (hw.trans (by norm_num : (1 : ℝ) ≤ 21 / 20))
    have hqD := endCylinder_subset_diskLeafDomain hq
    have hfix : S.chart (y : ι) (stdTube (t, w)) ∉ S.sideRegion (pl 1) := by
      rcases y.2 with hy | hy
      · rw [show (y : ι) = pl 2 from hy]
        intro hm
        obtain ⟨r₀, hr₀, e⟩ := hbox hqD hm
        exact absurd (RootedSlab.slot_eq_of_mem_overlap (Or.inl hq) hr₀ e) (by decide)
      · exact disjoint_right.1 hdab (mem_iUnion₂.2 ⟨y, hy, _, hqD, rfl⟩)
    rw [Ψa.fixed 1 _ fun hm => hfix (hΨa hm), he, h2]
  · -- the lines
    intro q hq hq1
    obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ = Φ.invFun 1 q := ⟨_, rfl⟩
    have hΦi : Φ.invFun 1 q = (q.1, ψ.invFun 1 q.2) := (hΦ 1 q.1 q.2 hq1.le).2
    have hq₀1 : q₀.1 = q.1 := by rw [hq₀, hΦi]
    have hq₀2 : q₀.2 = ψ.invFun 1 q.2 := by rw [hq₀, hΦi]
    have hq₀dom : q₀ ∈ nodeEdgeDomain := by
      rw [hq₀]
      by_cases hs : q ∈ Φ.support
      · exact hΦdom (Φ.mapsTo_support_inv 1 hs)
      · rw [Φ.inv_fixed 1 hs]
        exact Or.inl hq
    show Ψa.invFun 1 (Ψb.invFun 1 (P.invFun 1 (S.chart x q))) ∈ L ↔ _
    rw [← hJx q hq, hPi 1 q (Or.inl hq), ← hq₀]
    set Zp : Set ℂ := flipC '' ((fun v => slotDir 1 * v) '' Za ∪ (fun v => slotDir 2 * v) '' Zb)
      with hZp
    have hZC : Zp ⊆ flipC '' C₀ := by
      rintro _ ⟨u, hu, rfl⟩
      refine mem_image_of_mem _ ?_
      rcases hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · exact Or.inl (Or.inr ⟨v, Or.inr hv, rfl⟩)
      · exact Or.inr ⟨v, Or.inr hv, rfl⟩
    -- the plane coordinate before the squeeze
    have hback : q.2 ∈ σ '' Zp ↔ q₀.2 ∈ Zp := by
      rw [hq₀2]
      constructor
      · rintro ⟨z, hz, e⟩
        rw [← e, ← hψσ (hZC hz), ψ.left_inv]
        exact hz
      · intro hz
        exact ⟨_, hz, by rw [← hψσ (hZC hz), ψ.right_inv]⟩
    have hFiff : q₀.2 ∈ (F x : Set ℂ) ↔ q.2 ∈ (F x : Set ℂ) := by
      have hre : ∀ z ∈ (F x : Set ℂ), z.re ≤ 306 / 100 := fun z hz => by
        linarith [hF z (Finset.mem_coe.1 hz), Complex.re_le_norm z]
      rw [hq₀2]
      constructor <;> intro hz
      · have e := hψid _ (hre _ hz)
        rw [ψ.right_inv] at e
        rwa [← e] at hz
      · have e := hψid _ (hre _ hz)
        rwa [← e, ψ.left_inv]
    rw [mem_union, hback, ← hFiff]
    by_cases hD₀ : q₀ ∈ diskLeafDomain
    · have hnot : q₀.2 ∉ Zp := by
        rintro ⟨u, hu, e⟩
        have hre : q₀.2.re < 7 / 2 := by
          rcases hD₀ with ⟨-, h'⟩ | h'
          · linarith [(Complex.re_le_norm q₀.2).trans_lt h']
          · exact h'.2.2.1
        have hu' : u.re < 6 / 5 := by
          rcases hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
          · exact RootedSlab.re_slotDir_mul_lt (by decide) (hZab hv)
          · exact RootedSlab.re_slotDir_mul_lt (by decide) (hZbb hv)
        have : q₀.2.re = 26 / 5 - u.re := by
          rw [← e, hflipC]
          cases tw <;> simp [stdFlip]
        linarith
      rw [hJx q₀ hD₀, Ψb.inv_fixed 1 fun hm => hchild (by decide) hD₀ (hΨb hm),
        Ψa.inv_fixed 1 fun hm => hchild (by decide) hD₀ (hΨa hm), hL x q₀ hD₀,
        or_iff_right hnot, Finset.mem_coe]
    -- the lines in the chart of the node
    have hfl : q₀ ∈ stdFlip false '' nodeDomain := hq₀dom.resolve_left hD₀
    have hnotF : q₀.2 ∉ (F x : Set ℂ) := fun hz => hD₀ (Or.inl
      ⟨by rw [hq₀1]; linarith, by linarith [hF _ (Finset.mem_coe.1 hz)]⟩)
    rw [or_iff_left hnotF]
    obtain ⟨k, r, hr, hkr⟩ := exists_slot_of_mem_nodeDomain (stdFlip_mem_nodeDomain tw hfl)
    have hq₀' : q₀ = stdFlip tw (slotRot k r) := by rw [hkr, stdFlip_stdFlip]
    have hr1 : |r.1| < 96 / 100 := by
      have e : |q₀.1| = |r.1| := by
        rw [hq₀']
        exact RootedSlab.abs_stdFlip_fst tw (slotRot k r)
      rw [← e, hq₀1]
      exact hq1
    have hflipC' : ∀ p : ℝ × ℂ, (stdFlip tw p).2 = flipC p.2 := fun p =>
      RootedSlab.stdFlip_snd tw p
    have hflipinj : Injective flipC := fun u u' e => by
      have := congrArg (fun z : ℂ => (stdFlip tw ((0 : ℝ), z)).2) e
      simp only [hflipC] at this
      rwa [← RootedSlab.stdFlip_snd, ← RootedSlab.stdFlip_snd,
        stdFlip_stdFlip, stdFlip_stdFlip] at this
    have hband : ∀ {Z : Set ℂ}, Z ⊆ band → ∀ (j : Fin 3) {p : ℝ × ℂ}, |p.1| < 1 →
        p.2 ∈ (fun v => slotDir j * v) '' Z → ∃ r₀ ∈ stdOverlap, p = slotRot j r₀ := by
      intro Z hZ j p hp ⟨v, hv, e⟩
      exact ⟨(p.1, v), ⟨hp, (hZ hv).1, (hZ hv).2.1, (hZ hv).2.2⟩, Prod.ext rfl e.symm⟩
    rw [hq₀', hflipC', hflipinj.mem_set_image]
    clear hnotF hD₀ hFiff hback hq₀2 hΦi hq₀ hq₀dom hfl
    rw [hJk k r hr]
    have hp1 : |(slotRot k r).1| < 1 := lt_trans hr1 (by norm_num)
    by_cases h1 : ∃ r₀ ∈ stdOverlap, slotRot k r = slotRot 1 r₀
    · obtain ⟨r₀, hr₀, e⟩ := h1
      have hr₀D : r₀ ∈ diskLeafDomain :=
        Or.inr ⟨hr₀.1, show (0 : ℝ) < r₀.2.re by linarith [hr₀.2.1], hr₀.2.2.1, hr₀.2.2.2⟩
      have e1 : |r₀.1| < 96 / 100 := by
        rw [show r₀.1 = r.1 from (congrArg Prod.fst e).symm]
        exact hr1
      have ech : S.chart (pl k) r = S.chart (pl 1) r₀ := by
        rw [← hJk k r hr, e, hJk 1 r₀ hr₀D]
      rw [ech, Ψb.inv_fixed 1 fun hm => ?_, hca r₀ hr₀D e1, hF0, Finset.coe_empty, union_empty, e]
      · refine ⟨fun hz => Or.inl ⟨r₀.2, hz, rfl⟩, ?_⟩
        rintro (⟨v, hv, ev⟩ | ⟨v, hv, ev⟩)
        · rwa [← mul_left_cancel₀ (fun h0' : slotDir 1 = 0 => by
            simpa [h0'] using norm_slotDir 1) ev]
        · exact absurd (RootedSlab.eq_of_slotDir_mul_band (hZbb hv)
            ⟨hr₀.2.1, hr₀.2.2.1, hr₀.2.2.2⟩ ev) (by decide)
      · obtain ⟨r', hr', e'⟩ := hbox hr₀D (hΨb hm)
        exact absurd (RootedSlab.slot_eq_of_mem_overlap
          (Or.inr ⟨hr₀.2.1, hr₀.2.2.1, hr₀.2.2.2⟩) hr' e') (by decide)
    have hn1 : S.chart (pl k) r ∉ S.sideRegion (pl 1) := fun hm => h1 (hbox hr hm)
    by_cases h2 : ∃ r₀ ∈ stdOverlap, slotRot k r = slotRot 2 r₀
    · obtain ⟨r₀, hr₀, e⟩ := h2
      have hr₀D : r₀ ∈ diskLeafDomain :=
        Or.inr ⟨hr₀.1, show (0 : ℝ) < r₀.2.re by linarith [hr₀.2.1], hr₀.2.2.1, hr₀.2.2.2⟩
      have e1 : |r₀.1| < 96 / 100 := by
        rw [show r₀.1 = r.1 from (congrArg Prod.fst e).symm]
        exact hr1
      have ech : S.chart (pl k) r = S.chart (pl 2) r₀ := by
        rw [← hJk k r hr, e, hJk 2 r₀ hr₀D]
      rw [ech] at hn1 ⊢
      rw [Ψa.inv_fixed 1 fun hm => ?_, hcb r₀ hr₀D e1, hF0, Finset.coe_empty, union_empty, e]
      · refine ⟨fun hz => Or.inr ⟨r₀.2, hz, rfl⟩, ?_⟩
        rintro (⟨v, hv, ev⟩ | ⟨v, hv, ev⟩)
        · exact absurd (RootedSlab.eq_of_slotDir_mul_band (hZab hv)
            ⟨hr₀.2.1, hr₀.2.2.1, hr₀.2.2.2⟩ ev) (by decide)
        · rwa [← mul_left_cancel₀ (fun h0' : slotDir 2 = 0 => by
            simpa [h0'] using norm_slotDir 2) ev]
      · by_cases hs : S.chart (pl 2) r₀ ∈ Ψb.support
        · exact disjoint_left.1 hdab (hΨa hm) (hΨb (Ψb.mapsTo_support_inv 1 hs))
        · rw [Ψb.inv_fixed 1 hs] at hm
          exact hn1 (hΨa hm)
    rw [Ψb.inv_fixed 1 fun hm => h2 (hbox hr (hΨb hm)),
      Ψa.inv_fixed 1 fun hm => hn1 (hΨa hm), hL _ r hr, hF0]
    refine ⟨fun hz => absurd hz (Finset.notMem_empty _), ?_⟩
    rintro (hz | hz)
    · exact absurd (hband hZab 1 hp1 hz) h1
    · exact absurd (hband hZbb 2 hp1 hz) h2

end Clasper.TreeSurgery.PlaceSystem

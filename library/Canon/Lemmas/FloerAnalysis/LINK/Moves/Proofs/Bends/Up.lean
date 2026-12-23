/-
A bend of a side stabilises a diagram placed there for a link.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlacedStabilisation
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Bends.Moved
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Bends.Transfer
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Stabilisation

/-!
# Up a bend

The shadows of a placed diagram are moved off a point of the surface away from circles and marks.
Flows carry the chart of a bend of the side into a small neighbourhood of that point, where it
misses the link, the circles and the shadows, and there the bend stabilises the diagram.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_stabilised`: the stabilisation at a bend.
* `FloerAnalysis.Link.Reaches.of_isBend`: bends of a side reached are reached.
-/

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open Canon Canon.BirthModel MOV Bridge.Stable

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {P : LinkPointed k}
  {L : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r} {U V : Set M.carrier}
  {e : P.D.Surface → M.carrier}

/-- In a disc which misses what finitely many shadows avoid there is a point which new shadows of
them avoid, when the disc goes into the sets of the shadows off their curves. -/
theorem exists_point_shadows {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    {ι : Type*} [Finite ι] {K : ι → Circle → M.carrier} {A : ι → Set M.carrier}
    {avoid : ι → Set S} {θ θ' : ι → ℝ} {e : S → M.carrier} (he : IsEmbedding e)
    (h : ∀ i, BP.HasShadow (K i) (A i) e (avoid i) (θ i) (θ' i))
    {η : OpenPartialHomeomorph S ℂ} (hball : closedBall (0 : ℂ) 1 ⊆ η.target)
    (hav : ∀ i, Disjoint η.source (avoid i)) (hA : ∀ i, ∀ x ∈ η.source, e x ∈ A i)
    (hK : ∀ i, ∀ x ∈ η.source, e x ∉ range (K i)) :
    ∃ q ∈ η.source, ∀ i, BP.HasShadow (K i) (A i) e (insert q (avoid i)) (θ i) (θ' i) := by
  choose σ G hσ hG hσav hends hcorner hGA hoff using h
  set τ : ι → ℝ → S := fun i s => σ i (projIcc 0 1 zero_le_one s) with hτ
  have hτc : ∀ i, Continuous (τ i) := fun i =>
    (continuousOn_iff_continuous_domRestrict.1 (hσ i)).comp continuous_projIcc
  have hτeq : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, τ i s = σ i s := fun i s hs => by
    simp only [hτ, projIcc_of_mem zero_le_one hs]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have e0 : ∀ i, e (τ i 0) = K i (Circle.exp (θ i)) := fun i => by
    rw [hτeq i 0 h0, ← (hends i 0 h0).1, (hcorner i 0 h0).1]
  have e1 : ∀ i, e (τ i 1) = K i (Circle.exp (θ' i)) := fun i => by
    rw [hτeq i 1 h1, ← (hends i 1 h1).1, (hcorner i 0 h0).2]
  obtain ⟨q, hq, hH⟩ := BP.exists_point_forall_homotopic η hball τ hτc
    (fun i hm => hK i _ hm (e0 i ▸ mem_range_self _))
    fun i hm => hK i _ hm (e1 i ▸ mem_range_self _)
  refine ⟨q, hq, fun i => ?_⟩
  obtain ⟨H, hHc, hH1, hHl, hHr, hHcase, hHq⟩ := hH i
  have hG0 : ∀ s ∈ Icc (0 : ℝ) 1, G i (s, 0) = e (τ i s) := fun s hs => by
    rw [hτeq i s hs]; exact (hends i s hs).1
  refine BP.hasShadow_of_homotopy he.continuous (hG i) (fun s hs => (hends i s hs).2) (hcorner i)
    (hGA i) (hoff i) hHc (fun s hs => by rw [hH1, hG0 s hs])
    (fun t _ => ⟨by rw [hHl]; exact e0 i, by rw [hHr]; exact e1 i⟩) (fun p hp => ?_)
    (fun s hs t _ hm => ?_) fun s hs hm => ?_
  · rcases hHcase p with hc | hc
    · rw [hc, ← hG0 p.1 hp.1]
      exact hGA i _ ⟨hp.1, h0⟩
    · exact hA i _ hc
  · rcases hHcase (s, t) with hc | hc
    · rw [hc, ← hG0 s (Ioo_subset_Icc_self hs)] at hm
      exact hoff i s hs 0 ⟨le_rfl, zero_lt_one⟩ hm
    · exact hK i _ hc hm
  · rcases hm with hm | hm
    · exact hHq s hm
    · rcases hHcase (s, 0) with hc | hc
      · exact hσav i s hs (hτeq i s hs ▸ hc ▸ hm)
      · exact disjoint_left.1 (hav i) hc hm

/-- A chart of a bend is moved and shrunk by flows into any open set about a point of the frontier
of the side. -/
theorem exists_isBendChart_moved (hU : IsFlatSide U) (hb : IsBend U V) {x : M.carrier}
    (hx : x ∈ frontier U) {O : Set M.carrier} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ (V' : Set M.carrier) (ψ : OpenPartialHomeomorph M.carrier Space),
      IsBendChart ∅ U V' ψ ∧ ψ.source ⊆ O ∧ IsFlowMovable 3 V' V := by
  obtain ⟨ψ₁, h₁⟩ := isBendOff_iff_exists_isBendChart.1 (isBendOff_empty.2 hb)
  have h0 : (0 : Space) ∈ ψ₁.target := h₁.2.1 (mem_closedBall_self (by norm_num))
  have hp : ψ₁.symm 0 ∈ frontier U \ ∅ := ⟨(mem_frontier_iff_flat h₁.1
    (fun y hy => (h₁.2.2.1 y hy).1) (ψ₁.map_target h0)).2
      (by rw [ψ₁.right_inv h0]; simp [flat]), notMem_empty _⟩
  obtain ⟨g, hg, hgx⟩ := exists_isMoveKeeping_apply_eq isClosed_empty hU (by simp) hp
    (q := x) ⟨hx, notMem_empty _⟩
  have h₂ := h₁.image g hg.image_eq
  rw [hg.1] at h₂
  set ψ₂ := g.symm.toHomeomorph.toOpenPartialHomeomorph.trans ψ₁
  have hc : ψ₂.symm 0 = x := hgx
  obtain ⟨h, hh, hhO, c, hc0, hflat⟩ := exists_isMoveKeeping_shrink h₂.1 h₂.2.2.2.2
    (by norm_num : (0 : ℝ) ≤ 128) h₂.2.1 (fun z hz => (h₂.2.2.1 z hz).1)
    (N := O) (hO.mem_nhds (hc ▸ hxO))
  have h₃ := h₂.image h hh.image_eq
  rw [hh.1] at h₃
  set ψ₃ := h.symm.toHomeomorph.toOpenPartialHomeomorph.trans ψ₂
  have h₄ := h₃.restrOpen hO (by
    rintro _ ⟨y, hy, rfl⟩
    exact hhO ⟨ψ₂.symm y, ⟨y, hy, rfl⟩, rfl⟩)
  exact ⟨_, _, h₄, fun y hy => hy.2, ((hg.2 V).trans (hh.2 _)).isFlowMovable.symm⟩

/-- **Up a bend.**  A bend of a side carrying a placed diagram is, up to flows, one at which a
stabilisation of the diagram is placed for the same link. -/
theorem LinkPointed.IsPlacedFor.exists_stabilised [ConnectedSpace M.carrier]
    (h : P.IsPlacedFor L comp U e) (hb : IsBend U V) :
    ∃ (Q : LinkPointed k) (V' : Set M.carrier) (e' : Q.D.Surface → M.carrier),
      P.IsStabilisation Q ∧ IsFlowMovable 3 V' V ∧ Q.IsPlacedFor L comp V' e' := by
  obtain ⟨N, hN⟩ := h.isSide
  set X : Set P.D.Surface :=
    (⋃ i, range (P.D.lower i)) ∪ (⋃ j, range (P.D.upper j)) ∪ range P.D.w ∪ range P.z with hX
  obtain ⟨p, hpX⟩ : ∃ p, p ∉ X := by
    obtain ⟨p, hp⟩ := (Stab.dense_compl_avoided (D := P.D)
      (z := (finite_range P.z).toFinset)).nonempty
    exact ⟨p, fun hm => hp (by simpa [Stab.avoided, hX] using hm)⟩
  have hXo : IsOpen Xᶜ := (P.D.isClosed_union_points (finite_range P.z).isClosed).isOpen_compl
  obtain ⟨η, hη, hηX⟩ := BP.exists_chart_within hXo hpX
  have hηL : ∀ x ∈ η.source, e x ∉ L.carrier := fun x hx hm =>
    hηX hx ((h.preimage_carrier.le hm).elim (fun hw => .inl (.inr (P.range_w ▸ hw))) .inr)
  have hsides : ∀ x, e x ∈ closure U ∧ e x ∈ Uᶜ := h.mem_sides
  choose θl θl' hl0 hlz hlw hlU hls using h.lower_arc
  choose θu θu' hu0 huz huw huU hus using h.upper_arc
  obtain ⟨q, hq, hsh⟩ := exists_point_shadows (ι := Fin k ⊕ Fin k)
    (K := Sum.elim (fun i => L.toCircle (comp i)) fun i => L.toCircle (comp i))
    (A := Sum.elim (fun i => closure U ∩ offOthers L (comp i))
      fun i => Uᶜ ∩ offOthers L (comp i))
    (avoid := Sum.elim (fun _ => ⋃ j, range (P.D.lower j)) fun _ => ⋃ j, range (P.D.upper j))
    (θ := Sum.elim θl θu) (θ' := Sum.elim θl' θu') h.isEmbedding
    (fun i => by cases i with | inl i => exact hls i | inr i => exact hus i) hη
    (fun i => disjoint_left.2 fun x hx hm => hηX hx (by
      cases i with
      | inl i => exact .inl (.inl (.inl hm))
      | inr i => exact .inl (.inl (.inr hm))))
    (fun i x hx => by
      have hoff : ∀ c, e x ∈ offOthers L c := fun c j _ hm =>
        hηL x hx (range_toCircle_subset_carrier j hm)
      cases i with
      | inl i => exact ⟨(hsides x).1, hoff _⟩
      | inr i => exact ⟨(hsides x).2, hoff _⟩)
    fun i x hx hm => hηL x hx (by
      cases i with
      | inl i => exact range_toCircle_subset_carrier _ hm
      | inr i => exact range_toCircle_subset_carrier _ hm)
  choose C hC hCd hCs using fun i => BP.exists_isCompact_hasShadow (hsh i)
  -- the chart of the bend
  set Y : Set P.D.Surface := X ∪ ⋃ i, C i with hY
  have hYc : IsClosed Y :=
    (P.D.isClosed_union_points (finite_range P.z).isClosed).union
      (isClosed_iUnion_of_finite fun i => (hC i).isClosed)
  have hO : IsOpen (L.carrier ∪ e '' Y)ᶜ :=
    (isClosed_carrier.union
      (hYc.isCompact.image h.isEmbedding.continuous).isClosed).isOpen_compl
  have hqO : e q ∈ (L.carrier ∪ e '' Y)ᶜ := by
    rintro (hm | ⟨y, hy, hyq⟩)
    · exact hηL q hq hm
    · obtain rfl := h.isEmbedding.injective hyq
      rcases hy with hy | hy
      · exact hηX hq hy
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        exact disjoint_left.1 (hCd i) hi (mem_insert _ _)
  obtain ⟨V', ψ, hψ₀, hψO, hflow⟩ := exists_isBendChart_moved
    ((isFlatSide_lowSide N).of_isFlowMovable hN) hb (h.range_eq.le (mem_range_self q)) hO hqO
  have hψ : IsBendChart L.carrier U V' ψ := ⟨hψ₀.1, hψ₀.2.1, hψ₀.2.2.1, hψ₀.2.2.2.1,
    disjoint_left.2 fun x hx hm => hψO hx (.inl hm)⟩
  have hoff : ∀ x ∈ Y, e x ∉ ψ.source := fun x hx hm => hψO hm (.inr ⟨x, hx, rfl⟩)
  obtain ⟨Q, e', q', φ, -, -, hQ, -, hmap, hQw, hfix', -⟩ :=
    exists_stabilisation hN hψ h.toIsPlaced (z := range P.z)
      (fun i => disjoint_right.2 fun _ ⟨u, hu⟩ =>
        hu ▸ hoff _ (.inl (.inl (.inl (.inl (mem_iUnion.2 ⟨i, mem_range_self u⟩))))))
      (fun i => disjoint_right.2 fun _ ⟨u, hu⟩ =>
        hu ▸ hoff _ (.inl (.inl (.inl (.inr (mem_iUnion.2 ⟨i, mem_range_self u⟩))))))
      (disjoint_right.2 fun _ ⟨x, hx, hxy⟩ =>
        hxy ▸ hoff x (.inl (hx.elim (fun hw => .inl (.inr hw)) .inr)))
  have hfix : ∀ x, e x ∉ ψ.source → x ∈ φ.source ∧ e' (φ x) = e x := fun x hx =>
    hfix' x fun hs => absurd hs hx
  obtain ⟨a, b, c, hqX, hab, hsrc, htgt, hφ, hφ', hor, hlo, hup⟩ := id hmap
  have hsrcX : ∀ x, x ∈ Y → x ∈ φ.source := fun x hx => (hfix x (hoff x hx)).1
  set R := P.carried Q φ (φ.injOn.mono fun x hx => hsrcX x (.inl (.inl (.inr hx)))) hQw.symm
  have hm : P.Matches R φ := fun i => ⟨rfl, rfl⟩
  have hst : P.IsStabilisation R := LinkPointed.isStabilisation_iff.2
    ⟨q', φ, hmap, fun ⟨i, hi⟩ => by
      have : P.z i ∈ φ.source := hsrcX _ (.inl (.inr (mem_range_self i)))
      rw [hsrc, hi] at this
      exact this rfl, hm⟩
  obtain ⟨g, hgc, hgm, hgid, hgK⟩ := hψ.exists_pushDown
  obtain ⟨g', hgc', hgm', hgid', hgK'⟩ := hψ.exists_pushUp
  obtain ⟨N', -, hN'⟩ := IsBend.exists_node hN ⟨ψ, hψ.1, hψ.2.1, hψ.2.2.1, hψ.2.2.2.1⟩
  have havoid : ∀ {n : ℕ} {γ : Fin n → Circle → P.D.Surface} {δ : Fin Q.d → Circle → Q.Surface}
      {j : Fin Q.d}, range (range ∘ δ) = insert (range (δ j)) (range fun i => range (φ ∘ γ i)) →
      range (δ j) ⊆ φ.targetᶜ → (∀ i, range (γ i) ⊆ φ.source) →
      ∀ x, e x ∉ ψ.source → x ∉ ⋃ i, range (γ i) → φ x ∉ ⋃ i, range (δ i) := by
    intro n γ δ j hr hj hγ x hx hav hm
    obtain ⟨l, hl⟩ := mem_iUnion.1 hm
    rcases hr.le (mem_range_self l) with hll | ⟨i, hi⟩
    · simp only [comp_apply] at hll
      exact hj (hll ▸ hl) (φ.map_source (hfix x hx).1)
    · simp only [comp_apply] at hi
      obtain ⟨u, hu⟩ := hi ▸ hl
      exact hav (mem_iUnion.2 ⟨i, u, φ.injOn (hγ i (mem_range_self u)) (hfix x hx).1 hu⟩)
  refine ⟨R, V', e', hst, hflow, h.transfer (f := φ) ⟨N', hN'.symm⟩ hQ hψ.2.2.2.2
    (fun x hx => hψ.eventually_iff hx) hm (φ.continuousOn.mono fun x hx => (hfix x hx).1)
    (fun x hx => (hfix x hx).2) ?_ ?_ hgc hgm hgid hgK hgc' hgm' hgid' hgK'
    (fun i => ⟨θl i, θl' i, hl0 i, hlz i, hlw i, hlU i, (hCs (.inl i)).mono ?_⟩)
    fun i => ⟨θu i, θu' i, hu0 i, huz i, huw i, huU i, (hCs (.inr i)).mono ?_⟩⟩
  · exact havoid hlo (by rw [htgt, compl_compl]; exact subset_union_left) fun i x hx =>
      hsrcX x (.inl (.inl (.inl (.inl (mem_iUnion.2 ⟨i, hx⟩)))))
  · exact havoid hup (by rw [htgt, compl_compl]; exact subset_union_right) fun i x hx =>
      hsrcX x (.inl (.inl (.inl (.inr (mem_iUnion.2 ⟨i, hx⟩)))))
  all_goals
    rintro x (hx | hx) hC'
    · exact disjoint_left.1 (hCd _) hC' (mem_insert_of_mem _ hx)
    · exact hoff x (.inr (mem_iUnion.2 ⟨_, hC'⟩)) hx

/-- **Bends of reached sides are reached.** -/
theorem Reaches.of_isBend [ConnectedSpace M.carrier] {st : OnComponents r} (h : Reaches st L U)
    (hb : IsBend U V) : Reaches st L V := by
  obtain ⟨k', Q, comp', L', e', hk, hst, hL, hQ⟩ := h
  obtain ⟨R, V', e'', hR, hflow, hplaced⟩ := hQ.exists_stabilised hb
  exact Reaches.of_isFlowMovable ⟨k', R, comp', L', e'', hk,
    hst.tail (.move (.inr (.inr (.inr (.inl hR))))), hL, hplaced⟩ hflow

end FloerAnalysis.Link

end

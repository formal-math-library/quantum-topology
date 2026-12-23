/-
A cell code read on a surface embedded onto the Heegaard surface, and its admissibility.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.HeegaardFloer.CellCodeTransport

/-!
# Cell codes pulled back to a surface

A code sees the circles only as sets.  If an embedding of an abstract surface maps onto the
Heegaard surface and its circles go onto the circles of a code, the abstract diagram has the same
code.  The crossing charts of a code show that an admissible code comes from an admissible
diagram.

## Main results

* `FloerAnalysis.Surgery.isCellCode_pullback`: the pulled back code.
* `FloerAnalysis.Surgery.exists_isCrossingChart_of_isCellCode`: the crossing charts of a code.
* `FloerAnalysis.Surgery.isAdmissibleDiagram_of_isCellCode`: admissibility.
-/

noncomputable section

open Set Function Metric Topology HeegaardFloer FloerAnalysis.CornerChart

namespace FloerAnalysis.Surgery

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {m g : ℕ}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)}

/-- **A code pulled back.**  A code on the surface `S` is a code of circles with the same images on
a space embedded onto `S`. -/
theorem isCellCode_pullback {ι : X → M} (hι : IsEmbedding ι) {S : Set M} (hr : range ι = S)
    {a b : Fin g → Circle → M} {a' b' : Fin g → Circle → X}
    (ha : ∀ i, range (ι ∘ a' i) = range (a i)) (hb : ∀ i, range (ι ∘ b' i) = range (b i))
    {w : M} {w' : X} (hw : ι w' = w)
    (h : IsCellCode S (uncurry a) (uncurry b) w edge circ P) :
    IsCellCode (univ : Set X) (uncurry a') (uncurry b') w' edge circ P := by
  obtain ⟨pt, c, ⟨hinj, hpt⟩, hcirc, hchart, hcoh, hedge, ⟨hwS, hP⟩, hdisc, hcorner⟩ := h
  have : Nonempty X := ⟨w'⟩
  let θ : (univ : Set X) ≃ₜ S :=
    (Homeomorph.Set.univ X).trans (hι.toHomeomorph.trans (Homeomorph.setCongr hr))
  let c' : Fin m → OpenPartialHomeomorph (univ : Set X) ℂ :=
    fun p => θ.transOpenPartialHomeomorph (c p)
  let κ : M → X := invFun ι
  have hκ : ∀ y ∈ S, ι (κ y) = y := fun y hy => invFun_eq (hr ▸ hy : y ∈ range ι)
  have hκι : ∀ x, κ (ι x) = x := leftInverse_invFun hι.injective
  have hsymm : ∀ p z, ι (((c' p).symm z : (univ : Set X)) : X) = ((c p).symm z : S) :=
    fun p z => congrArg Subtype.val (θ.apply_symm_apply ((c p).symm z))
  have hcs : ∀ p j, ι '' cornerSet (c' p) j = cornerSet (c p) j := fun p j => by
    rw [cornerSet, cornerSet, image_image]
    exact image_congr fun z _ => hsymm p z
  have hcurve : ∀ {u : Fin g → Circle → M} {u' : Fin g → Circle → X},
      (∀ i, range (ι ∘ u' i) = range (u i)) →
        ι '' range (uncurry u') = range (uncurry u) := fun {u u'} hu => by
    ext y
    constructor
    · rintro ⟨_, ⟨⟨i, s⟩, rfl⟩, rfl⟩
      obtain ⟨t, ht⟩ := (hu i).subset ⟨s, rfl⟩
      exact ⟨(i, t), ht⟩
    · rintro ⟨⟨i, t⟩, rfl⟩
      obtain ⟨s, hs⟩ := (hu i).symm.subset ⟨t, rfl⟩
      exact ⟨_, ⟨(i, s), rfl⟩, hs⟩
  have hA := hcurve ha
  have hB := hcurve hb
  have hsub : range (uncurry a) ⊆ S ∧ range (uncurry b) ⊆ S :=
    ⟨hA ▸ hr ▸ image_subset_range _ _, hB ▸ hr ▸ image_subset_range _ _⟩
  have hoff : ι '' ((univ : Set X) \ (range (uncurry a') ∪ range (uncurry b'))) =
      S \ (range (uncurry a) ∪ range (uncurry b)) := by
    rw [image_sdiff hι.injective, image_univ, hr, image_union, hA, hB]
  have hreg : ∀ x, ι '' region univ (range (uncurry a') ∪ range (uncurry b')) x =
      region S (range (uncurry a) ∪ range (uncurry b)) (ι x) := fun x => by
    rw [← region_image hι, image_univ, hr, image_union, hA, hB]
  have hiff : ∀ {Q Q' : Set X}, ι '' Q ⊆ ι '' Q' ↔ Q ⊆ Q' := image_subset_image_iff hι.injective
  have hptS : ∀ p, pt p ∈ S := fun p => hsub.1 ((hpt _).1 ⟨p, rfl⟩).1
  have hlift : ∀ {Q : Set ℝ} {G : ℝ → ℝ → M}, ContinuousOn (uncurry G) (Icc 0 1 ×ˢ Q) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Q, G t s ∈ S) →
      ContinuousOn (uncurry fun t s => κ (G t s)) (Icc 0 1 ×ˢ Q) := fun hG hmem =>
    hι.isInducing.continuousOn_iff.2 (hG.congr fun ts hts => hκ _ (hmem _ hts.1 _ hts.2))
  refine ⟨κ ∘ pt, c', ⟨fun p q e => hinj ?_, fun x => ?_⟩, fun p => ⟨?_, ?_⟩, fun p => ?_,
    fun p q => ?_, fun d => ?_, ⟨?_, fun d => ?_⟩, fun d hd => ?_, fun x hx hwx => ?_⟩
  · rw [← hκ _ (hptS p), ← hκ _ (hptS q)]
    exact congrArg ι e
  · rw [← hι.injective.mem_set_image, ← hι.injective.mem_set_image (s := range (uncurry a')),
      ← hι.injective.mem_set_image (s := range (uncurry b')), hA, hB, ← hpt, ← range_comp]
    have : ι ∘ (κ ∘ pt) = pt := funext fun p => hκ _ (hptS p)
    rw [this]
  · obtain ⟨u, hu⟩ := (hcirc p).1
    obtain ⟨s, hs⟩ := (ha (circ (p, false))).symm.subset ⟨u, hu⟩
    exact ⟨s, hι.injective (hs.trans (hκ _ (hptS p)).symm)⟩
  · obtain ⟨u, hu⟩ := (hcirc p).2
    obtain ⟨s, hs⟩ := (hb (circ (p, true))).symm.subset ⟨u, hu⟩
    exact ⟨s, hι.injective (hs.trans (hκ _ (hptS p)).symm)⟩
  · obtain ⟨ht, h0, hz⟩ := hchart p
    refine ⟨by simp [c', ht], hι.injective ((hsymm p 0).trans (h0.trans (hκ _ (hptS p)).symm)),
      fun z hz' => ?_⟩
    rw [← hι.injective.mem_set_image, ← hι.injective.mem_set_image (s := range (uncurry b')),
      hA, hB, hsymm]
    exact hz z hz'
  · obtain ⟨k, hk, hmem, hends⟩ := hcoh p q
    refine ⟨fun t z => κ (k t z), hι.isInducing.continuousOn_iff.2
        (hk.congr fun tz htz => hκ _ ((hmem _ htz.1).2 htz.2)),
      fun t ht => ⟨fun z hz z' hz' e => (hmem t ht).1 hz hz' ?_, fun z _ => mem_univ _⟩,
      fun z hz => ?_⟩
    · rw [← hκ _ ((hmem t ht).2 hz), ← hκ _ ((hmem t ht).2 hz')]
      exact congrArg ι e
    · change κ (k 0 z) = _ ∧ κ (k 1 z) = _
      rw [(hends z hz).1, (hends z hz).2, ← hsymm, ← hsymm, hκι, hκι]
      exact ⟨rfl, rfl⟩
  · obtain ⟨he1, he2, k, hcont, h00, h10, harc, ⟨ε, hε, hstart⟩, ⟨δ, hδ, hend⟩, hside⟩ := hedge d
    have hk0 : ∀ t ∈ Ioo (0 : ℝ) 1, k t 0 ∈ S := fun t ht =>
      (harc t ht).1.elim (fun hm => hsub.1 hm) fun hm => hsub.2 hm
    have hkS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, k t s ∈ S := fun t ht s hs => by
      rcases hs.1.eq_or_lt with rfl | hs'
      · rcases ht.1.eq_or_lt with rfl | ht0
        · exact h00 ▸ hptS _
        rcases ht.2.eq_or_lt with rfl | ht1
        · exact h10 ▸ hptS _
        exact hk0 t ⟨ht0, ht1⟩
      · exact ((hside s ⟨hs', hs.2⟩).2.2 t ht).1
    have hends : ∀ (p : Fin m) (z : ℂ) {y : M}, y = ((c p).symm z : S) →
        κ y = ((c' p).symm z : (univ : Set X)) := fun p z y hy => by
      rw [hy, ← hsymm, hκι]
    refine ⟨he1, he2, fun t s => κ (k t s), hlift hcont hkS, congrArg κ h00, congrArg κ h10,
      fun t ht => ⟨?_, fun ⟨p, hp⟩ => (harc t ht).2 ⟨p, ?_⟩⟩,
      ⟨ε, hε, fun t ht => (hstart t ht).imp fun r hr' => ⟨hr'.1, hends _ _ hr'.2⟩⟩,
      ⟨δ, hδ, fun t ht => (hend t ht).imp fun r hr' => ⟨hr'.1, hends _ _ hr'.2⟩⟩,
      fun s hs => ⟨?_, ?_, fun t ht => ?_⟩⟩
    · rw [mem_union, ← hι.injective.mem_set_image (s := range (uncurry a')),
        ← hι.injective.mem_set_image (s := range (uncurry b')), hA, hB, hκ _ (hk0 t ht)]
      exact (harc t ht).1
    · rw [← hκ _ (hptS p), ← hκ _ (hk0 t ht)]
      exact congrArg ι hp
    · rw [← hι.injective.mem_set_image, hcs,
        hκ _ (hkS 0 ⟨le_rfl, zero_le_one⟩ s ⟨hs.1.le, hs.2⟩)]
      exact (hside s hs).1
    · rw [← hι.injective.mem_set_image, hcs,
        hκ _ (hkS 1 ⟨zero_le_one, le_rfl⟩ s ⟨hs.1.le, hs.2⟩)]
      exact (hside s hs).2.1
    · rw [← hι.injective.mem_set_image, hoff, hκ _ (hkS t ht s ⟨hs.1.le, hs.2⟩)]
      exact (hside s hs).2.2 t ht
  · rw [← hι.injective.mem_set_image, hoff, hw]
    exact hwS
  · rw [hP d, ← hiff, hcs, hreg, hw]
  · obtain ⟨y, hy, ⟨e⟩⟩ := hdisc d hd
    have hyS : y ∈ S := by
      have hne : (region S (range (uncurry a) ∪ range (uncurry b)) y).Nonempty := by
        refine Nonempty.mono hy ?_
        exact ⟨_, _, middle_mem_sector d.2, rfl⟩
      exact (connectedComponentIn_nonempty_iff.1 hne).1
    refine ⟨κ y, ?_, ⟨?_⟩⟩
    · rw [← hiff, hcs, hreg, hκ y hyS]
      exact hy
    · refine (hι.homeomorphImage _).trans ((Homeomorph.setCongr ?_).trans e)
      rw [hreg, hκ y hyS]
  · obtain ⟨d, hd⟩ := hcorner (ι x) (hoff ▸ mem_image_of_mem ι hx) fun hm => hwx (by
      rw [← hι.injective.mem_set_image, hreg, hw]
      exact hm)
    exact ⟨d, hiff.1 (by rwa [hcs, hreg])⟩

/-- Every common point of the two families of a code has a crossing chart. -/
theorem exists_isCrossingChart_of_isCellCode {S : Set M} {a b : Fin g → Circle → M} {w : M}
    (h : IsCellCode S (uncurry a) (uncurry b) w edge circ P) {p : M}
    (hp : p ∈ (⋃ i, range (a i)) ∩ ⋃ i, range (b i)) :
    ∃ c : OpenPartialHomeomorph S ℂ,
      Manifold3.IsCrossingChart S (⋃ i, range (a i)) (⋃ i, range (b i)) p c := by
  obtain ⟨pt, c, ⟨-, hpt⟩, -, hchart, -⟩ := h
  have hu : ∀ u : Fin g → Circle → M, range (uncurry u) = ⋃ i, range (u i) := fun u => by
    ext; simp
  rw [← hu, ← hu] at hp ⊢
  obtain ⟨q, rfl⟩ := (hpt p).2 hp
  exact ⟨c q, hchart q⟩

/-- **An admissible code comes from an admissible diagram.** -/
theorem isAdmissibleDiagram_of_isCellCode {S : Set M} {a b : Fin g → Circle → M} {w : M}
    (h : IsCellCode S (uncurry a) (uncurry b) w edge circ P) (hadm : IsAdmissibleCode edge P) :
    Manifold3.IsAdmissibleDiagram S a b {w} := by
  obtain ⟨pt, c, ⟨-, hpt⟩, -, hchart, -, hedge, ⟨hw, hP⟩, -, hcorner⟩ := h
  intro φ ⟨hconst, hbase, hsum⟩ hnn
  simp only [Manifold3.circleSet_eq_range_uncurry] at hconst hsum hnn ⊢
  set C := range (uncurry a) ∪ range (uncurry b)
  let q : Fin m × ZMod 4 → M := fun d =>
    (((c d.1).symm ((1 + Complex.I) / 2 * Complex.I ^ d.2.val) : S) : M)
  have hq : ∀ d, q d ∈ cornerSet (c d.1) d.2 := fun d => ⟨_, middle_mem_sector d.2, rfl⟩
  have hqoff : ∀ d, q d ∈ S \ C := fun d =>
    Manifold3.IsCrossingChart.cornerSet_subset (hchart d.1) d.2 (hq d)
  have hcpre : ∀ d : Fin m × ZMod 4, ∀ r ∈ cornerSet (c d.1) d.2, φ r = φ (q d) := fun d r hr => by
    have hc : Manifold3.IsCrossingChart S (range (uncurry a)) (range (uncurry b)) (pt d.1)
      (c d.1) := hchart d.1
    refine hconst (q d) (hqoff d) r ((hc.cornerSet_subset_iff d.2 (q d)).2 ?_ hr)
    exact ⟨q d, hq d, mem_connectedComponentIn (hqoff d)⟩
  have hzero : ∀ d, φ (q d) = 0 := by
    refine hadm (fun d => φ (q d)) ⟨fun d => ?_, fun d hd => ?_, fun p => ?_⟩ fun d =>
      hnn _ (hqoff d)
    · obtain ⟨-, -, k, hk, -, -, -, -, -, hside⟩ := hedge d
      obtain ⟨h0, h1, hoff⟩ := hside 1 ⟨one_pos, le_rfl⟩
      beta_reduce
      rw [← hcpre _ _ h0, ← hcpre _ _ h1]
      refine hconst _ (hoff 0 ⟨le_rfl, zero_le_one⟩) _ ?_
      have hpre : IsPreconnected ((fun t => k t 1) '' Icc (0 : ℝ) 1) :=
        isPreconnected_Icc.image _ (hk.comp (Continuous.prodMk_left 1).continuousOn
          fun t ht => ⟨ht, zero_le_one, le_rfl⟩)
      exact hpre.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
        (image_subset_iff.2 fun t ht => hoff t ht) ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    · beta_reduce
      rw [← hbase w rfl]
      exact hconst w hw (q d) ((hP d).1 hd (hq d))
    · have hp := (hpt (pt p)).1 ⟨p, rfl⟩
      have := hsum (pt p) hp (c p) (hchart p) (fun j => q (p, j)) fun j => hq (p, j)
      rw [Manifold3.sum_neg_one_pow_mul_quarter] at this
      simp only [Finset.notMem_empty, if_false, sub_self]
      omega
  intro y hy
  by_cases hwy : w ∈ region S C y
  · rw [← hbase w rfl]
    exact (hconst y hy w hwy).symm
  · obtain ⟨d, hd⟩ := hcorner y hy hwy
    rw [← hzero d]
    exact (hconst y hy (q d) (hd (hq d))).symm

end FloerAnalysis.Surgery

end

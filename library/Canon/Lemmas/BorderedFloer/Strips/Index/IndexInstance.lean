/-
The branched system of a cover of the source adapted to deformation discs.
-/
import Canon.Lemmas.BorderedFloer.Strips.Index.PushOperator
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ValueFrame

/-!
# Branched systems from covers of the source

A cover adapted to deformation discs of order at least two is a system of branched charts: on a
disc chart the projection is a power of the coordinate about `1/2`, in the others it is the
coordinate, and high up and far down each puncture has one whole chart.  With changes of frame,
fields of complex structures that they carry into each other, and terms of order zero that turn
with one angle at the ends, the systems of the sections and of the values are those of a branched
system, so that what is proved of branched systems holds of the linearised operators of covers.

## Main results

* `BorderedFloer.Strips.SourceCover.ncard_fibre_of_discs`: the fibres off the values of the discs.
* `BorderedFloer.Strips.SourceCover.exists_branchedSystem`: the branched system of a cover.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover DiscBranchedCover EuclideanHalfSpace
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {r : ℝ} {g : ℕ}
  {ι κ : Type} [Fintype ι]

namespace SourceCover

variable (C : SourceCover H u v Pm Pp E r) (D : DeformationData v ι κ)

omit [BorderedRiemannSurface X] [Fintype ι] in
/-- The centre of a disc lies in its core, and the core is a neighbourhood of it. -/
theorem disc_symm_zero (l : ι) :
    (D.disc l).symm 0 ∈ D.core l ∧ D.disc l ((D.disc l).symm 0) = 0 ∧
      D.core l ∈ 𝓝 ((D.disc l).symm 0) ∧ v ((D.disc l).symm 0) = D.value l := by
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) (D.cut l).rOut := mem_closedBall_self (D.cut l).rOut_pos.le
  have h0t := D.closedBall_subset l h0
  have hd0 : D.disc l ((D.disc l).symm 0) = 0 := (D.disc l).right_inv h0t
  refine ⟨mem_image_of_mem _ h0, hd0, ?_, ?_⟩
  · filter_upwards [(D.disc l).open_source.mem_nhds ((D.disc l).map_target h0t),
      ((D.disc l).continuousAt ((D.disc l).map_target h0t)).preimage_mem_nhds
        (t := ball 0 (D.cut l).rOut) (by rw [hd0]; exact ball_mem_nhds _ (D.cut l).rOut_pos)]
      with q hq hq'
    exact ⟨D.disc l q, ball_subset_closedBall hq', (D.disc l).left_inv hq⟩
  · rw [D.eq_pow l _ ((D.disc l).map_target h0t), hd0, zero_pow (D.order_pos l).ne', add_zero]

omit [Fintype ι] in
/-- **The fibres off the values of the discs** have as many points as there are punctures at an
end. -/
theorem ncard_fibre_of_discs [CompactSpace X] (hv : IsStripMap v Pm Pp) {w : ℂ}
    (hw : w ∈ closedStrip) (hne : ∀ l, w ≠ D.value l) :
    {q | q ∉ Pm ∪ Pp ∧ v q = w}.ncard = Pm.ncard := by
  have hf := hv.isDiscMap
  have hnc := hv.isNowhereConstant
  obtain ⟨d, hd⟩ := hf.exists_degree hnc
  have hcirc : ∀ q, ‖completion v Pm Pp q‖ = 1 →
      DiscBranchedCover.IsSimplePoint (completion v Pm Pp) q := fun q hq =>
    hf.isSimplePoint_of_mem_boundary hnc (hf.mem_boundary_of_norm_eq_one hnc hq)
  have hsimple : ∀ q, completion v Pm Pp q = toDisc w →
      DiscBranchedCover.IsSimplePoint (completion v Pm Pp) q := fun q hq => by
    obtain ⟨hqP, hvq⟩ := (hv.completion_fibre hw).subset hq
    by_cases hb : q ∈ (𝓡∂ 2).boundary X
    · refine hcirc q ?_
      rw [hq]
      exact norm_toDisc_of_line (hvq ▸ hv.boundary q hb hqP)
    · set e := chartAt (EuclideanHalfSpace 2) q
      have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ _
      have hqe : q ∈ e.source := mem_chart_source _ _
      have hi : 0 < (coord e q).im :=
        (coord_im_nonneg e q).lt_of_ne fun h' =>
          hb ((coord_im_eq_zero_iff he hqe).1 h'.symm)
      have ht := (coord_mem_half e hqe).2
      obtain ⟨U, hU, hinj⟩ := hv.exists_injOn_nhds_of_deriv_ne_zero he hi ht fun h0 => by
        obtain ⟨l, hl, hl0⟩ := D.critical e he _ hi ht h0
        rw [param_coord e hqe] at hl hl0
        exact hne l (by rw [← hvq, D.eq_pow l q hl, hl0, zero_pow (D.order_pos l).ne', add_zero])
      rw [param_coord e hqe] at hU
      refine ⟨U ∩ (Pm ∪ Pp)ᶜ, inter_mem hU (hv.finite.isClosed.isOpen_compl.mem_nhds hqP),
        fun a ha b hb hab => hinj ha.1 hb.1 ?_⟩
      rw [IsStripMap.completion_of_notMem ha.2, IsStripMap.completion_of_notMem hb.2] at hab
      exact toDisc_inj (hv.strip a ha.2) (hv.strip b hb.2) hab
  have hP : Pm.ncard = d := by
    rw [← (hd 1 (by simp)).2 fun q hq => hcirc q (by rw [hq, norm_one])]
    exact congrArg Set.ncard (Set.ext fun q => hv.completion_eq_one_iff.symm)
  rw [← hv.completion_fibre hw, hP]
  exact (hd _ (norm_toDisc_le hw)).2 hsimple

omit [BorderedRiemannSurface X] [Fintype ι] in
/-- A chart about a disc is not the projection, so its region lies in the open strip. -/
theorem region_disc_subset {l : ι} {i : Fin C.size} (hord : 2 ≤ D.order l)
    (hcore : D.core l ⊆ (C.chart i).source) (hsub : C.nbhd i ⊆ (D.disc l).source) {s : ℝ}
    (hs : 0 < s) (heq : EqOn (C.chart i).toFun (fun p => 1 / 2 + D.disc l p / (4 * s))
      (C.chart i).source) : (C.chart i).region ⊆ openStrip := by
  refine (C.chart i).kind.resolve_left fun hk => ?_
  set δ := (D.cut l).rOut
  have hδ : 0 < δ := (D.cut l).rOut_pos
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ δ → D.value l + (t : ℂ) ^ D.order l =
      1 / 2 + (t : ℂ) / (4 * s) := fun t ht htδ => by
    have hmem : (t : ℂ) ∈ closedBall (0 : ℂ) δ := by
      simpa [mem_closedBall_zero_iff, abs_of_nonneg ht] using htδ
    have htt := D.closedBall_subset l hmem
    have hp : (D.disc l).symm t ∈ (C.chart i).source := hcore (mem_image_of_mem _ hmem)
    have h1 := heq hp
    rw [hk hp, D.eq_pow l _ (hsub (C.mem_nbhd hp))] at h1
    simpa [(D.disc l).right_inv htt] using h1
  have h0 := key 0 le_rfl hδ.le
  simp only [Complex.ofReal_zero, zero_pow (D.order_pos l).ne', add_zero, zero_div] at h0
  have h1 := key δ hδ.le le_rfl
  have h2 := key (δ / 2) (by positivity) (by linarith)
  rw [h0, add_right_inj] at h1 h2
  have e1 : δ ^ D.order l = δ / (4 * s) := by exact_mod_cast h1
  have e2 : (δ / 2) ^ D.order l = δ / 2 / (4 * s) := by exact_mod_cast h2
  have e3 : (2 : ℝ) ^ D.order l = 2 := by
    rw [div_pow, e1] at e2
    field_simp at e2
    linarith
  have e4 : (2 : ℝ) ^ 2 ≤ 2 ^ D.order l := pow_le_pow_right₀ one_le_two hord
  linarith

variable (hv : IsStripMap v Pm Pp)
  {L : Fin C.size → Fin C.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
  {K : Fin C.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
include hv

/-- A height beyond which the points of the strip lie in the chart of a puncture at the upper end,
where its cut-off function is one and the other functions vanish. -/
theorem eventually_end_top {p : X} (hp : p ∈ Pp) {i : Fin C.size} (hi : p ∈ C.nbhd i) :
    ∀ᶠ T in atTop, ∀ w ∈ closedStrip, T ≤ w.im → w ∈ (C.chart i).target ∧
      C.psi i ((C.chart i).invFun w) = 1 ∧ ∀ j, j ≠ i →
        (C.chart i).invFun w ∉ tsupport (C.psi j) ∪ tsupport (C.plateau j) := by
  have hN : {q | C.psi i q = 1 ∧
      ∀ j, j ≠ i → q ∉ tsupport (C.psi j) ∪ tsupport (C.plateau j)} ∈ 𝓝 p := by
    refine inter_mem (C.eventually_psi_eq_one (.inl (.inr hp)) hi) (eventually_all.2 fun j => ?_)
    by_cases hj : j = i
    · exact .of_forall fun _ h => absurd hj h
    · exact ((((isClosed_tsupport _).union (isClosed_tsupport _)).isOpen_compl.eventually_mem
        fun h => hj (C.puncture_unique p (.inl (.inr hp)) j i
          (h.elim (fun h => C.psi_subset j h) fun h => C.plateau_subset j h) hi))).mono
          fun _ h _ => h
  obtain ⟨R, hR⟩ := exists_high_top hv hp (C.chart i) (C.insert_source_mem_nhds (.inr hp) hi)
    (C.coord_eq i ⟨p, hi, hv.subset_boundary (.inr hp)⟩) hN
  filter_upwards [eventually_gt_atTop R] with T hT w hw hwT
  obtain ⟨h1, h2, h3⟩ := hR w hw (hT.trans_le hwT)
  exact ⟨h1, h2, h3⟩

/-- The same far down at a puncture at the lower end. -/
theorem eventually_end_bot {p : X} (hp : p ∈ Pm) {i : Fin C.size} (hi : p ∈ C.nbhd i) :
    ∀ᶠ T in atTop, ∀ w ∈ closedStrip, w.im ≤ -T → w ∈ (C.chart i).target ∧
      C.psi i ((C.chart i).invFun w) = 1 ∧ ∀ j, j ≠ i →
        (C.chart i).invFun w ∉ tsupport (C.psi j) ∪ tsupport (C.plateau j) := by
  have hN : {q | C.psi i q = 1 ∧
      ∀ j, j ≠ i → q ∉ tsupport (C.psi j) ∪ tsupport (C.plateau j)} ∈ 𝓝 p := by
    refine inter_mem (C.eventually_psi_eq_one (.inl (.inl hp)) hi) (eventually_all.2 fun j => ?_)
    by_cases hj : j = i
    · exact .of_forall fun _ h => absurd hj h
    · exact ((((isClosed_tsupport _).union (isClosed_tsupport _)).isOpen_compl.eventually_mem
        fun h => hj (C.puncture_unique p (.inl (.inl hp)) j i
          (h.elim (fun h => C.psi_subset j h) fun h => C.plateau_subset j h) hi))).mono
          fun _ h _ => h
  obtain ⟨R, hR⟩ := exists_high_bot hv hp (C.chart i) (C.insert_source_mem_nhds (.inl hp) hi)
    (C.coord_eq i ⟨p, hi, hv.subset_boundary (.inl hp)⟩) hN
  filter_upwards [eventually_gt_atTop (-R)] with T hT w hw hwT
  obtain ⟨h1, h2, h3⟩ := hR w hw (by linarith)
  exact ⟨h1, h2, h3⟩

omit [BorderedRiemannSurface X] in
/-- High up and far down every point is in the chart of a puncture at that end. -/
theorem eventually_end_covers [CompactSpace X] :
    ∀ᶠ T in atTop, ∀ q ∉ Pm ∪ Pp,
      (T ≤ (v q).im → ∃ i, (∃ p ∈ Pp, p ∈ C.nbhd i) ∧ q ∈ (C.chart i).source) ∧
      ((v q).im ≤ -T → ∃ i, (∃ p ∈ Pm, p ∈ C.nbhd i) ∧ q ∈ (C.chart i).source) := by
  set G : Set (Fin C.size) := {i | ∃ p ∈ Pm ∪ Pp, p ∈ C.nbhd i}
  set K' : Set X := (⋃ i ∈ G, C.nbhd i)ᶜ
  have hKc : IsCompact K' := (isOpen_biUnion fun i _ => C.isOpen_nbhd i).isClosed_compl.isCompact
  have hKs : K' ⊆ (Pm ∪ Pp)ᶜ := fun q hq hp => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (C.covers.symm.subset (mem_univ q))
    exact hq (mem_biUnion (show i ∈ G from ⟨q, hp, hi⟩) hi)
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (hv.continuousOn.mono hKs)
  have hbot : ∀ i, (C.nbhd i ∩ Pm).Nonempty → ∀ᶠ T in atTop,
      ∀ q ∈ (C.chart i).source, (v q).im < T := fun i hi => by
    obtain ⟨R, hR⟩ := C.region_bot i hi
    obtain ⟨p, hpi, hp⟩ := hi
    filter_upwards [eventually_gt_atTop R] with T hT q hq
    have h := ((C.chart i).mem_region hq).1
    rw [C.coord_eq i ⟨p, hpi, hv.subset_boundary (.inl hp)⟩ hq, hR] at h
    exact lt_trans h hT
  have htop : ∀ i, (C.nbhd i ∩ Pp).Nonempty → ∀ᶠ T in atTop,
      ∀ q ∈ (C.chart i).source, -T < (v q).im := fun i hi => by
    obtain ⟨R, hR⟩ := C.region_top i hi
    obtain ⟨p, hpi, hp⟩ := hi
    filter_upwards [eventually_gt_atTop (-R)] with T hT q hq
    have h := ((C.chart i).mem_region hq).1
    rw [C.coord_eq i ⟨p, hpi, hv.subset_boundary (.inr hp)⟩ hq, hR] at h
    have h' : R < (v q).im := h
    linarith
  have hbot' : ∀ᶠ T in atTop, ∀ i, (C.nbhd i ∩ Pm).Nonempty →
      ∀ q ∈ (C.chart i).source, (v q).im < T := eventually_all.2 fun i => by
    by_cases hi : (C.nbhd i ∩ Pm).Nonempty
    · exact (hbot i hi).mono fun T h _ => h
    · exact .of_forall fun T h => absurd h hi
  have htop' : ∀ᶠ T in atTop, ∀ i, (C.nbhd i ∩ Pp).Nonempty →
      ∀ q ∈ (C.chart i).source, -T < (v q).im := eventually_all.2 fun i => by
    by_cases hi : (C.nbhd i ∩ Pp).Nonempty
    · exact (htop i hi).mono fun T h _ => h
    · exact .of_forall fun T h => absurd h hi
  filter_upwards [hbot', htop', eventually_gt_atTop B] with T hTb hTt hTB q hq
  have hnear : T ≤ |(v q).im| → ∃ i ∈ G, q ∈ (C.chart i).source := fun h => by
    by_cases hK : q ∈ K'
    · have := (Complex.abs_im_le_norm (v q)).trans (hB q hK)
      linarith
    · obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 (not_not.1 hK)
      exact ⟨i, hi, C.source_eq i ▸ ⟨hqi, hq⟩⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨i, ⟨p, hp, hpi⟩, hqi⟩ := hnear (h.trans (le_abs_self _))
    rcases hp with hp | hp
    · exact absurd (hTb i ⟨p, hpi, hp⟩ q hqi) (not_lt.2 h)
    · exact ⟨i, ⟨p, hp, hpi⟩, hqi⟩
  · obtain ⟨i, ⟨p, hp, hpi⟩, hqi⟩ := hnear (le_trans (by linarith) (neg_le_abs _))
    rcases hp with hp | hp
    · exact ⟨i, ⟨p, hp, hpi⟩, hqi⟩
    · exact absurd (hTt i ⟨p, hpi, hp⟩ q hqi) (not_lt.2 h)

open scoped Classical in
/-- **The branched system of a cover.**  The charts about the discs are the branched ones, with
the orders and values of the discs; the frames, complex structures and terms of order zero are
those given; the systems are those of the cover for the frames of sections and of values, read by
the readings of the cover and cut off by its cut-offs. -/
theorem exists_branchedSystem [CompactSpace X] {f : ι → Fin C.size} {s : ι → ℝ}
    (hf : Function.Injective f)
    (hord : ∀ l, 2 ≤ D.order l)
    (hdisc : ∀ l, D.core l ⊆ (C.chart (f l)).source ∧ C.nbhd (f l) ⊆ (D.disc l).source ∧
      0 < s l ∧ EqOn (C.chart (f l)).toFun (fun p => 1 / 2 + D.disc l p / (4 * s l))
        (C.chart (f l)).source)
    (hother : ∀ i ∉ range f, EqOn (C.chart i).toFun v (C.chart i).source ∧
      ∀ l, Disjoint (C.nbhd i) (D.core l))
    (hg : Pm.ncard = g) (hL : C.IsFrame L) (hK : C.IsFibreStructure L K)
    (hL' : C.IsFrame (C.valueFrame L K))
    {J A : Fin C.size → ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hJ : ∀ i, ∀ q ∈ (C.chart i).source \ E,
      J i (equivRealProdCLM ((C.chart i).toFun q)) = K i q)
    (hm : ∀ i, ContDiffOn ℝ ∞ (J i) (equivRealProdCLM.symm ⁻¹' (C.chart i).target) ∧
      ∀ x ∈ equivRealProdCLM.symm ⁻¹' (C.chart i).target,
        (∀ w, J i x (J i x w) = -w) ∧ 0 < (J i x (fun _ => 1) 0).im)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) (equivRealProdCLM.symm ⁻¹' (C.chart i).target))
    {φ : ℝ} (hφ : ∀ n : ℤ, φ ≠ n * Real.pi)
    (hend : ∀ i, ((C.nbhd i ∩ Pp).Nonempty → ∀ᶠ T in atTop, ∀ x ∈ strip, T ≤ x.2 →
        J i x = J i (x.1, T) ∧ A i x = CR.diagTerm (fun _ _ => φ) (0, 0)) ∧
      ((C.nbhd i ∩ Pm).Nonempty → ∀ᶠ T in atTop, ∀ x ∈ strip, x.2 ≤ -T →
        J i x = J i (x.1, -T) ∧ A i x = CR.diagTerm (fun _ _ => φ) (0, 0))) :
    ∃ B : Index.BranchedSystem X g (C.system hv hL) (C.system hv hL'),
      B.proj = v ∧ B.bot = Pm ∧ B.top = Pp ∧
      (∀ i, (B.chart i).toPartialEquiv = (C.chart i).toPartialEquiv) ∧
      B.branched = Finset.univ.image f ∧
      (∀ l, B.order (f l) = D.order l ∧ B.value (f l) = D.value l) ∧
      B.change = L ∧ B.lead = J ∧ B.zeroth = A ∧ B.angle = φ ∧
      B.psi = (fun i => ⇑(C.psi i)) ∧ B.IsReading (C.reading hv hL) (C.cutoff hv hL') := by
  -- the charts about the discs
  have hnp : ∀ l, ∀ q ∈ C.nbhd (f l), q ∉ Pm ∪ Pp := fun l q hq hp =>
    D.inside l q ((hdisc l).2.1 hq) (hv.subset_boundary hp)
  have hreg : ∀ l, (C.chart (f l)).region ⊆ openStrip := fun l =>
    C.region_disc_subset D (hord l) (hdisc l).1 (hdisc l).2.1 (hdisc l).2.2.1 (hdisc l).2.2.2
  have hbr : ∀ {i}, i ∈ Finset.univ.image f → ∃ l, f l = i := fun {i} hi => by
    simpa using hi
  have hunbr : ∀ {i}, i ∉ Finset.univ.image f → i ∉ range f := fun {i} hi h => hi (by simpa using h)
  have hend_disc : ∀ {i p}, p ∈ Pm ∪ Pp → p ∈ C.nbhd i → i ∉ Finset.univ.image f :=
    fun {i p} hp hpi hi => by
      obtain ⟨l, rfl⟩ := hbr hi
      exact hnp l p hpi hp
  -- the charts at the ends
  obtain ⟨d, hdm, hdp, -⟩ := hv.exists_degree
  have hgp : Pp.ncard = g := hdp.trans (hdm.symm.trans hg)
  have : Finite Pm := (hv.finite.subset subset_union_left).to_subtype
  have : Finite Pp := (hv.finite.subset subset_union_right).to_subtype
  let em : Fin g ≃ Pm := (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, hg])).symm
  let ep : Fin g ≃ Pp := (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, hgp])).symm
  have hcov : ∀ p : X, ∃ i, p ∈ C.nbhd i := fun p =>
    mem_iUnion.1 (C.covers.symm.subset (mem_univ p))
  choose ch hch using hcov
  set eT : Fin g → Fin C.size := fun j => ch (ep j) with heT
  set eB : Fin g → Fin C.size := fun j => ch (em j) with heB
  have hTi : Function.Injective eT := fun a b h => ep.injective (Subtype.ext
    (C.puncture_single (eT a) ⟨.inl (.inr (ep a).2), hch _⟩
      ⟨.inl (.inr (ep b).2), h.symm ▸ hch _⟩))
  have hBi : Function.Injective eB := fun a b h => em.injective (Subtype.ext
    (C.puncture_single (eB a) ⟨.inl (.inl (em a).2), hch _⟩
      ⟨.inl (.inl (em b).2), h.symm ▸ hch _⟩))
  obtain ⟨Tc, hTtop, hTbot, hTcov, hTval, hTA, hTA'⟩ := (((eventually_all.2 fun j : Fin g =>
    C.eventually_end_top hv (ep j).2 (hch (ep j))).and <| (eventually_all.2 fun j : Fin g =>
    C.eventually_end_bot hv (em j).2 (hch (em j))).and <|
    (C.eventually_end_covers hv).and <| (eventually_all.2 fun l : ι =>
    eventually_gt_atTop |(D.value l).im|).and <| (eventually_all.2 fun j : Fin g =>
    (hend (eT j)).1 ⟨ep j, hch _, (ep j).2⟩).and <| eventually_all.2 fun j : Fin g =>
    (hend (eB j)).2 ⟨em j, hch _, (em j).2⟩)).exists
  have hns : ∀ i, Disjoint (C.chart i).source (Pm ∪ Pp) := C.disjoint_source
  let c0 : Index.BranchedCharts X (Fin C.size) g :=
    { proj := v
      bot := Pm
      top := Pp
      isStripMap := hv
      chart := C.chart
      disjoint_punctures := hns
      covers := fun q hq => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (C.covers.symm.subset (mem_univ q))
        exact ⟨i, C.source_eq i ▸ ⟨hi, hq⟩⟩
      branched := Finset.univ.image f
      order := Function.extend f D.order 0
      center := fun _ => 1 / 2
      value := Function.extend f D.value 0
      scale := Function.extend f (fun l => (4 * (s l : ℂ)) ^ D.order l) 0
      nondegenerate := fun i hi => by
        obtain ⟨l, rfl⟩ := hbr hi
        rw [hf.extend_apply, hf.extend_apply]
        exact ⟨hord l, pow_ne_zero _ (by simpa using (hdisc l).2.2.1.ne')⟩
      region_branched := fun i hi => by
        obtain ⟨l, rfl⟩ := hbr hi
        obtain ⟨hc, hd0, -, -⟩ := disc_symm_zero D l
        have hp := (hdisc l).1 hc
        have h := ((C.chart (f l)).mem_region hp).1
        rw [(hdisc l).2.2.2 hp] at h
        simp only [hd0, zero_div, add_zero] at h
        exact ⟨h, hreg l, C.region_bounded _ (disjoint_left.2 fun q hq => hnp l q hq)⟩
      proj_branched := fun i hi q hq => by
        obtain ⟨l, rfl⟩ := hbr hi
        rw [hf.extend_apply, hf.extend_apply, hf.extend_apply, (hdisc l).2.2.2 hq,
          D.eq_pow l q ((hdisc l).2.1 (C.mem_nbhd hq)), Index.powerMap, add_sub_cancel_left,
          ← mul_pow, mul_div_cancel₀ _ (by simpa using (hdisc l).2.2.1.ne')]
      proj_eq := fun i hi => (hother i (hunbr hi)).1
      value_mem := fun i hi => by
        obtain ⟨l, rfl⟩ := hbr hi
        obtain ⟨hc, -, -, hval⟩ := disc_symm_zero D l
        rw [hf.extend_apply, ← hval]
        exact hv.re_mem_Ioo (D.inside l _ ((hdisc l).2.1 (C.mem_nbhd ((hdisc l).1 hc))))
      ncard_fibre := fun w hw hne => (ncard_fibre_of_discs D hv hw fun l h =>
        hne (f l) (by simp) (by rw [hf.extend_apply, h])).trans hg
      psi := fun i => C.psi i
      chi := fun i => C.plateau i
      sum_psi := fun q _ => by
        rw [← finsum_eq_sum_of_fintype]
        exact C.psi.sum_eq_one (mem_univ q)
      chi_eq_one := fun i q _ hq =>
        (eventually_nhdsSet_iff_forall.1 (C.plateau_one i) q hq).self_of_nhds
      support_subset := fun i => ⟨fun q hq => C.source_eq i ▸ ⟨C.psi_subset i hq.1, hq.2⟩,
        fun q hq => C.source_eq i ▸ ⟨C.plateau_subset i hq.1, hq.2⟩⟩
      support_branched := fun i hi => by
        obtain ⟨l, rfl⟩ := hbr hi
        refine ⟨fun q hq => ?_, fun q hq => ?_⟩
        · exact C.source_eq (f l) ▸ ⟨C.psi_subset _ hq, hnp l q (C.psi_subset _ hq)⟩
        · exact C.source_eq (f l) ▸ ⟨C.plateau_subset _ hq, hnp l q (C.plateau_subset _ hq)⟩
      smooth_cut := fun i j => by
        have h1 := (contMDiffOn_stripChart_symm hv (C.chart j) (hns j)).comp
          equivRealProdCLM.symm.contDiff.contMDiff.contMDiffOn
          (s := equivRealProdCLM.symm ⁻¹' (C.chart j).target) fun x hx => hx
        exact ⟨contMDiffOn_iff_contDiffOn.1 ((C.psi i).contMDiff.comp_contMDiffOn h1),
          contMDiffOn_iff_contDiffOn.1 ((C.plateau i).contMDiff.comp_contMDiffOn h1)⟩
      core := fun i hi => by
        obtain ⟨l, rfl⟩ := hbr hi
        obtain ⟨hc, hd0, hnb, -⟩ := disc_symm_zero D l
        have hp := (hdisc l).1 hc
        have hp0 : (C.chart (f l)).invFun (1 / 2) = (D.disc l).symm 0 := by
          have h := (C.chart (f l)).left_inv' hp
          rw [(hdisc l).2.2.2 hp] at h
          simpa [hd0] using h
        rw [hp0]
        filter_upwards [hnb] with q hq
        have hoff : ∀ j, j ≠ f l → q ∉ C.nbhd j := fun j hj hqj => by
          by_cases hr : j ∈ range f
          · obtain ⟨l', rfl⟩ := hr
            exact disjoint_left.1 (D.disjoint fun h => hj (congrArg f h)) ((hdisc l').2.1 hqj)
              ((hdisc l).2.1 (C.mem_nbhd ((hdisc l).1 hq)))
          · exact disjoint_left.1 ((hother j hr).2 l) hqj hq
        refine ⟨?_, fun j hj h => hoff j hj (C.mem_nbhd h)⟩
        have hsum := C.psi.sum_eq_one (mem_univ q)
        rwa [finsum_eq_single _ (f l) fun j hj => image_eq_zero_of_notMem_tsupport
          fun h => hoff j hj (C.psi_subset j h)] at hsum
      endTop := eT
      endBot := eB
      end_injective := ⟨hTi, hBi⟩
      end_unbranched := fun j => ⟨hend_disc (.inr (ep j).2) (hch _),
        hend_disc (.inl (em j).2) (hch _)⟩
      height := Tc
      end_top := hTtop
      end_bot := hTbot
      end_covers := fun q hq => ⟨fun h => by
          obtain ⟨i, ⟨p, hp, hpi⟩, hqi⟩ := (hTcov q hq).1 h
          obtain ⟨j, hj⟩ := ep.surjective ⟨p, hp⟩
          refine ⟨j, ?_⟩
          rwa [show eT j = i from C.puncture_unique p (.inl (.inr hp)) _ _
            (by simpa [heT, hj] using hch p) hpi],
        fun h => by
          obtain ⟨i, ⟨p, hp, hpi⟩, hqi⟩ := (hTcov q hq).2 h
          obtain ⟨j, hj⟩ := em.surjective ⟨p, hp⟩
          refine ⟨j, ?_⟩
          rwa [show eB j = i from C.puncture_unique p (.inl (.inl hp)) _ _
            (by simpa [heB, hj] using hch p) hpi]⟩
      value_lt := fun i hi => by
        obtain ⟨l, rfl⟩ := hbr hi
        rw [hf.extend_apply]
        exact hTval l }
  have hpt : ∀ {i x}, x ∈ c0.dom i → c0.point i x ∈ (C.chart i).source := fun {i x} hx =>
    c0.point_mem_source hx
  have hne : ∀ {i j q}, i ≠ j → q ∈ (C.chart i).source → q ∈ (C.chart j).source → q ∉ E :=
    fun {i j q} hij hi hj => C.notMem_east hij (C.mem_nbhd hi) (C.mem_nbhd hj)
  have hJc : ∀ {i q}, q ∈ (C.chart i).source → q ∉ E → J i (c0.coords i q) = K i q :=
    fun {i q} hq hqE => hJ i q ⟨hq, hqE⟩
  have hfield : ∀ (M : Fin C.size → Fin C.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))
      (hM : C.IsFrame M) {a b : Fin C.size → X → ℝ} (ha : C.IsWeight a) (hb : C.IsWeight b)
      (k i : Fin C.size) (x : ℝ × ℝ), x ∈ strip →
      (C.transfer hv hM ha hb k i).mult x =
        if x ∈ c0.dom k ∧ c0.point k x ∈ (C.chart i).source then
          (a k (c0.point k x) * b i (c0.point k x)) • M k i (c0.point k x)
        else 0 := fun M hM a b ha hb k i x hx => by
    refine (C.transfer_mult hv hM ha hb k i hx).trans ?_
    by_cases hxt : equivRealProdCLM.symm x ∈ (C.chart k).target
    · rw [chartField_of_mem _ _ hxt]
      by_cases hxi : c0.point k x ∈ (C.chart i).source
      · rw [if_pos ⟨hxt, hxi⟩]
        rfl
      · rw [if_neg fun h => hxi h.2]
        refine C.field_eq_zero fun h => hxi (C.mem_source (hpt hxt) (hb.subset i ?_))
        exact h.2
    · rw [chartField_of_notMem _ _ hxt, if_neg (fun h : x ∈ c0.dom k ∧ _ => hxt h.1)]
  refine ⟨{ toBranchedCharts := c0
            change := L
            lead := J
            zeroth := A
            change_self := hL.self
            change_comp := fun a b c q ha hb hc => ?_
            change_real := fun a b q ha hb hq w hw => ?_
            change_lead := fun a b q ha hb => ?_
            smooth_change := fun a b => ?_
            smooth_coeff := fun i => ⟨(hm i).1, hA i⟩
            lead_sq := fun i x hx => ((hm i).2 x hx).1
            positive := fun i x hx => ((hm i).2 x hx).2
            angle := φ
            angle_ne := hφ
            leadTop := fun j t => J (eT j) (t, Tc)
            leadBot := fun j t => J (eB j) (t, -Tc)
            coeff_top := hTA
            coeff_bot := hTA'
            glue_field := fun a b x hx => ?_
            glue_field' := fun a b x hx => ?_
            glue_map := fun a b x hx hb T hT => ?_
            glue_map_id := fun a b ha hb => ?_ },
    rfl, rfl, rfl, fun _ => rfl, rfl, fun l => ⟨hf.extend_apply _ _ l, hf.extend_apply _ _ l⟩,
    rfl, rfl, rfl, rfl, rfl,
    { reading_mult := fun j i x hx => hfield L hL C.isWeight_plateau C.isWeight_plateau j i x hx
      reading_map := fun j i => ?_
      cutoff_mult := fun j x hx => ?_
      cutoff_map := fun j => rfl }⟩
  · by_cases hE : q ∈ E
    · obtain rfl : a = b := by_contra fun h => hne h ha hb hE
      rw [hL.self a q ha]
      exact ContinuousLinearMap.id_comp _
    · exact hL.comp a b c q ⟨⟨⟨ha, hb⟩, hc⟩, hE⟩
  · rcases eq_or_ne a b with rfl | hab
    · rwa [hL.self a q ha]
    refine hL.real a b q ⟨⟨ha, hb⟩, hne hab ha hb⟩ ?_ w hw
    refine (hv.mem_boundary_iff_re (disjoint_left.1 (hns a) ha)).2 fun h => ?_
    rcases hq with hq | hq
    · exact h.1.ne' hq
    · exact h.2.ne hq
  · rcases eq_or_ne a b with rfl | hab
    · rw [hL.self a q ha, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
    have hE := hne hab ha hb
    rw [hJc ha hE, hJc hb hE]
    exact ContinuousLinearMap.ext fun w => hK.intertwine a b hab q ⟨⟨ha, hb⟩, hE⟩ w
  · rcases eq_or_ne a b with rfl | hab
    · exact contDiffOn_const.congr fun x hx => hL.self a _ hx.2
    refine contMDiffOn_iff_contDiffOn.1 ((hL.smooth a b).comp
      (((contMDiffOn_stripChart_symm hv (C.chart a) (hns a)).comp
        equivRealProdCLM.symm.contDiff.contMDiff.contMDiffOn
        (s := c0.dom a) fun x hx => hx).mono fun x hx => hx.1) fun x hx => ?_)
    exact ⟨⟨hpt hx.1, hx.2⟩, hne hab (hpt hx.1) hx.2⟩
  · rw [show ((C.system hv hL).glue a b).mult x = _ from
      hfield L hL C.isWeight_psi C.isWeight_plateau a b x hx, Index.glueField]
    simp only [ContinuousLinearMap.comp_id]
    rfl
  · rw [show ((C.system hv hL').glue a b).mult x = _ from
      hfield _ hL' C.isWeight_psi C.isWeight_plateau a b x hx, Index.glueField]
    by_cases h : x ∈ c0.dom a ∧ c0.point a x ∈ (C.chart b).source
    · rw [if_pos h, if_pos h]
      congr 1
      have hq : (C.chart a).toFun (c0.point a x) = equivRealProdCLM.symm x :=
        (C.chart a).right_inv' h.1
      have hmap : deriv ((C.system hv hL').glue a b).map (equivRealProdCLM.symm x) =
          C.changeDeriv a b (c0.point a x) := by
        rw [show ((C.system hv hL').glue a b).map = C.chartChange a b from
          C.transfer_map hv hL' C.isWeight_psi C.isWeight_plateau a b, changeDeriv, hq]
      refine ContinuousLinearMap.ext fun w => ?_
      rw [valueFrame_apply hL (hpt h.1), hmap]
      rcases eq_or_ne a b with rfl | hab
      · simp [Index.cplxSMul]
      · rw [hJc h.2 (hne hab (hpt h.1) h.2)]
        simp [Index.cplxSMul, sub_eq_add_neg]
    · rw [if_neg h, if_neg h]
  · have hTm : T.map = C.chartChange a b := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl
      exacts [C.transfer_map hv hL C.isWeight_psi C.isWeight_plateau a b,
        C.transfer_map hv hL' C.isWeight_psi C.isWeight_plateau a b]
    have hq : (C.chart a).toFun (c0.point a x) = equivRealProdCLM.symm x :=
      (C.chart a).right_inv' hx
    have h1 := ((C.chartChange_spec a b).2.2.1 _ ⟨hpt hx, hb⟩).1
    rw [hq] at h1
    have h2 := C.holoMap_chartChange (hpt hx) hb
    rw [hq, ContinuousLinearEquiv.apply_symm_apply] at h2
    rw [hTm]
    exact ⟨h1, h2⟩
  · rw [show ((C.system hv hL').glue a b).map = C.chartChange a b from
      C.transfer_map hv hL' C.isWeight_psi C.isWeight_plateau a b]
    rcases eq_or_ne a b with rfl | hab
    · rw [C.chartChange_self]
      exact fun z _ => rfl
    rw [chartChange, if_neg hab]
    exact ((C.chart a).exists_change (C.chart b)).choose_spec.2.2.2.2.2
      (hother a (hunbr ha)).1 (hother b (hunbr hb)).1
  · exact (C.transfer_map hv hL C.isWeight_plateau C.isWeight_plateau j i).trans
      (C.transfer_map hv hL C.isWeight_psi C.isWeight_plateau j i).symm
  · refine (hfield _ hL' C.isWeight_psi C.isWeight_plateau j j x hx).trans ?_
    by_cases h : x ∈ c0.dom j
    · rw [if_pos ⟨h, hpt h⟩, if_pos h, C.psi_mul_plateau, hL'.self j _ (hpt h)]
    · rw [if_neg fun h' => h h'.1, if_neg h]

end SourceCover

end BorderedFloer.Strips

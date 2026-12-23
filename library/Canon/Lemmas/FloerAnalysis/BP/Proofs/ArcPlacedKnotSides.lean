/-
Arc placed diagrams with one basepoint are placed at sides of the knot.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPieces
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlacedStraight
import Canon.Lemmas.FloerAnalysis.BP.Proofs.SphereClass
import Canon.Lemmas.FloerAnalysis.BP.Proofs.SystemSphere
import Canon.Lemmas.FloerAnalysis.BP.Proofs.SystemSegment
import Canon.Lemmas.FloerAnalysis.MOV.DiagramsJoined
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotDiagramOfCharts
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotDiagramSide
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SmallUnknotSingly

/-!
# Knot sides of arc placed diagrams

With one basepoint the knot of an arc placed diagram has one arc below and one arc above the
surface.  Each shadow is homotopic, over the surface capped along the circles, to an embedded
segment between the same two marks, so both arcs of the straightened knot have normal charts over
parametrised planes with the same feet, and the side is a side of the knot.

## Main results

* `FloerAnalysis.BP.IsArcPlaced.finite_furtherPoints`: the further points are finitely many.
* `FloerAnalysis.BP.IsArcPlaced.exists_isKnotDiagramOf`: with one basepoint the diagram is of the
  knot.
* `FloerAnalysis.BP.arcPlacedKnotSides`: with one basepoint there is a knot side.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff Real

namespace FloerAnalysis.BP

open Canon MOV

variable {M : Canon.ClosedOrientedManifold 3}

/-- A shadow of an arc, run backwards, is one of the arc run backwards. -/
theorem HasShadow.reverse {S : Type*} [TopologicalSpace S] {K : Circle → M.carrier}
    {A : Set M.carrier} {e : S → M.carrier} {avoid : Set S} {θ θ' : ℝ}
    (h : HasShadow K A e avoid θ θ') : HasShadow K A e avoid θ' θ := by
  obtain ⟨σ, G, hσ, hG, hav, he, hc, hGA, hoff⟩ := h
  have hflip : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → 1 - s ∈ Icc (0 : ℝ) 1 := fun hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨fun s => σ (1 - s), fun p => G (1 - p.1, p.2),
    hσ.comp (continuous_const.sub continuous_id).continuousOn fun s hs => hflip hs,
    hG.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp => ⟨hflip hp.1, hp.2⟩,
    fun s hs => hav _ (hflip hs), fun s hs => ⟨(he _ (hflip hs)).1, ?_⟩, fun t ht => ?_,
    fun p hp => hGA _ ⟨hflip hp.1, hp.2⟩,
    fun s hs t ht => hoff _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ t ht⟩
  · show G (1 - s, 1) = _
    rw [(he _ (hflip hs)).2, sub_sub_cancel, add_comm]
  · simp only [sub_zero, sub_self]
    exact (hc t ht).symm

/-- **Embedded shadows.**  A shadow off a system of circles which bound discs off the knot is
homotopic off the knot to the segment of a parametrised plane between its two ends. -/
private theorem exists_segmentShadow {S : Type} [TopologicalSpace S] [CompactSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ} {γ : Fin n → Circle → S} {avoid : Set S}
    (hX : Surface.IsOfType S n 0 0) (hn : 0 < n) (hγ : IsSystem avoid γ) {K : Circle → M.carrier}
    {A : Set M.carrier} {e : S → M.carrier} (he : IsEmbedding e) (hA : ∀ p, e p ∈ A) {x y : S}
    (hxy : x ≠ y) (hmark : ∀ p, e p ∈ range K → p = y ∨ p = x)
    (hd : ∀ i, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ range K ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (γ i u))
    {θ θ' : ℝ} (h : HasShadow K A e (⋃ i, range (γ i)) θ θ') (h0 : K (Circle.exp θ) = e x)
    (h1 : K (Circle.exp θ') = e y) :
    ∃ τ : EuclideanSpace ℝ (Fin 2) → S, IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ τ ∧ Injective τ ∧
      (∀ v, τ v ∉ ⋃ i, range (γ i)) ∧ τ !₂[-1, 0] = x ∧ τ !₂[1, 0] = y ∧
      IsAvoidingHomotopic A (range K) (fun s => e (τ !₂[2 * s - 1, 0]))
        fun s => K (Circle.exp ((1 - s) * θ + s * θ')) := by
  obtain ⟨σ, G, hσ, hG, hav, hends, hsides, hGA, hoff⟩ := h
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hσ0 : σ 0 = x := he.injective ((hends 0 i0).1.symm.trans ((hsides 0 i0).1.trans h0))
  have hσ1 : σ 1 = y := he.injective ((hends 1 i1).1.symm.trans ((hsides 0 i0).2.trans h1))
  have hx : x ∉ ⋃ i, range (γ i) := hσ0 ▸ hav 0 i0
  have hy : y ∉ ⋃ i, range (γ i) := hσ1 ▸ hav 1 i1
  obtain ⟨τ, hτ, hτi, hτγ, hτ0, hτ1⟩ := exists_segment_of_system hX hn hγ hx hy hxy
  refine ⟨τ, hτ, hτi, hτγ, hτ0, hτ1, ?_⟩
  set δ : ℝ → S := fun s => τ !₂[2 * s - 1, 0] with hδ
  have hδc : ContinuousOn δ (Icc 0 1) := (hτ.contMDiff.continuous.comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop))).continuousOn
  have hδ0 : δ 0 = x := by rw [← hτ0, hδ]; norm_num
  have hδ1 : δ 1 = y := by rw [← hτ1, hδ]; norm_num
  have hδin : ∀ s ∈ Ioo (0 : ℝ) 1, δ s ∉ ⋃ i, range (γ i) ∧ δ s ≠ y ∧ δ s ≠ x := fun s hs => by
    refine ⟨hτγ _, fun hm => ?_, fun hm => ?_⟩
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (hτi (hm.trans hτ1.symm))
      simp at this
      linarith [hs.2]
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (hτi (hm.trans hτ0.symm))
      simp at this
      linarith [hs.1]
  have hσin : ∀ s ∈ Ioo (0 : ℝ) 1, σ s ∉ ⋃ i, range (γ i) ∧ σ s ≠ y ∧ σ s ≠ x := fun s hs => by
    have hoff0 := hoff s hs 0 (left_mem_Ico.2 one_pos)
    rw [(hends s (Ioo_subset_Icc_self hs)).1] at hoff0
    exact ⟨hav s (Ioo_subset_Icc_self hs), fun hm => hoff0 (hm ▸ ⟨_, h1⟩),
      fun hm => hoff0 (hm ▸ ⟨_, h0⟩)⟩
  refine (isAvoidingHomotopic_of_system hX hn hγ hy hx hxy.symm he.continuous hA hmark hd hδc hσ
    hδin hσin hδ0 hδ1 hσ0 hσ1).trans ⟨G, hG, hends, fun t ht => ?_, hGA, hoff⟩
  simp only [comp_apply, hσ0, hσ1]
  exact ⟨(hsides t ht).1.trans h0, (hsides t ht).2.trans h1⟩

namespace IsArcPlaced

variable {D : PointedDiagram} {z : Set D.Surface} {K : Circle → M.carrier} {U : Set M.carrier}
  {e : D.Surface → M.carrier}

/-- The knot crosses the surface at isolated angles, so there are finitely many further
points. -/
theorem finite_furtherPoints (h : IsArcPlaced D z K U e) (hK : IsEmbedding K) : z.Finite := by
  have hU := isOpen_of_isSide h.isSide
  have hfr : ∀ {p : M.carrier}, p ∈ U ∨ p ∉ closure U → p ∉ frontier U := fun {p} hp hf => by
    rw [frontier, hU.interior_eq] at hf
    exact hp.elim hf.2 fun hp => hp hf.1
  set S := {s ∈ Icc (0 : ℝ) (2 * π) | K (Circle.exp s) ∈ frontier U}
  have hS : IsCompact S := isCompact_Icc.inter_right
    (isClosed_frontier.preimage (hK.continuous.comp Circle.exp.continuous))
  have hiso : ∀ s ∈ S, ∃ W ∈ 𝓝 s, W ∩ S ⊆ {s} := by
    rintro s ⟨-, hs⟩
    obtain ⟨x, hx, hxs⟩ : K (Circle.exp s) ∈ e '' (range D.w ∪ z) :=
      h.inter_eq.le ⟨mem_range_self _, hs⟩
    obtain ⟨θ, hθ, hev⟩ : ∃ θ, K (Circle.exp θ) = e x ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ),
        K (Circle.exp (θ + u)) ∉ frontier U ∧ K (Circle.exp (θ - u)) ∉ frontier U := by
      rcases hx with ⟨i, rfl⟩ | hx
      · obtain ⟨θ, hθ, hev⟩ := h.crossesOut i
        exact ⟨θ, hθ, hev.mono fun u hu => ⟨hfr (Or.inr hu.1), hfr (Or.inl hu.2)⟩⟩
      · obtain ⟨θ, hθ, hev⟩ := h.crossesIn x hx
        exact ⟨θ, hθ, hev.mono fun u hu => ⟨hfr (Or.inl hu.1), hfr (Or.inr hu.2)⟩⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hK.injective (hθ.trans hxs))
    obtain ⟨δ, hδ, hball⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
    refine ⟨Ioo (s - δ) (s + δ), Ioo_mem_nhds (by linarith [mem_Ioi.1 hδ])
      (by linarith [mem_Ioi.1 hδ]), ?_⟩
    rintro t ⟨ht, -, htf⟩
    by_contra hne
    rcases Ne.lt_or_gt hne with hlt | hgt
    · have := (hball (show s - t ∈ Ioc 0 δ from ⟨by linarith, by linarith [ht.1]⟩)).2
      rw [hm, show s + m * (2 * π) - (s - t) = t + m * (2 * π) by ring,
        IsArcIn.apply_add_turn K] at this
      exact this htf
    · have := (hball (show t - s ∈ Ioc 0 δ from ⟨by linarith, by linarith [ht.2]⟩)).1
      rw [hm, show s + m * (2 * π) + (t - s) = t + m * (2 * π) by ring,
        IsArcIn.apply_add_turn K] at this
      exact this htf
  choose! W hW hWS using hiso
  obtain ⟨T, hT, hcov⟩ := hS.elim_nhds_subcover W hW
  have hSfin : S.Finite := T.finite_toSet.subset fun s hs => by
    obtain ⟨t, ht, hst⟩ := mem_iUnion₂.1 (hcov hs)
    exact (hWS t (hT t ht) ⟨hst, hs⟩) ▸ ht
  refine Finite.of_finite_image ((hSfin.image fun s => K (Circle.exp s)).subset ?_)
    h.isEmbedding.injective.injOn
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨θ, hθ, -⟩ := h.crossesIn x hx
  obtain ⟨s, hs, hse⟩ :=
    Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos θ 0
  rw [zero_add] at hs
  refine ⟨s, ⟨Ico_subset_Icc_self hs, ?_⟩, ?_⟩
  · rw [← hse, hθ]
    exact h.range_eq.le (mem_range_self x)
  · show K (Circle.exp s) = e x
    rw [← hse, hθ]

end IsArcPlaced

/-- **Knot diagrams.**  An arc placed diagram with one basepoint is placed at a side of the knot,
and it is a diagram of the knot. -/
theorem IsArcPlaced.exists_isKnotDiagramOf [ConnectedSpace M.carrier]
    {L : Knot.Link (𝓡 3) M.carrier 1} {D : PointedDiagram} {z : Set D.Surface}
    {U₀ : Set M.carrier} {e : D.Surface → M.carrier} (h₀ : IsArcPlaced D z (L.toCircle 0) U₀ e)
    (hk : D.k = 1) :
    (∃ V e', IsKnotSide (L.toCircle 0) V ∧ IsKnotPlaced D z (L.toCircle 0) V e') ∧
      ∃ x, z = {x} ∧
        D.IsKnotDiagramOf (_root_.Manifold.Orientation.ofOther M.orientation) (fun _ => x) L := by
  have hzfin := h₀.finite_furtherPoints (L.isSmoothEmbedding_toCircle 0).isEmbedding
  obtain ⟨N, Φ, T, L', rfl, hm, hL', hLt, -, -, h, hst, -⟩ := h₀.exists_straightened hzfin
  set m := N.middle
  set K := L'.toCircle 0 with hKdef
  have hKs := L'.isSmoothEmbedding_toCircle 0
  have hK : IsEmbedding K := hKs.isEmbedding
  have hKe : ∀ t, K (Circle.exp t) = L' 0 t := fun t => L'.toCircle_exp 0 t
  have hKr : range K = range (L' 0) := L'.range_toCircle 0
  have hπ := Real.two_pi_pos
  have hfurther := h.isFurtherPoints hK.injective hzfin
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  set i₀ : Fin D.k := ⟨0, by omega⟩
  set w := D.w i₀
  -- one further point
  have hsysl := isSystem_lower (z := z) hk fun i => disjoint_right.2 fun p hp hi =>
    h.notMem_circles hp (Or.inl (mem_iUnion.2 ⟨i, hi⟩))
  have hsysu := isSystem_upper (z := z) hk fun i => disjoint_right.2 fun p hp hi =>
    h.notMem_circles hp (Or.inr (mem_iUnion.2 ⟨i, hi⟩))
  have hsub : z.Subsingleton := fun p hp q hq => by
    have hwA : w ∉ ⋃ i, range (D.lower i) := fun hw => D.w_notMem i₀ (Or.inl hw)
    have hin : ∀ r ∈ z, r ∈ connectedComponentIn (⋃ i, range (D.lower i))ᶜ w := fun r hr =>
      hsysl.isPreconnected_compl.subset_connectedComponentIn hwA subset_rfl
        fun hm => h.notMem_circles hr (Or.inl hm)
    exact (h.hasPointEach_lower hK hzfin w hwA).unique ⟨hp, hin p hp⟩ ⟨hq, hin q hq⟩
  -- the two arcs
  obtain ⟨θ, θ', hθ, ⟨x, hx, hx0⟩, hθ', hθin, hshl⟩ := h.lower_arc i₀
  obtain ⟨φ, φ', hφ, ⟨x', hx', hx'1⟩, hφw, hφin, hshu⟩ := h.upper_arc i₀
  obtain rfl := hsub hx hx'
  have hxw : x ≠ w := fun hh =>
    disjoint_left.1 hfurther.disjoint hx (Or.inr ⟨i₀, hh.symm⟩)
  have hne : K (Circle.exp θ) ≠ K (Circle.exp θ') := by
    rw [← hx0, hθ']
    exact h.isEmbedding.injective.ne hxw
  have hshort : ∀ {a b : ℝ} {W : Set M.carrier}, a < b → K (Circle.exp a) ∉ W →
      K (Circle.exp a) ≠ K (Circle.exp b) → (∀ s ∈ Ioo a b, K (Circle.exp s) ∈ W) →
      b < a + 2 * π := by
    intro a b W hab ha hab' hW
    by_contra! hge
    have hper : K (Circle.exp (a + 2 * π)) = K (Circle.exp a) :=
      congrArg K (Circle.periodic_exp a)
    rcases hge.lt_or_eq with hlt | heq
    · exact ha (hper ▸ hW _ ⟨by linarith, hlt⟩)
    · exact hab' (heq ▸ hper.symm)
  have hθ2 : θ' < θ + 2 * π :=
    hshort hθ (hx0 ▸ (h.mem_closure_diff x).2) hne hθin
  have hφ2 : φ' < φ + 2 * π :=
    hshort (W := (closure m.lowSide)ᶜ) hφ (fun hh => hh (hφw ▸ (h.mem_closure_diff _).1))
      (by rw [hφw, ← hx'1, ← hθ']; exact fun hh => hne (hx0.symm.trans hh.symm)) hφin
  obtain ⟨a, ha⟩ := Circle.exp_eq_exp.1 (hK.injective (hφw.trans hθ'.symm))
  obtain ⟨b, hb⟩ := Circle.exp_eq_exp.1 (hK.injective (hx'1.symm.trans hx0))
  have hba : b = a + 1 := by
    have h1 : (a : ℝ) < b := by nlinarith
    have h2 : (b : ℝ) < a + 2 := by nlinarith
    have h1' : a < b := by exact_mod_cast h1
    have h2' : b < a + 2 := by exact_mod_cast h2
    omega
  have hb' : φ' = θ + 2 * π + a * (2 * π) := by rw [hb, hba]; push_cast; ring
  -- the shadows as segments
  have hgenus : D.genus = D.d := by have := D.d_add_one; omega
  have hX : Surface.IsOfType D.Surface D.d 0 0 := hgenus ▸ D.isOfType
  have hmark : ∀ p, e p ∈ range K → p = w ∨ p = x := fun p hp =>
    (h.mark_of_mem_range hp).imp (fun ⟨j, hj⟩ => by rw [← hj, Subsingleton.elim j i₀])
      fun hpz => hsub hpz hx
  obtain ⟨τ₁, hτ₁, hτ₁i, hτ₁γ, hτ₁x, hτ₁w, G₁, hG₁c, hG₁e, hG₁s, hG₁A, hG₁off⟩ :=
    exists_segmentShadow hX D.d_pos hsysl h.isEmbedding (fun p => (h.mem_closure_diff p).1)
      hxw hmark h.lower_null hshl hx0.symm hθ'
  obtain ⟨τ₂, hτ₂, hτ₂i, hτ₂γ, hτ₂x, hτ₂w, G₂, hG₂c, hG₂e, hG₂s, hG₂A, hG₂off⟩ :=
    exists_segmentShadow hX D.d_pos hsysu h.isEmbedding
      (A := m.lowSideᶜ) (fun p => (h.mem_closure_diff p).2)
      hxw hmark h.upper_null hshu.reverse hx'1.symm hφw
  -- the charts
  obtain ⟨Φs, hΦs⟩ := exists_diffeomorph_middle m
    (Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) h.contMDiff h.isEmbedding.injective
      h.injective_mfderiv) h.range_eq
  have hloc : ∀ {τ : EuclideanSpace ℝ (Fin 2) → D.Surface},
      IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ τ → IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (Φs ∘ τ) :=
    fun hτ v => IsLocalDiffeomorphAt.comp (hg := Φs.isLocalDiffeomorph _) (hf := hτ v)
  have hU : IsOpen m.lowSide := isOpen_of_isSide h.isSide
  rw [hKr] at hG₁off hG₂off
  have hstr : ∀ {p : D.Surface} {t : ℝ}, K (Circle.exp t) = e p →
      IsStraightAt m.collar (range (L' 0)) (Φs p) := fun {p t} hp =>
    hst _ ⟨t, by rw [hΦs, ← hp, hKe]⟩
  obtain ⟨η₁, ψ₁, hψ₁, -⟩ := exists_arcNormalChart_of_homotopy
    (Bridge.isSideBicollar_closure_lowSide m) L' hθ.ne
    (abs_lt.2 ⟨by linarith, by linarith⟩) (hloc hτ₁) (Φs.injective.comp hτ₁i)
    (by simp only [comp_apply, hτ₁x, hΦs, ← hKe, hx0])
    (by simp only [comp_apply, hτ₁w, hΦs, ← hKe, hθ']; rfl)
    (fun s hs => interior_maximal subset_closure hU
      (hKe _ ▸ hθin _ ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩))
    (by rw [comp_apply, hτ₁x]; exact hstr hx0.symm)
    (by rw [comp_apply, hτ₁w]; exact hstr hθ')
    hG₁c (fun s hs => ⟨by rw [(hG₁e s hs).1, comp_apply, hΦs], (hG₁e s hs).2.trans (hKe _)⟩)
    (fun t ht => ⟨by
      rw [(hG₁s t ht).1, ← hKe, ← hx0]
      norm_num [hτ₁x], by
      rw [(hG₁s t ht).2, ← hKe, hθ']
      norm_num [hτ₁w]; rfl⟩)
    hG₁A hG₁off isOpen_univ (mapsTo_univ _ _)
  obtain ⟨η₂, ψ₂, hψ₂, -⟩ := exists_arcNormalChart_of_homotopy
    (Bridge.isSideBicollar_compl_lowSide m) L' hφ.ne'
    (abs_lt.2 ⟨by linarith, by linarith⟩) (hloc hτ₂) (Φs.injective.comp hτ₂i)
    (by simp only [comp_apply, hτ₂x, neg_zero, hΦs, ← hKe, hx'1])
    (by simp only [comp_apply, hτ₂w, neg_zero, hΦs, ← hKe, hφw]; rfl)
    (fun s hs => by
      rw [interior_compl, ← hKe]
      exact hφin _ ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩)
    (by rw [comp_apply, hτ₂x]; exact (hstr hx'1.symm).reverse)
    (by rw [comp_apply, hτ₂w]; exact (hstr hφw).reverse)
    hG₂c (fun s hs => ⟨by rw [(hG₂e s hs).1]; simp only [comp_apply, neg_zero, hΦs],
      (hG₂e s hs).2.trans (hKe _)⟩)
    (fun t ht => ⟨by
      rw [(hG₂s t ht).1, ← hKe, ← hx'1]
      norm_num [hτ₂x], by
      rw [(hG₂s t ht).2, ← hKe, hφw]
      norm_num [hτ₂w]; rfl⟩)
    hG₂A hG₂off isOpen_univ (mapsTo_univ _ _)
  have hcover : range K = L' 0 '' uIcc θ θ' ∪ L' 0 '' uIcc φ' φ := by
    rw [hKr]
    refine subset_antisymm ?_ (union_subset (image_subset_range _ _) (image_subset_range _ _))
    rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs, hse⟩ := (L'.periodic 0).exists_mem_Ico hπ t θ
    rw [hse]
    rcases le_or_gt s θ' with h1 | h1
    · exact Or.inl (mem_image_of_mem _ (Icc_subset_uIcc ⟨hs.1, h1⟩))
    · refine Or.inr ⟨s + a * (2 * π), Icc_subset_uIcc' ⟨?_, ?_⟩, ?_⟩
      · rw [ha]; linarith
      · rw [hb']; linarith [hs.2]
      · rw [← hKe, IsArcIn.apply_add_turn K, hKe]
  have hside : IsKnotSide K m.lowSide :=
    isKnotSide_of_normalCharts m hKs (hloc hτ₁) (Φs.injective.comp hτ₁i) (hloc hτ₂)
      (Φs.injective.comp hτ₂i) (congrArg Φs (hτ₂w.trans hτ₁w.symm))
      (congrArg Φs (hτ₂x.trans hτ₁x.symm)) hψ₁ hψ₂ hcover
  have hplaced : IsKnotPlaced D z K m.lowSide e :=
    { toIsPlaced := h.toIsPlaced
      k_eq_one := hk
      subsingleton := hsub
      crossesOut := h.crossesOut
      crossesIn := h.crossesIn
      inter_eq := h.inter_eq }
  have hΦ := hm.preserves.symm_diffeomorph
  have hcomp : Φ.symm ∘ K = L.toCircle 0 := by
    rw [hL', ← Function.comp_assoc]
    funext u
    simp
  refine ⟨⟨_, _, hcomp ▸ hside.map Φ.symm hΦ, hcomp ▸ hplaced.map Φ.symm hΦ⟩, ?_⟩
  obtain rfl : z = {x} := hsub.eq_singleton_of_mem hx
  have hi : ∀ i, D.w i = w := fun i => congrArg D.w (Subsingleton.elim i i₀)
  refine ⟨x, rfl, (isKnotDiagramOf_of_normalCharts hplaced (fun ⟨i, h⟩ => hxw (h.symm.trans (hi i)))
    hΦs hτ₁γ hτ₂γ ?_ hψ₁ hψ₂ hcover).map_diffeomorph Φ.symm
      ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2 hΦ)
        fun t => by rw [hLt, Φ.symm_apply_apply]⟩
  rintro p (⟨i, rfl⟩ | rfl)
  · exact ⟨1, abs_one, hτ₁w.trans (hi i).symm, hτ₂w.trans (hi i).symm⟩
  · exact ⟨-1, by simp, hτ₁x, hτ₂x⟩

/-- **Knot sides.**  An arc placed diagram with one basepoint is placed at a side of the knot. -/
theorem arcPlacedKnotSides : ArcPlacedKnotSides :=
  fun _ _ _ _ _ _ _ h hk => (h.exists_isKnotDiagramOf hk).1

end FloerAnalysis.BP

end

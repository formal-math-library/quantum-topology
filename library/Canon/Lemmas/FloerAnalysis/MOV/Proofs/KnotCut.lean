/-
Cuts of fields tangent to a knot through a given point, and with a birth inserted.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotSplit.Unique

/-!
# Cuts of tangent fields

For a field tangent to a knot the points crossed by a cut are dense after the field is made linear
at the critical points off the knot: at the two points on the knot no orbit comes from elsewhere
against the extremum. Through a crossed point passes a cut of the same field which is the height
near the point, moved to the first keeping the knot. A birth inserted in a chart off the knot
keeps the field tangent, so it changes a splitting relative to the knot into one.

## Main results

* `FloerAnalysis.IsKnotHeight.exists_dense_crossed`: crossed points are dense;
* `FloerAnalysis.IsKnotHeight.exists_eq_sub_nhds`: the cut through a point;
* `FloerAnalysis.KnotSplit.exists_knotSplitting_of_ne`,
  `FloerAnalysis.KnotSplit.exists_knotSplitting_of_eq`: the birth inserted.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.KnotSplit

variable {M : ClosedOrientedManifold 3} {K : Circle → M.carrier} {f h : M.carrier → ℝ}
  {X : M.carrier → EuclideanSpace ℝ (Fin 3)}

/-- An orbit along which a function rises does not end at a strict local minimum of it. -/
theorem not_tendsto_atTop_of_lt_near {g : M.carrier → ℝ} (hg : Continuous g) {γ : ℝ → M.carrier}
    (hmono : Monotone fun t => g (γ t)) {b : M.carrier} (hmin : ∀ᶠ y in 𝓝[≠] b, g b < g y)
    (hne : ∀ t, γ t ≠ b) : ¬Tendsto γ atTop (𝓝 b) := fun hlim => by
  obtain ⟨t, ht⟩ := (hlim.eventually (eventually_nhdsWithin_iff.1 hmin)).exists
  exact (ht (hne t)).not_ge
    (hmono.ge_of_tendsto ((hg.tendsto b).comp hlim) t)

/-- For some tangent field with the same cut the crossed points are dense. -/
theorem _root_.FloerAnalysis.IsKnotHeight.exists_dense_crossed
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) (hf : IsKnotHeight K f)
    (hm : IsMorseFunction (𝓡 3) f) (hs : IsSplitting f X h) (hT : IsTangentField K X) :
    ∃ Z ψ, IsSplitting f Z h ∧ IsTangentField K Z ∧ IsFlowOf ψ Z ∧
      Dense (IsFlowCut.crossed ψ h) := by
  classical
  set C := {q // IsCriticalPoint (𝓡 3) f q}
  have : Finite C := hm.finite_setOf_isCriticalPoint.to_subtype
  obtain ⟨i, e, he, hdis, hL⟩ := hm.exists_normalCharts
    (isClosed_eq hs.cut.contMDiff.continuous continuous_const) fun q hq =>
      hs.cut.ne_zero_of_field_eq_zero (hs.pseudoGradient.eq_zero q hq)
  have hcl := (isCompact_range hK.isEmbedding.continuous).isClosed
  set off : C → Set M.carrier := fun q => if q.1 ∈ range K then univ else (range K)ᶜ
  have hoff : ∀ q, off q ∈ 𝓝 q.1 := fun q => by
    simp only [off]
    split_ifs with hq
    exacts [univ_mem, hcl.isOpen_compl.mem_nhds hq]
  choose B hB hBc hBs using fun q : C => exists_mem_nhds_isClosed_subset
    (Filter.inter_mem ((e q).open_source.mem_nhds (he q).2.1.mem_source) (hoff q))
  obtain ⟨Z₀, hZ₀, hZ₀L, hlin₀⟩ := hs.pseudoGradient.exists_isLinearChart hm
    (fun q => (he q).2.1) hdis hBc (fun q => (hBs q).trans inter_subset_left)
    (fun q => mem_interior_iff_mem_nhds.2 (hB q)) hL
  set S := ⋃ q : {q : C // q.1 ∉ range K}, B q.1
  have hSc : IsClosed S := isClosed_iUnion_of_finite fun q => hBc q.1
  have hdisj : Disjoint S (range K) := disjoint_left.2 fun x hx hxK => by
    obtain ⟨q, hq⟩ := mem_iUnion.1 hx
    have := (hBs q.1 hq).2
    simp only [off, if_neg q.2] at this
    exact this hxK
  obtain ⟨χ, hχ0, hχ1, hχI⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞)) hSc hcl hdisj
  set Z : M.carrier → EuclideanSpace ℝ (Fin 3) := fun x => (1 - χ x) • Z₀ x + χ x • X x
  have hZ : IsPseudoGradient f Z := by
    refine ⟨((contMDiff_const.sub χ.contMDiff).smul_section hZ₀.contMDiff_field).add_section
      (χ.contMDiff.smul_section hs.pseudoGradient.contMDiff_field), fun p hp => ?_, fun x hx => ?_⟩
    · simp [Z, hZ₀.eq_zero p hp, hs.pseudoGradient.eq_zero p hp]
    · simp only [Z, map_add, map_smul]
      exact convex_Ioi (0 : ℝ) (hZ₀.pos x hx) (hs.pseudoGradient.pos x hx)
        (sub_nonneg.2 (hχI x).2) (hχI x).1 (sub_add_cancel 1 _)
  have hTZ : IsTangentField K Z := fun z => by
    have h1 : χ (K z) = 1 := (eventually_nhdsSet_iff_forall.1 hχ1 _ ⟨z, rfl⟩).self_of_nhds
    have e : Z (K z) = X (K z) := by simp [Z, h1]
    exact e ▸ hT z
  have hZL : ∀ x, h x = 0 → Z x = X x := fun x hx => by
    simp only [Z, hZ₀L hx, ← add_smul, sub_add_cancel, one_smul]
  have hlin : ∀ q : C, q.1 ∉ range K →
      IsLinearChart Z q.1 (i q) ((e q).restr (interior (B q))) := fun q hq =>
    ⟨(hlin₀ q).mem_atlas, (hlin₀ q).mem_source, (hlin₀ q).map_center, fun x hx l => by
      have hxB : x ∈ B q := by
        rw [(e q).restr_source' _ isOpen_interior] at hx
        exact interior_subset hx.2
      have h0 : χ x = 0 :=
        (eventually_nhdsSet_iff_forall.1 hχ0 _ (mem_iUnion.2 ⟨⟨q, hq⟩, hxB⟩)).self_of_nhds
      have e' : Z x = Z₀ x := by simp [Z, h0]
      rw [e']
      exact (hlin₀ q).differential_apply x hx l⟩
  have hcut : IsFlowCut Z h := ⟨hs.cut.contMDiff, fun x hx => by
    rw [hZL x hx]; exact hs.cut.pos x hx⟩
  have hsZ : IsSplitting f Z h := ⟨hZ, hcut, hs.neg_iff⟩
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf hZ.contMDiff_field
  refine ⟨Z, ψ, hsZ, hTZ, hψ, ?_⟩
  choose r hr0 hr using fun q : {q : C // q.1 ∉ range K} => exists_coordBox_subset
    (((e q.1).restr (interior (B q.1))).open_target.mem_nhds
      ((hlin q.1 q.2).map_center ▸
        ((e q.1).restr (interior (B q.1))).map_source (hlin q.1 q.2).mem_source))
  let pt : {q : C // q.1 ∉ range K} × Bool → M.carrier := fun j =>
    ((e j.1.1).restr (interior (B j.1.1))).symm
      (((bif j.2 then 1 else -1) * r j.1) • EuclideanSpace.single
        (if i j.1.1 ≤ 1 then 0 else 2) 1)
  let γ : {q : C // q.1 ∉ range K} × Bool ⊕ C → ℝ → M.carrier :=
    Sum.elim (fun j t => ψ t (pt j)) fun q _ => q.1
  have hγ : ∀ j, ∀ t ∈ (univ : Set ℝ), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 1 (γ j) t := by
    rintro (j | q) t -
    · exact ((hψ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).of_le
        (by simp)).contMDiffAt
    · exact contMDiffAt_const
  rw [← compl_compl (IsFlowCut.crossed ψ h), ← interior_eq_empty_iff_dense_compl]
  refine interior_eq_empty_of_subset_curves (I := 𝓡 3) (s := fun _ => univ) (γ := γ) (by simp)
    hγ fun x hx => ?_
  have hLy := hZ.isLyapunovFlow hm hψ
  obtain ⟨a, ha0, hal'⟩ := hLy.reverse.exists_tendsto x
  obtain ⟨b, hb0, hbl⟩ := hLy.exists_tendsto x
  have ha := hZ.eq_zero_iff.1 ha0
  have hb := hZ.eq_zero_iff.1 hb0
  have hal : Tendsto (fun t => ψ t x) atBot (𝓝 a) := by
    simpa [comp_def] using hal'.comp tendsto_neg_atBot_atTop
  by_cases hxc : IsCriticalPoint (𝓡 3) f x
  · exact mem_iUnion.2 ⟨.inr ⟨x, hxc⟩, 0, trivial, rfl⟩
  have key : ∀ (q : {q : C // q.1 ∉ range K}) (d : ℝ), (d = 1 ∨ d = -1) →
      (∀ l : Fin 3, l ≠ (if i q.1 ≤ 1 then 0 else 2) → morseSign (i q.1) l = d) →
      Tendsto (fun t => ψ (d * t) x) atTop (𝓝 q.1.1) → x ∈ ⋃ j, γ j '' univ := by
    intro q d hd hl hlim
    obtain ⟨t, σ, hσ, ht⟩ := (hlin q.1 q.2).exists_flow_eq_axis hψ hZ.contMDiff_field hd (hr0 q)
      (hr q) hl (fun h' : x = q.1.1 => hxc (h' ▸ q.1.2)) hlim
    refine mem_iUnion.2 ⟨.inl (q, decide (σ = 1)), -t, trivial, ?_⟩
    show ψ (-t) (pt _) = x
    rw [← hψ.neg_apply t x, ht]
    rcases hσ with rfl | rfl
    · simp [pt]
    · norm_num [pt]
  have hne : ∀ {p : M.carrier}, IsCriticalPoint (𝓡 3) f p → ∀ t, ψ t x ≠ p := fun hp t e' => by
    have := hZ.flow_eq_self hψ hp (-t)
    rw [← e', hψ.neg_apply] at this
    exact hxc (by rw [this, e']; exact hp)
  by_cases hlb : IsLowCritical f b
  · by_cases hbK : b ∈ range K
    · obtain ⟨z, rfl⟩ := hbK
      rcases hf.eq_or_eq_of_isCriticalPoint hK.isImmersion.contMDiff hb with rfl | rfl
      · exact absurd hbl (not_tendsto_atTop_of_lt_near hm.1.continuous
          (hZ.monotone_height hψ hm.1 x)
          ((eventually_lt_of_chartHessian_pos hm hf.source_critical (.inl rfl) fun v hv => by
            simpa using hf.source_pos v hv).mono fun y hy => by simpa using hy) (hne hb))
      · exact absurd hlb hf.not_low_neg_one
    have hi : i ⟨b, hb⟩ ≤ 1 := by
      obtain ⟨hi3, -, A, hA⟩ := he ⟨b, hb⟩
      exact (isLowCritical_iff_le_one hb hi3 hA).1 hlb
    refine key ⟨⟨b, hb⟩, hbK⟩ 1 (.inl rfl) (fun l hl => ?_) (by simpa using hbl)
    rw [if_pos (show i _ ≤ 1 from hi)] at hl
    show morseSign (i ⟨b, hb⟩) l = 1
    exact if_neg (by have := Fin.val_ne_of_ne hl; simp at this; omega)
  by_cases hla : IsLowCritical f a
  · refine absurd ((hcut.mem_crossed_iff hψ (hZ.eq_zero a ha) (hZ.eq_zero b hb) hal hbl).2
      ⟨(hs.neg_iff a ha).2 hla, ?_⟩) hx
    exact (hcut.ne_zero_of_field_eq_zero (hZ.eq_zero b hb)).lt_or_gt.resolve_left
      fun hn => hlb ((hs.neg_iff b hb).1 hn)
  · by_cases haK : a ∈ range K
    · obtain ⟨z, rfl⟩ := haK
      rcases hf.eq_or_eq_of_isCriticalPoint hK.isImmersion.contMDiff ha with rfl | rfl
      · exact absurd hf.low_one hla
      · refine absurd (hal.comp tendsto_neg_atTop_atBot) (not_tendsto_atTop_of_lt_near
          hm.1.continuous.neg (γ := fun t => ψ (-t) x) (fun s t hst => neg_le_neg
            (hZ.monotone_height hψ hm.1 x (neg_le_neg hst)))
          ((eventually_lt_of_chartHessian_pos hm hf.sink_critical (.inr rfl) fun v hv => by
            simpa using hf.sink_neg v hv).mono fun y hy => by simpa using hy) fun t => hne ha (-t))
    have hi : ¬i ⟨a, ha⟩ ≤ 1 := fun hi => by
      obtain ⟨hi3, -, A, hA⟩ := he ⟨a, ha⟩
      exact hla ((isLowCritical_iff_le_one ha hi3 hA).2 hi)
    refine key ⟨⟨a, ha⟩, haK⟩ (-1) (.inr rfl) (fun l hl => ?_) ?_
    · rw [if_neg (show ¬i _ ≤ 1 from hi)] at hl
      show morseSign (i ⟨a, ha⟩) l = -1
      exact if_pos (by have := Fin.val_ne_of_ne hl; simp at this; omega)
    · exact (hal.comp tendsto_neg_atTop_atBot).congr fun t => by simp

/-- A splitting by a tangent field has another cut of that field, moved to it keeping the knot,
which near a given crossed point is the height less its value there. -/
theorem _root_.FloerAnalysis.IsKnotHeight.exists_eq_sub_nhds (hf : IsKnotHeight K f)
    (hm : IsMorseFunction (𝓡 3) f) (hs : IsSplitting f X h) (hT : IsTangentField K X) {φ : ℝ →
        M.carrier → M.carrier} (hφ : IsFlowOf φ X) {p : M.carrier}
    (hp : p ∈ IsFlowCut.crossed φ h) :
    ∃ h', IsSplitting f X h' ∧ IsKnotMovable K {x | h x < 0} {x | h' x < 0} ∧
      h' =ᶠ[𝓝 p] fun x => f x - f p := by
  obtain ⟨h', hs', -, he⟩ := hs.exists_eq_sub_nhds hm hφ hp
  exact ⟨h', hs', hf.isKnotMovable hm hs.pseudoGradient hT hs.cut hs'.cut fun q hq =>
    (hs.neg_iff q hq).trans (hs'.neg_iff q hq).symm, he⟩

variable {G G' : M.carrier → ℝ} {s s' a c : ℝ}
  {ψ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}

/-- With different signs and a chart off the knot, a birth added to the cut of a tangent field
gives a splitting by a tangent field. -/
theorem exists_knotSplitting_of_ne (hb : IsBirth G G' s s' a c ψ)
    (hKψ : Disjoint ψ.source (range K)) (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hG' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G') (hs : IsSplitting G X h) (hT : IsTangentField K X)
    (hss : s ≠ s') (hlevel : ∀ x ∈ ψ.source, h x = G x - c) :
    IsKnotSplittingSet K G' {x | h x + (G' x - G x) < 0} := by
  obtain ⟨Y₀, hY₀⟩ := hb.exists_isSplitting_of_ne hG hG' hs hss hlevel
  obtain ⟨Y, hY, hout, -⟩ := hb.exists_pseudoGradient hG hG' hs.pseudoGradient
  refine ⟨Y, _, ⟨hY, ⟨hY₀.cut.contMDiff, fun x hx => ?_⟩, hY₀.neg_iff⟩, fun z => ?_, rfl⟩
  · by_cases hxs : x ∈ ψ.source
    · have hnc : ¬IsCriticalPoint (𝓡 3) G' x := fun hc =>
        hY₀.cut.ne_zero_of_field_eq_zero (hY₀.pseudoGradient.eq_zero x hc) hx
      have hev : (fun y => h y + (G' y - G y)) =ᶠ[𝓝 x] fun y => G' y - c := by
        filter_upwards [ψ.open_source.mem_nhds hxs] with y hy
        rw [hlevel y hy]; ring
      rw [differential_congr hev]
      have e : differential (𝓡 3) 𝓘(ℝ, ℝ) (fun y => G' y - c) x (Y x) =
          differential (𝓡 3) 𝓘(ℝ, ℝ) G' x (Y x) :=
        DFunLike.congr_fun ((((hG'.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.sub
          (hasMFDerivAt_const c x)).mfderiv).trans (sub_zero _)) (Y x)
      rw [e]
      exact hY.pos x hnc
    · have hev : (fun y => h y + (G' y - G y)) =ᶠ[𝓝 x] h := by
        filter_upwards [hb.eventuallyEq (x := x) fun ⟨y, hy, hyx⟩ => hxs (hyx ▸ ψ.map_target
          (hb.closedBall_subset (Metric.closedBall_subset_closedBall (by norm_num) hy)))] with y hy
        simp [hy]
      rw [differential_congr hev, hout x hxs]
      exact hs.cut.pos x (hev.self_of_nhds ▸ hx)
  · rw [hout (K z) fun hz => disjoint_left.1 hKψ hz ⟨z, rfl⟩]
    exact hT z

/-- With equal signs, and a chart off the knot on their side of the cut, the cut of a tangent
field stays the cut of one. -/
theorem exists_knotSplitting_of_eq (hb : IsBirth G G' s s' a c ψ)
    (hKψ : Disjoint ψ.source (range K)) (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hG' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G') (hs : IsSplitting G X h) (hT : IsTangentField K X)
    (hss : s = s') (hside : ∀ x ∈ ψ.source, s * h x < 0) :
    IsKnotSplittingSet K G' {x | h x < 0} := by
  obtain ⟨Y₀, hY₀⟩ := hb.exists_isSplitting_of_eq hG hG' hs hss hside
  obtain ⟨Y, hY, hout, -⟩ := hb.exists_pseudoGradient hG hG' hs.pseudoGradient
  refine ⟨Y, h, ⟨hY, ⟨hs.cut.contMDiff, fun x hx => ?_⟩, hY₀.neg_iff⟩, fun z => ?_, rfl⟩
  · have hxs : x ∉ ψ.source := fun hxs => by
      have := hside x hxs
      rw [hx, mul_zero] at this
      exact lt_irrefl _ this
    rw [hout x hxs]
    exact hs.cut.pos x hx
  · rw [hout (K z) fun hz => disjoint_left.1 hKψ hz ⟨z, rfl⟩]
    exact hT z

end FloerAnalysis.KnotSplit

end

/-
Continuous logarithms of functions whose zeros move on a surface.
-/
import Canon.Lemmas.ContinuousLog.Discs

/-!
# Logarithms off moving zeros

A family of functions on a surface depends on the time, and its zeros move. If the functions do not
turn round the origin along small circles about the zeros, then they have logarithms off the zeros
at all times or at none.

## Main result

* `ContinuousLog.hasLogOn_div_carried`
-/

open Complex Filter Metric Set Topology

namespace ContinuousLog

variable {X : Type*} [TopologicalSpace X] {K : Set X} {ι : Type*} {l : Filter ι}
  {q : ι → ℝ → X → ℂ} {Z : ℝ → Set X} {J : Set ℝ}

/-- The ends of a homotopy of functions without zeros differ by the exponential of a function. -/
theorem hasLogOn_div_of_uIcc (hK : IsCompact K) {F : ℝ → X → ℂ} {a b : ℝ}
    (hF : ContinuousOn (fun p : ℝ × X => F p.1 p.2) (uIcc a b ×ˢ K))
    (h0 : ∀ t ∈ uIcc a b, ∀ p ∈ K, F t p ≠ 0) : HasLogOn (fun p => F b p / F a p) K := by
  have hs (t) (ht : t ∈ uIcc a b) : ContinuousOn (F t) K :=
    hF.comp (Continuous.prodMk_right t).continuousOn fun p hp => ⟨ht, hp⟩
  refine isPreconnected_uIcc.induction₂' (fun s t => HasLogOn (fun p => F t p / F s p) K)
    (fun t ht => ?_) (fun r s t _ hs _ h1 h2 => (h1.mul h2).congr fun p hp => ?_)
    left_mem_uIcc right_mem_uIcc
  · have h1 : ∀ᶠ s in 𝓝[uIcc a b] t, ∀ p ∈ K, F s p / F t p ∈ slitPlane := by
      have h2 (p) (hp : p ∈ K) : {z : ℝ × X | z.2 ∈ K → F z.1 z.2 / F t z.2 ∈ slitPlane} ∈
          𝓝[uIcc a b] t ×ˢ 𝓝 p := by
        have h3 : ContinuousWithinAt (fun z : ℝ × X => F z.1 z.2 / F t z.2) (uIcc a b ×ˢ K)
            (t, p) := (hF (t, p) ⟨ht, hp⟩).div ((hs t ht).comp continuousOn_snd (fun z hz => hz.2)
              (t, p) ⟨ht, hp⟩) (h0 t ht p hp)
        have h4 := h3.preimage_mem_nhdsWithin (t := slitPlane) (isOpen_slitPlane.mem_nhds (by
          simp only [div_self (h0 t ht p hp), one_mem_slitPlane]))
        rw [nhdsWithin_prod_eq, mem_prod_iff] at h4
        obtain ⟨u, hu, v, hv, huv⟩ := h4
        exact mem_prod_iff.2 ⟨u, hu, _, mem_nhdsWithin_iff_eventually.1 hv, fun z hz hK =>
          huv ⟨hz.1, hz.2 hK⟩⟩
      exact (Eventually.curry (hK.mem_prod_nhdsSet_of_forall h2)).mono fun s hs p hp =>
        hs.self_of_nhdsSet p hp hp
    filter_upwards [h1, self_mem_nhdsWithin] with s h2 hst
    have h3 : HasLogOn (fun p => F s p / F t p) K :=
      ⟨fun p => log (F s p / F t p), ((hs s hst).div (hs t ht) fun p hp => h0 t ht p hp).clog h2,
        fun p hp => (exp_log (slitPlane_ne_zero (h2 p hp))).symm⟩
    exact ⟨h3, h3.inv.congr fun p _ => (inv_div _ _).symm⟩
  · rw [mul_comm, div_mul_div_cancel₀ (h0 s hs p hp)]

/-- Logarithms can be followed along a homotopy. -/
theorem HasLogOn.of_uIcc (hK : IsCompact K) {F : ℝ → X → ℂ} {a b : ℝ}
    (hF : ContinuousOn (fun p : ℝ × X => F p.1 p.2) (uIcc a b ×ˢ K))
    (h0 : ∀ t ∈ uIcc a b, ∀ p ∈ K, F t p ≠ 0) (h : HasLogOn (F a) K) : HasLogOn (F b) K :=
  (h.mul (hasLogOn_div_of_uIcc hK hF h0)).congr fun p hp =>
    (mul_div_cancel₀ _ (h0 a left_mem_uIcc p hp)).symm

/-- Near a compact set without zeros there are no zeros. -/
private theorem exists_forall_ne_zero {A : Set X} {t : ℝ} (hA : IsCompact A) (hAK : A ⊆ K)
    (h : ∀ p ∈ A, ∀ᶠ x in l ×ˢ 𝓝[J ×ˢ K] (t, p), ContinuousWithinAt
      (fun y : ℝ × X => q x.1 y.1 y.2) (J ×ˢ K) x.2 ∧ q x.1 x.2.1 x.2.2 ≠ 0) :
    ∃ V ∈ 𝓝[J] t, V ⊆ J ∧ ∀ᶠ i in l, ContinuousOn (fun y : ℝ × X => q i y.1 y.2) (V ×ˢ A) ∧
      ∀ s ∈ V, ∀ p ∈ A, q i s p ≠ 0 := by
  have h1 (p) (hp : p ∈ A) : {x : (ι × ℝ) × X | x.2 ∈ K → ContinuousWithinAt
      (fun y : ℝ × X => q x.1.1 y.1 y.2) (J ×ˢ K) (x.1.2, x.2) ∧ q x.1.1 x.1.2 x.2 ≠ 0} ∈
        (l ×ˢ 𝓝[J] t) ×ˢ 𝓝 p := by
    have h2 := h p hp
    rw [nhdsWithin_prod_eq] at h2
    obtain ⟨u, hu, v, hv, huv⟩ := mem_prod_iff.1 h2
    obtain ⟨v₁, h3, v₂, h4, h5⟩ := mem_prod_iff.1 hv
    exact mem_prod_iff.2 ⟨u ×ˢ v₁, prod_mem_prod hu h3, _, mem_nhdsWithin_iff_eventually.1 h4,
      fun x hx hK => huv (show (x.1.1, x.1.2, x.2) ∈ u ×ˢ v from ⟨hx.1.1, h5 ⟨hx.1.2, hx.2 hK⟩⟩)⟩
  obtain ⟨u, hu, V, hV, h2⟩ := mem_prod_iff.1 (Eventually.curry (hA.mem_prod_nhdsSet_of_forall h1))
  refine ⟨V ∩ J, inter_mem hV self_mem_nhdsWithin, inter_subset_right, mem_of_superset hu
    fun i hi => ?_⟩
  have h3 (s) (hs : s ∈ V) (p) (hp : p ∈ A) := (h2 (show (i, s) ∈ u ×ˢ V from
    ⟨hi, hs⟩)).self_of_nhdsSet p hp (hAK hp)
  exact ⟨fun x hx => (h3 x.1 hx.1.1 x.2 hx.2).1.mono (prod_mono inter_subset_right hAK),
    fun s hs p hp => (h3 s hs.1 p hp).2⟩

/-- The functions `q i t` on `K` have zeros near the finite sets `Z t` at most, and do not turn
round the origin along the boundaries of small discs about the points of `Z t`. If they have
logarithms off `Z t` at one time, then also at all other times. -/
private theorem hasLogOn_of_discs [T2Space X] [NormalSpace X] [ChartedSpace ℂ X]
    (hJ : J.OrdConnected) (hK : IsCompact K) (hZ : ∀ t ∈ J, (Z t).Finite ∧ Z t ⊆ interior K)
    (hZc : ∀ t ∈ J, ∀ p ∈ K, p ∉ Z t → ∀ᶠ x in 𝓝[J ×ˢ K] (t, p), x.2 ∉ Z x.1)
    (hq : ∀ t ∈ J, ∀ p ∈ K, p ∉ Z t → ∀ᶠ x in l ×ˢ 𝓝[J ×ˢ K] (t, p), ContinuousWithinAt
      (fun y : ℝ × X => q x.1 y.1 y.2) (J ×ˢ K) x.2 ∧ q x.1 x.2.1 x.2.2 ≠ 0)
    (hB : ∀ t ∈ J, ∀ p ∈ Z t, ∀ U ∈ 𝓝 p, ∃ C O, p ∈ O ∧ C ⊆ U ∧ IsLogDisc C O ∧
      ∀ᶠ i in l, HasLogOn (q i t) (C \ O)) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J)
    (h : ∀ A ⊆ K, IsCompact A → Disjoint A (Z a) → ∀ᶠ i in l, HasLogOn (q i a) A) {A : Set X}
    (hA : A ⊆ K) (hAc : IsCompact A) (hAZ : Disjoint A (Z b)) :
    ∀ᶠ i in l, HasLogOn (q i b) A := by
  let P (t : ℝ) : Prop := ∀ A ⊆ K, IsCompact A → Disjoint A (Z t) → ∀ᶠ i in l, HasLogOn (q i t) A
  suffices h1 : ∀ t ∈ J, ∀ᶠ s in 𝓝[J] t, P t ↔ P s from
    hJ.isPreconnected.induction₂' (fun s t => P s → P t)
      (fun t ht => (h1 t ht).mono fun _ h => ⟨h.1, h.2⟩) (fun _ _ _ _ _ _ h1 h2 => h2 ∘ h1) ha hb h
        A hA hAc hAZ
  intro t ht
  -- discs about the zeros at the time `t`
  obtain ⟨C, O, hCO, hC⟩ := exists_pairwise_disjoint_isLogDisc (hZ t ht).1
    (P := fun _ C _ => C ⊆ K) fun p hp U hU => by
      obtain ⟨C, O, h1, h2, h3⟩ := exists_isLogDisc (inter_mem hU
        (isOpen_interior.mem_nhds ((hZ t ht).2 hp)))
      exact ⟨C, O, h1, h2.trans inter_subset_left, h3,
        h2.trans (inter_subset_right.trans interior_subset)⟩
  have := (hZ t ht).1.to_subtype
  have hO : IsOpen (⋃ p, O p) := isOpen_iUnion fun p => (hCO p).2.1.isOpen
  set K' := K \ ⋃ p, O p
  have hK' : IsCompact K' := hK.diff hO
  have hKt (p) (hp : p ∈ K') : p ∉ Z t := fun h => hp.2 (mem_iUnion.2 ⟨⟨p, h⟩, (hCO ⟨p, h⟩).1⟩)
  have h1 : ∀ᶠ s in 𝓝[J] t, ∀ p ∈ K', p ∉ Z s := by
    have h2 (p) (hp : p ∈ K') : {x : ℝ × X | x.2 ∈ K → x.2 ∉ Z x.1} ∈ 𝓝[J] t ×ˢ 𝓝 p := by
      have h3 := hZc t ht p hp.1 (hKt p hp)
      rw [nhdsWithin_prod_eq] at h3
      obtain ⟨u, hu, v, hv, huv⟩ := mem_prod_iff.1 h3
      exact mem_prod_iff.2 ⟨u, hu, _, mem_nhdsWithin_iff_eventually.1 hv,
        fun x hx hK => huv ⟨hx.1, hx.2 hK⟩⟩
    exact (Eventually.curry (hK'.mem_prod_nhdsSet_of_forall h2)).mono fun s hs p hp =>
      hs.self_of_nhdsSet p hp hp.1
  obtain ⟨V, hV, hVJ, h2⟩ := exists_forall_ne_zero hK' sdiff_subset
    fun p hp => hq t ht p hp.1 (hKt p hp)
  -- it is enough to look at `K'`
  have h3 (s) (hs : s ∈ J) (h1 : ∀ p ∈ K', p ∉ Z s) : P s ↔ ∀ᶠ i in l, HasLogOn (q i s) K' := by
    refine ⟨fun h => h K' sdiff_subset hK' (disjoint_left.2 h1), fun h A hA hAc hAZ => ?_⟩
    obtain ⟨D, U, hDU, hD⟩ := exists_pairwise_disjoint_isLogDisc (hZ s hs).1
      (P := fun _ D U => Disjoint D A ∧ (∃ p, D ⊆ O p) ∧ ∀ᶠ i in l, HasLogOn (q i s) (D \ U))
      fun p hp U hU => by
        have h4 : p ∈ ⋃ p, O p := by_contra fun h =>
          h1 p ⟨interior_subset ((hZ s hs).2 hp), h⟩ hp
        obtain ⟨p', h4⟩ := mem_iUnion.1 h4
        obtain ⟨D, U', h5, h6, h7, h8⟩ := hB s hs p hp _ (inter_mem hU (inter_mem
          ((hCO p').2.1.isOpen.mem_nhds h4) (hAc.isClosed.isOpen_compl.mem_nhds
            (disjoint_right.1 hAZ hp))))
        exact ⟨D, U', h5, fun _ h => (h6 h).1, h7, disjoint_left.2 fun _ h => (h6 h).2.2,
          ⟨p', fun _ h => (h6 h).2.1⟩, h8⟩
    have := (hZ s hs).1.to_subtype
    have hU : IsOpen (⋃ p, U p) := isOpen_iUnion fun p => (hDU p).2.1.isOpen
    obtain ⟨W, hW, -, h4⟩ := exists_forall_ne_zero (hK.diff hU) sdiff_subset fun p hp =>
      hq s hs p hp.1 fun h => hp.2 (mem_iUnion.2 ⟨⟨p, h⟩, (hDU ⟨p, h⟩).1⟩)
    have hW := mem_of_mem_nhdsWithin hs hW
    filter_upwards [h, h4, eventually_all.2 fun p => (hDU p).2.2.2.2] with i h5 h6 h7
    refine (HasLogOn.of_discs (fun p => (hCO p).2.1) (fun p => (hDU p).2.1) hC hD
      (fun p => (hDU p).2.2.2.1) hK.isClosed (fun p => (hCO p).2.2) (h6.1.comp
        (Continuous.prodMk_right s).continuousOn fun p hp => ⟨hW, hp⟩) (h6.2 s hW) h7 h5).mono
          fun p hp => ⟨hA hp, fun h => ?_⟩
    obtain ⟨p', h⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hDU p').2.2.1 ((hDU p').2.1.subset h) hp
  obtain ⟨δ, hδ, h4⟩ := mem_nhdsWithin_iff.1 hV
  filter_upwards [h1, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hδ)]
    with s hs hsJ hst
  rw [h3 t ht hKt, h3 s hsJ hs]
  have h5 : uIcc t s ⊆ V := fun x hx => h4 ⟨by
    rw [Real.ball_eq_Ioo] at hst ⊢
    exact ordConnected_Ioo.uIcc_subset ⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩ hst hx,
        hJ.uIcc_subset ht hsJ hx⟩
  refine eventually_congr (h2.mono fun i hi => ?_)
  have h6 := hi.1.mono (prod_mono_left (t := K') h5)
  exact ⟨.of_uIcc hK' h6 fun x hx => hi.2 x (h5 hx), .of_uIcc hK' (uIcc_comm t s ▸ h6)
    fun x hx => hi.2 x (h5 (uIcc_comm t s ▸ hx))⟩

/-- **Logarithms are carried along.** The functions `q i t` on `K` have zeros near the finite sets
`Z t` at most, and do not turn round the origin along small circles about the points of `Z t`. Then
the quotients at two times have logarithms. -/
theorem hasLogOn_div_carried [T2Space X] [NormalSpace X] [ChartedSpace ℂ X] (hJ : J.OrdConnected)
    (hK : IsCompact K) (hZ : ∀ t ∈ J, (Z t).Finite ∧ Z t ⊆ interior K)
    (hZc : ∀ t ∈ J, ∀ p ∈ K, p ∉ Z t → ∀ᶠ x in 𝓝[J ×ˢ K] (t, p), x.2 ∉ Z x.1)
    (hq : ∀ t ∈ J, ∀ p ∈ K, p ∉ Z t → ∀ᶠ x in l ×ˢ 𝓝[J ×ˢ K] (t, p), ContinuousWithinAt
      (fun y : ℝ × X => q x.1 y.1 y.2) (J ×ˢ K) x.2 ∧ q x.1 x.2.1 x.2.2 ≠ 0)
    (hB : ∀ t ∈ J, ∀ p ∈ Z t, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ i in l,
      HasLogOn (q i t) ((chartAt ℂ p).symm '' sphere (chartAt ℂ p p) r)) {a b : ℝ} (ha : a ∈ J)
    (hb : b ∈ J) {A : Set X} (hA : A ⊆ K) (hAc : IsCompact A) (hAa : Disjoint A (Z a))
    (hAb : Disjoint A (Z b)) : ∀ᶠ i in l, HasLogOn (fun p => q i b p / q i a p) A := by
  -- small circles about all points
  have h1 (t) (ht : t ∈ J) (p) (hp : p ∈ interior K) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ i in l,
      HasLogOn (q i t) ((chartAt ℂ p).symm '' sphere (chartAt ℂ p p) r) := by
    by_cases h : p ∈ Z t
    · exact hB t ht p h
    have h2 : (chartAt ℂ p).target ∩ (chartAt ℂ p).symm ⁻¹' (K \ Z t) ∈ 𝓝 (chartAt ℂ p p) :=
      inter_mem (chart_target_mem_nhds ℂ p) ((chartAt ℂ p).symm.continuousAt
        (mem_chart_target ℂ p) (by
          rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
          exact sdiff_mem (mem_interior_iff_mem_nhds.1 hp)
            ((hZ t ht).1.isClosed.isOpen_compl.mem_nhds h)))
    obtain ⟨r, hr, h2⟩ := nhds_basis_closedBall.mem_iff.1 h2
    have h3 := isLogDisc_image fun w h => (h2 h).1
    obtain ⟨V, hV, -, h4⟩ := exists_forall_ne_zero (A := (chartAt ℂ p).symm '' closedBall _ r)
      ((isCompact_closedBall _ r).image_of_continuousOn ((chartAt ℂ p).symm.continuousOn.mono
        fun w h => (h2 h).1)) (image_subset_iff.2 fun w h => (h2 h).2.1)
        (forall_mem_image.2 fun w h => hq t ht _ (h2 h).2.1 (h2 h).2.2)
    have hV := mem_of_mem_nhdsWithin ht hV
    filter_upwards [Ioc_mem_nhdsGT hr] with r' hr'
    filter_upwards [h4] with i hi
    exact (h3.hasLogOn _ (hi.1.comp (Continuous.prodMk_right t).continuousOn fun p hp => ⟨hV, hp⟩)
      (hi.2 t hV)).mono (image_mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall
        hr'.2)))
  -- the quotients
  have hZ' (t) (ht : t ∈ J) : (Z t ∪ Z a).Finite ∧ Z t ∪ Z a ⊆ interior K :=
    ⟨(hZ t ht).1.union (hZ a ha).1, union_subset (hZ t ht).2 (hZ a ha).2⟩
  refine hasLogOn_of_discs (Z := fun t => Z t ∪ Z a) (q := fun i t p => q i t p / q i a p) hJ hK hZ'
    (fun t ht p hp hpZ => ?_) (fun t ht p hp hpZ => ?_) (fun t ht p hpZ U hU => ?_) ha hb
      (fun A hA hAc hAZ => ?_) hA hAc (disjoint_union_right.2 ⟨hAb, hAa⟩)
  · simp only [mem_union, not_or] at hpZ ⊢
    have h2 : Tendsto Prod.snd (𝓝[J ×ˢ K] (t, p)) (𝓝 p) :=
      continuousAt_snd.mono_left nhdsWithin_le_nhds
    exact (hZc t ht p hp hpZ.1).and (h2 ((hZ a ha).1.isClosed.isOpen_compl.mem_nhds hpZ.2))
  · simp only [mem_union, not_or] at hpZ
    have h3 : ∀ᶠ x : ι × ℝ × X in l ×ˢ 𝓝[J ×ˢ K] (t, p), x.2 ∈ J ×ˢ K :=
      tendsto_snd.eventually self_mem_nhdsWithin
    have h2 : Tendsto (fun x : ι × ℝ × X => (x.1, a, x.2.2)) (l ×ˢ 𝓝[J ×ˢ K] (t, p))
        (l ×ˢ 𝓝[J ×ˢ K] (a, p)) := by
      refine tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact tendsto_const_nhds.prodMk_nhds
          ((continuousAt_snd.mono_left nhdsWithin_le_nhds).comp tendsto_snd)
      · exact h3.mono fun x hx => ⟨ha, hx.2⟩
    filter_upwards [hq t ht p hp hpZ.1, h2.eventually (hq a ha p hp hpZ.2), h3] with x h4 h5 h6
    refine ⟨h4.1.div (ContinuousWithinAt.comp (t := J ×ˢ K) (f := fun y : ℝ × X => (a, y.2)) h5.1
      (by fun_prop) fun y hy => ⟨ha, hy.2⟩) h5.2, div_ne_zero h4.2 h5.2⟩
  · have hpK := (hZ' t ht).2 hpZ
    have h4 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    have h5 := eventually_closedBall_subset (inter_mem (chart_target_mem_nhds ℂ p)
      ((chartAt ℂ p).symm.continuousAt (mem_chart_target ℂ p) (by simpa using hU)))
    obtain ⟨r, ⟨h2, h3⟩, h4, h5⟩ := (((h1 t ht p hpK).and (h1 a ha p hpK)).and
      (h4.and (h5.filter_mono nhdsWithin_le_nhds))).exists
    refine ⟨(chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) r, (chartAt ℂ p).symm '' ball _ r,
      ⟨_, mem_ball_self h4, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)⟩,
      image_subset_iff.2 fun _ h => (h5 h).2, isLogDisc_image fun _ h => (h5 h).1, ?_⟩
    filter_upwards [h2, h3] with i h2 h3
    rw [← ((chartAt ℂ p).symm.injOn.mono fun _ h => (h5 h).1).image_sdiff_subset
      ball_subset_closedBall, closedBall_sdiff_ball]
    exact h2.div h3
  · obtain ⟨V, hV, -, h2⟩ := exists_forall_ne_zero hAc hA fun p hp =>
      hq a ha p (hA hp) fun h => disjoint_left.1 hAZ hp (.inl h)
    have hV := mem_of_mem_nhdsWithin ha hV
    filter_upwards [h2] with i hi
    exact (hasLogOn_const one_ne_zero A).congr fun p hp => div_self (hi.2 a hV p hp)

end ContinuousLog

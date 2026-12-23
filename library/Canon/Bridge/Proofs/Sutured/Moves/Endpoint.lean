/-
The lower side of a height with hyperbolic zeros as a relative splitting set.
-/
import Canon.Bridge.Proofs.Sutured.Moves.RelativePseudoGradient
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BirthShrink
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Rechart.LinearIndex
import Canon.Lemmas.Manifold.EmbeddedPushforward

/-!
# Endpoints of a path of splitting sets

A height with the given germ at the boundary increases along a field with linear zeros, those of
index at most one below the level zero and the others above.  The height need not be a Morse
function.  A small multiple of the normal forms at the zeros makes it one, the field glued to the
given one near the boundary is a pseudo-gradient of it, and the old height is the cut.

## Main results

* `Sutured.Moves.exists_glued`: the glued field.
* `Sutured.Moves.exists_isRelSplittingSet_endpoint`: the lower side is a splitting set.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

open Canon EndFlow

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {P : Type u} [TopologicalSpace P]
  [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}
  {v₀ v : M → EuclideanSpace ℝ (Fin 3)} {g f : M → ℝ}

omit [T2Space P] [IsManifold (𝓡 3) ∞ P] in
/-- A field along which a height with the given germ increases off finitely many zeros is changed
away from the zeros to the given field near the boundary, keeping the increase. -/
theorem exists_glued (hB : IsBoundaryPair ι v₀ g)
    (hfg : f =ᶠ[𝓝ˢ ((𝓡∂ 3).boundary M)] g)
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, v q⟩ : TangentBundle (𝓡∂ 3) M))
    (hfin : {y | pullField ι v y = 0}.Finite)
    (hpos : ∀ y, pullField ι v y ≠ 0 →
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ ι) y (pullField ι v y)) :
    ∃ v' : M → EuclideanSpace ℝ (Fin 3),
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun q => (⟨q, v' q⟩ : TangentBundle (𝓡∂ 3) M)) ∧
      v' =ᶠ[𝓝ˢ ((𝓡∂ 3).boundary M)] v₀ ∧
      (∀ p, pullField ι v p = 0 → ∀ᶠ y in 𝓝 p, pullField ι v' y = pullField ι v y) ∧
      ∀ y, pullField ι v y ≠ 0 →
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ ι) y (pullField ι v' y) := by
  have hι := hB.isInteriorModel
  obtain ⟨U, hU, hbU, hUg⟩ := mem_nhdsSet_iff_exists.1 hfg
  obtain ⟨K, hK, hKp⟩ := mem_cocompact.1 hB.eventually_increases
  set K' := K ∪ {y | pullField ι v y = 0}
  have hK' : IsCompact K' := hK.union hfin.isCompact
  have hW : IsOpen (U \ ι '' K') :=
    hU.sdiff (hK'.image hι.contMDiff.continuous).isClosed
  have hbW : (𝓡∂ 3).boundary M ⊆ U \ ι '' K' := fun q hq => ⟨hbU hq, fun ⟨y, _, hy⟩ =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1 (hy ▸ hι.mem_interior y) hq⟩
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ 3) (n := (⊤ : ℕ∞))
    hW.isClosed_compl (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp))
    (disjoint_left.2 fun q hq hb => hq (hbW hb))
  set v' : M → EuclideanSpace ℝ (Fin 3) := fun q => (1 - χ q) • v q + χ q • v₀ q
  have hpull : ∀ y, pullField ι v' y =
      (1 - χ (ι y)) • pullField ι v y + χ (ι y) • pullField ι v₀ y := fun y =>
    (hι.pullField_congr (v := v')
      (w := fun q => (1 - χ (ι y)) • v q + χ (ι y) • v₀ q) (y := y) rfl).trans
      (pullField_segment hι _ v v₀ y)
  refine ⟨v', ?_, hχ1.mono fun q hq => by simp [v', hq], fun p hp => ?_, fun y hy => ?_⟩
  · exact ((contMDiff_const.sub χ.contMDiff).smul_section hv).add_section
      (χ.contMDiff.smul_section hB.contMDiff_field)
  · have hmem : ι p ∈ (U \ ι '' K')ᶜ := fun h => h.2 ⟨p, Or.inr hp, rfl⟩
    have h0 : ∀ᶠ q in 𝓝 (ι p), χ q = 0 := hχ0.filter_mono (nhds_le_nhdsSet hmem)
    filter_upwards [hι.contMDiff.continuous.continuousAt.eventually h0] with y hy
    rw [hpull, hy]
    simp
  · have h1 := hpos y hy
    have h2 : 0 < χ (ι y) → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ ι) y (pullField ι v₀ y) :=
      fun hc => by
      have hyW : ι y ∈ U \ ι '' K' := by
        by_contra hn
        exact hc.ne' (hχ0.self_of_nhdsSet _ hn)
      have he : f ∘ ι =ᶠ[𝓝 y] g ∘ ι := by
        filter_upwards [(hU.preimage hι.contMDiff.continuous).mem_nhds hyW.1] with z hz
        exact hUg hz
      rw [differential, he.mfderiv_eq]
      exact hKp fun hyK => hyW.2 ⟨y, Or.inl hyK, rfl⟩
    have hsplit : differential (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ ι) y (pullField ι v' y) =
        (1 - χ (ι y)) * differential (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ ι) y (pullField ι v y) +
          χ (ι y) * differential (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ ι) y (pullField ι v₀ y) := by
      rw [hpull]
      exact (map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))
    rw [hsplit]
    rcases (hχI (ι y)).1.eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using h1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (hχI _).2) h1.le)
        (mul_pos h0 (h2 h0))

/-- The lower side of a height with the given germ, whose field has linear zeros with those of
index at most one exactly at negative height and none at height zero, is a splitting set of a
nearby relative Morse height. -/
theorem exists_isRelSplittingSet_endpoint (hB : IsBoundaryPair ι v₀ g)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) (hfg : f =ᶠ[𝓝ˢ ((𝓡∂ 3).boundary M)] g)
    (hfI : ∀ y, |f (ι y)| < 1)
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, v q⟩ : TangentBundle (𝓡∂ 3) M))
    (hfin : {y | pullField ι v y = 0}.Finite)
    (hzero : ∀ y, pullField ι v y = 0 → f (ι y) ≠ 0 ∧
      ∃ i, IsLinearZero (pullField ι v) y i ∧ (f (ι y) < 0 ↔ i ≤ 1))
    (hpos : ∀ y, pullField ι v y ≠ 0 →
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ ι) y (pullField ι v y)) :
    ∃ f₁, IsRelFunction ι g f₁ ∧ IsRelSplittingSet ι v₀ g f₁ (lowerSide ι f) := by
  classical
  obtain ⟨v', hv's, hv'g, hnear, hpos'⟩ := exists_glued hB hfg hv hfin hpos
  have hι := hB.isInteriorModel
  obtain ⟨hloc, hsig⟩ := locallyCompact_and_sigmaCompact (P := P) hι
  set X := pullField ι v'
  set F : P → ℝ := f ∘ ι
  set Z := {y | pullField ι v y = 0}
  have hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, X y⟩ : TangentBundle (𝓡 3) P) :=
    hι.contMDiff_pullField hv's
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F := hf.comp hι.contMDiff
  have hlin : ∀ p ∈ Z, ∃ i, IsLinearZero X p i ∧ (F p < 0 ↔ i ≤ 1) := fun p hp =>
    (hzero p hp).2.imp fun i h => ⟨h.1.congr (hnear p hp), h.2⟩
  have hXZ : ∀ y, X y = 0 ↔ y ∈ Z := fun y => by
    refine ⟨fun h => by_contra fun hy => ?_, fun hy => ?_⟩
    · have := hpos' y hy
      rw [show X y = 0 from h, map_zero] at this
      exact lt_irrefl (0 : ℝ) this
    · obtain ⟨i, hi, -⟩ := hlin y hy
      exact hi.field_eq_zero
  choose i hi hiF using hlin
  choose e he using fun p : Z => (hi p.1 p.2).exists_chart
  obtain ⟨K, hK, hZK⟩ := exists_compact_superset hfin.isCompact
  have : Finite Z := hfin.to_subtype
  let := Fintype.ofFinite Z
  choose w V hw hVo hpV hVs hwV hw0 using fun p : Z =>
    (he p).exists_formBump (s := (interior K)ᶜ ∪ (Z \ {p.1}))
      (isOpen_interior.isClosed_compl.union (hfin.subset sdiff_subset).isClosed)
      (by rintro (h | h); exacts [h (hZK p.2), h.2 rfl])
  set b : P → ℝ := fun y => ∑ p, w p y
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b := ContMDiff.sum fun p _ => hw p
  have hbK : ∀ y ∉ K, b y = 0 := fun y hy => Finset.sum_eq_zero fun p _ =>
    (hw0 p y (Or.inl fun h => hy (interior_subset h))).self_of_nhds
  have hform : ∀ p : Z, ∀ᶠ y in 𝓝 p.1, y ∈ (e p).source ∧ b y = morseForm (i p.1 p.2) (e p y) := by
    intro p
    have hall : ∀ᶠ y in 𝓝 p.1, ∀ q : Z, q ≠ p → w q y = 0 := eventually_all.2 fun q => by
      by_cases hne : q = p
      · exact .of_forall fun y h => absurd hne h
      · exact (hw0 q p.1 (Or.inr ⟨p.2, fun h => hne (Subtype.ext h).symm⟩)).mono fun y hy _ => hy
    filter_upwards [hall, (hVo p).eventually_mem (hpV p)] with y hy hyV
    exact ⟨hVs p hyV, (Finset.sum_eq_single p (fun q _ h => hy q h) (by simp)).trans
      (hwV p y hyV)⟩
  -- the rates of the two summands
  set D : (P → ℝ) → P → ℝ := fun u y => differential (𝓡 3) 𝓘(ℝ, ℝ) u y (X y)
  have hDt : ∀ (t : ℝ) (y : P), D (fun z => F z + t * b z) y = D F y + t * D b y := fun t y => by
    have h : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => F z + t * b z) y _ :=
      (hF.mdifferentiableAt (by simp)).hasMFDerivAt.add
        (((hb.mdifferentiableAt (by simp)).hasMFDerivAt (x := y)).const_smul t)
    exact DFunLike.congr_fun h.mfderiv (X y)
  have hDF : ∀ y, 0 ≤ D F y := fun y => by
    by_cases hy : y ∈ Z
    · simp [D, (hXZ y).2 hy]
    · exact (hpos' y hy).le
  have hDb : ∀ p : Z, ∀ᶠ y in 𝓝 p.1, D b y = 2 * ‖e p y‖ ^ 2 := fun p => by
    filter_upwards [(hform p).eventually_nhds] with y hy
    have he' : b =ᶠ[𝓝 y] fun z => morseForm (i p.1 p.2) (e p z) := hy.mono fun z hz => hz.2
    simp only [D, differential, he'.mfderiv_eq]
    refine ((he p).differential_morseForm hy.self_of_nhds.1).trans ?_
    simp [EuclideanSpace.norm_sq_eq]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ K,
      (0 < t → y ∉ Z → 0 < D F y + t * D b y) ∧ |F y + t * b y| < 1 := by
    refine hK.eventually_forall_of_forall_eventually fun p _ => ?_
    have h1 : ∀ᶠ a in 𝓝 ((0 : ℝ), p), |F a.2 + a.1 * b a.2| < 1 :=
      (((hF.continuous.comp continuous_snd).add
        (continuous_fst.mul (hb.continuous.comp continuous_snd))).abs.tendsto
          ((0 : ℝ), p)).eventually (eventually_lt_nhds (by simpa [F] using hfI p))
    by_cases hp : p ∈ Z
    · filter_upwards [h1, continuousAt_snd.eventually
        ((hDb ⟨p, hp⟩).and ((hform ⟨p, hp⟩).and (.of_forall fun y => hDF y)))] with a ha ha'
      refine ⟨fun ht hy => ?_, ha⟩
      obtain ⟨hDb', ⟨hsrc, -⟩, hnn⟩ := ha'
      rw [hDb']
      have hne : e ⟨p, hp⟩ a.2 ≠ 0 := fun h0 => hy <| by
        rw [(e ⟨p, hp⟩).injOn hsrc (he _).mem_source (h0.trans (he _).map_center.symm)]
        exact hp
      positivity
    · filter_upwards [h1, (((continuous_differential_apply hX hF).comp continuous_snd).add
        (continuous_fst.mul ((continuous_differential_apply hX hb).comp continuous_snd))).tendsto
          ((0 : ℝ), p) |>.eventually (eventually_gt_nhds (by simpa [D] using hpos' p hp))]
        with a ha ha'
      exact ⟨fun _ _ => ha', ha⟩
  obtain ⟨t, ht, ht0⟩ :=
    ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
  replace ht0 : (0 : ℝ) < t := ht0
  set f₁ : M → ℝ := fun q => f q + extend ι (fun y => t * b y) 0 q
  set G : P → ℝ := fun y => F y + t * b y
  have hG : f₁ ∘ ι = G := funext fun y => by
    simp [f₁, G, F, hι.isOpenEmbedding.injective.extend_apply]
  have hGs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := hF.add (contMDiff_const.mul hb)
  have hposG : ∀ y, y ∉ Z → 0 < D G y := fun y hy => by
    rw [hDt]
    by_cases hyK : y ∈ K
    · exact (ht y hyK).1 ht0 hy
    · have he' : b =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
        eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds hyK) hbK
      have h0 : D b y = 0 := by
        simp only [D, differential, he'.mfderiv_eq, mfderiv_const]
        rfl
      rw [h0, mul_zero, add_zero]
      exact hpos' y hy
  have hstrict : ∀ p : Z, IsCriticalPoint (𝓡 3) G p.1 ∧ ∀ u, u ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (G ∘ (e p).symm)) 0 u (linField (i p.1 p.2) u) := by
    intro p
    have h0t : (0 : EuclideanSpace ℝ (Fin 3)) ∈ (e p).target :=
      (he p).map_center ▸ (e p).map_source (he p).mem_source
    have hs0 : (e p).symm 0 = p.1 := by
      rw [← (he p).map_center, (e p).left_inv (he p).mem_source]
    have hC := HandleCalculus.contDiffAt_comp_symm hGs (he p).mem_atlas h0t
    have hrate : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)),
        2 * t * ‖y‖ ^ 2 ≤ fderiv ℝ (G ∘ (e p).symm) y (linField (i p.1 p.2) y) := by
      filter_upwards [(e p).open_target.eventually_mem h0t,
        ((e p).continuousAt_symm h0t).eventually (hs0 ▸ hDb p)] with y hy hy'
      have hd := HandleCalculus.Rechart.differential_apply_eq_fderiv (he p) hGs
        ((e p).map_target hy)
      rw [(e p).right_inv hy] at hd hy'
      rw [← hd]
      calc 2 * t * ‖y‖ ^ 2 = 0 + t * (2 * ‖y‖ ^ 2) := by ring
        _ ≤ D F ((e p).symm y) + t * D b ((e p).symm y) := by
          rw [hy']; exact add_le_add_left (hDF _) _
        _ = _ := (hDt t _).symm
    have hlim : ∀ u, 0 ≤ fderiv ℝ (G ∘ (e p).symm) 0 (linField (i p.1 p.2) u) := fun u => by
      have hc : ContinuousAt (fun y => fderiv ℝ (G ∘ (e p).symm) y (linField (i p.1 p.2) u))
          (0 : EuclideanSpace ℝ (Fin 3)) :=
        ((hC.fderiv_right (m := 1) le_rfl).continuousAt.clm_apply continuousAt_const)
      have hru : Tendsto (fun r : ℝ => r • u) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_id.smul continuous_const).tendsto (0 : ℝ)
          (f := fun r : ℝ => r • u)).mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto (hc.tendsto.comp hru) ?_
      filter_upwards [hru.eventually hrate, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
      rw [← HandleCalculus.linFieldCLM_apply, map_smul, map_smul, HandleCalculus.linFieldCLM_apply, smul_eq_mul] at hr
      exact nonneg_of_mul_nonneg_right ((by positivity : (0 : ℝ) ≤ 2 * t * ‖r • u‖ ^ 2).trans hr) hr0
    have hd0 : fderiv ℝ (G ∘ (e p).symm) 0 = 0 := by
      ext u
      have h2 := hlim (linField (i p.1 p.2) u)
      have h3 := hlim (linField (i p.1 p.2) (-u))
      have hJ : ∀ z : EuclideanSpace ℝ (Fin 3), linField (i p.1 p.2) (linField (i p.1 p.2) z) = z :=
        fun z => PiLp.ext fun l => by
          rw [linField_apply, linField_apply, ← mul_assoc, morseSign_mul_self, one_mul]
      rw [hJ] at h2 h3
      rw [map_neg] at h3
      simpa using le_antisymm (neg_nonneg.1 h3) h2
    refine ⟨?_, fun u hu => ?_⟩
    · rw [HandleCalculus.fderiv_comp_symm_eq_zero_iff (he p).mem_atlas hGs
        (he p).mem_source, (he p).map_center]
      exact hd0
    · exact lt_of_lt_of_le (by positivity)
        (HandleCalculus.Rechart.le_apply_linField hC hd0 hrate u)
  have hcrit : ∀ y, IsCriticalPoint (𝓡 3) G y ↔ y ∈ Z := fun y => by
    refine ⟨fun hc => by_contra fun hy => ?_, fun hy => (hstrict ⟨y, hy⟩).1⟩
    have := hposG y hy
    simp only [D, differential, hc.2] at this
    exact lt_irrefl (0 : ℝ) this
  have hmorse : IsMorseFunction (𝓡 3) G := ⟨hGs, fun y hy => by
    refine ⟨BoundarylessManifold.isInteriorPoint,
      hGs.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top), hy, fun a ha => by_contra fun ha0 => ?_⟩
    set p : Z := ⟨y, (hcrit y).1 hy⟩
    obtain ⟨T, hT⟩ := exists_chartHessian_eq_of_mem_maximalAtlas (he p).mem_atlas (he p).mem_source
      (hGs.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) hy
    have h1 := hT a (T.symm (linField (i p.1 p.2) (T a)))
    rw [ha, T.apply_symm_apply, (he p).map_center] at h1
    exact ((hstrict p).2 (T a) fun h => ha0 (T.injective (h.trans (map_zero T).symm))).ne h1⟩
  have hXG : IsPseudoGradient G X :=
    ⟨hX, fun y hy => (hXZ y).2 ((hcrit y).1 hy), fun y hy => hposG y fun h => hy ((hcrit y).2 h)⟩
  have hf₁ : IsRelFunction ι g f₁ := by
    refine ⟨hf.add (Manifold.contMDiff_extend_zero hι.isLocalDiffeomorph
      hι.isOpenEmbedding.injective (contMDiff_const.mul hb) hK fun y hy => by simp [hbK y hy]),
      EventuallyEq.trans ?_ hfg, fun y => ?_, hG ▸ hmorse⟩
    · refine eventuallyEq_iff_exists_mem.2 ⟨(ι '' K)ᶜ,
        (hK.image hι.contMDiff.continuous).isClosed.isOpen_compl.mem_nhdsSet.2
          fun q hq ⟨y, _, hy⟩ => ?_, fun q hq => ?_⟩
      · exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1 (hy ▸ hι.mem_interior y) hq
      · by_cases hr : q ∈ range ι
        · obtain ⟨y, rfl⟩ := hr
          simp [f₁, hι.isOpenEmbedding.injective.extend_apply,
            hbK y fun hy => hq (mem_image_of_mem _ hy)]
        · simp [f₁, extend_apply' _ _ _ hr]
    · rw [show f₁ (ι y) = G y from congrFun hG y]
      by_cases hy : y ∈ K
      · exact (ht y hy).2
      · simpa [G, F, hbK y hy] using hfI y
  refine ⟨f₁, hf₁, v', F, ⟨hv's, hv'g, hG ▸ hXG⟩,
    ⟨hG ▸ hXG, ⟨hF, fun y h0 => hpos' y fun h => (hzero y h).1 h0⟩, fun p hp => ?_⟩, ?_, rfl⟩
  · rw [hG] at hp ⊢
    have hpZ := (hcrit p).1 hp
    obtain ⟨k, A, hk, hik, hA⟩ := HandleCalculus.exists_index_eq hmorse hXG (hi p hpZ)
    rw [isLowCritical_iff_le_one hp hk hA, ← hik]
    exact hiF p hpZ
  · filter_upwards [eventually_cocompact_of_boundary hι hfg] with y hy
    simp only [F, comp_apply, hy, iff_self, and_self]

end Sutured.Moves

end

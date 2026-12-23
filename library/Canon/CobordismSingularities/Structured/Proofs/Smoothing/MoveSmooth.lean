import Canon.CobordismSingularities.Proofs.Excision.CommonFaces
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandedDefect
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandedField
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandedSmoothing
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MoveImage

/-!
# Smoothing a move

The images of a move form a banded family.  Its banded defects are smoothed keeping the faces
along which the images are smooth, and the points of the smoothed family over the same feet give
a move with smooth images, equal to the old one over these faces.

## Main results

* `IsMove.exists_isSmoothMove`
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Manifold Topology

namespace CobordismSingularities.StrataSmoothing

/-- A map smooth along fibres on an open set is, cut off, smooth along fibres everywhere and
unchanged near a compact part of the set. -/
theorem exists_isSmoothAlongFibres_extend {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] {W K : Set (E × V)} {f : E × V → F}
    (hW : IsOpen W) (hf : IsSmoothAlongFibres f W) (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ f' : E × V → F, IsSmoothAlongFibres f' univ ∧ f' =ᶠ[𝓝ˢ K] f := by
  obtain ⟨L, hLc, hKL, hLW⟩ := exists_compact_between hK hW hKW
  obtain ⟨η, hη1, hη0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E × V)
    (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have hηc : ContDiff ℝ ∞ (η : E × V → ℝ) := contMDiff_iff_contDiff.1 η.contMDiff
  refine ⟨fun q ↦ η q • f q, ?_, hη1.mono fun q hq ↦ ?_⟩
  · have hsm : IsControlled (∅ : Set (V → V)) (fun q ↦ η q • f q) univ := by
      refine IsControlled.of_locally (fun ψ hψ ↦ hψ.elim) fun q _ ↦ ?_
      by_cases hq : q ∈ W
      · refine ⟨W, hW, hq, (IsControlled.smul (c := η) ⟨?_, fun ψ hψ ↦ hψ.elim⟩
          ⟨hf, fun ψ hψ ↦ hψ.elim⟩ hW).mono fun x hx ↦ hx.2⟩
        exact IsSmoothAlongFibres.of_contDiffOn_prod hW hηc.contDiffOn
      · refine ⟨Lᶜ, hLc.isClosed.isOpen_compl, fun h' ↦ hq (hLW h'),
          ((IsControlled.of_contDiff (W := Lᶜ) (g := fun _ ↦ (0 : F)) contDiff_const).congr
            hLc.isClosed.isOpen_compl fun x hx ↦ ?_).mono fun x hx ↦ hx.2⟩
        show η x • f x = 0
        rw [hη0 x hx, zero_smul]
    exact hsm.smooth
  · show η q • f q = f q
    rw [hq, one_smul]

variable {n k l N : ℕ} {X : StructuredSingularityDatum n (k + 1)}
  {u : ExtSimplex l → X.topBundle.Base}
  {σ : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ}

/-- **Smoothing a move** relative to faces along which its images are smooth. -/
theorem IsMove.exists_isSmoothMove (h : IsMove X u univ N σ) (hA : HasBandedDoubles X u)
    (F : Finset (Fin (l + 1)))
    (hF : ∀ a ∈ F, ∀ γ : (Fin l → ℝ) → ExtSimplex l, ContDiff ℝ ∞ (fun v ↦ (γ v).1) →
      (∀ v, (γ v).1 a = 0) → IsImageSmoothAlong X u N σ γ) :
    ∃ σ', IsSmoothMove X u N σ' ∧ ∀ a ∈ F, ∀ s : ExtSimplex l, s.1 a = 0 →
      ∀ j, ∀ e ∈ doublePoints X j (u s), σ' j s e = σ j s e := by
  obtain ⟨ε, hε, hε0, hbw, hb⟩ := h.exists_isBanded_moveImage hA
  set ch := ExtSimplex.chart l
  set B := standardCoords h.le (freeSlots k) fun _ ↦ le_of_mem_freeSlots
  set S := moveImage X u N σ
  -- the reparametrisations into the faces
  let Γ : Set ((Fin l → ℝ) → Fin l → ℝ) := {ψ | ∃ a ∈ F, ∃ γ : (Fin l → ℝ) → ExtSimplex l,
    ContDiff ℝ ∞ (fun v ↦ (γ v).1) ∧ (∀ v, (γ v).1 a = 0) ∧ ψ = ch ∘ γ}
  have hΓ : StrataCoords.IsSmoothAlong (fun j : Fin (k + 1) ↦ k - (j : ℕ)) S
      (Prod.snd ⁻¹' univ) (fun q : (Fin N → ℝ) × (Fin l → ℝ) ↦ ε q.2) Γ := by
    rintro ψ ⟨a, ha, γ, hγ, hγ0, rfl⟩
    have hc : ContDiff ℝ ∞ (ch ∘ γ) :=
      contDiff_pi.2 fun i ↦ (contDiff_apply ℝ ℝ i.succ).comp hγ
    exact ⟨hc, (hε.comp (hc.comp contDiff_snd)).contDiffOn, fun j ↦ hF a ha γ hγ hγ0 j⟩
  obtain ⟨c, W₀, C, hc, hc1, hC⟩ := B.exists_bandedField hb.toIsBandedStrata hb.isWidthOn hΓ
  obtain ⟨g, W, hg, -⟩ := B.exists_bandedDefect hb.toIsBandedStrata hΓ
    (hb.isWidthOn.const_mul hc) (fun q _ ↦ mul_le_of_le_one_left (hε0 q.2).le hc1) hC
  let w : (Fin l → ℝ) → ℝ := fun v ↦ c * ε v / 2
  have hw0 : ∀ v, 0 < w v := fun v ↦ half_pos (mul_pos hc (hε0 v))
  have hwε : ∀ v, w v ≤ ε v := fun v ↦ by
    have := mul_le_of_le_one_left (hε0 v).le hc1
    have := hε0 v
    simp only [w]
    linarith
  choose R hR hRS hRinj using fun j ↦ exists_isOpen_injOn_tangent (hg.isOpen j)
    (hg.controlled j).smooth (hg.subset j) (hg.ker_eq j)
  let G₀ : Fin (k + 1) → Set (((Fin N → ℝ) × (Fin l → ℝ)) × (Fin N → ℝ)) := fun _ ↦
    {x | dist x.2 x.1.1 < 1}
  -- the family has no times
  let τ : (Fin N → ℝ) →L[ℝ] (Fin 0 → ℝ) := 0
  have hScpt : ∀ j, ∀ K ⊆ (univ : Set ((Fin 0 → ℝ) × (Fin l → ℝ))), IsCompact K →
      IsCompact (S j ∩ (fun q ↦ (τ q.1, q.2)) ⁻¹' K) := fun j K _ hK ↦ by
    convert (hb.compact j (Prod.snd '' K) (subset_univ _) (hK.image continuous_snd)).inter_right
      (hK.isClosed.preimage ((τ.continuous.comp continuous_fst).prodMk continuous_snd)) using 1
    exact Set.ext fun q ↦ ⟨fun hq ↦ ⟨⟨hq.1, _, hq.2, rfl⟩, hq.2⟩, fun hq ↦ ⟨hq.1.1, hq.2⟩⟩
  obtain ⟨A, O, Q, Nd, -, hseg, hZ, hZc, hnear⟩ :=
    StrataCoords.IsBandedDefect.exists_smoothing B (τ := τ) isOpen_univ
    (fun _ _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _) hb.toIsBandedStrata hScpt hg
    (((continuous_const.mul hε.continuous).div_const 2).comp continuous_snd).continuousOn
    (fun q _ ↦ hw0 q.2) (fun q _ ↦ hwε q.2) (isClosed_faceUnion F)
    (Excision.isCommonRelSmooth_faceUnion F fun j a ha γ hγ hγ0 ↦
      (hg.controlled j).joint _ ⟨a, ha, γ, hγ, hγ0, rfl⟩)
    (G₀ := G₀) (fun _ ↦ isOpen_lt (continuous_snd.dist continuous_fst.fst) continuous_const)
    (fun j p _ ↦ by simp [G₀]) hR fun j q hq P hP hrange ↦ hRS j q hq P hP hrange
  set Z := fun j ↦ segmentZeros A τ Q (g j) (Nd j)
  have hmem : ∀ j, ∀ z ∈ Z j, (z.1, z.2.1) ∈ W j := fun j z hz ↦ (hseg j).subset_dom hz.1
  have hS₀ : ∀ j e v, (e, (v, (0 : unitInterval))) ∈ Z j ↔ (e, v) ∈ S j := fun j ↦
    (hseg j).smoothing.mem_zero_iff
  have hfoot : ∀ j : Fin (k + 1),
      IsFootFamily (k - (j : ℕ)) (S j) (g j) (W j) (Z j) := fun j ↦
    { submanifold_base := hb.submanifold j
      isOpen := hg.isOpen j
      subset := hg.subset j
      smooth := (hg.controlled j).smooth
      eq_zero := hg.eq_zero j
      foot_mem := hg.foot_mem j
      submanifold := (hseg j).smoothing.isFibrewiseSubmanifold
      compact_over := fun x v _ ↦ isCompact_over_foot (hg.controlled j).smooth (hmem j)
        (hZc j (univ ×ˢ ({v} ×ˢ univ)) (fun _ _ ↦ trivial)
          (isCompact_univ.prod (isCompact_singleton.prod isCompact_univ)))
        inter_subset_left fun z hz h₁ _ ↦ ⟨hz, trivial, h₁, trivial⟩
      mem := hmem j
      mem_zero_iff := hS₀ j
      injOn := fun z hz ↦ by
        have hz' := hRinj j _ _ ((hseg j).smoothing.mem z hz).2
          ((hseg j).smoothing.isIdempotentElem z hz)
        rw [(hseg j).smoothing.range_eq z hz] at hz'
        exact hz'.2 }
  choose G hG using fun j ↦ (hfoot j).exists_footInverse
  let pr : (ℕ → ℝ) → Fin N → ℝ := fun e p ↦ e p
  -- the points of the images
  have hx : ∀ j s, ∀ e ∈ doublePoints X j (u s),
      σ j s e = extendZero N (pr (σ j s e)) ∧ (pr (σ j s e), ch s) ∈ S j := fun j s e he ↦ by
    have h1 : σ j s e = extendZero N (pr (σ j s e)) := funext fun p ↦ by
      unfold extendZero
      split_ifs with hp
      · rfl
      · exact h.support j s trivial e he p (Or.inr (not_lt.1 hp))
    refine ⟨h1, e, ?_, ?_⟩
    · show e ∈ doublePoints X j (u (ch.symm (ch s)))
      rwa [ch.symm_apply_apply]
    · show σ j (ch.symm (ch s)) e = _
      rwa [ch.symm_apply_apply]
  have hrad : ∀ (i : Fin k) (v : Fin N → ℝ), B.radial i v = extendZero N v (radialCoord k i) :=
    fun i v ↦ by rw [standardCoords_radial, extendZero_radialCoord h.le]
  have hxr : ∀ j s, ∀ e ∈ doublePoints X j (u s), ∀ i : Fin k,
      B.radial i (pr (σ j s e)) = σ j s e (radialCoord k i) := fun j s e he i ↦ by
    rw [hrad, ← (hx j s e he).1]
  have hxW : ∀ j s, ∀ e ∈ doublePoints X j (u s), ∀ t : unitInterval,
      (pr (σ j s e), (ch s, t)) ∈ overBase (W j) :=
    fun j s e he t ↦ hg.subset j (hx j s e he).2
  have hxfoot : ∀ j s, ∀ e ∈ doublePoints X j (u s), ∀ t : unitInterval,
      foot (g j) (G j (pr (σ j s e), (ch s, t)), (ch s, t)) = pr (σ j s e) := fun j s e he t ↦ by
    rw [(hG j).foot_eq _ (hxW j s e he t)]
    simp [foot, hg.eq_zero j _ (hx j s e he).2]
  -- what arrives in a band was there
  have hkey : ∀ j s, ∀ e ∈ doublePoints X j (u s), ∀ (i : Fin k),
      j ≤ i.castSucc → ∀ t : unitInterval,
      |B.radial i (G j (pr (σ j s e), (ch s, t)))| < w (ch s) →
        B.radial i (G j (pr (σ j s e), (ch s, t))) = σ j s e (radialCoord k i) := by
    intro j s e he i hij t hb'
    refine Eq.trans ?_ (hxr j s e he i)
    refine Eq.trans ?_ (congrArg (B.radial i) (hxfoot j s e he t))
    show _ = B.radial i (G j (pr (σ j s e), (ch s, t)) - g j _)
    rw [map_sub, hg.radial_eq_zero i j hij (G j (pr (σ j s e), (ch s, t)), ch s)
      (hmem j _ ((hG j).mem _ (hxW j s e he t))) hb', sub_zero]
  let σ' : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ := fun j s e ↦
    extendZero N (G j (pr (σ j s e), (ch s, (1 : unitInterval))))
  have hfree : ∀ j s, ∀ e ∈ doublePoints X j (u s), ∀ p,
      p ∉ stratumCoords k (j : ℕ) \ freeSlots k → σ' j s e p = 0 := fun j s e he p hp ↦
    extendZero_eq_zero_of_proj_eq_self h.le _ j
      (hZ.support j _ ((hG j).mem _ (hxW j s e he 1))) hp
  let ε' : ExtSimplex l → ℝ := fun s ↦ w (ch s) / 4
  have hε' : ∀ s, ε' s ≤ ε (ch s) := fun s ↦
    (div_le_self (hw0 _).le (by norm_num)).trans (hwε _)
  have hbw' := hbw.mono fun s _ ↦ hε' s
  have hw' : ∀ v, w v / 4 ≤ w v := fun v ↦ div_le_self (hw0 v).le (by norm_num)
  refine ⟨σ', ⟨⟨h.le, fun j s₀ _ ↦ ?_, fun j s _ e he e' he' heq ↦ ?_, fun j s _ e he p hp ↦ ?_,
    ?_, fun j s _ e he p hp ↦ ?_, fun j s _ e he p hp hpos ↦ ?_, ?_⟩, fun j ↦ ?_⟩, ?_⟩
  · -- locally a smooth family of immersions
    obtain ⟨U, hU, hs₀, M, Ψ, hM, hΨ, hspec⟩ := h.smooth j s₀ trivial
    obtain ⟨K, hK, -, hKc⟩ := local_compact_nhds (univ_mem (f := 𝓝 (ch s₀)))
    have hCK := hb.compact j K (subset_univ _) hKc
    obtain ⟨f, hf, hfG⟩ := exists_isSmoothAlongFibres_extend (hg.isOpen j)
      (((hG j).smooth.pullback
        (continuous_id.prodMk (continuous_const :
          Continuous fun _ : Fin l → ℝ ↦ (1 : unitInterval)))).mono
        (fun q hq ↦ hq : W j ⊆ {q | (q.1, (id q.2, (1 : unitInterval))) ∈ overBase (W j)}))
      hCK fun q hq ↦ hg.subset j hq.1
    let U' := U ∩ ch ⁻¹' interior K
    have hU' : IsOpen U' := hU.inter (isOpen_interior.preimage ch.continuous)
    have hUu : ∀ s ∈ U' ∩ univ, s ∈ U ∩ univ := fun s hs ↦ ⟨hs.1.1, trivial⟩
    refine ⟨U', hU', ⟨hs₀, mem_interior_iff_mem_nhds.2 hK⟩, M,
      fun s e ↦ f (Ψ s e, ch s), hM, isSmoothFamily_iff.2 ?_, fun s hs ↦
        ⟨(hspec s (hUu s hs)).1, fun e he ↦ ?_⟩⟩
    · exact (hf.pullback ch.continuous).comp
        ((isSmoothFamily_iff.1 hΨ).mono fun q hq ↦ ⟨trivial, hUu q.2 hq.2⟩)
        (isOpen_univ.prod (hU'.inter isOpen_univ))
        (isOpen_univ.preimage (by fun_prop)) fun q _ ↦ trivial
    obtain ⟨hval, hinj⟩ := (hspec s (hUu s hs)).2 e he
    have hpe : pr (σ j s (extendZero M e)) = Ψ s e := by
      rw [hval]
      funext p
      exact dif_pos p.isLt
    have hmemS : (Ψ s e, ch s) ∈ S j := hpe ▸ (hx j s _ he).2
    have hnhds : ∀ᶠ y in 𝓝 (Ψ s e, ch s), f y = G j (y.1, (y.2, (1 : unitInterval))) :=
      hfG.filter_mono (nhds_le_nhdsSet ⟨hmemS, (interior_subset hs.1.2 : ch s ∈ K)⟩)
    refine ⟨?_, fun v hv h0 ↦ hinj v hv ?_⟩
    · show extendZero N (G j (pr (σ j s (extendZero M e)), (ch s, (1 : unitInterval)))) = _
      rw [hpe]
      exact congrArg _ hnhds.self_of_nhds.symm
    have hd1 : HasFDerivAt (fun y ↦ f (y, ch s))
        (fibreDeriv (G j) (Ψ s e, (ch s, (1 : unitInterval))))
        (Ψ s e) := by
      refine ((hG j).smooth.hasFDerivAt (q := (Ψ s e, (ch s, (1 : unitInterval))))
        (hg.subset j hmemS)).congr_of_eventuallyEq ?_
      exact ((Continuous.prodMk_left (ch s)).tendsto (Ψ s e)).eventually hnhds
    have hd2 : HasFDerivAt (Ψ s) (fderiv ℝ (Ψ s) e) e :=
      ((hΨ.1 s (hUu s hs)).differentiable (by simp) e).hasFDerivAt
    change fderiv ℝ ((fun y ↦ f (y, ch s)) ∘ Ψ s) e v = 0 at h0
    rw [(hd1.comp e hd2).fderiv] at h0
    have hvt : fderiv ℝ (Ψ s) e v ∈ StrataCoords.tangent (S j) (Ψ s e, ch s) := by
      have hsub : Submodule.span ℝ (tangentConeAt ℝ
          {e' | extendZero M e' ∈ doublePoints X j (u s)} e) ≤
            (StrataCoords.tangent (S j) (Ψ s e, ch s)).comap (fderiv ℝ (Ψ s) e).toLinearMap :=
        Submodule.span_le.2 fun y hy ↦ Submodule.subset_span (tangentConeAt_mono (by
          rintro _ ⟨e', he', rfl⟩
          refine ⟨extendZero M e', ?_, ?_⟩
          · show _ ∈ doublePoints X j (u (ch.symm (ch s)))
            rwa [ch.symm_apply_apply]
          · show σ j (ch.symm (ch s)) _ = _
            rw [ch.symm_apply_apply]
            exact ((hspec s (hUu s hs)).2 e' he').1)
          (hd2.hasFDerivWithinAt.mapsTo_tangent_cone hy))
      exact hsub hv
    have hgv : fibreDeriv (g j) (Ψ s e, ch s) (fderiv ℝ (Ψ s) e v) = 0 := by
      rw [← hg.ker_eq j _ hmemS] at hvt
      exact hvt
    have h2 := ((hG j).fibreDeriv_spec (hg.isOpen j) (hg.controlled j).smooth (hmem j)
      (q := (Ψ s e, (ch s, (1 : unitInterval)))) (hg.subset j hmemS) (fderiv ℝ (Ψ s) e v)).2
    rw [show fibreDeriv (G j) (Ψ s e, (ch s, (1 : unitInterval))) (fderiv ℝ (Ψ s) e v) = 0 from h0,
      map_zero] at h2
    simpa [hgv] using h2.symm
  · -- injective
    refine h.injOn j s trivial he he' ?_
    rw [(hx j s e he).1, (hx j s e' he').1]
    have := congrArg (fun y ↦ foot (g j) (y, (ch s, (1 : unitInterval))))
      (extendZero_injective N heq)
    rw [hxfoot j s e he, hxfoot j s e' he'] at this
    rw [this]
  · -- supports
    rcases hp with hp | hp
    · exact hfree j s e he p hp
    · exact dif_neg hp.not_gt
  · -- bounded
    obtain ⟨R', hR'⟩ := h.bounded
    refine ⟨R' + 1, fun j s _ e he p ↦ ?_⟩
    have hp' := hR' j s trivial e he p
    by_cases hpN : p < N
    · have hd := hnear j _ ((hG j).mem _ (hxW j s e he 1))
      have h1 : dist (G j (pr (σ j s e), (ch s, (1 : unitInterval)))) (pr (σ j s e)) < 1 := by
        conv_lhs => arg 2; rw [← hxfoot j s e he 1]
        exact hd
      show |extendZero N _ p| ≤ _
      rw [extendZero, dif_pos hpN]
      have h2 := (dist_le_pi_dist (G j (pr (σ j s e), (ch s, (1 : unitInterval)))) (pr (σ j s e))
        ⟨p, hpN⟩).trans h1.le
      rw [Real.dist_eq] at h2
      have h3 := abs_sub_abs_le_abs_sub (G j (pr (σ j s e), (ch s, (1 : unitInterval))) ⟨p, hpN⟩)
        (pr (σ j s e) ⟨p, hpN⟩)
      have h4 : |pr (σ j s e) ⟨p, hpN⟩| ≤ R' := hp'
      linarith
    · show |extendZero N _ p| ≤ _
      rw [extendZero, dif_neg hpN, abs_zero]
      linarith [abs_nonneg (σ j s e p)]
  · -- symmetric
    obtain ⟨i, hij, rfl⟩ := exists_radialCoord_eq hp
    have he' := update_neg_mem_doublePoints X hp he
    have hpr : pr (σ j s (Function.update e (radialCoord k i) (-(e (radialCoord k i))))) =
        B.flip i (pr (σ j s e)) := by
      refine extendZero_injective N ?_
      rw [← (hx j s _ he').1, extendZero_flip, ← (hx j s e he).1]
      exact h.flip j s trivial e he _ hp
    show extendZero N _ = _
    rw [hpr, StrataCoords.IsBandedDefect.footInverse_flip hg hG hZ hmem hij (hxW j s e he 1)
      (hpr ▸ hxW j s _ he' 1), extendZero_flip]
  · -- signs
    obtain ⟨i, hij, rfl⟩ := exists_radialCoord_eq hp
    have hσ := h.sign j s trivial e he _ hp hpos
    show 0 ≤ extendZero N _ _
    rw [← hrad]
    by_cases hb' : |σ j s e (radialCoord k i)| < w (ch s)
    · rw [StrataCoords.IsBandedDefect.footInverse_radial hg hG hmem (hS₀ j) hij
        (hxW j s e he 1) (c := w (ch s)) (by rw [hxr j s e he]; exact hb') le_rfl
        (fun z _ hz _ ↦ (congrArg w hz).ge), hxr j s e he]
      exact hσ
    · by_contra hneg
      let φ : unitInterval → ℝ := fun t ↦ B.radial i (G j (pr (σ j s e), (ch s, t)))
      have hφ : Continuous φ := (B.radial i).continuous.comp
        ((hG j).smooth.continuousOn.comp_continuous
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)) (hxW j s e he))
      have hφ0 : φ 0 = σ j s e (radialCoord k i) := by
        rw [← hxr j s e he]
        exact congrArg _ ((hG j).eq_of_foot (z := (pr (σ j s e), (ch s, (0 : unitInterval))))
          (hxW j s e he 0)
          ((hS₀ j _ _).2 (hx j s e he).2) rfl rfl)
      obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0 hφ
        ⟨(not_le.1 hneg).le, hφ0.symm ▸ hσ⟩
      have h1 := hkey j s e he i hij t (by
        show |φ t| < _
        rw [ht, abs_zero]
        exact hw0 _)
      rw [show B.radial i (G j (pr (σ j s e), (ch s, t))) = φ t from rfl, ht] at h1
      rw [← h1, abs_zero] at hb'
      exact hb' (hw0 _)
  · -- bands
    refine ⟨ε', (((continuous_const.mul hε.continuous).div_const 2).comp
      ch.continuous).div_const 4 |>.continuousOn, fun s _ ↦ div_pos (hw0 _) (by norm_num),
      fun s _ i j hij e he ↦ ⟨fun hb' ↦ ?_, fun hb' ↦ ?_⟩⟩
    · have hσe := hbw'.apply_radial (mem_univ s) hij he hb'
      have hxb : |B.radial i (pr (σ j s e))| < w (ch s) / 4 := by
        rw [hxr j s e he, hσe]
        exact hb'
      obtain ⟨⟨hind, hind'⟩, hsl⟩ := (hbw' s (mem_univ s) i j hij e he).1 hb'
      have hfr : ∀ y : Fin N → ℝ, extendZero N y = σ' j s e → ∀ p ∈ freeSlots k,
          extendZero N y p = 0 := fun y hy p hp ↦ by
        rw [hy]
        exact hfree j s e he p fun hp' ↦ hp'.2 hp
      refine ⟨⟨hind, ?_⟩, fun a ha ↦ ⟨(hsl a ha).1, ?_⟩⟩
      · have hpr : pr (σ i.succ s ((stratumCoords k ((i : ℕ) + 1)).indicator e)) =
            B.proj i.succ (pr (σ j s e)) := by
          refine extendZero_injective N ?_
          rw [← (hx i.succ s _ hind).1, extendZero_proj h.le _ i.succ fun p hp ↦ by
            rw [← (hx j s e he).1]
            exact h.support j s trivial e he p (Or.inl fun hp' ↦ hp'.2 hp),
            ← (hx j s e he).1, Fin.val_succ]
          exact hind'
        show extendZero N _ = _
        rw [hpr, StrataCoords.IsBandedDefect.footInverse_proj hg hG hZ hmem (hS₀ j) hij
          (hxW j s e he 1) (hxb.trans_le (hw' _)) le_rfl (fun z _ hz _ ↦ (congrArg w hz).ge) hxb
          (hpr ▸ hxW i.succ s _ hind 1),
          extendZero_proj h.le _ i.succ (hfr _ rfl), Fin.val_succ]
      · have hpr : pr (σ j s (Function.update e (radialCoord k i) a)) =
            B.slide i a (pr (σ j s e)) := by
          refine extendZero_injective N ?_
          rw [← (hx j s _ (hsl a ha).1).1, extendZero_slide, ← (hx j s e he).1]
          exact (hsl a ha).2
        show extendZero N _ = _
        rw [hpr, StrataCoords.IsBandedDefect.footInverse_slide hg hG hZ hmem (hS₀ j) hij
          (hxW j s e he 1) (hxb.trans_le (hw' _)) le_rfl (fun z _ hz _ ↦ (congrArg w hz).ge) hxb
          (ha.trans_le (hw' _)) ha (hpr ▸ hxW j s _ (hsl a ha).1 1), extendZero_slide]
    · refine le_of_not_gt fun hlt ↦ ?_
      change |extendZero N _ _| < _ at hlt
      rw [← hrad] at hlt
      have h1 := hkey j s e he i hij 1 (hlt.trans_le (hw' _))
      rw [h1] at hlt
      exact not_le.2 hlt ((hbw' s (mem_univ s) i j hij e he).2 hb')
  · -- smooth images
    convert (hseg j).smoothing.isSmoothFamilyOn_one using 1
    ext ⟨x, v⟩
    constructor
    · rintro ⟨e, he, hex⟩
      have hm := (hG j).mem _ (hxW j _ e he 1)
      rw [extendZero_injective N hex, ch.apply_symm_apply] at hm
      exact hm
    · intro hz
      obtain ⟨e, he, hex⟩ := hg.foot_mem j _ (hmem j _ hz)
      refine ⟨e, he, congrArg (extendZero N) ?_⟩
      have hp : pr (σ j (ch.symm v) e) = x - g j (x, v) :=
        extendZero_injective N ((hx j _ e he).1.symm.trans hex)
      refine (hG j).eq_of_foot (z := (x, (v, (1 : unitInterval)))) (hxW j _ e he 1) hz
        (by rw [ch.apply_symm_apply]) ?_
      show x - g j (x, v) = pr (σ j (ch.symm v) e) - g j (pr (σ j (ch.symm v) e), ch (ch.symm v))
      rw [hp, ch.apply_symm_apply, hg.eq_zero j _ (hg.foot_mem j (x, v) (hmem j _ hz)), sub_zero]
  · -- unchanged over the faces
    intro a ha s hs j e he
    refine (congrArg (extendZero N) ?_).trans (hx j s e he).1.symm
    refine (hG j).eq_of_foot (z := (pr (σ j s e), (ch s, (1 : unitInterval)))) (hxW j s e he 1)
      (((hseg j).smoothing.mem_iff_of_mem (ch s) ⟨a, ha, ?_⟩ _ _).2 (hx j s e he).2) rfl rfl
    show (ch.symm (ch s)).1 a = 0
    rwa [ch.symm_apply_apply]

end CobordismSingularities.StrataSmoothing

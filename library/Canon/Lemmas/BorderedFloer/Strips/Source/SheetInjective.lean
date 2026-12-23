/-
The surface projections of nearby curves are injective on a sheet at a regular point of a disc.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.BranchCoordinate
import Canon.Lemmas.BorderedFloer.Strips.Source.Approximation
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Entries
import Canon.Lemmas.BorderedFloer.CurveBootstrap.CurveLimit

/-!
# Injectivity on a sheet

At a point of a branch disc other than the centre the sheets of late nearby curves are graphs over
a small disc of the strip, and their surface projections converge with all derivatives to that of
the limit, which is a local diffeomorphism there.  So late projections are injective on the sheet.

## Main results

* `BorderedFloer.Strips.IsEmbeddedApproximationOn.eventually_injOn_sheet`.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric DiscBranchedCover EuclideanHalfSpace CauchyTransform
  FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.IsEmbeddedApproximationOn

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y x' y' : H.Generator} {O' : Set ℂ}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {D : DeformationData v ι κ} {i : ι}

/-- A local diffeomorphism of the plane has injective derivative. -/
theorem injective_fderiv_of_smooth_inverse {ϑ : OpenPartialHomeomorph ℂ ℂ}
    (h : ContDiffOn ℝ ∞ ϑ ϑ.source) (h' : ContDiffOn ℝ ∞ ϑ.symm ϑ.target) {z : ℂ}
    (hz : z ∈ ϑ.source) :
    DifferentiableAt ℝ ϑ z ∧ Function.Injective (fderiv ℝ ϑ z) := by
  have hd : DifferentiableAt ℝ ϑ z :=
    (h.differentiableOn (by simp)).differentiableAt (ϑ.open_source.mem_nhds hz)
  refine ⟨hd, ?_⟩
  have hid : (⇑ϑ.symm ∘ ⇑ϑ) =ᶠ[𝓝 z] id := ϑ.eventually_left_inverse hz
  have h1 := hid.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z ((h'.differentiableOn (by simp)).differentiableAt
    (ϑ.open_target.mem_nhds (ϑ.map_source hz))) hd, fderiv_id] at h1
  intro a b hab
  have := congrArg (fderiv ℝ ϑ.symm (ϑ z)) hab
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, h1] at this
  exact this

/-- Curves over a disc about `i` in a translated coordinate of the strip, converging to a map with
injective derivative at `i`, are eventually injective near `i`. -/
theorem eventually_injOn_of_tendsto {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hJn : ∀ n, (Jn n : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hlimJ : Tendsto (β := EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) Jn atTop (𝓝 J)) {a : ℂ} {O : Set ℂ}
    (hO : IsOpen O) (hI : Complex.I ∈ O) (hOim : ∀ z ∈ O, 0 < z.im)
    (hre : ∀ z ∈ O, (a + z).re ∈ Ioo (0 : ℝ) 1) {U : ℕ → ℂ → H.Surface} {U₀ : ℂ → H.Surface}
    (hlocal : ∀ n, ∀ z ∈ O, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (U n) z ∧
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U n) z Complex.I =
        Jn n (a + z).re (U n z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U n) z (1 : ℂ)))
    (hlim : ∀ z ∈ O, Tendsto (fun p : ℕ × ℂ => U p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (U₀ z)))
    {φ : OpenPartialHomeomorph H.Surface ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
    (hφ0 : U₀ Complex.I ∈ φ.source) {L : ℂ →L[ℝ] ℂ}
    (hL : HasFDerivAt (⇑φ ∘ U₀) L Complex.I) (hLinj : Function.Injective L) :
    ∃ ρ > 0, ball Complex.I ρ ⊆ O ∧ ∀ᶠ n in atTop, InjOn (U n) (ball Complex.I ρ) := by
  obtain ⟨ρ₁, hρ₁, -, -, hsmooth₀, -, hmaps, hderivs⟩ :=
    CurveBootstrap.exists_tendsto_derivs_halfPlane (P := Jn) (P₀ := J)
      (W := fun _ z => a + z) (W₀ := fun z => a + z) (U := U) (U₀ := U₀) (φ := φ)
      hlimJ (fun n => (hJn n).1) hJ.1
      (fun n t ht a b => area_nonneg (hJn n) ht a b) hO (fun _ => differentiableOn_id.const_add a)
      (Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε z _ =>
        ⟨univ, univ_mem, .of_forall fun n w _ => by simp [hε]⟩)
      (fun _ z hz _ => Ioo_subset_Icc_self (hre z hz))
      (fun n z hz => (hlocal n z hz.1).1.contMDiffWithinAt)
      (fun n z hz _ => (hlocal n z hz).2)
      (fun z hz _ => (hlim z hz).comp (tendsto_id.prodMk tendsto_const_nhds))
      hI (by simp) ((hlim _ hI).mono_left (prod_mono_right atTop nhdsWithin_le_nhds))
      hφ hφ0 (fun h => absurd h (by simp))
  set S := ball Complex.I ρ₁ ∩ {z : ℂ | 0 ≤ z.im}
  obtain ⟨κ₀, hκ₀, hanti⟩ := L.toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hLinj)
  set ε : ℝ := 1 / (2 * κ₀)
  have hε : 0 < ε := by positivity
  have hmidS : Complex.I ∈ S := ⟨mem_ball_self hρ₁, by simp⟩
  have hSn : S ∈ 𝓝 Complex.I := inter_mem (ball_mem_nhds _ hρ₁)
    (mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (by simp : (0 : ℝ) < Complex.I.im)) fun z hz => show 0 ≤ z.im from le_of_lt hz)
  obtain ⟨t₁, ht₁, hconv⟩ :=
    Metric.tendstoLocallyUniformlyOn_iff.1 (hderivs 1) (ε / 2) (half_pos hε) _ hmidS
  rw [nhdsWithin_eq_nhds.2 hSn] at ht₁
  have hLc : ContinuousAt (fderiv ℝ (⇑φ ∘ U₀)) Complex.I :=
    ((hsmooth₀.contDiffAt hSn).fderiv_right (m := 0) (by simp)).continuousAt
  obtain ⟨ρ₂, hρ₂, hρ₂sub⟩ := Metric.eventually_nhds_iff_ball.1
    ((Metric.tendsto_nhds.1 hLc.tendsto (ε / 2) (half_pos hε)).and ((eventually_mem_set.2 hSn).and
      ((eventually_mem_set.2 ht₁).and (eventually_mem_set.2 (hO.mem_nhds hI)))))
  refine ⟨ρ₂, hρ₂, fun z hz => (hρ₂sub z hz).2.2.2, ?_⟩
  filter_upwards [hconv, hmaps] with n hcn hmn
  have hUd : ∀ z ∈ ball Complex.I ρ₂, DifferentiableAt ℝ (⇑φ ∘ U n) z := fun z hz => by
    obtain ⟨-, hzS, -, hzO⟩ := hρ₂sub z hz
    exact (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas hφ
      (hmn hzS)).comp z (hlocal n z hzO).1)).differentiableAt (by simp)
  have hbound : ∀ z ∈ ball Complex.I ρ₂, ‖fderiv ℝ (⇑φ ∘ U n) z - L‖ ≤ ε := by
    intro z hz
    obtain ⟨hd, -, hzt, hzO⟩ := hρ₂sub z hz
    have h1 := hcn z hzt
    rw [dist_eq_norm] at h1 hd
    rw [hL.fderiv] at hd
    have hH : {w : ℂ | 0 ≤ w.im} ∈ 𝓝 z := mem_of_superset
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (hOim z hzO))
      fun w hw => show 0 ≤ w.im from le_of_lt hw
    have hu : UniqueDiffWithinAt ℝ {w : ℂ | 0 ≤ w.im} z :=
      (uniqueDiffWithinAt_univ (𝕜 := ℝ)).mono_nhds (by
        rw [nhdsWithin_univ, nhdsWithin_eq_nhds.2 hH])
    have h2 : ‖fderiv ℝ (⇑φ ∘ U n) z - fderiv ℝ (⇑φ ∘ U₀) z‖ ≤ ε / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun b => ?_
      have h3 := ((iteratedFDerivWithin ℝ 1 (⇑φ ∘ U₀) {w : ℂ | 0 ≤ w.im} z -
        iteratedFDerivWithin ℝ 1 (⇑φ ∘ U n) {w : ℂ | 0 ≤ w.im} z)).le_opNorm fun _ => b
      simp only [sub_apply, iteratedFDerivWithin_one_apply hu, fderivWithin_of_mem_nhds hH,
        Finset.univ_unique, Finset.prod_singleton] at h3
      rw [sub_apply, norm_sub_rev]
      exact h3.trans (mul_le_mul_of_nonneg_right h1.le (norm_nonneg b))
    calc ‖fderiv ℝ (⇑φ ∘ U n) z - L‖ ≤ ‖fderiv ℝ (⇑φ ∘ U n) z - fderiv ℝ (⇑φ ∘ U₀) z‖ +
          ‖fderiv ℝ (⇑φ ∘ U₀) z - L‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε := by linarith
  intro z hz z' hz' hzz
  have hmv := (convex_ball Complex.I ρ₂).norm_image_sub_le_of_norm_fderiv_le' hUd hbound hz hz'
  rw [show (⇑φ ∘ U n) z' = (⇑φ ∘ U n) z from congrArg φ hzz.symm, sub_self, zero_sub,
    norm_neg] at hmv
  have hlow := hanti.le_mul_norm (map_zero _) (z' - z)
  have h1 : ‖z' - z‖ ≤ (κ₀ : ℝ) * (ε * ‖z' - z‖) := hlow.trans
    (mul_le_mul_of_nonneg_left hmv κ₀.coe_nonneg)
  rw [← mul_assoc, show (κ₀ : ℝ) * ε = 1 / 2 by simp only [ε]; field_simp] at h1
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (z' - z)]))).symm

/-- **Injectivity on a sheet** at a point of the disc other than the centre. -/
theorem eventually_injOn_sheet (hA : IsEmbeddedApproximationOn H O' J Jn x y ρs x' y' ρs' Pm Pp E u
    v w Pmn Ppn En un vn)
    (hO : ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 → StripCover.toDisc c ∈ O')
    {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hJn : ∀ n, (Jn n : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {ϑ : OpenPartialHomeomorph ℂ ℂ} {R ρ : ℝ}
    (hc : IsBranchCoordinate J Pm Pp u D i ϑ R ρ) {z₀ : ℂ} (hz₀ : z₀ ∈ closedBall (0 : ℂ) R)
    (hne : z₀ ≠ 0) :
    ∃ N ∈ 𝓝 (u ((D.disc i).symm z₀)), ∃ δ > 0, ∀ᶠ n in atTop,
      InjOn (un n) {q | q ∉ Pmn n ∪ Ppn n ∧ ‖vn n q - (D.value i + z₀ ^ D.order i)‖ < δ ∧
        un n q ∈ N} := by
  classical
  have := hA.borderedRiemannSurface
  have := hA.compactSpace
  have := fun n => (hA.curves n).source.1
  have := fun n => (hA.curves n).source.2
  have hvn := fun n => (hA.curves n).isStripMap
  set Φ := D.disc i
  set m := D.order i
  set c₀ := D.value i
  set c := chartAt ℂ (u (Φ.symm 0))
  have hz₀s : z₀ ∈ ϑ.source := hc.radius.2.2 hz₀
  obtain ⟨hz₀t, hu₀, hϑ₀⟩ := hc.value z₀ hz₀s
  set r₀ := Φ.symm z₀
  have hr₀s : r₀ ∈ Φ.source := Φ.map_target hz₀t
  have hr₀b : r₀ ∉ (𝓡∂ 2).boundary X := D.inside i r₀ hr₀s
  have hr₀E : r₀ ∉ E := fun h => hr₀b (hA.curve.punctures.2.1 (.inr h))
  have hne0 : u r₀ ≠ H.puncture := fun h => hr₀E ((hA.curve.eq_puncture_iff _).1 h)
  set P : ℂ → ℂ := fun z => c₀ + z ^ m
  set ζ₀ := P z₀
  have hre : ζ₀.re ∈ Ioo (0 : ℝ) 1 := (hc.equation z₀ hz₀s).1
  -- the root near the point
  have hPd : HasStrictDerivAt P ((m : ℂ) * z₀ ^ (m - 1)) z₀ :=
    (hasStrictDerivAt_pow m z₀).const_add c₀
  have hm0 : (m : ℂ) * z₀ ^ (m - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (D.order_pos i).ne') (pow_ne_zero _ hne)
  set Q := (hPd.hasStrictFDerivAt_equiv hm0).toOpenPartialHomeomorph P
  have hQ : (Q : ℂ → ℂ) = P := (hPd.hasStrictFDerivAt_equiv hm0).toOpenPartialHomeomorph_coe
  have hz₀Q : z₀ ∈ Q.source := (hPd.hasStrictFDerivAt_equiv hm0).mem_toOpenPartialHomeomorph_source
  have hζQ : ζ₀ ∈ Q.target := by
    have := Q.map_source hz₀Q
    rwa [hQ] at this
  have hQ0 : Q.symm ζ₀ = z₀ := by
    have := Q.left_inv hz₀Q
    rwa [hQ] at this
  -- the point is simple
  have hvm := hA.isStripMap
  have hsimple : ∀ z ∈ Q.source ∩ Φ.target,
      IsSimplePoint (StripCover.completion v Pm Pp) (Φ.symm z) := fun z hz => by
    refine ⟨Φ.source ∩ Φ ⁻¹' Q.source, (Φ.isOpen_inter_preimage Q.open_source).mem_nhds
      ⟨Φ.map_target hz.2, by rw [mem_preimage, Φ.right_inv hz.2]; exact hz.1⟩,
      fun a ha b hb h => ?_⟩
    have hP : ∀ p ∈ Φ.source, p ∉ Pm ∪ Pp := fun p hp h' =>
      D.inside i p hp (hvm.subset_boundary h')
    rw [StripCover.IsStripMap.completion_of_notMem (hP a ha.1),
      StripCover.IsStripMap.completion_of_notMem (hP b hb.1)] at h
    have h1 := StripCover.toDisc_inj (hvm.strip a (hP a ha.1)) (hvm.strip b (hP b hb.1)) h
    rw [D.eq_pow i a ha.1, D.eq_pow i b hb.1] at h1
    refine Φ.injOn ha.1 hb.1 (Q.injOn ha.2 hb.2 ?_)
    rw [hQ]
    exact h1
  -- the sheets over points near the image
  set sheet : ℂ → X := fun ζ => Φ.symm (Q.symm ζ)
  set G := Q.target ∩ Q.symm ⁻¹' (Q.source ∩ (ϑ.source ∩ Φ.target))
  have hG : IsOpen G := Q.isOpen_inter_preimage_symm
    (Q.open_source.inter (ϑ.open_source.inter Φ.open_target))
  have hζG : ζ₀ ∈ G := ⟨hζQ, by rw [mem_preimage, hQ0]; exact ⟨hz₀Q, hz₀s, hz₀t⟩⟩
  have hsheetc : ContinuousOn sheet G := Φ.continuousOn_symm.comp
    (Q.continuousOn_symm.mono inter_subset_left) fun ζ hζ => hζ.2.2.2
  have hsheetv : ∀ ζ ∈ G, StripCover.completion v Pm Pp (sheet ζ) = StripCover.toDisc ζ :=
    fun ζ hζ => by
    have hs := Φ.map_target hζ.2.2.2
    rw [StripCover.IsStripMap.completion_of_notMem
      fun h' => D.inside i _ hs (hvm.subset_boundary h'), D.eq_pow i _ hs, Φ.right_inv hζ.2.2.2]
    have := Q.right_inv hζ.1
    rw [hQ] at this
    exact congrArg _ this
  have hpoint : ∀ ζ ∈ G, ∀ M ∈ 𝓝 (u (sheet ζ)), ∃ M' ⊆ M, IsOpen M' ∧ u (sheet ζ) ∈ M' ∧
      ∀ᶠ a : ℕ × ℂ in atTop ×ˢ 𝓝 ζ, ∃! q, StripCover.completion (vn a.1) (Pmn a.1) (Ppn a.1) q =
        StripCover.toDisc a.2 ∧ un a.1 q ∈ M' := by
    intro ζ hζ M hM
    obtain ⟨M', hM', ho, hm', hev⟩ := hA.exists_nhds_existsUnique D (b := fun _ => 0)
      tendsto_const_nhds (r₀ := sheet ζ) (by
        rw [hsheetv ζ hζ]
        refine hO ζ ?_
        have h := (hc.equation _ hζ.2.2.1).1
        have h' := Q.right_inv hζ.1
        rw [hQ] at h'
        rwa [← h']) (hsimple _ ⟨hζ.2.1, hζ.2.2.2⟩)
      (fun q hf hu => (eq_of_completion_eq hA.embedded hu.symm hf.symm
        fun h => D.inside i _ (Φ.map_target hζ.2.2.2) (hA.curve.punctures.2.1 (.inr h))).symm) hM
    refine ⟨M', hM', ho, hm', ?_⟩
    have ht : Tendsto (fun a : ℕ × ℂ => (a.1, sheet a.2)) (atTop ×ˢ 𝓝 ζ)
        (atTop ×ˢ 𝓝 (sheet ζ)) :=
      tendsto_fst.prodMk ((hsheetc.continuousAt (hG.mem_nhds hζ)).tendsto.comp tendsto_snd)
    filter_upwards [ht.eventually hev, tendsto_snd.eventually (hG.mem_nhds hζ)] with a ha haG
    simpa [DeformationData.deform_zero, hsheetv a.2 haG] using ha
  have hr₀ : sheet ζ₀ = r₀ := congrArg Φ.symm hQ0
  obtain ⟨N, hNsub, hNo, hN₀, hev⟩ := hpoint ζ₀ hζG (c.source ∩ {H.puncture}ᶜ) (by
    rw [hr₀]
    exact inter_mem (c.open_source.mem_nhds hu₀) (isOpen_compl_singleton.mem_nhds hne0))
  rw [hr₀] at hN₀
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hev
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hpb.and
    ((eventually_mem_set.2 (hG.mem_nhds hζG)).and ((eventually_mem_set.2
      ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hre)).and
      (((hA.curve.continuous.1.comp_continuousOn hsheetc).continuousAt
        (hG.mem_nhds hζG)).eventually_mem (hNo.mem_nhds (by
          show u (sheet ζ₀) ∈ N
          rwa [hr₀]))))))
  obtain ⟨δ, hδ, hδ₀', hδ1⟩ : ∃ δ > 0, δ ≤ δ₀ ∧ δ ≤ 1 :=
    ⟨min δ₀ 1, lt_min hδ₀ one_pos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hpa
  set B := ball ζ₀ δ
  have hB : ∀ ζ ∈ B, pb ζ ∧ ζ ∈ G ∧ ζ.re ∈ Ioo (0 : ℝ) 1 ∧ u (sheet ζ) ∈ N := fun ζ hζ =>
    hball ζ (ball_subset_ball hδ₀' hζ)
  have huniq : ∀ n, ∀ ζ ∈ B, ∃! q, StripCover.completion (vn (n + N₁)) (Pmn (n + N₁))
      (Ppn (n + N₁)) q = StripCover.toDisc ζ ∧ un (n + N₁) q ∈ N := fun n ζ hζ =>
    hab (hN₁ _ (by omega)) (hB ζ hζ).1
  have hfib : ∀ n, ∀ ζ ∈ B, ∀ q, StripCover.completion (vn n) (Pmn n) (Ppn n) q =
      StripCover.toDisc ζ ↔ q ∉ Pmn n ∪ Ppn n ∧ vn n q = ζ := fun n ζ hζ q =>
    Set.ext_iff.1 ((hvn n).completion_fibre (Ioo_subset_Icc_self (hB ζ hζ).2.2.1)) q
  -- the late curves on the sheet
  choose σ hσ hσu using huniq
  set a₀ : ℂ := ζ₀ - Complex.I
  set O : Set ℂ := ball Complex.I δ
  have hOim : ∀ z ∈ O, 0 < z.im := fun z hz => by
    have := (Complex.abs_im_le_norm (z - Complex.I)).trans_lt (mem_ball_iff_norm.1 hz)
    rw [Complex.sub_im, Complex.I_im] at this
    linarith [(abs_lt.1 this).1]
  have hOB : ∀ z ∈ O, a₀ + z ∈ B := fun z hz => by
    rw [mem_ball, dist_eq_norm, show a₀ + z - ζ₀ = z - Complex.I by simp only [a₀]; ring,
      ← dist_eq_norm]
    exact hz
  set U : ℕ → ℂ → H.Surface := fun n z =>
    if hz : a₀ + z ∈ B then un (n + N₁) (σ n (a₀ + z) hz) else H.puncture
  set U₀ : ℂ → H.Surface := fun z => u (sheet (a₀ + z))
  have hlocal : ∀ n, ∀ z ∈ O, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (U n) z ∧
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U n) z Complex.I =
        Jn (n + N₁) (a₀ + z).re (U n z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U n) z (1 : ℂ)) := by
    intro n z hz
    set n' := n + N₁
    have hzB := hOB z hz
    set q := σ n _ hzB
    obtain ⟨hqv, hqN⟩ := hσ n _ hzB
    obtain ⟨hqP, hqζ⟩ := (hfib n' _ hzB q).1 hqv
    have hqb : q ∉ (𝓡∂ 2).boundary (Xn n') := fun hb => by
      rcases (hvn n').boundary q hb hqP with h | h <;> rw [hqζ] at h
      · exact (hB _ hzB).2.2.1.1.ne' h
      · exact (hB _ hzB).2.2.1.2.ne h
    set W : Set (Xn n') := ((Pmn n' ∪ Ppn n')ᶜ ∩ vn n' ⁻¹' B) ∩ un n' ⁻¹' N
    have hWo : IsOpen W := ((hvn n').continuousOn.isOpen_inter_preimage
      (hvn n').finite.isClosed.isOpen_compl isOpen_ball).inter
      (hNo.preimage (hA.curves n').continuous.1)
    have hqW : q ∈ W := ⟨⟨hqP, by rw [mem_preimage, hqζ]; exact hzB⟩, hqN⟩
    have hWinj : InjOn (vn n') W := fun p hp p' hp' h => by
      have h1 := hσu n _ hp.1.2 p ⟨(hfib n' _ hp.1.2 p).2 ⟨hp.1.1, rfl⟩, hp.2⟩
      have h2 := hσu n _ hp.1.2 p' ⟨(hfib n' _ hp.1.2 p').2 ⟨hp'.1.1, h.symm⟩, hp'.2⟩
      exact h1.trans h2.symm
    set e := chartAt (EuclideanHalfSpace 2) q
    have he : e ∈ atlas (EuclideanHalfSpace 2) (Xn n') := chart_mem_atlas _ q
    have hqe : q ∈ e.source := mem_chart_source _ q
    set z₁ := coord e q
    have hz₁ : 0 < z₁.im := (coord_im_nonneg e q).lt_of_ne' fun h' =>
      hqb ((coord_im_eq_zero_iff he hqe).1 h')
    have hd := (hvn n').deriv_ne_zero_of_injOn he hz₁ (coord_mem_half e hqe).2 (U := W)
      (by rw [param_coord e hqe]; exact hWo.mem_nhds hqW) hWinj
    set s := {a : ℂ | 0 < a.im ∧ ofComplex a ∈ e.target}
    have hso : IsOpen s :=
      (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_preimage_target e)
    have hgA : AnalyticAt ℂ (fun a => vn n' (param e a)) z₁ :=
      ((hvn n').holomorphic e he).analyticAt (hso.mem_nhds ⟨hz₁, (coord_mem_half e hqe).2⟩)
    set T := (hgA.hasStrictDerivAt.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph
      (fun a => vn n' (param e a))
    have hT : (T : ℂ → ℂ) = fun a => vn n' (param e a) :=
      (hgA.hasStrictDerivAt.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph_coe
    have hz₁T : z₁ ∈ T.source :=
      (hgA.hasStrictDerivAt.hasStrictFDerivAt_equiv hd).mem_toOpenPartialHomeomorph_source
    have hTz : T z₁ = a₀ + z := by
      rw [hT]
      show vn n' (param e (coord e q)) = _
      rw [param_coord e hqe, hqζ]
    set S₁ := T.source ∩ (s ∩ (param e ⁻¹' W ∩
      {a | AnalyticAt ℂ (fun a => vn n' (param e a)) a ∧ deriv (fun a => vn n' (param e a)) a ≠ 0}))
    have hS₁ : S₁ ∈ 𝓝 z₁ := by
      refine inter_mem (T.open_source.mem_nhds hz₁T) (inter_mem
        (hso.mem_nhds ⟨hz₁, (coord_mem_half e hqe).2⟩) (inter_mem ?_ ?_))
      · exact ((continuousOn_param e).continuousAt ((isOpen_preimage_target e).mem_nhds
          (coord_mem_half e hqe).2)).preimage_mem_nhds
            (by rw [param_coord e hqe]; exact hWo.mem_nhds hqW)
      · exact hgA.eventually_analyticAt.and (hgA.deriv.continuousAt.eventually_ne hd)
    have hnear : T.target ∩ T.symm ⁻¹' interior S₁ ∈ 𝓝 (a₀ + z) := by
      rw [← hTz]
      refine inter_mem (T.open_target.mem_nhds (T.map_source hz₁T))
        ((T.continuousAt_symm (T.map_source hz₁T)).preimage_mem_nhds ?_)
      rw [T.left_inv hz₁T]
      exact interior_mem_nhds.2 hS₁
    obtain ⟨t, htsub, hto, hzt⟩ := _root_.mem_nhds_iff.1
      ((Continuous.tendsto (f := fun b : ℂ => a₀ + b) (by fun_prop) z).eventually_mem hnear)
    set φ := fun b => T.symm (a₀ + b)
    have hφ : DifferentiableOn ℂ φ t := fun b hb => by
      obtain ⟨hbt, hb'⟩ := htsub hb
      obtain ⟨-, -, -, hA1, hA2⟩ := interior_subset hb'
      have := T.hasDerivAt_symm hbt hA2 (by rw [hT]; exact hA1.differentiableAt.hasDerivAt)
      exact (this.differentiableAt.comp b
        (differentiableAt_id.const_add a₀)).differentiableWithinAt
    have hφs : MapsTo φ t s := fun b hb => (interior_subset (htsub hb).2).2.1
    have hcurve := ((hA.curves n').isSurfaceCurveOn_param (hJn n')
      he).comp_holomorphic hto hφ hφs
    have hWval : ∀ b ∈ t, vn n' (param e (φ b)) = a₀ + b := fun b hb => by
      have := T.right_inv (htsub hb).1
      rwa [hT] at this
    have heq : U n =ᶠ[𝓝 z] (un n' ∘ param e) ∘ φ := by
      filter_upwards [hto.mem_nhds hzt, isOpen_ball.mem_nhds hz] with b hb hbO
      simp only [U, dif_pos (hOB b hbO), Function.comp_apply]
      obtain ⟨-, -, hbW, -⟩ := interior_subset (htsub hb).2
      refine congrArg (un n') (hσu n _ (hOB b hbO) _ ⟨(hfib n' _ (hOB b hbO) _).2 ?_, hbW.2⟩).symm
      exact ⟨hbW.1.1, hWval b hb⟩
    refine ⟨((hcurve.smooth z hzt).contMDiffAt (hto.mem_nhds hzt)).congr_of_eventuallyEq heq, ?_⟩
    rw [heq.mfderiv_eq]
    have h1 := hcurve.equation z hzt
    rw [show ((vn n' ∘ param e) ∘ φ) z = a₀ + z from hWval z hzt] at h1
    rw [heq.self_of_nhds]
    exact h1
  have hlim : ∀ z ∈ O, Tendsto (fun p : ℕ × ℂ => U p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (U₀ z)) := by
    intro z hz
    refine tendsto_nhds.2 fun M hMo hM => ?_
    obtain ⟨M', hM', -, hm', hev'⟩ := hpoint _ (hB _ (hOB z hz)).2.1
      (M ∩ N) (inter_mem (hMo.mem_nhds hM) (hNo.mem_nhds (hB _ (hOB z hz)).2.2.2))
    have ht : Tendsto (fun p : ℕ × ℂ => (p.1 + N₁, a₀ + p.2)) (atTop ×ˢ 𝓝 z)
        (atTop ×ˢ 𝓝 (a₀ + z)) :=
      ((tendsto_add_atTop_nat N₁).comp tendsto_fst).prodMk
        (tendsto_const_nhds.add tendsto_snd)
    filter_upwards [ht.eventually hev', tendsto_snd.eventually (isOpen_ball.mem_nhds hz)]
      with p hp hpO
    obtain ⟨q, ⟨hq1, hq2⟩, -⟩ := hp
    simp only [mem_preimage, U, dif_pos (hOB p.2 hpO)]
    rw [← hσu p.1 _ (hOB p.2 hpO) q ⟨hq1, (hM' hq2).2⟩]
    exact (hM' hq2).1
  -- the derivative of the limit is injective
  have hmidO : Complex.I ∈ O := mem_ball_self hδ
  have haI : a₀ + Complex.I = ζ₀ := sub_add_cancel _ _
  have hU₀ : U₀ Complex.I = u r₀ := by
    show u (sheet (a₀ + Complex.I)) = _
    rw [haI, hr₀]
  have hev₀ : (⇑c ∘ U₀) =ᶠ[𝓝 Complex.I] fun z => ϑ (Q.symm (a₀ + z)) := by
    filter_upwards [isOpen_ball.mem_nhds hmidO] with z hz
    exact (hc.value _ (hB _ (hOB z hz)).2.1.2.2.1).2.2.symm
  have hQd : HasDerivAt Q.symm ((m : ℂ) * z₀ ^ (m - 1))⁻¹ (a₀ + Complex.I) := by
    rw [haI]
    refine Q.hasDerivAt_symm hζQ hm0 ?_
    rw [hQ0, hQ]
    exact hPd.hasDerivAt
  obtain ⟨hϑd, hϑinj⟩ := injective_fderiv_of_smooth_inverse hc.smooth hc.smooth_symm hz₀s
  have hderiv : HasFDerivAt (⇑c ∘ U₀) ((fderiv ℝ ϑ z₀).comp
      ((ContinuousLinearMap.mul ℝ ℂ) ((m : ℂ) * z₀ ^ (m - 1))⁻¹)) Complex.I := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hev₀
    refine HasFDerivAt.comp (g := ⇑ϑ) (f := fun z => Q.symm (a₀ + z)) _ ?_ ?_
    · rw [haI, hQ0]
      exact hϑd.hasFDerivAt
    · have h1 := (hQd.comp Complex.I
        ((hasDerivAt_id Complex.I).const_add a₀)).hasFDerivAt.restrictScalars ℝ
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
      simp only [ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply,
        ContinuousLinearMap.mul_apply', smul_eq_mul, mul_one]
      ring
  obtain ⟨ρ₂, hρ₂, hρ₂O, hinj⟩ := eventually_injOn_of_tendsto hJ (fun n => hJn (n + N₁))
    (hA.structures.comp (tendsto_add_atTop_nat N₁)) (a := a₀) (O := O) isOpen_ball
    hmidO hOim (fun z hz => (hB _ (hOB z hz)).2.2.1) hlocal hlim (φ := c)
    (IsManifold.chart_mem_maximalAtlas _) (by rw [hU₀]; exact hu₀) hderiv
    (hϑinj.comp fun a b h => mul_left_cancel₀ (inv_ne_zero hm0) h)
  refine ⟨N, hNo.mem_nhds hN₀, ρ₂, hρ₂, ?_⟩
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hinj
  refine eventually_atTop.2 ⟨N₁ + N₂, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + N₁ := ⟨n - N₁, by omega⟩
  rintro q ⟨hq, hqd, hqN⟩ q' ⟨hq', hqd', hqN'⟩ hqq
  have hval : ∀ p, p ∉ Pmn (n + N₁) ∪ Ppn (n + N₁) → ‖vn (n + N₁) p - ζ₀‖ < ρ₂ →
      un (n + N₁) p ∈ N → ∃ hp : vn (n + N₁) p ∈ B, p = σ n _ hp ∧
        vn (n + N₁) p - a₀ ∈ ball Complex.I ρ₂ ∧
        U n (vn (n + N₁) p - a₀) = un (n + N₁) p := fun p hp hpd hpN => by
    have hball' : vn (n + N₁) p - a₀ ∈ ball Complex.I ρ₂ := by
      rw [mem_ball, dist_eq_norm, show vn (n + N₁) p - a₀ - Complex.I = vn (n + N₁) p - ζ₀ by
        simp only [a₀]; ring]
      exact hpd
    have hpB := hOB _ (hρ₂O hball')
    have hpB' : vn (n + N₁) p ∈ B := by rwa [add_sub_cancel] at hpB
    have hp' := hσu n _ hpB' p ⟨(hfib _ _ hpB' p).2 ⟨hp, rfl⟩, hpN⟩
    refine ⟨hpB', hp', hball', ?_⟩
    simp only [U, dif_pos hpB]
    refine congrArg (un (n + N₁)) (hσu n _ hpB p ⟨?_, hpN⟩).symm
    rw [add_sub_cancel]
    exact (hfib _ _ hpB' p).2 ⟨hp, rfl⟩
  obtain ⟨hB1, hq1, hz1, hU1⟩ := hval q hq hqd hqN
  obtain ⟨hB2, hq2, hz2, hU2⟩ := hval q' hq' hqd' hqN'
  have hzero : vn (n + N₁) q = vn (n + N₁) q' := sub_left_injective
    (hN₂ n (by omega) hz1 hz2 (by rw [hU1, hU2, hqq]))
  exact ((hσu n _ hB1 q ⟨(hfib _ _ hB1 q).2 ⟨hq, rfl⟩, hqN⟩).trans
    (hσu n _ hB1 q' ⟨(hfib _ _ hB1 q').2 ⟨hq', hzero.symm⟩, hqN'⟩).symm)

end BorderedFloer.Strips.IsEmbeddedApproximationOn

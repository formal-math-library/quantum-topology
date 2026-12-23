import Canon.Bridge.Proofs.CGP.State.Johnson.DiscModel
import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.PictureSpace
import Canon.Other.Proofs.Lemmas.Manifold.Graph.StrandChart
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.RegularLevels
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.PairTwist

/-!
# Twist discs at the points of a split surface

Where the graph of a split triple crosses the level, a small disc of the level round the crossing
gives copies of space whose twists turn the bands round the centre of the disc and whose axis is
the strand through the crossing.

## Main results

* `Canon.ColouredTriple.IsSplit.exists_pointChart`
* `Canon.ColouredTriple.IsSplit.exists_pointTwistDisc`
-/

noncomputable section

open Set Function Real Filter Topology
open scoped Manifold ContDiff

namespace Canon

open FourPuncturedSphere (pictureEquiv)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The open cube of half side `ε` about the origin. -/
private def cube (ε : ℝ) : Set E3 := {p | ∀ i, |p i| < ε}

private lemma cube_mono {ε ε' : ℝ} (h : ε ≤ ε') : cube ε ⊆ cube ε' :=
  fun _ hp i => (hp i).trans_le h

private lemma exists_cube_subset {W : Set E3} (hW : W ∈ 𝓝 (0 : E3)) : ∃ ε > 0, cube ε ⊆ W := by
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW
  refine ⟨r / 2, half_pos hr, fun p hp => hrW (mem_ball_zero_iff.2 ?_)⟩
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, sqrt_lt' hr]
  have := fun i => pow_lt_pow_left₀ (hp i) (abs_nonneg _) two_ne_zero
  simp only [Real.norm_eq_abs, sq_abs] at this ⊢
  nlinarith [this 0, this 1, this 2]

namespace ColouredTriple

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r} {S : DecoratedSurface r}
  {f : X.manifold.carrier → ℝ} {e : S.surface.carrier → X.manifold.carrier}

/-- At a crossing of the level by the graph there are positive coordinates in which the level is
the plane of a given positive disc, the sublevel is below it and the graph is the vertical
axis. -/
theorem IsSplit.exists_pointChart (hs : X.IsSplit S f e) (i : Fin S.numPoints)
    {c : ℂ → S.surface.carrier} (hc : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ c)
    (hco : IsOrientationPreserving Manifold.planeOrientation S.surface.orientation c)
    (hc0 : c 0 = (S.point i).proj) {U : Set X.manifold.carrier}
    (hU : U ∈ 𝓝 (e (S.point i).proj)) :
    ∃ ε > 0, ∃ (Ψ : E3 → X.manifold.carrier) (s : X.graph.Strand) (t₀ σ : ℝ),
      X.graph.strandColour s = S.colour i ∧ (σ = 1 ∨ σ = -1) ∧
      (∀ p : E3, (∀ j, |p j| < ε) → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ p ∧
        PreservesOrientationAt (standardOrientation 3) X.manifold.orientation Ψ p ∧ Ψ p ∈ U ∧
        (Ψ p ∈ X.graph.image ↔ p 0 = 0 ∧ p 1 = 0) ∧ (f (Ψ p) ≤ 0 ↔ p 2 ≤ 0) ∧
        (f (Ψ p) = 0 ↔ p 2 = 0)) ∧
      InjOn Ψ {p | ∀ j, |p j| < ε} ∧
      (∀ p : E3, (∀ j, |p j| < ε) → p 2 = 0 → Ψ p = e (c ⟨p 0, p 1⟩)) ∧
      ∀ h : ℝ, |h| < ε → t₀ + σ * h ∈ X.graph.domain s ∧
        Ψ !₂[0, 0, h] = X.graph.curve s (t₀ + σ * h) := by
  have hmem : e (S.point i).proj ∈ X.graph.image ∩ f ⁻¹' {0} := by
    rw [hs.image_inter]
    exact mem_image_of_mem e ⟨i, rfl⟩
  obtain ⟨s, t₀, ht₀, hst⟩ : ∃ s, ∃ t ∈ X.graph.domain s,
      X.graph.curve s t = e (S.point i).proj := by
    rcases hmem.1 with h | h
    · obtain ⟨s, t, ht, h⟩ := mem_iUnion.1 h
      exact ⟨s, t, ht, h⟩
    · obtain ⟨k, q, hq, h⟩ := mem_iUnion.1 h
      exact absurd (by rw [h]; exact hmem.2) (hs.coupon_ne_zero k q hq)
  obtain ⟨hcol, hsign, -⟩ := hs.crossing i s t₀ ht₀ hst
  have hint : t₀ ∈ interior (X.graph.domain s) := by
    rcases s with k | k
    · exact mem_interior_iff_mem_nhds.2 univ_mem
    · refine interior_Icc.superset ⟨ht₀.1.lt_of_ne' fun h => ?_, ht₀.2.lt_of_ne fun h => ?_⟩
      all_goals
        obtain ⟨a, q, hq, hcq⟩ :=
          X.graph.exists_coupon_of_end X.isClosed k (x := t₀) (by simp [h])
        exact hs.coupon_ne_zero a q hq (by rw [← hcq, hst]; exact hmem.2)
  set σ : ℝ := if S.sign i then -1 else 1
  have hσ : σ = 1 ∨ σ = -1 := by unfold σ; split <;> simp
  have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
  rw [← hc0] at hU hst hsign hmem
  set p₀ := e (c 0) with hp₀
  set χ := extChartAt (𝓡 3) p₀
  set γ : ℝ → X.manifold.carrier := fun h => X.graph.curve s (t₀ + σ * h)
  have hγ0 : γ 0 = p₀ := by simp [γ, hst]
  -- the three open conditions
  set I₀ : Set ℝ := (fun h => t₀ + σ * h) ⁻¹' interior (X.graph.domain s)
  have hI₀ : IsOpen I₀ := isOpen_interior.preimage (by fun_prop)
  have hγs : ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ γ I₀ := fun h hh =>
    ((X.graph.contMDiffAt_curve hh).comp h
      ((contDiff_const.add (contDiff_const.mul contDiff_id) :
        ContDiff ℝ ∞ fun h : ℝ => t₀ + σ * h).contMDiff h)).contMDiffWithinAt
  have hec : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (e ∘ c) := hs.contMDiff_param.comp hc
  set P : E3 → ℂ := fun y => (pictureEquiv.symm y).1
  have hPs : ContDiff ℝ ∞ P := contDiff_fst.comp pictureEquiv.symm.contDiff
  set G : E3 → EuclideanSpace ℝ (Fin 3) := fun y => χ (e (c (P y))) + χ (γ (y 2)) - χ p₀
  set A : Set E3 := (fun y => e (c (P y))) ⁻¹' χ.source ∩
    ((fun y : E3 => y 2) ⁻¹' I₀ ∩ (fun y : E3 => γ (y 2)) ⁻¹' χ.source)
  have h2s : ContDiff ℝ ∞ fun y : E3 => y 2 := contDiff_euclidean.1 contDiff_id 2
  have hPm : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : E3 => e (c (P y)) := hec.comp hPs.contMDiff
  have hγ2 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun y : E3 => γ (y 2)) ((fun y : E3 => y 2) ⁻¹' I₀) :=
    hγs.comp h2s.contMDiff.contMDiffOn Subset.rfl
  have hA : IsOpen A := ((isOpen_extChartAt_source p₀).preimage hPm.continuous).inter
    (hγ2.continuousOn.isOpen_inter_preimage (hI₀.preimage h2s.continuous)
      (isOpen_extChartAt_source p₀))
  have hχ : ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ χ χ.source := by
    simpa [χ, extChartAt_source] using contMDiffOn_extChartAt (I := 𝓡 3) (x := p₀) (n := ∞)
  have hGs : ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ G A :=
    ((hχ.comp hPm.contMDiffOn fun y hy => hy.1).add
      (hχ.comp (hγ2.mono fun y hy => hy.2.1) fun y hy => hy.2.2)).sub contMDiffOn_const
  set W : Set E3 := A ∩ G ⁻¹' χ.target
  have hW : IsOpen W := hGs.continuousOn.isOpen_inter_preimage hA (isOpen_extChartAt_target p₀)
  have hP0 : P 0 = 0 := by simp [P]
  have h0I : (0 : ℝ) ∈ I₀ := by simpa [I₀] using hint
  have hG0 : G 0 = χ p₀ := by simp [G, hP0, hγ0, ← hp₀]
  have hW0 : (0 : E3) ∈ W := by
    refine ⟨⟨?_, by simpa using h0I, ?_⟩, ?_⟩
    · show e (c (P 0)) ∈ χ.source
      rw [hP0]; exact mem_extChartAt_source (I := 𝓡 3) p₀
    · show γ 0 ∈ χ.source
      rw [hγ0]; exact mem_extChartAt_source (I := 𝓡 3) p₀
    · show G 0 ∈ χ.target
      rw [hG0]; exact χ.map_source (mem_extChartAt_source p₀)
  set Ψ : E3 → X.manifold.carrier := χ.symm ∘ G
  have hΨs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ W :=
    (contMDiffOn_extChartAt_symm p₀).comp (hGs.mono inter_subset_left) fun y hy => hy.2
  have hΨw : ∀ w : ℂ, pictureEquiv (w, 0) ∈ W → Ψ (pictureEquiv (w, 0)) = e (c w) := by
    intro w hw
    have h : e (c w) ∈ χ.source := by
      have h := hw.1.1
      simpa only [mem_preimage, P, ContinuousLinearEquiv.symm_apply_apply] using h
    simp only [Ψ, comp_apply, G, P, ContinuousLinearEquiv.symm_apply_apply]
    simp [hγ0, χ.left_inv h]
  have hΨh : ∀ h : ℝ, pictureEquiv (0, h) ∈ W → Ψ (pictureEquiv (0, h)) = γ h := by
    intro h hh
    have h' : γ h ∈ χ.source := by simpa using hh.1.2.2
    simp only [Ψ, comp_apply, G, P, ContinuousLinearEquiv.symm_apply_apply]
    simp [← hp₀, χ.left_inv h']
  -- the differential at the origin
  set D : E3 →L[ℝ] E3 := differential (𝓡 3) (𝓡 3) Ψ 0
  have hD : HasMFDerivAt (𝓡 3) (𝓡 3) Ψ 0 D :=
    ((hΨs.contMDiffAt (hW.mem_nhds hW0)).mdifferentiableAt (by simp)).hasMFDerivAt
  set de := differential (𝓡 2) (𝓡 3) e (c 0)
  set dc := differential 𝓘(ℝ, ℂ) (𝓡 2) c 0
  set v : E3 := σ • X.graph.velocity s t₀
  have hDw : ∀ w : ℂ, D (pictureEquiv (w, 0)) = de (dc w) := by
    intro w
    set L : ℂ →L[ℝ] E3 := (pictureEquiv : ℂ × ℝ →L[ℝ] E3).comp (.inl ℝ ℂ ℝ)
    have hL : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) L 0 L := hasMFDerivAt_iff_hasFDerivAt.2 L.hasFDerivAt
    have h1 := HasMFDerivAt.comp (0 : ℂ) (show HasMFDerivAt (𝓡 3) (𝓡 3) Ψ (L 0) D by
      rw [map_zero]; exact hD) hL
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (e ∘ c) 0 (de.comp dc) :=
      HasMFDerivAt.comp (0 : ℂ) ((hs.contMDiff_param _).mdifferentiableAt (by simp)).hasMFDerivAt
        ((hc 0).mdifferentiableAt (by simp)).hasMFDerivAt
    have heq : Ψ ∘ L =ᶠ[𝓝 0] e ∘ c := by
      filter_upwards [L.continuous.continuousAt (hW.mem_nhds (by rw [map_zero]; exact hW0))]
        with z hz
      exact hΨw z hz
    exact DFunLike.congr_fun (hasMFDerivAt_unique (h1.congr_of_eventuallyEq heq.symm) h2) w
  have hDh : ∀ h : ℝ, D (pictureEquiv (0, h)) = h • v := by
    intro h
    set L : ℝ →L[ℝ] E3 := (pictureEquiv : ℂ × ℝ →L[ℝ] E3).comp (.inr ℝ ℂ ℝ)
    have hL : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) L 0 L := hasMFDerivAt_iff_hasFDerivAt.2 L.hasFDerivAt
    have h1 := HasMFDerivAt.comp (0 : ℝ) (show HasMFDerivAt (𝓡 3) (𝓡 3) Ψ (L 0) D by
      rw [map_zero]; exact hD) hL
    have hcurve : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (X.graph.curve s) t₀
        (mfderivWithin 𝓘(ℝ) (𝓡 3) (X.graph.curve s) (X.graph.domain s) t₀) := by
      rw [mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint)]
      exact ((X.graph.contMDiffAt_curve hint).mdifferentiableAt (by simp)).hasMFDerivAt
    have haff : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun h : ℝ => t₀ + σ * h) 0
        (σ • ContinuousLinearMap.id ℝ ℝ) :=
      hasMFDerivAt_iff_hasFDerivAt.2 (((hasFDerivAt_id (0 : ℝ)).const_mul σ).const_add t₀)
    have h2 := HasMFDerivAt.comp (0 : ℝ)
      (g := X.graph.curve s) (f := fun h : ℝ => t₀ + σ * h) (show HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3)
        (X.graph.curve s) (t₀ + σ * 0) _ by rw [mul_zero, add_zero]; exact hcurve) haff
    have heq : Ψ ∘ L =ᶠ[𝓝 0] γ := by
      filter_upwards [L.continuous.continuousAt (hW.mem_nhds (by rw [map_zero]; exact hW0))]
        with z hz
      exact hΨh z hz
    refine (DFunLike.congr_fun
      (hasMFDerivAt_unique (h1.congr_of_eventuallyEq heq.symm) h2) h).trans ?_
    show mfderivWithin 𝓘(ℝ) (𝓡 3) (X.graph.curve s) (X.graph.domain s) t₀ (σ * h) = h • v
    rw [show σ * h = (h * σ) • (1 : ℝ) by simp [mul_comm]]
    refine (map_smul _ _ _).trans ?_
    exact mul_smul h σ _
  have hv : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f p₀ v := by
    rw [map_smul]
    exact hsign
  have hDp : D.comp (pictureEquiv : ℂ × ℝ →L[ℝ] E3) =
      (de.coprod (ContinuousLinearMap.toSpanSingleton ℝ v)).comp
        (dc.prodMap (ContinuousLinearMap.id ℝ ℝ)) := by
    refine ContinuousLinearMap.ext fun q => ?_
    show D (pictureEquiv q) = de (dc q.1) + q.2 • v
    rw [← hDw, ← hDh, ← map_add, ← map_add]
    simp
  have hΨ0 : Ψ 0 = p₀ := by
    show χ.symm (G 0) = p₀
    rw [hG0]; exact χ.left_inv (mem_extChartAt_source p₀)
  have hDo : PreservesOrientationAt (standardOrientation 3) X.manifold.orientation Ψ 0 := by
    refine PreservesOrientation.of_comp_right FourPuncturedSphere.preservesOrientation_pictureEquiv
      (B := D.toLinearMap) ?_
    rw [hΨ0]
    have hprod := (hco 0).prodMap (preservesOrientation_id realOrientation)
    have := hprod.comp (hs.outward (c 0) v hv)
    have e1 : D.toLinearMap ∘ₗ (pictureEquiv : ℂ × ℝ →L[ℝ] E3).toLinearMap =
        (de.coprod (ContinuousLinearMap.toSpanSingleton ℝ v)).toLinearMap ∘ₗ
          dc.toLinearMap.prodMap LinearMap.id :=
      LinearMap.ext fun q => DFunLike.congr_fun hDp q
    exact (congrArg (fun L => PreservesOrientation L _ _) e1).mpr this
  have hDb : Bijective (mfderiv (𝓡 3) (𝓡 3) Ψ 0) := hDo.bijective
  obtain ⟨Φ, h0Φ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
    BoundarylessManifold.isInteriorPoint (hW.mem_nhds hW0) hΨs hDb
  have hΦld : ∀ p ∈ Φ.source, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ p := fun p hp => ⟨Φ, hp, hΦ⟩
  -- the sign of the level
  set O : Set E3 := W ∩ Φ.source
  have hO : IsOpen O := hW.inter Φ.open_source
  set F : E3 → ℝ := f ∘ Ψ
  have hFs : ContDiffOn ℝ ∞ F O :=
    (hs.contMDiff_fun.comp_contMDiffOn (hΨs.mono inter_subset_left)).contDiffOn
  set u : E3 := pictureEquiv (0, 1)
  have hFu : 0 < fderiv ℝ F 0 u := by
    have h := (HasMFDerivAt.comp (0 : E3) (show HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) f (Ψ 0)
      (differential (𝓡 3) 𝓘(ℝ, ℝ) f (Ψ 0)) from
        ((hs.contMDiff_fun _).mdifferentiableAt (by simp)).hasMFDerivAt) hD).mfderiv
    rw [mfderiv_eq_fderiv] at h
    rw [show fderiv ℝ F 0 u = _ from DFunLike.congr_fun h u]
    show 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f (Ψ 0) (D u)
    rw [hΨ0, hDh, one_smul]
    exact hv
  have hpos : ∀ᶠ p in 𝓝 (0 : E3), 0 < fderiv ℝ F p u :=
    (((hFs.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt
      (hO.mem_nhds ⟨hW0, h0Φ⟩)).clm_apply continuousAt_const).eventually_const_lt hFu
  obtain ⟨ε₁, hε₁, hbox⟩ := exists_cube_subset
    (inter_mem (hO.mem_nhds ⟨hW0, h0Φ⟩) (inter_mem hpos
      (inter_mem (hDo.eventually ((hΨs.contMDiffAt (hW.mem_nhds hW0)).of_le (by simp)))
        ((hΨs.continuousOn.continuousAt (hW.mem_nhds hW0)).preimage_mem_nhds (hΨ0 ▸ hU)))))
  have hpw : ∀ q : ℂ × ℝ, pictureEquiv q = !₂[q.1.re, q.1.im, q.2] :=
    FourPuncturedSphere.pictureEquiv_apply
  have hlev : ∀ p ∈ cube ε₁, p 2 = 0 → Ψ p = e (c ⟨p 0, p 1⟩) := by
    intro p hp hp2
    have hp' : p = pictureEquiv (⟨p 0, p 1⟩, 0) := by
      rw [hpw]; ext j; fin_cases j <;> simp [hp2]
    conv_lhs => rw [hp']
    exact hΨw _ (hp' ▸ (hbox hp).1.1)
  have hsgn : ∀ p ∈ cube ε₁, (f (Ψ p) ≤ 0 ↔ p 2 ≤ 0) ∧ (f (Ψ p) = 0 ↔ p 2 = 0) := by
    intro p hp
    set l : ℝ → E3 := fun h => pictureEquiv (⟨p 0, p 1⟩, h)
    have hl : ∀ h ∈ Ioo (-ε₁) ε₁, l h ∈ cube ε₁ := fun h hh j => by
      simp only [l, hpw]
      fin_cases j
      exacts [hp 0, hp 1, abs_lt.2 hh]
    have hld : ∀ h, HasDerivAt l u h := fun h => by
      have := ((pictureEquiv : ℂ × ℝ →L[ℝ] E3).hasFDerivAt.comp_hasDerivAt h
        ((hasDerivAt_const h (⟨p 0, p 1⟩ : ℂ)).prodMk (hasDerivAt_id' h)))
      exact this
    have hFd : ∀ h ∈ Ioo (-ε₁) ε₁, HasDerivAt (F ∘ l) (fderiv ℝ F (l h) u) h := fun h hh =>
      (((hFs.differentiableOn (by simp)).differentiableAt
        (hO.mem_nhds (hbox (hl h hh)).1)).hasFDerivAt).comp_hasDerivAt h (hld h)
    have hmono : StrictMonoOn (F ∘ l) (Ioo (-ε₁) ε₁) :=
      strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        (fun h hh => (hFd h hh).continuousAt.continuousWithinAt)
        fun h hh => by
          rw [interior_Ioo] at hh
          rw [(hFd h hh).deriv]
          exact (hbox (hl h hh)).2.1
    have hp2 : p 2 ∈ Ioo (-ε₁) ε₁ := abs_lt.1 (hp 2)
    have h0 : (0 : ℝ) ∈ Ioo (-ε₁) ε₁ := ⟨neg_neg_of_pos hε₁, hε₁⟩
    have hl0 : (F ∘ l) 0 = 0 := by
      show f (Ψ (l 0)) = 0
      rw [hlev (l 0) (hl 0 h0) (by simp [l, hpw])]
      exact hs.range_param.subset ⟨_, rfl⟩
    have hlp : (F ∘ l) (p 2) = f (Ψ p) := by
      show f (Ψ (l (p 2))) = _
      congr 2
      simp only [l, hpw]
      ext j; fin_cases j <;> simp
    have hle := hmono.le_iff_le hp2 h0
    have heq := hmono.injOn.eq_iff hp2 h0
    rw [hlp, hl0] at hle heq
    exact ⟨hle, heq⟩
  -- the graph
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  set ρ : ℝ := min ε₁ (min δ (1 / 2))
  have hρ : 0 < ρ := by positivity
  have hsubI : ∀ t ∈ Ioo (t₀ - ρ) (t₀ + ρ), t ∈ interior (X.graph.domain s) := fun t ht =>
    interior_maximal hδsub Metric.isOpen_ball <| by
      have hρδ : ρ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
  have hcl : IsClosed (X.graph.image \ X.graph.curve s '' Ioo (t₀ - ρ) (t₀ + ρ)) :=
    X.graph.isClosed_image_diff hsubI (by
      linarith [show ρ ≤ 1 / 2 from (min_le_right _ _).trans (min_le_right _ _)])
  have hout : Ψ 0 ∈ (X.graph.image \ X.graph.curve s '' Ioo (t₀ - ρ) (t₀ + ρ))ᶜ := fun h =>
    h.2 ⟨t₀, ⟨by linarith, by linarith⟩, hst.trans hΨ0.symm⟩
  obtain ⟨ε₂, hε₂, hbox₂⟩ := exists_cube_subset
    ((hΨs.continuousOn.continuousAt (hW.mem_nhds hW0)).preimage_mem_nhds
      (hcl.isOpen_compl.mem_nhds hout))
  refine ⟨min ρ ε₂, lt_min hρ hε₂, Ψ, s, t₀, σ, hcol, hσ, ?_⟩
  have hsub₁ : cube (min ρ ε₂) ⊆ cube ε₁ :=
    cube_mono ((min_le_left _ _).trans (min_le_left _ _))
  have hinj : InjOn Ψ (cube ε₁) := (Φ.toPartialEquiv.injOn.congr hΦ.symm).mono
    fun p hp => (hbox hp).1.2
  have haxis : ∀ h, |h| < ρ → pictureEquiv (0, h) ∈ cube ε₁ := fun h hh j => by
    rw [hpw]
    fin_cases j
    exacts [by simpa using hε₁, by simpa using hε₁, hh.trans_le (min_le_left _ _)]
  have hline : ∀ h, |h| < ρ → Ψ (pictureEquiv (0, h)) = γ h := fun h hh =>
    hΨh h (hbox (haxis h hh)).1.1
  have hdom : ∀ h, |h| < ρ → t₀ + σ * h ∈ X.graph.domain s := fun h hh =>
    interior_subset <| hsubI _ <| by
      rcases hσ with h' | h' <;> constructor <;> rw [h'] <;> linarith [abs_lt.1 hh]
  have hax : ∀ h : ℝ, (!₂[0, 0, h] : E3) = pictureEquiv (0, h) := fun h => by simp [hpw]
  refine ⟨fun p hp => ?_, hinj.mono hsub₁, fun p hp hp2 => hlev p (hsub₁ hp) hp2,
    fun h hh => ⟨hdom h (hh.trans_le (min_le_left _ _)), by
      rw [hax]; exact hline h (hh.trans_le (min_le_left _ _))⟩⟩
  obtain ⟨⟨-, hpΦ⟩, -, hpo, hpU⟩ := hbox (hsub₁ hp)
  refine ⟨hΦld p hpΦ, hpo, hpU, ⟨fun him => ?_, fun h01 => ?_⟩, hsgn p (hsub₁ hp)⟩
  · obtain ⟨t, ht, htp⟩ := not_not.1 fun h => hbox₂ (cube_mono (min_le_right _ _) hp) ⟨him, h⟩
    set h := σ * (t - t₀)
    have hh : |h| < ρ := by
      rcases hσ with h' | h' <;> simp only [h, h'] <;> rw [abs_lt] <;> constructor <;>
        linarith [ht.1, ht.2]
    have hth : γ h = X.graph.curve s t := by
      show X.graph.curve s (t₀ + σ * (σ * (t - t₀))) = _
      rw [← mul_assoc, hσσ, one_mul, add_sub_cancel]
    have := hinj (hsub₁ hp) (haxis h hh) (by rw [hline h hh, hth, htp])
    rw [this, hpw]
    simp
  · have hp' : p = pictureEquiv (0, p 2) := by
      rw [hpw]; ext j; fin_cases j <;> simp [h01.1, h01.2]
    have hh := (hp 2).trans_le (min_le_left ρ ε₂)
    rw [hp', hline _ hh]
    exact .inl (mem_iUnion.2 ⟨s, _, hdom _ hh, rfl⟩)

/-- **A twist disc at a point of a split surface.** A small band round a point, read in a positive
disc about the point, is turned by a copy of space near the crossing whose axis is the graph there:
one strand of the colour of the point, run monotonically along it. The band runs anticlockwise in
the disc and inwards. -/
theorem IsSplit.exists_pointTwistDisc (hs : X.IsSplit S f e) (i : Fin S.numPoints)
    {c : ℂ → S.surface.carrier} (hc : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ c) (hcinj : Injective c)
    (hcd : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c z))
    (hco : IsOrientationPreserving Manifold.planeOrientation S.surface.orientation c)
    (hc0 : c 0 = (S.point i).proj) {U : Set X.manifold.carrier}
    (hU : U ∈ 𝓝 (e (S.point i).proj)) :
    ∃ δ > 0, ∀ ρ ∈ Ioo (0 : ℝ) δ, ∃ φ : E3 → X.manifold.carrier, range φ ⊆ U ∧
      X.IsTwistDisc f e (discBand c ρ) φ (1 / 2) ∧
      (∀ p, φ p ∈ X.graph.image ↔ p 0 = 0 ∧ p 1 = 0) ∧
      ∃ (s : X.graph.Strand) (τ : ℝ → ℝ), X.graph.strandColour s = S.colour i ∧
        (StrictMono τ ∨ StrictAnti τ) ∧ Continuous τ ∧
        ∀ z, τ z ∈ X.graph.domain s ∧ φ !₂[0, 0, z] = X.graph.curve s (τ z) := by
  obtain ⟨ε, hε, Ψ, s, t₀, σ, hcol, hσ, hΨ, hinj, hlev, hline⟩ :=
    hs.exists_pointChart i hc hco hc0 hU
  obtain ⟨δ, hδ, hmodel⟩ := exists_discModel hε
  refine ⟨δ, hδ, fun ρ hρ => ?_⟩
  obtain ⟨g, hgs, hginj, hgd, hgo, hgε, hgax, hgcyl, hgband, hgz⟩ := hmodel ρ hρ
  have hgl : ∀ p, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g p := fun p =>
    isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint univ_mem hgs.contMDiff.contMDiffOn
      (by rw [mfderiv_eq_fderiv]; exact hgd p)
  refine ⟨Ψ ∘ g, range_subset_iff.2 fun p => (hΨ _ (hgε p)).2.2.1,
    ⟨isAnnularBand_discBand hc hcinj hcd hρ.1,
      fun p => (hgl p).comp (K := 𝓡 3) (P := X.manifold.carrier) (hΨ _ (hgε p)).1,
      fun p q h => hginj (hinj (hgε p) (hgε q) h),
      fun p => (hΨ _ (hgε p)).2.1.comp (hgo p)
        (((hΨ _ (hgε p)).1).mdifferentiableAt (by simp)) ((hgl p).mdifferentiableAt (by simp)),
      ⟨by norm_num, by norm_num⟩,
      fun p hp => ((hΨ _ (hgε p)).2.2.2.2.1).trans (hgcyl p hp).1,
      fun p hp hpe => (hgcyl p hp).2.1 ((hΨ _ (hgε p)).2.2.2.2.2.1
        (hs.range_param.subset hpe)),
      fun x t ht => ?_, fun p _ hp => (hgax p).1 ((hΨ _ (hgε p)).2.2.2.1.1 hp)⟩,
    fun p => ((hΨ _ (hgε p)).2.2.2.1).trans (hgax p),
    s, fun z => t₀ + σ * g !₂[0, 0, z] 2, hcol, ?_, ?_, fun z => ?_⟩
  · have h2 : |2 * t| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hg := hgband (2 * π * x) (2 * t) h2
    show e (discBand c ρ (x, t)) = Ψ (g _)
    rw [hg, hlev _ (hg ▸ hgε _) (by simp)]
    simp only [discBand]
    congr 2
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im] <;> simp
  · rcases hσ with rfl | rfl
    · exact .inl fun a b h => by have h' := hgz h; simp at h' ⊢; linarith
    · exact .inr fun a b h => by have h' := hgz h; simp at h' ⊢; linarith
  · have hcont : Continuous fun z : ℝ => g !₂[0, 0, z] 2 :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous.comp (hgs.continuous.comp (by fun_prop))
    exact continuous_const.add (continuous_const.mul hcont)
  · obtain ⟨h0, h1⟩ := (hgax !₂[0, 0, z]).2 ⟨by simp, by simp⟩
    have heq : g !₂[0, 0, z] = !₂[0, 0, g !₂[0, 0, z] 2] := by
      ext j; fin_cases j <;> simp [h0, h1]
    obtain ⟨hd, hl⟩ := hline _ (hgε !₂[0, 0, z] 2)
    exact ⟨hd, (congrArg Ψ heq).trans hl⟩

end ColouredTriple

end Canon

end

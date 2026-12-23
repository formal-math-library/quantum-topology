import Canon.Bridge.Proofs.BHMV.ConformalBlocks.CollarRetract
import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.BandPlane
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CurveIsotopy
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscPlane

/-!
# Coordinates of a handlebody about the vertical annulus over a curve

A function that measures how far a point lies below a level of the collar, and the coordinates
that a band about a curve and the height give near the vertical annulus over the curve.

## Main results

* `Canon.IsBoundaryCollar.exists_sideFunction`
* `Canon.IsBoundaryCollar.exists_bandCoords`
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.IsBoundaryCollar

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {oP : ManifoldOrientation ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)}
  {oU : ManifoldOrientation (𝓡 3) U} {c : F × openUnitInterval → U}

/-- A smooth function which is `T` less the height on the top of the collar, is as large as there
elsewhere, and has no critical zero. -/
theorem exists_sideFunction [CompactSpace F] [Nonempty F] (hc : IsBoundaryCollar oP oU c)
    (a T : openUnitInterval) (haT : (a : ℝ) < T) :
    ∃ (h : U → ℝ) (a₁ : ℝ), (a : ℝ) < a₁ ∧ a₁ < T ∧ ContMDiff (𝓡 3) 𝓘(ℝ) ∞ h ∧
      (∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ) h x ≠ 0) ∧
      (∀ p (t : openUnitInterval), a₁ ≤ t → h (c (p, t)) = T - t) ∧
      ∀ x, h x < T - a₁ → ∃ p, ∃ t : openUnitInterval, a₁ < t ∧ x = c (p, t) := by
  classical
  set a₁ : ℝ := ((a : ℝ) + T) / 2 with ha₁
  have h₁ : (a : ℝ) < a₁ := by linarith
  have h₂ : a₁ < T := by linarith
  have : Nonempty openUnitInterval := ⟨a⟩
  let S : ℝ → ℝ := fun t => Real.smoothTransition ((t - a) / (a₁ - a))
  let ψ : ℝ → ℝ := fun t => ((T : ℝ) - t) * S t + (1 - S t)
  have hψs : ContDiff ℝ ∞ ψ := by
    have : ContDiff ℝ ∞ S :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    exact ((contDiff_const.sub contDiff_id).mul this).add (contDiff_const.sub this)
  have hψhi : ∀ t, a₁ ≤ t → ψ t = T - t := fun t ht => by
    simp only [ψ, S]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div₀ (by linarith)).2 (by linarith))]
    ring
  have hψlo : ∀ t ≤ (a : ℝ), ψ t = 1 := fun t ht => by
    simp only [ψ, S]
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
    ring
  let inv := invFunOn c univ
  let h : U → ℝ := fun x => if x ∈ range c then ψ (inv x).2 else 1
  have hinv : ∀ q, inv (c q) = q := fun q =>
    hc.injective.injOn.leftInvOn_invFunOn (mem_univ q)
  have hhc : ∀ p t, h (c (p, t)) = ψ t := fun p t => by
    simp only [h, mem_range_self, if_true, hinv]
  refine ⟨h, a₁, h₁, h₂, fun x => ?_, fun x hx => ?_, fun p t ht => (hhc p t).trans (hψhi _ ht),
    fun x hx => ?_⟩
  · by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      refine ContMDiffAt.congr_of_eventuallyEq ?_
        ((hc.isOpenEmbedding.isOpen_range.eventually_mem ⟨q, rfl⟩).mono
          fun y hy => (if_pos hy : h y = ψ (inv y).2))
      exact hψs.contMDiff.contMDiffAt.comp _ ((contMDiff_subtype_val.contMDiffAt).comp _
        (contMDiffAt_snd.comp _ (map_nhds_and_contMDiffAt_invFunOn isOpen_univ
          hc.contMDiff.contMDiffOn hc.injective.injOn (mem_univ q) (hc.bijective_mfderiv q)).2))
    · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(hc.isClosed_image_Ici a).isOpen_compl.mem_nhds
        fun hm => hx (image_subset_range _ _ hm)] with y hy
      by_cases hyc : y ∈ range c
      · obtain ⟨⟨p, t⟩, rfl⟩ := hyc
        exact (hhc p t).trans (hψlo _ (not_lt.1 fun hlt => hy ⟨(p, t), ⟨trivial, hlt.le⟩, rfl⟩))
      · exact if_neg hyc
  · obtain ⟨⟨p, t⟩, rfl⟩ : x ∈ range c := by
      by_contra hxc
      exact one_ne_zero ((if_neg hxc : h x = 1).symm.trans hx)
    have hta : a₁ < t := by
      by_contra hle
      rw [not_lt] at hle
      have hS := Real.smoothTransition.le_one (((t : ℝ) - a) / (a₁ - a))
      have hS0 := Real.smoothTransition.nonneg (((t : ℝ) - a) / (a₁ - a))
      rw [hhc] at hx
      simp only [ψ, S] at hx
      nlinarith [T.2.2, a.2.1]
    intro hd
    have hj : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun u : openUnitInterval => c (p, u) :=
      hc.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    have hh : (fun u : openUnitInterval => h (c (p, u))) =ᶠ[𝓝 t]
        (fun r : ℝ => (T : ℝ) - r) ∘ Subtype.val := by
      filter_upwards [(continuous_subtype_val.tendsto t).eventually
        (eventually_gt_nhds (show a₁ < (t : ℝ) from hta))] with u hu
      exact (hhc p u).trans (hψhi _ hu.le)
    have hhd : MDifferentiableAt (𝓡 3) 𝓘(ℝ) h (c (p, t)) := by
      have hψd : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun y => ψ (inv y).2) (c (p, t)) :=
        hψs.contMDiff.contMDiffAt.comp _ ((contMDiff_subtype_val.contMDiffAt).comp _
          (contMDiffAt_snd.comp _ (map_nhds_and_contMDiffAt_invFunOn isOpen_univ
            hc.contMDiff.contMDiffOn hc.injective.injOn (mem_univ _)
            (hc.bijective_mfderiv _)).2))
      exact (hψd.congr_of_eventuallyEq ((hc.isOpenEmbedding.isOpen_range.eventually_mem
        ⟨_, rfl⟩).mono fun y hy => (if_pos hy : h y = ψ (inv y).2))).mdifferentiableAt (by simp)
    have hz := hhd.hasMFDerivAt.comp t ((hj.mdifferentiableAt (x := t) (by simp)).hasMFDerivAt)
    rw [hd] at hz
    have hv := ((hasFDerivAt_id (𝕜 := ℝ) (t : ℝ)).const_sub (T : ℝ)).hasMFDerivAt.comp t
      ((contMDiff_subtype_val (I := 𝓘(ℝ)) (n := ∞)).mdifferentiableAt (by simp)).hasMFDerivAt
    have he := DFunLike.congr_fun (hasMFDerivAt_unique (hz.congr_of_eventuallyEq hh.symm) hv)
        (1 : ℝ)
    rw [mfderiv_opens_val] at he
    exact one_ne_zero (α := ℝ) (neg_eq_zero.1 he.symm)
  · by_cases hxc : x ∈ range c
    · obtain ⟨⟨p, t⟩, rfl⟩ := hxc
      refine ⟨p, t, not_le.1 fun hle => ?_, rfl⟩
      have hS := Real.smoothTransition.le_one (((t : ℝ) - a) / (a₁ - a))
      have hS0 := Real.smoothTransition.nonneg (((t : ℝ) - a) / (a₁ - a))
      rw [hhc] at hx
      simp only [ψ, S] at hx
      nlinarith [T.2.2, a.2.1]
    · simp only [h, if_neg hxc] at hx
      linarith [T.2.2, a.2.1]

/-- The points of the plane and the heights as coordinates about the vertical annulus over a
curve, the unit circle giving the curve. -/
theorem exists_bandCoords [T2Space F] [CompactSpace F] (hc : IsBoundaryCollar oP oU c)
    (o : ManifoldOrientation (𝓡 2) F) (γ : SimpleClosedCurve (𝓡 2) F) :
    ∃ (b : ℂ → F) (Θ : ℂ × ℝ → U) (Ξ : U → ℂ × ℝ), b '' Metric.sphere 0 1 = γ.range ∧
      (∀ z (t : openUnitInterval), Θ (z, t) = c (b z, t)) ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Θ {q | q.1 ≠ 0 ∧ q.2 ∈ Ioo 0 1} ∧
      (∀ q ∈ {q : ℂ × ℝ | q.1 ≠ 0 ∧ q.2 ∈ Ioo 0 1}, Ξ (Θ q) = q ∧
        Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Θ q) ∧
        map Θ (𝓝 q) = 𝓝 (Θ q) ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ Ξ (Θ q)) := by
  classical
  obtain ⟨e, he, hcore⟩ := exists_annularBand o γ
  set b := e ∘ planeBandCoord
  have hhalf : (1 / 2 : ℝ) ∈ (openUnitInterval : Set ℝ) := ⟨by norm_num, by norm_num⟩
  let τ : ℝ → openUnitInterval := fun r =>
    if h : r ∈ (openUnitInterval : Set ℝ) then ⟨r, h⟩ else ⟨1 / 2, hhalf⟩
  have hτ : ∀ t : openUnitInterval, τ t = t := fun t => dif_pos t.2
  set D : Set (ℂ × ℝ) := {q | q.1 ≠ 0 ∧ q.2 ∈ Ioo 0 1}
  let Θ : ℂ × ℝ → U := fun q => c (b q.1, τ q.2)
  have hDo : IsOpen D := isOpen_ne.preimage continuous_fst |>.inter
    (isOpen_Ioo.preimage continuous_snd)
  have hτd : ∀ r (hr : r ∈ (openUnitInterval : Set ℝ)), ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ τ r ∧
      Bijective (mfderiv 𝓘(ℝ) 𝓘(ℝ) τ r) := fun r hr => by
    have hev : Subtype.val ∘ τ =ᶠ[𝓝 r] id :=
      (openUnitInterval.isOpen.eventually_mem hr).mono fun x hx => congrArg Subtype.val (dif_pos hx)
    have hsm : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ τ r :=
      (ContMDiffAt.subtypeVal_comp_iff _ _ r).1 (contMDiffAt_id.congr_of_eventuallyEq hev)
    refine ⟨hsm, ?_⟩
    have hc' := mfderiv_comp r ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hsm.mdifferentiableAt (by simp))
    rw [hev.mfderiv_eq, mfderiv_id, mfderiv_opens_val] at hc'
    exact ⟨fun u v huv => (DFunLike.congr_fun hc' u).trans (huv.trans
      (DFunLike.congr_fun hc' v).symm), fun u => ⟨u, (DFunLike.congr_fun hc' u).symm⟩⟩
  have hΘ : ∀ q ∈ D, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Θ q ∧
      Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Θ q) := fun q hq => by
    obtain ⟨h1, h2⟩ := he.comp_planeBandCoord hq.1
    obtain ⟨h3, h4⟩ := hτd q.2 hq.2
    have hf : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) ((𝓡 2).prod 𝓘(ℝ)) ∞
        (fun q : ℂ × ℝ => (b q.1, τ q.2)) q :=
      (h1.comp q contDiff_fst.contMDiff.contMDiffAt).prodMk
        (h3.comp q contDiff_snd.contMDiff.contMDiffAt)
    refine ⟨(hc.contMDiff _).comp q hf, ?_⟩
    show Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (c ∘ fun q : ℂ × ℝ => (b q.1, τ q.2)) q)
    rw [mfderiv_comp q ((hc.contMDiff _).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))]
    refine (hc.bijective_mfderiv _).comp ?_
    have hd := ((h1.mdifferentiableAt (by simp)).hasMFDerivAt.comp q
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).hasMFDerivAt)).prodMk
      ((h3.mdifferentiableAt (by simp)).hasMFDerivAt.comp q
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).hasMFDerivAt))
    rw [show mfderiv 𝓘(ℝ, ℂ × ℝ) ((𝓡 2).prod 𝓘(ℝ)) (fun q : ℂ × ℝ => (b q.1, τ q.2)) q = _ from
      hd.mfderiv]
    refine ⟨fun u v huv => Prod.ext (h2.1 (congrArg Prod.fst huv)) (h4.1 (congrArg Prod.snd huv)),
      fun w => ?_⟩
    obtain ⟨u, hu⟩ := h2.2 w.1
    obtain ⟨v, hv⟩ := h4.2 w.2
    exact ⟨(u, v), Prod.ext hu hv⟩
  have hinj : InjOn Θ D := fun q hq q' hq' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hc.injective h)
    refine Prod.ext (he.injOn_comp_planeBandCoord hq.1 hq'.1 h1) ?_
    have := congrArg Subtype.val h2
    simpa only [τ, dif_pos (show q.2 ∈ (openUnitInterval : Set ℝ) from hq.2),
      dif_pos (show q'.2 ∈ (openUnitInterval : Set ℝ) from hq'.2)] using this
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Θ D := fun q hq => (hΘ q hq).1.contMDiffWithinAt
  refine ⟨b, Θ, invFunOn Θ D, ?_, fun z t => by simp only [Θ, hτ], hsm, fun q hq => ?_⟩
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(planeBandCoord z).1, ?_⟩
      show γ (planeBandCoord z).1 = e (planeBandCoord z)
      rw [← hcore]
      refine congrArg e (Prod.ext rfl ?_)
      rw [planeBandCoord_snd, mem_sphere_zero_iff_norm.1 hz]
      simp
    · rintro ⟨t, rfl⟩
      refine ⟨planeBandPoint (t, 0), mem_sphere_zero_iff_norm.2 ?_, ?_⟩
      · simp [norm_planeBandPoint]
      · show e _ = γ t
        rw [he.comp_planeBandCoord_planeBandPoint, hcore]
  · obtain ⟨hm, hi⟩ := map_nhds_and_contMDiffAt_invFunOn hDo hsm hinj hq (hΘ q hq).2
    exact ⟨hinj.leftInvOn_invFunOn hq, (hΘ q hq).2, hm, hi⟩

end Canon.IsBoundaryCollar

end

/-
Existence of strips along the boundary circles of a marked surface.
-/
import Canon.Bridge.Proofs.Skein.Marked.Sweep.PeriodicCover
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Setting
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.PlaneToHalfCylinder
import Canon.Lemmas.Manifold.SurfaceCollar

/-!
# Strips along every boundary circle

The collar of the boundary of a compact surface, read over the universal cover of one boundary
circle, is a strip along that circle.

## Main results

* `Skein.MarkedBridge.exists_isBoundaryStrip`: every boundary circle has a smooth strip which
  points inwards and is immersive along the circle.
-/

noncomputable section

open Set Function Canon Topology
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

/-- Every boundary circle of a marked surface has a smooth strip whose velocity in depth points
inwards along the circle and which is immersive there. -/
theorem exists_isBoundaryStrip (S : Canon.MarkedSurface) {x₀ : S.carrier} (hx : x₀ ∈ S.boundary) :
    ∃ π : ℝ × ℝ → S.carrier, IsBoundaryStrip S π ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ π stripDomain ∧
      (∀ θ, 0 < depthVelocity π θ 0) ∧
      (∀ θ : ℝ, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain (θ, 0))) ∧
      outerCircle π = connectedComponentIn S.boundary x₀ := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S.carrier) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 S.carrier
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S.carrier) :=
    Manifold.BoundaryChart.isManifold_boundary 2 S.carrier
  have : CompactSpace ((𝓡∂ 2).boundary S.carrier) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isCompact
  obtain ⟨c, hc, hcinj, hc0, hcint, hcv⟩ := Manifold.exists_collar_boundary (F := S.carrier)
  obtain ⟨g, hg, hgr, hgeq⟩ := exists_periodicCover_component
    (M := (𝓡∂ 2).boundary S.carrier) ⟨x₀, hx⟩
  let π' : ℝ × ℝ → S.carrier := fun p => c (Manifold.halfLineMk p.2, g p.1)
  have hbd : ∀ p ∈ stripDomain, π' p ∈ S.boundary ↔ p.2 = 0 := fun p hp => by
    refine ⟨fun hb => le_antisymm (not_lt.1 fun hlt => ?_) hp.2.1, fun h0 => ?_⟩
    · refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hcint (Manifold.halfLineMk p.2) (g p.1) ?_) hb
      rwa [Manifold.halfLineCoord_mk_of_nonneg hp.2.1]
    · show c (Manifold.halfLineMk p.2, g p.1) ∈ S.boundary
      rw [h0, hc0]
      exact (g p.1).2
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ π' stripDomain := by
    intro p hp
    have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) ∞
        (fun x : ℝ × ℝ => Manifold.halfLineMk x.2) stripDomain p := by
      rw [Manifold.contMDiffWithinAt_iff_halfLineCoord_comp]
      exact contDiff_snd.contMDiff.contMDiffAt.contMDiffWithinAt.congr
        (fun y hy => Manifold.halfLineCoord_mk_of_nonneg hy.2.1)
        (Manifold.halfLineCoord_mk_of_nonneg hp.2.1)
    exact (hc.contMDiff.contMDiffAt).comp_contMDiffWithinAt p
      (h1.prodMk ((hg.contMDiff.contMDiffAt).comp_contMDiffWithinAt p
        contDiff_fst.contMDiff.contMDiffAt.contMDiffWithinAt))
  have hder : ∀ θ : ℝ, ∀ v : ℝ × ℝ,
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π' stripDomain (θ, 0) v =
        mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c (Manifold.halfLineMk 0, g θ)
          (v.2 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
            mfderiv 𝓘(ℝ, ℝ) (𝓡 1) g θ v.1) := by
    intro θ v
    have hs : (θ, (0 : ℝ)) ∈ stripDomain := ⟨trivial, le_rfl, two_pos⟩
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) stripDomain (θ, (0 : ℝ)) :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        ((uniqueDiffOn_univ.prod (uniqueDiffOn_Ico 0 2)) _ hs)
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.snd : ℝ × ℝ → ℝ) stripDomain (θ, 0)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).hasMFDerivAt.hasMFDerivWithinAt
    have h2 := (Manifold.hasMFDerivWithinAt_halfLineMk (le_refl (0 : ℝ))).comp (θ, (0 : ℝ)) h1
      fun y hy => hy.2.1
    have h3 := ((hg θ).mdifferentiableAt (by simp)).hasMFDerivAt.comp (θ, (0 : ℝ))
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (θ, (0 : ℝ)))).hasMFDerivAt
    have h4 := ((hc (Manifold.halfLineMk 0, g θ)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt (θ, (0 : ℝ))
        (h2.prodMk h3.hasMFDerivWithinAt)
    exact congrArg (fun L => L v) (h4.mfderivWithin hu)
  refine ⟨π', ⟨hsmooth.continuousOn, fun p hp q hq => ?_, fun U hU => ?_, hbd, fun p hp => ?_⟩,
    hsmooth, fun θ => ?_, fun θ => ?_, ?_⟩
  · constructor
    · intro h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hcinj h)
      exact ⟨by simpa [Manifold.halfLineCoord_mk_of_nonneg hp.2.1,
        Manifold.halfLineCoord_mk_of_nonneg hq.2.1] using congrArg Manifold.halfLineCoord h1,
        (hgeq _ _).1 h2⟩
    · rintro ⟨h1, h2⟩
      show c _ = c _
      rw [h1, (hgeq _ _).2 h2]
  · let V : Set (EuclideanHalfSpace 1 × ℝ) :=
      {q | (q.2, Manifold.halfLineCoord q.1) ∈ U ∧ Manifold.halfLineCoord q.1 < 2}
    have hV : IsOpen V :=
      (hU.preimage (continuous_snd.prodMk (Manifold.continuous_halfLineCoord.comp
        continuous_fst))).inter
        (isOpen_Iio.preimage (Manifold.continuous_halfLineCoord.comp continuous_fst))
    have e : π' '' (U ∩ stripDomain) = c '' (Prod.map id g '' V) := by
      ext y
      constructor
      · rintro ⟨p, ⟨hpU, hp⟩, rfl⟩
        refine ⟨_, ⟨(Manifold.halfLineMk p.2, p.1), ?_, rfl⟩, rfl⟩
        show (p.1, _) ∈ U ∧ _
        rw [Manifold.halfLineCoord_mk_of_nonneg hp.2.1]
        exact ⟨hpU, hp.2.2⟩
      · rintro ⟨_, ⟨⟨r, t⟩, ⟨hrU, hr⟩, rfl⟩, rfl⟩
        refine ⟨(t, Manifold.halfLineCoord r),
          ⟨hrU, trivial, Manifold.halfLineCoord_nonneg r, hr⟩, ?_⟩
        show c (Manifold.halfLineMk (Manifold.halfLineCoord r), g t) = c (r, g t)
        rw [Manifold.halfLineMk_coord]
    rw [e]
    exact hc.isOpenMap _ ((IsOpenMap.id.prodMap hg.isOpenMap) _ hV)
  · have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ Prod.swap p :=
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toDiffeomorph.isLocalDiffeomorph p
    have h2 : IsLocalDiffeomorphAt (𝓘(ℝ).prod 𝓘(ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ)) ∞
        (fun q : ℝ × ℝ => (Manifold.halfLineMk (0 + q.1), q.2)) p.swap :=
      Manifold.isLocalDiffeomorphAt_prod_halfLineMk_add (by simpa using hp.1)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
    have h3 := ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
      (Manifold.halfLineMk (0 + p.2))).prodMap (hg p.1)
    have h4 := ((h1.comp _ _ h2).comp _ _ h3).comp _ _ (hc _)
    convert h4 using 1
    funext q
    simp [π', comp_def]
  · refine lt_of_lt_of_eq (hcv (g θ)) ?_
    rw [depthVelocity, hder]
    have h0 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) g θ ((0 : ℝ)) = (0 : EuclideanSpace ℝ (Fin 1)) :=
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) g θ).map_zero
    simp only [h0, one_smul]
    rfl
  · intro v w hvw
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1
      (((hc (Manifold.halfLineMk 0, g θ)).mfderivToContinuousLinearEquiv (by simp)).injective
        ((hder θ v).symm.trans (hvw.trans (hder θ w))))
    refine Prod.ext (((hg θ).mfderivToContinuousLinearEquiv (by simp)).injective h2) ?_
    simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 1) => u 0) h1
  · show π' '' (univ ×ˢ {0}) = connectedComponentIn ((𝓡∂ 2).boundary S.carrier) x₀
    rw [connectedComponentIn_eq_image (show x₀ ∈ (𝓡∂ 2).boundary S.carrier from hx), ← hgr,
      ← range_comp]
    ext y
    constructor
    · rintro ⟨⟨θ, r⟩, ⟨-, rfl : r = 0⟩, rfl⟩
      exact ⟨θ, (hc0 (g θ)).symm⟩
    · rintro ⟨θ, rfl⟩
      exact ⟨(θ, 0), ⟨trivial, rfl⟩, hc0 (g θ)⟩

/-- A strip with its depth compressed by a factor `ε ≤ 1` is a smooth strip of the same circle,
with velocity in depth multiplied by `ε`. -/
theorem IsBoundaryStrip.scale {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier}
    (h : IsBoundaryStrip S π) (hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ π stripDomain)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IsBoundaryStrip S (fun p => π (p.1, ε * p.2)) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun p => π (p.1, ε * p.2)) stripDomain ∧
      (∀ θ, depthVelocity (fun p => π (p.1, ε * p.2)) θ = ε • depthVelocity π θ) ∧
      ((∀ θ : ℝ, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain (θ, 0))) →
        ∀ θ : ℝ, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun p => π (p.1, ε * p.2))
          stripDomain (θ, 0))) ∧
      outerCircle (fun p => π (p.1, ε * p.2)) = outerCircle π := by
  let sc : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hsc : ∀ p : ℝ × ℝ, sc p = (p.1, ε * p.2) := fun p => rfl
  have hmaps : MapsTo sc stripDomain stripDomain := fun p hp => by
    rw [hsc]
    exact ⟨trivial, mul_nonneg hε.le hp.2.1,
      (mul_le_of_le_one_left hp.2.1 hε1).trans_lt hp.2.2⟩
  have hzero : ∀ r, ε * r = 0 ↔ r = 0 := fun r => mul_eq_zero.trans (or_iff_right hε.ne')
  have hs₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (π ∘ sc) stripDomain :=
    hs.comp sc.contDiff.contMDiff.contMDiffOn hmaps
  have hder : ∀ (θ : ℝ) (w : ℝ × ℝ),
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (π ∘ sc) stripDomain (θ, 0) w =
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain (θ, 0) (sc w) := fun θ w => by
    have hm : (θ, (0 : ℝ)) ∈ stripDomain := ⟨trivial, le_rfl, two_pos⟩
    have hu' : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) stripDomain (θ, (0 : ℝ)) :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        ((uniqueDiffOn_univ.prod (uniqueDiffOn_Ico 0 2)) _ hm)
    have e0 : sc (θ, (0 : ℝ)) = (θ, 0) := by rw [hsc, mul_zero]
    have hπd : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain (sc (θ, 0))
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain (θ, 0)) :=
      e0.symm ▸ ((hs _ hm).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    exact congrArg (fun L => L w)
      ((hπd.comp (θ, (0 : ℝ)) sc.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
        hmaps).mfderivWithin hu')
  show IsBoundaryStrip S (π ∘ sc) ∧ _
  refine ⟨⟨hs₁.continuousOn, fun p hp q hq => ?_, fun V hV => ?_, fun p hp => ?_,
    fun p hp => ?_⟩, hs₁, fun θ => ?_, fun hi θ => ?_, ?_⟩
  · refine (h.eq_iff _ (hmaps hp) _ (hmaps hq)).trans ?_
    simp only [hsc, mul_right_inj' hε.ne']
  · have e1 : (π ∘ sc) '' (V ∩ stripDomain) = π '' ({q : ℝ × ℝ | (q.1, ε⁻¹ * q.2) ∈ V ∧
        q.2 < 2 * ε} ∩ stripDomain) := by
      rw [image_comp]
      refine congrArg (π '' ·) (Subset.antisymm ?_ ?_)
      · rintro _ ⟨p, ⟨hpV, hp⟩, rfl⟩
        refine ⟨?_, hmaps hp⟩
        rw [mem_ofPred_eq, hsc, inv_mul_cancel_left₀ hε.ne']
        exact ⟨hpV, by nlinarith [hp.2.2]⟩
      · rintro q ⟨⟨hqV, hq2⟩, hq⟩
        refine ⟨(q.1, ε⁻¹ * q.2), ⟨hqV, trivial, mul_nonneg (inv_nonneg.2 hε.le) hq.2.1, ?_⟩,
          by rw [hsc, mul_inv_cancel_left₀ hε.ne']⟩
        rw [inv_mul_lt_iff₀ hε]
        linarith
    rw [e1]
    exact h.isOpen_image _ ((hV.preimage (continuous_fst.prodMk
      (continuous_snd.const_mul ε⁻¹))).inter (isOpen_Iio.preimage continuous_snd))
  · refine (h.mem_boundary_iff _ (hmaps hp)).trans ?_
    rw [hsc]
    exact hzero _
  · have hld : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
        (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
          (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 ε hε.ne'))).toDiffeomorph) p :=
      Diffeomorph.isLocalDiffeomorph _ p
    have hm : ε * p.2 ∈ Ioo (0 : ℝ) 2 :=
      ⟨mul_pos hε hp.1, (mul_le_of_le_one_left hp.1.le hε1).trans_lt hp.2⟩
    have h2 := hld.comp _ _ (h.isLocalDiffeomorphAt (p.1, p.2 * ε) (by rwa [mul_comm]))
    convert h2 using 1
    funext q
    show π (sc q) = π (q.1, q.2 * ε)
    rw [hsc, mul_comm]
  · have hw : sc ((0 : ℝ), (1 : ℝ)) = ε • ((0 : ℝ), (1 : ℝ)) := by simp [hsc]
    show mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (π ∘ sc) stripDomain (θ, 0) ((0 : ℝ), (1 : ℝ)) = _
    rw [hder, hw]
    exact map_smul _ _ _
  · intro v w hvw
    have e2 : (((v : ℝ × ℝ).1, ε * (v : ℝ × ℝ).2) : ℝ × ℝ) =
        ((w : ℝ × ℝ).1, ε * (w : ℝ × ℝ).2) := hi θ ((hder θ v).symm.trans (hvw.trans (hder θ w)))
    rw [Prod.mk.injEq, mul_right_inj' hε.ne'] at e2
    exact Prod.ext e2.1 e2.2
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, ⟨-, hp : p.2 = 0⟩, rfl⟩
      exact ⟨sc p, ⟨trivial, by simp [hsc, hp]⟩, rfl⟩
    · rintro _ ⟨p, ⟨-, hp : p.2 = 0⟩, rfl⟩
      refine ⟨p, ⟨trivial, hp⟩, ?_⟩
      show π (sc p) = π p
      rw [show sc p = p from Prod.ext rfl (by simp [hsc, hp])]

/-- Small depths lie over a given neighbourhood of the boundary circle. -/
theorem IsBoundaryStrip.exists_pos_image_subset {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier}
    (h : IsBoundaryStrip S π) {U : Set S.carrier} (hU : IsOpen U) (hsub : outerCircle π ⊆ U) :
    ∃ e > 0, ∀ p ∈ stripDomain, p.2 < e → π p ∈ U := by
  obtain ⟨u, v, hu, hv, hIu, h0v, huv⟩ : ∃ (u : Set ℝ) (v : Set ℝ), IsOpen u ∧ IsOpen v ∧
      Icc (0 : ℝ) 1 ⊆ u ∧ ({0} : Set ℝ) ⊆ v ∧ u ×ˢ v ∩ stripDomain ⊆ π ⁻¹' U := by
    obtain ⟨W, hW, hWe⟩ := continuousOn_iff'.1 h.continuousOn U hU
    obtain ⟨u, v, hu, hv, hIu, h0v, huv⟩ := generalized_tube_lemma isCompact_Icc
      (isCompact_singleton (x := (0 : ℝ))) hW fun p (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) => by
        have hp2 : p.2 = 0 := hp.2
        have hps : p ∈ stripDomain := ⟨trivial, by rw [hp2]; exact ⟨le_rfl, two_pos⟩⟩
        exact (hWe.subset ⟨hsub ⟨p, ⟨trivial, hp2⟩, rfl⟩, hps⟩).1
    exact ⟨u, v, hu, hv, hIu, h0v, fun p hp => (hWe.superset ⟨huv hp.1, hp.2⟩).1⟩
  obtain ⟨e, he, hev⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  refine ⟨e, he, fun p hps hpe => ?_⟩
  rw [← h.apply_add_int hps (-⌊p.1⌋)]
  refine huv ⟨⟨hIu ?_, hev ?_⟩, trivial, hps.2⟩
  · simp only [Int.cast_neg]
    exact ⟨by linarith [Int.floor_le p.1], by linarith [Int.lt_floor_add_one p.1]⟩
  · rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hps.2.1]

end Skein.MarkedBridge

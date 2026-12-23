/-
Cobordisms of linked balls that agree in product coordinates are isotopic.
-/
import Canon.Lemmas.FloerLinks.Ball.CompositeUniqueFrames
import Canon.Lemmas.FloerLinks.Ball.CoordChange.PolarChart
import Canon.Lemmas.FloerLinks.BallCoordinates.ShellCoordinates
import Canon.Lemmas.FoamCategories.Ball.ShellTwist
import Canon.Lemmas.FurtherNotions.LinkedBalls.OuterIsotopy
import Canon.Lemmas.FurtherNotions.LinkedBalls.Regions

/-!
# Cobordisms that agree in product coordinates

The region of a cobordism of linked balls is a product of the 3-sphere and an interval.  If two
cobordisms have product coordinates with the same ends in which the surfaces agree up to a change of
heights, then the change of coordinates is a diffeomorphism of their regions.

## Main results

* `AdditionalLemmas.LinkedBalls.exists_isRegionDiffeomorph_of_isAnnulusChart`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Manifold FoamCat FurtherNotions.LinkedBalls FloerLinks.Ball

noncomputable section

namespace AdditionalLemmas.LinkedBalls

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

section Image

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W']
  [ChartedSpace H' W'] [IsManifold I' ∞ W']

/-- A map that is an injective immersion on a set carries an oriented surface in that set to one. -/
theorem exists_orientedSurface_image (S : OrientedSurface I W) {A : Set W} (hS : S.carrier ⊆ A)
    {D : W → W'} (hD : ContMDiffOn I I' ∞ D A) (hi : InjOn D A)
    (hd : ∀ y ∈ A, Injective (mfderivWithin I I' D A y)) :
    ∃ T : OrientedSurface I' W', T.carrier = D '' S.carrier ∧
      T.frames = Prod.map (tangentMapWithin I I' D A) (tangentMapWithin I I' D A) '' S.frames := by
  obtain ⟨T, iT, h2, hc, cT, mT, oT, ι, hι, hinj, hdι, e1, e2, e3⟩ := S.exists_parametrization'
  have hA : ∀ s, ι s ∈ A := fun s => hS (e1 ▸ mem_range_self s)
  have hcomp : ∀ s, mfderiv (𝓡∂ 2) I' (D ∘ ι) s =
      (mfderivWithin I I' D A (ι s)).comp (mfderiv (𝓡∂ 2) I ι s) := fun s =>
    (hasMFDerivWithinAt_univ.1 (((hD _ (hA s)).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt.comp s ((hι s).mdifferentiableAt
        (by simp)).hasMFDerivAt.hasMFDerivWithinAt fun s _ => hA s)).mfderiv
  refine ⟨⟨D '' S.carrier, D '' S.boundary, _, T, iT, h2, hc, cT, mT, oT, D ∘ ι,
    hD.comp_contMDiff hι hA, fun s t e => hinj (hi (hA s) (hA t) e),
    fun s => ?_, by rw [e1, range_comp], by rw [e2, image_comp], ?_⟩, rfl, rfl⟩
  · rw [hcomp]
    exact (hd _ (hA s)).comp (hdι s)
  · rw [e3]
    ext p
    constructor
    · rintro ⟨-, ⟨s, b, hb, rfl⟩, rfl⟩
      refine ⟨s, b, hb, ?_⟩
      rw [hcomp]
      rfl
    · rintro ⟨s, b, hb, rfl⟩
      refine ⟨_, ⟨s, b, hb, rfl⟩, ?_⟩
      rw [hcomp]
      rfl

end Image

variable {X Y : BallLink} {f h : BallCobordism X Y} {Θ G : sphere (0 : E4) 1 × ℝ → Y.space}

/-- Product coordinates have a smooth inverse on the region. -/
theorem exists_chart_inverse (hΘ : f.IsAnnulusChart Θ) :
    ∃ R : Y.space → sphere (0 : E4) 1 × ℝ,
      ContMDiffOn (𝓡∂ 4) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ R (region f) ∧
      ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, R (Θ (p, t)) = (p, t) := by
  obtain ⟨P, Q, K, -, -, hPQ, hK, hK0, -, hKs, -, hKA, hKE⟩ := exists_shellCoordinates hΘ
  have hn := fun y => (nested_norms hPQ y).1
  have hm : ∀ y ∈ region f, coord P y ∈ K '' roundShell := fun y hy =>
    hKA.ge ⟨(hn y).1 hy, norm_coord_le P y⟩
  have hs : ContMDiffOn (𝓡∂ 4) (𝓡 4) ∞ (fun y => K.symm (coord P y)) (region f) :=
    (contMDiffOn_iff_contDiffOn.2 hKs).comp (contMDiff_coord P).contMDiffOn fun y hy => by
      obtain ⟨x, hx, e⟩ := hm y hy
      rw [mem_preimage, ← e]
      exact K.map_source (hK hx)
  have h0 : ∀ y ∈ region f, K.symm (coord P y) ≠ 0 := fun y hy e => by
    obtain ⟨x, hx, ex⟩ := hm y hy
    rw [← ex, K.left_inv (hK hx)] at e
    exact hK0 (e ▸ hK hx)
  refine ⟨fun y => (FloerLinks.LinkedBall.radialDir (K.symm (coord P y)),
    shellLevel (K.symm (coord P y))), ?_, fun p t ht => ?_⟩
  · refine (FloerLinks.LinkedBall.contMDiffOn_radialDir.comp hs h0).prodMk ?_
    have hl : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ shellLevel {0}ᶜ := contMDiffOn_iff_contDiffOn.2
      ((contDiffOn_const.mul fun x hx => (contDiffAt_norm ℝ hx).contDiffWithinAt).sub
        contDiffOn_const)
    exact hl.comp hs h0
  · have e : K.symm (coord P (Θ (p, t))) = shellAt p t := by
      rw [show coord P (Θ (p, t)) = _ from (hKE p t ht).symm]
      exact K.left_inv (hK (shellAt_mem_roundShell p ht))
    simp only [e]
    exact Prod.ext (radialDir_shellAt p (by linarith [ht.1]))
      (shellLevel_shellAt p (by linarith [ht.1]))

/-- **Cobordisms that agree in product coordinates.**  The surfaces of `f` and `h` agree in product
coordinates with the same ends up to the change `l` of heights.  On a set `J` of heights that every
vertical segment in the surface of `f` can reach, some smooth map `Ξ` changes the one coordinates
into the other, and it carries the orientation of `f` to that of `h`.  Then the change of
coordinates is a diffeomorphism of regions, which is `Ξ` near the heights in `J`. -/
theorem exists_isRegionDiffeomorph_of_isAnnulusChart (hΘ : f.IsAnnulusChart Θ)
    (hG : h.IsAnnulusChart G)
    (h1 : ∀ p, G (p, 1) = Θ (p, 1))
    (h0 : ∀ p, ∀ x ∈ (𝓡∂ 4).boundary X.space, Θ (p, 0) = f.embedding x →
      G (p, 0) = h.embedding x) {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) (hl' : ∀ s, 0 < deriv l s)
    (hl0 : l 0 = 0) (hl1 : l 1 = 1)
    (hS : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, Θ (p, s) ∈ f.surface.carrier ↔
      G (p, l s) ∈ h.surface.carrier)
    {Ξ : Y.space → Y.space} (hΞ : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ Ξ)
    (hF : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) Ξ) (tangentMap (𝓡∂ 4) (𝓡∂ 4) Ξ) ''
      f.surface.frames ⊆ h.surface.frames) {J : Set ℝ} (hJ : IsOpen J)
    (hE : ∀ p, ∀ s ∈ J ∩ Icc 0 1, G (p, l s) = Ξ (Θ (p, s)))
    (hc : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, Θ (p, s) ∈ f.surface.carrier →
      ∃ s' ∈ J ∩ Icc 0 1, ∀ r ∈ uIcc s s', Θ (p, r) ∈ f.surface.carrier) :
    ∃ (D : Y.space → Y.space) (O : Set Y.space), IsRegionDiffeomorph f h D ∧
      (∀ p, ∀ s ∈ Icc (0 : ℝ) 1, D (Θ (p, s)) = G (p, l s)) ∧ IsOpen O ∧
      (∀ p, ∀ s ∈ J ∩ Icc 0 1, Θ (p, s) ∈ O) ∧ ∀ y ∈ O ∩ region f, D y = Ξ y := by
  obtain ⟨R, hR, hRΘ⟩ := exists_chart_inverse hΘ
  have hmono : StrictMono l := strictMono_of_deriv_pos hl'
  have hlI : ∀ s ∈ Icc (0 : ℝ) 1, l s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨hl0 ▸ hmono.monotone hs.1, hl1 ▸ hmono.monotone hs.2⟩
  let D : Y.space → Y.space := fun y => G ((R y).1, l (R y).2)
  have hDΘ : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, D (Θ (p, s)) = G (p, l s) := fun p s hs => by
    simp only [D, hRΘ p s hs]
  obtain ⟨hs, hinj, hd, himg, htop, hbot, -⟩ := id hΘ
  obtain ⟨hs', hinj', hd', himg', htop', hbot', -⟩ := id hG
  have hreg : ∀ y ∈ region f, ∃ p, ∃ s ∈ Icc (0 : ℝ) 1, Θ (p, s) = y := fun y hy => by
    obtain ⟨⟨p, s⟩, ⟨-, hs⟩, e⟩ := himg.ge hy
    exact ⟨p, s, hs, e⟩
  have hΘreg : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, Θ (p, s) ∈ region f := fun p s hs =>
    himg.le (mem_image_of_mem Θ ⟨mem_univ p, hs⟩)
  have hsurj : ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, l s = t := fun t ht =>
    intermediate_value_Icc zero_le_one hl.continuous.continuousOn (by rwa [hl0, hl1])
  have hL : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞
      fun q : sphere (0 : E4) 1 × ℝ => (q.1, l q.2) :=
    contMDiff_fst.prodMk (hl.contMDiff.comp contMDiff_snd)
  have hLm : MapsTo (fun q : sphere (0 : E4) 1 × ℝ => (q.1, l q.2)) (univ ×ˢ Icc 0 1)
      (univ ×ˢ Icc 0 1) := fun q hq => ⟨mem_univ _, hlI _ hq.2⟩
  have hDs : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ D (region f) :=
    hs'.comp (hL.comp_contMDiffOn hR) fun y hy => by
      obtain ⟨p, s, hs, rfl⟩ := hreg y hy
      exact ⟨mem_univ _, by simpa only [hRΘ p s hs] using hlI s hs⟩
  have hDi : InjOn D (region f) := fun y hy z hz e => by
    obtain ⟨p, s, hs, rfl⟩ := hreg y hy
    obtain ⟨p', s', hs', rfl⟩ := hreg z hz
    rw [hDΘ p s hs, hDΘ p' s' hs'] at e
    have e' := hinj' ⟨mem_univ _, hlI s hs⟩ ⟨mem_univ _, hlI s' hs'⟩ e
    rw [Prod.mk.injEq] at e'
    rw [e'.1, hmono.injective e'.2]
  have hDd : ∀ y ∈ region f, Bijective (mfderivWithin (𝓡∂ 4) (𝓡∂ 4) D (region f) y) :=
    fun y hy => by
    obtain ⟨p, s, hsI, rfl⟩ := hreg y hy
    have hq : (p, s) ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Icc (0 : ℝ) 1 := ⟨mem_univ _, hsI⟩
    have hu : UniqueMDiffWithinAt ((𝓡 3).prod 𝓘(ℝ, ℝ))
        ((univ : Set (sphere (0 : E4) 1)) ×ˢ Icc (0 : ℝ) 1) (p, s) :=
      (uniqueMDiffOn_univ.prod (uniqueDiffOn_Icc (zero_lt_one' ℝ)).uniqueMDiffOn) _ hq
    have hLd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) l s (deriv l s • ContinuousLinearMap.id ℝ ℝ) :=
      ((hl.differentiable (by simp) s).hasDerivAt.hasFDerivAt.congr_fderiv
        (by ext; simp)).hasMFDerivAt
    have hLd' := HasMFDerivAt.prodMap (p := (p, s)) (hasMFDerivAt_id (I := 𝓡 3) p) hLd
    rw [mfderiv_id, hLd.mfderiv] at hLd'
    have e₁ := (((hDs _ hy).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp (p, s)
      ((hs _ hq).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
        fun q hq => hΘreg q.1 q.2 hq.2)
    have e₂ := ((hs' _ (hLm hq)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp (p, s)
      hLd'.hasMFDerivWithinAt hLm
    have e := congrArg DFunLike.coe (hu.eq e₁ (e₂.congr_mono
      (fun q hq => hDΘ q.1 q.2 hq.2) (hDΘ p s hsI) Subset.rfl))
    refine (Bijective.of_comp_iff _ (hd _ hq)).1 ((congrArg Bijective e).mpr
      ((hd' _ (hLm hq)).comp (bijective_id.prodMap (g := fun x : ℝ => deriv l s * x) ?_)))
    exact ⟨fun x y e => mul_left_cancel₀ (hl' s).ne' e,
      fun y => ⟨(deriv l s)⁻¹ * y, mul_inv_cancel_left₀ (hl' s).ne' y⟩⟩
  have hDc : D '' f.surface.carrier = h.surface.carrier := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨p, s, hsI, rfl⟩ := hreg z (f.surface_subset' hz)
      rw [hDΘ p s hsI]
      exact (hS p s hsI).1 hz
    · intro hy
      obtain ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ := himg'.ge (h.surface_subset' hy)
      obtain ⟨s, hsI, rfl⟩ := hsurj t ht
      exact ⟨_, (hS p s hsI).2 hy, hDΘ p s hsI⟩
  obtain ⟨O, hO, hOJ⟩ := continuousOn_iff'.1 (continuous_snd.comp_continuousOn hR.continuousOn) J hJ
  have hmem : ∀ p, ∀ s ∈ J ∩ Icc (0 : ℝ) 1, Θ (p, s) ∈ O ∩ region f := fun p s hs =>
    hOJ.le ⟨by rw [mem_preimage, comp_apply, hRΘ p s hs.2]; exact hs.1, hΘreg p s hs.2⟩
  have hO' : ∀ w ∈ O ∩ region f, D w = Ξ w := fun w hw => by
    obtain ⟨q, r, hr, rfl⟩ := hreg w hw.2
    have h := (hOJ.ge hw).1
    rw [mem_preimage, comp_apply, hRΘ q r hr] at h
    rw [hDΘ q r hr, hE q r ⟨h, hr⟩]
  refine ⟨D, O, ⟨hDs, hDi, hDd, ?_, fun y hy => ?_, fun x hx => ?_, hDc, ?_⟩, hDΘ, hO,
    fun p s hs => (hmem p s hs).1, hO'⟩
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨p, s, hsI, rfl⟩ := hreg y hy
      rw [hDΘ p s hsI]
      exact himg'.le (mem_image_of_mem G ⟨mem_univ p, hlI s hsI⟩)
    · obtain ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ := himg'.ge hy
      obtain ⟨s, hsI, rfl⟩ := hsurj t ht
      exact ⟨_, hΘreg p s hsI, hDΘ p s hsI⟩
  · obtain ⟨p, rfl⟩ := htop.2.2.1.ge hy
    simp only [hDΘ p 1 ⟨zero_le_one, le_rfl⟩, hl1, h1]
  · obtain ⟨⟨p, t⟩, ⟨-, ht⟩, e⟩ := hbot.ge (mem_image_of_mem _ hx)
    obtain rfl : t = 0 := ht
    rw [← e, hDΘ p 0 ⟨le_rfl, zero_le_one⟩, hl0, h0 p x hx e]
  -- the positive bases
  obtain ⟨T, hTc, hTf⟩ := exists_orientedSurface_image (A := region f) f.surface f.surface_subset'
    hDs hDi fun y hy => (hDd y hy).1
  have hdP : ∀ P : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space, ∀ y,
      Injective (mfderiv (𝓡∂ 4) (𝓡 4) (coord P) y) := fun P y => (bijective_mfderiv_coord P y).1
  obtain ⟨P, -⟩ := exists_nested_diffeomorph f
  rw [← hTf]
  refine ((injective_tangentMap_coord P).prodMap (injective_tangentMap_coord P)).image_injective
    (FloerLinks.LinkedBall.frames_eq_of_common
      (S := T.mapImmersion (coord P) (contMDiff_coord P) (injective_coord P) (hdP P))
      (S' := h.surface.mapImmersion (coord P) (contMDiff_coord P) (injective_coord P) (hdP P))
      (congrArg (coord P '' ·) (hTc.trans hDc)) ?_)
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, rfl⟩ := hTc.le hy
  obtain ⟨p, s, hsI, rfl⟩ := hreg z (f.surface_subset' hz)
  obtain ⟨s', ⟨hs'J, hs'I⟩, hseg⟩ := hc p s hsI hz
  have hsub : uIcc s s' ⊆ Icc 0 1 := uIcc_subset_Icc hsI hs'I
  refine ⟨(fun r => coord P (D (Θ (p, r)))) '' uIcc s s', ?_, ?_, ⟨s, left_mem_uIcc, rfl⟩, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨_, hTc.ge ⟨_, hseg r hr, rfl⟩, rfl⟩
  · refine isPreconnected_uIcc.image _ ((contMDiff_coord P).continuous.comp_continuousOn
      (hDs.continuousOn.comp (hs.continuousOn.comp (by fun_prop) fun r hr => ?_) fun r hr => ?_))
    · exact ⟨mem_univ _, hsub hr⟩
    · exact hΘreg p r (hsub hr)
  obtain ⟨q, hq, hqz⟩ := (FurtherNotions.RadialUnits.carrier_eq_image_frames f.surface).le
    (hseg s' right_mem_uIcc)
  have hqO : q.1.proj ∈ O ∩ region f := mem_of_eq_of_mem hqz (hmem p s' ⟨hs'J, hs'I⟩)
  have hq' : Prod.map (tangentMapWithin (𝓡∂ 4) (𝓡∂ 4) D (region f))
      (tangentMapWithin (𝓡∂ 4) (𝓡∂ 4) D (region f)) q =
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) Ξ) (tangentMap (𝓡∂ 4) (𝓡∂ 4) Ξ) q :=
    Prod.ext (tangentMapWithin_eq_of_eqOn hΞ hO hO' hqO) (tangentMapWithin_eq_of_eqOn hΞ hO hO'
      ((FloerLinks.LinkedBall.UnitCoordinates.proj_eq_of_mem_frames hq).2 ▸ hqO))
  refine ⟨_, mem_image_of_mem _ (hTf.ge (mem_image_of_mem _ hq)),
    mem_image_of_mem _ (hq' ▸ hF (mem_image_of_mem _ hq)), s', right_mem_uIcc, ?_⟩
  exact congrArg (fun w => coord P (D w)) hqz.symm

end AdditionalLemmas.LinkedBalls

end

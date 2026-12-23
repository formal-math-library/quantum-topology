/-
Thickened discs in four-space as immersed discs of a domain of four-space.
-/
import Canon.Lemmas.DiscEmbedding.NormalThickening
import Canon.Lemmas.Manifold.Subdomain

/-!
# Thickened discs in domains of four-space

A normal thickening whose core has an embedded circle and transverse double points makes the core
a generic immersion: transversality to the boundary follows, the fibres over the circle staying
in the boundary.  A smooth map of `D × ℝ²` into a domain of `ℝ⁴` with bijective differential,
taking exactly the points over the circle to the boundary, is such a thickening.

## Main results

* `DiscEmbedding.isGenericDiscImmersion_of_isNormalThickening`: the core is generic.
* `DiscEmbedding.exists_discImmersion_of_subdomain`: discs in domains of four-space.
-/

open Set Metric Function Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- The closed disc has unique differentials. -/
theorem uniqueDiffOn_unitDisc : UniqueDiffOn ℝ unitDisc :=
  uniqueDiffOn_convex (convex_closedBall 0 1)
    (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)

/-- **The core of a normal thickening.**  If the circle of the core is embedded and the open core
has only transverse double points, the core is a generic immersion. -/
theorem isGenericDiscImmersion_of_isNormalThickening {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] {f : Plane → M}
    {F : Plane × Plane → M} (hF : IsNormalThickening f F) (hinj : InjOn f (sphere 0 1))
    (hdouble : HasTransverseDoublePointsOn (𝓡 2) f (ball 0 1)) : IsGenericDiscImmersion f := by
  have hFs : ContMDiffOn 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) ∞ F (unitDisc ×ˢ univ) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hF.contMDiffOn
  have hFb : ∀ x ∈ unitDisc, Bijective
      (mfderivWithin 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) F (unitDisc ×ˢ univ) (x, 0)) := fun x hx => by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hF.bijective_mfderivWithin x hx 0
  have hι : ContMDiff (𝓡 2) 𝓘(ℝ, Plane × Plane) ∞ fun x : Plane => (x, (0 : Plane)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hfs : ContMDiffOn (𝓡 2) (𝓡∂ 4) ∞ f unitDisc :=
    (hFs.comp hι.contMDiffOn fun x hx => ⟨hx, mem_univ _⟩).congr fun x hx =>
      (hF.apply_zero x hx).symm
  have hu := uniqueDiffOn_unitDisc
  -- the differential of the core
  have hd : ∀ x ∈ unitDisc, mfderivWithin (𝓡 2) (𝓡∂ 4) f unitDisc x =
      (mfderivWithin 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) F (unitDisc ×ˢ univ) (x, 0)).comp
        (ContinuousLinearMap.inl ℝ Plane Plane) := fun x hx => by
    have h1 := ((hFs (x, 0) ⟨hx, mem_univ _⟩).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt
    have h2 : HasMFDerivWithinAt (𝓡 2) 𝓘(ℝ, Plane × Plane) (fun y : Plane => (y, (0 : Plane)))
        unitDisc x (ContinuousLinearMap.inl ℝ Plane Plane) :=
      (hasFDerivAt_prodMk_left x (0 : Plane)).hasMFDerivAt.hasMFDerivWithinAt
    exact ((h1.comp x h2 fun y hy => mk_mem_prod hy (mem_univ _)).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun y hy => (hF.apply_zero y hy).symm)
      (hF.apply_zero x hx).symm).mfderivWithin
        (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hu x hx))
  refine ⟨hfs, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, hinj, hdouble⟩
  · rw [hd x hx]
    exact (hFb x hx).1.comp fun v w h => congrArg Prod.fst h
  · rw [← hF.apply_zero x hx]
    exact hF.mem_boundary_iff x hx 0
  -- transversality to the boundary
  have hxD : x ∈ unitDisc := sphere_subset_closedBall hx
  have hxm : (x, (0 : Plane)) ∈ unitDisc ×ˢ (univ : Set Plane) := ⟨hxD, mem_univ _⟩
  set φ := extChartAt (𝓡∂ 4) (f x) with hφ
  have hsrc : F (x, 0) ∈ φ.source := by
    rw [hF.apply_zero x hxD]; exact mem_extChartAt_source _
  set L := mfderivWithin 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) F (unitDisc ×ˢ univ) (x, 0) with hL
  have hchart : ∀ v, fderivWithin ℝ (fun q => φ (F q)) (unitDisc ×ˢ univ) (x, 0) v =
      (show FourSpace from L v) := fun v => by
    have h : mfderivWithin 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) F (unitDisc ×ˢ univ) (x, 0) =
        fderivWithin ℝ (fun q => φ (F q)) (unitDisc ×ˢ univ) (x, 0) := by
      rw [((hFs _ hxm).mdifferentiableWithinAt (by simp)).mfderivWithin]
      simp [writtenInExtChartAt, hF.apply_zero x hxD, hφ, comp_def, chartAt_self_eq]
      rfl
    rw [hL, h]
    rfl
  -- the fibre over the point stays in the boundary
  have hfib : ∀ b : Plane, (show FourSpace from L (0, b)) 0 = 0 := fun b => by
    obtain ⟨hψ, -⟩ := contDiffWithinAt_fderivWithin_extChartAt hFs uniqueDiffOn_disc_prod hxm hsrc
    have hline : HasDerivAt (fun s : ℝ => (x, s • b)) ((0 : Plane), b) 0 := by
      have h : HasDerivAt (fun s : ℝ => (x, s • b)) ((0 : Plane), (1 : ℝ) • b) 0 :=
        (hasDerivAt_const (0 : ℝ) x).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const b)
      simpa using h
    have hψd : HasDerivWithinAt (fun s : ℝ => φ (F (x, s • b)))
        (fderivWithin ℝ (fun q => φ (F q)) (unitDisc ×ˢ univ) (x, 0) (0, b)) univ 0 :=
      (hψ.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (0 : ℝ)
        hline.hasDerivWithinAt (fun s _ => mk_mem_prod hxD (mem_univ _)) (by simp)
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivWithinAt_univ.1 hψd)
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), φ (F (x, s • b)) 0 = 0 := by
      have hc : Continuous fun s : ℝ => F (x, s • b) :=
        hFs.continuousOn.comp_continuous (by fun_prop) fun s => mk_mem_prod hxD (mem_univ _)
      filter_upwards [hc.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (f x)).mem_nhds (show F (x, (0 : ℝ) • b) ∈ φ.source by
          rwa [zero_smul]))] with s hs
      exact (mem_boundary_iff_extChartAt_eq_zero hs).1 ((hF.mem_boundary_iff x hxD _).2 hx)
    have hz := h0.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [hev] with s hs using by simpa [Function.comp_apply] using hs))
    simpa [hchart] using hz
  obtain ⟨⟨a, b⟩, hab⟩ := (hFb x hxD).2 (EuclideanSpace.single 0 1 : FourSpace)
  refine ⟨a, fun h0 => ?_⟩
  rw [hd x hxD] at h0
  have hsplit : L (a, b) = L (a, 0) + L (0, b) :=
    (congrArg L (show ((a, b) : Plane × Plane) = (a, 0) + (0, b) by simp)).trans
      (L.map_add (a, 0) (0, b))
  have h1 := congrArg (fun v : FourSpace => v 0) (hsplit.symm.trans hab)
  have h2 : (show FourSpace from L (a, 0)) 0 + (show FourSpace from L (0, b)) 0 = 1 :=
    h1.trans (by simp)
  rw [hfib b, add_zero, show (show FourSpace from L (a, 0)) 0 = 0 from h0] at h2
  exact zero_ne_one h2

/-- **Discs in domains of four-space.**  A smooth map of `D × ℝ²` into a domain `K` of four-space
with bijective differential, taking exactly the points over the circle to the boundary of `K`,
whose core has embedded circle and transverse double points, is a generic immersion of the disc
in `K` with a normal thickening. -/
theorem exists_discImmersion_of_subdomain {K : Set FourSpace}
    (h : ∀ x : K, ∃ c : SubdomainChart 4 K, (x : FourSpace) ∈ c.toFlat.source)
    {F : Plane × Plane → FourSpace} (hF : ContDiff ℝ ∞ F)
    (hbij : ∀ x ∈ unitDisc, ∀ v, Bijective (fderiv ℝ F (x, v)))
    (hmem : ∀ x ∈ unitDisc, ∀ v, F (x, v) ∈ K)
    (hbdry : letI := SubdomainChart.chartedSpace h
      ∀ x (hx : x ∈ unitDisc) v,
        (⟨F (x, v), hmem x hx v⟩ : K) ∈ (𝓡∂ 4).boundary K ↔ x ∈ sphere 0 1)
    (hinj : InjOn (fun p => F (p, 0)) (sphere 0 1))
    (henc : ∀ y, (ball (0 : Plane) 1 ∩ (fun p => F (p, 0)) ⁻¹' {y}).encard ≤ 2)
    (hdouble : ∀ x ∈ ball (0 : Plane) 1, ∀ y ∈ ball (0 : Plane) 1, x ≠ y →
      F (x, 0) = F (y, 0) → Surjective fun w : Plane × Plane =>
        fderiv ℝ (fun p => F (p, 0)) x w.1 - fderiv ℝ (fun p => F (p, 0)) y w.2) :
    letI := SubdomainChart.chartedSpace h
    letI := SubdomainChart.isManifold h
    ∃ (f : Plane → K) (G : Plane × Plane → K),
      IsGenericDiscImmersion f ∧ IsNormalThickening f G ∧
        ∀ x ∈ unitDisc, ∀ v, (G (x, v) : FourSpace) = F (x, v) := by
  classical
  let _ := SubdomainChart.chartedSpace h
  have := SubdomainChart.isManifold h
  let G : Plane × Plane → K := fun q =>
    if hq : q.1 ∈ unitDisc then ⟨F q, hmem q.1 hq q.2⟩
    else ⟨F (0, 0), hmem 0 (mem_closedBall_self zero_le_one) 0⟩
  have hGF : ∀ x ∈ unitDisc, ∀ v, (G (x, v) : FourSpace) = F (x, v) := fun x hx v => by
    simp only [G, dif_pos hx]
  have hval : EqOn (fun q => (G q : FourSpace)) F (unitDisc ×ˢ univ) := fun q hq =>
    hGF q.1 hq.1 q.2
  have hGs : ContMDiffOn 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) ∞ G (unitDisc ×ˢ univ) := fun q hq =>
    SubdomainChart.contMDiffWithinAt_of_comp_val h ((hF.contMDiff.contMDiffOn q hq).congr
      (fun z hz => hval hz) (hval hq))
  have hval' : ∀ z, MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, FourSpace) (Subtype.val : K → FourSpace) z :=
    fun z => (SubdomainChart.contMDiff_val h z).mdifferentiableAt (by simp)
  have hN : IsNormalThickening (fun x => G (x, 0)) G := by
    refine ⟨?_, fun x hx v => ?_, fun x _ => rfl, fun x hx v => ?_⟩
    · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hGs
    · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      have hq : (x, v) ∈ unitDisc ×ˢ (univ : Set Plane) := ⟨hx, mem_univ _⟩
      have hu := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_disc_prod _ hq)
      have hc := ((hval' (G (x, v))).hasMFDerivAt.comp_hasMFDerivWithinAt (x, v)
        ((hGs _ hq).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt).mfderivWithin hu
      have hF' : HasMFDerivWithinAt 𝓘(ℝ, Plane × Plane) 𝓘(ℝ, FourSpace)
          ((Subtype.val : K → FourSpace) ∘ G) (unitDisc ×ˢ univ) (x, v) (fderiv ℝ F (x, v)) :=
        ((hF.differentiable (by simp) (x, v)).hasFDerivAt.hasFDerivWithinAt.congr
          (fun z hz => hval hz) (hval hq)).hasMFDerivWithinAt
      rw [hF'.mfderivWithin hu] at hc
      have hv := SubdomainChart.bijective_mfderiv_val h (G (x, v))
      have hb := hbij x hx v
      have hb' : Bijective (⇑(mfderiv (𝓡∂ 4) 𝓘(ℝ, FourSpace) (Subtype.val : K → FourSpace)
          (G (x, v))) ∘ ⇑(mfderivWithin 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) G (unitDisc ×ˢ univ)
            (x, v))) := by
        rw [← ContinuousLinearMap.coe_comp, ← hc]
        exact hb
      exact (Bijective.of_comp_iff' hv _).1 hb'
    · have h2 := hbdry x hx v
      simp only [G, dif_pos hx]
      exact h2
  have hopen : ∀ x ∈ ball (0 : Plane) 1,
      (fun p => (G (p, 0) : FourSpace)) =ᶠ[𝓝 x] fun p => F (p, 0) := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds hx] with p hp using hGF p (ball_subset_closedBall hp) 0
  refine ⟨_, G, isGenericDiscImmersion_of_isNormalThickening hN ?_ ⟨fun p => ?_, ?_⟩, hN, hGF⟩
  · intro x hx y hy he
    refine hinj hx hy ?_
    have := congrArg Subtype.val he
    rwa [hGF x (sphere_subset_closedBall hx), hGF y (sphere_subset_closedBall hy)] at this
  · refine le_trans (encard_le_encard fun z hz => ?_) (henc p)
    exact ⟨hz.1, (hGF z (ball_subset_closedBall hz.1) 0).symm.trans (congrArg Subtype.val hz.2)⟩
  intro x hx y hy hne he
  have he' : G (x, 0) = G (y, 0) := he
  have hsur := hdouble x hx y hy hne (by
    rw [← hGF x (ball_subset_closedBall hx) 0, ← hGF y (ball_subset_closedBall hy) 0, he'])
  have hd : ∀ z ∈ ball (0 : Plane) 1, ∀ w,
      mfderiv (𝓡∂ 4) 𝓘(ℝ, FourSpace) (Subtype.val : K → FourSpace) (G (z, 0))
        (mfderiv (𝓡 2) (𝓡∂ 4) (fun p => G (p, 0)) z w) = fderiv ℝ (fun p => F (p, 0)) z w := by
    intro z hz w
    have hdz : MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fun p => G (p, 0)) z :=
      ((hGs.comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
        fun p hp => ⟨hp, mem_univ _⟩).contMDiffAt
          (closedBall_mem_nhds_of_mem hz)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp (g := (Subtype.val : K → FourSpace)) z (hval' _) hdz
    rw [show ((Subtype.val : K → FourSpace) ∘ fun p => G (p, 0)) =
        (fun p => (G (p, 0) : FourSpace)) from rfl, (hopen z hz).mfderiv_eq,
      mfderiv_eq_fderiv] at h1
    exact (congrArg (fun L => L w) h1).symm
  intro v
  set D : K → FourSpace →L[ℝ] FourSpace := fun z =>
    mfderiv (𝓡∂ 4) 𝓘(ℝ, FourSpace) (Subtype.val : K → FourSpace) z with hD
  set A : Plane → Plane →L[ℝ] FourSpace := fun z =>
    mfderiv (𝓡 2) (𝓡∂ 4) (fun p => G (p, 0)) z with hA
  have hDA : ∀ z ∈ ball (0 : Plane) 1, ∀ w, D (G (z, 0)) (A z w) = fderiv ℝ (fun p => F (p, 0)) z w :=
    hd
  obtain ⟨⟨w, w'⟩, hw⟩ := hsur (D (G (x, 0)) v)
  simp only at hw
  refine ⟨(w, -w'), (SubdomainChart.bijective_mfderiv_val h (G (x, 0))).1 ?_⟩
  show D (G (x, 0)) (A x w + A y (-w')) = D (G (x, 0)) v
  rw [map_add, hDA x hx, he', hDA y hy, ← he', ← hw, map_neg, sub_eq_add_neg]

end DiscEmbedding

/-
The counts sorted by sheets do not change under regular homotopies.
-/
import Canon.Lemmas.DiscEmbedding.Dual.SheetLift
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.FrontEndCounts
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.Covering.FiniteCoveringManifold

/-!
# The sheet counts under regular homotopies

Let `p : E → M` be a quotient covering by `G`.  A motion of a thickened disc lifts with any lift
of the disc, and the lift of the end is the one agreeing with it on the rim; a homotopy of a
sphere lifts too.  So on every sheet the count of a disc with a sphere, or with a disc whose
lifted rim stays away, does not change, and neither does the count of a disc with itself on the
sheet `1`.

## Main results

* `DiscEmbedding.IsDiscMotion.exists_lift`: the lifted motion.
* `DiscEmbedding.IsDiscMotion.sheetNumber_sphere_eq`: a disc and a sphere.
* `DiscEmbedding.IsDiscMotion.sheetNumber_disc_eq`: two discs.
* `DiscEmbedding.IsDiscMotion.sheetNumber_self_eq`: one disc on the sheet `1`.
-/

open OpenPartialHomeomorph (univUnitBall)
open Manifold.Orientation (euclidean)
open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

section Charted

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  {E : Type*} [TopologicalSpace E] [ChartedSpace (EuclideanHalfSpace 4) E]
  [IsManifold (𝓡∂ 4) ∞ E] {p : E → M}
  {f f' : Plane → M} {H : ℝ × Plane → M} {K : Set Plane}

omit [IsManifold (𝓡∂ 4) ∞ E] in
/-- **A motion lifts** with any lift of the disc. -/
theorem IsDiscMotion.exists_lift (hp : IsCoveringMap p)
    (hd : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ p) (h : IsDiscMotion f f' H K)
    {fl : Plane → E} (hfl : ContinuousOn fl (closedBall 0 1))
    (hf : ∀ x ∈ closedBall (0 : Plane) 1, p (fl x) = f x) {fl' : Plane → E}
    (hfl' : ContinuousOn fl' (closedBall 0 1))
    (hf' : ∀ x ∈ closedBall (0 : Plane) 1, p (fl' x) = f' x)
    (hrim : ∀ x ∈ Metric.sphere (0 : Plane) 1, fl' x = fl x) :
    ∃ (e e' : Plane → E) (Hl : ℝ × Plane → E), IsDiscMotion e e' Hl K ∧
      EqOn e fl (closedBall 0 1) ∧ EqOn e' fl' (closedBall 0 1) := by
  classical
  obtain ⟨ρ, hρ, hρmem, hρeq⟩ := exists_retraction_closedBall
  obtain ⟨L, hLc, hL, hL0⟩ := exists_continuous_lift hp
    (Φ := fun q : ℝ × Plane => H (q.1, ρ q.2))
    (h.continuousOn.comp_continuous (continuous_fst.prodMk (hρ.comp continuous_snd))
      fun q => ⟨mem_univ _, hρmem _⟩)
    (fl := fun x => fl (ρ x)) (hfl.comp_continuous hρ hρmem) fun x => by
      rw [hf _ (hρmem x), h.zero]
  set Hl : ℝ × Plane → E := fun q => if q.2 ∈ closedBall (0 : Plane) 1 then L q else fl q.2
    with hHl
  have hval : ∀ t, ∀ x ∈ closedBall (0 : Plane) 1, Hl (t, x) = L (t, x) := fun t x hx =>
    if_pos (show (t, x).2 ∈ closedBall (0 : Plane) 1 from hx)
  have hlift : ∀ t, ∀ x ∈ closedBall (0 : Plane) 1, p (Hl (t, x)) = H (t, x) := fun t x hx => by
    rw [hval t x hx, hL, hρeq x hx]
  have h0 : ∀ x, Hl (0, x) = fl x := fun x => by
    by_cases hx : x ∈ closedBall (0 : Plane) 1
    · rw [hval 0 x hx, hL0, hρeq x hx]
    · exact if_neg hx
  have hfix : ∀ t, ∀ x ∉ K, Hl (t, x) = fl x := fun t x hxK => by
    by_cases hx : x ∈ closedBall (0 : Plane) 1
    · rw [← h0 x, hval t x hx, hval 0 x hx]
      exact hp.const_of_comp (g := fun s : ℝ => L (s, x)) (hLc.comp (by fun_prop))
        (fun s s' => by rw [hL, hL, hρeq x hx, h.fixed s x hxK, h.fixed s' x hxK]) t 0
    · exact if_neg hx
  have hHc : ∀ t : ℝ, ContinuousOn (fun x => Hl (t, x)) (closedBall 0 1) := fun t =>
    (hLc.comp (continuous_const.prodMk continuous_id)).continuousOn.congr fun x hx => hval t x hx
  have hne : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Plane) ∈ Metric.sphere (0 : Plane) 1 :=
    mem_sphere_zero_iff_norm.2 (by simp)
  refine ⟨fl, fun x => Hl (1, x), Hl,
    ⟨h.isCompact, h.subset_ball, ?_, h0, fun _ => rfl, hfix, fun t x hx hb => ?_⟩,
    fun x _ => rfl, ?_⟩
  · intro q hq
    refine contMDiffWithinAt_lift hd ?_ (h.contMDiffOn q hq)
      (fun y hy => hlift y.1 y.2 hy.2) hq
    exact (hLc.continuousOn.congr fun y hy => hval y.1 y.2 hy.2) q hq
  · exact h.mem_sphere t x hx (hlift t x hx ▸ (mem_boundary_lift_iff hd).1 hb)
  · refine hp.eqOn_of_comp_eqOn (convex_closedBall (0 : Plane) 1).isPreconnected (hHc 1) hfl'
      (fun x hx => ?_) (sphere_subset_closedBall hne) ?_
    · exact ((hlift 1 x hx).trans (h.one x)).trans (hf' x hx).symm
    · exact (hfix 1 _ fun hK => (mem_ball.1 (h.subset_ball hK)).ne (Metric.mem_sphere.1 hne)).trans
        (hrim _ hne).symm

omit [ChartedSpace (EuclideanHalfSpace 4) M] in
/-- Lifts of two thickenings which differ near the rim by a rescaling of the fibres differ by
it there, if their cores agree on the rim. -/
theorem eq_near_rim (hp : IsCoveringMap p) {F F' : Plane × Plane → M} {φ φ' : Plane → E}
    {Fl Fl' : Plane × Plane → E} (hFl : Manifold.IsNormalThickening φ Fl)
    (hFl' : Manifold.IsNormalThickening φ' Fl')
    (hF : ∀ x ∈ closedBall (0 : Plane) 1, ∀ v, p (Fl (x, v)) = F (x, v))
    (hF' : ∀ x ∈ closedBall (0 : Plane) 1, ∀ v, p (Fl' (x, v)) = F' (x, v))
    {σ : Plane → Plane} (hσ : Continuous σ) (hσ0 : σ 0 = 0)
    (hrim : ∀ x ∈ Metric.sphere (0 : Plane) 1, φ' x = φ x) {δ : ℝ}
    (hnear : ∀ x : Plane, 1 - min δ 1 ≤ ‖x‖ → ‖x‖ ≤ 1 → ∀ v, F' (x, v) = F (x, σ v))
    {y : Plane} (hy : 1 - min δ 1 ≤ ‖y‖) (hy1 : ‖y‖ ≤ 1) (v : Plane) :
    Fl' (y, v) = Fl (y, σ v) := by
  -- the ray from the rim to `y`
  obtain ⟨u, hu, hyu⟩ : ∃ u : Plane, ‖u‖ = 1 ∧ y = ‖y‖ • u := by
    rcases eq_or_ne y 0 with rfl | h0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp⟩
    · exact ⟨‖y‖⁻¹ • y, norm_smul_inv_norm h0, (smul_inv_smul₀ (norm_ne_zero_iff.2 h0) y).symm⟩
  have hcont : Continuous fun t : ℝ => t • u := continuous_id.smul continuous_const
  have hmem : ∀ t ∈ Icc ‖y‖ 1, t • u ∈ closedBall (0 : Plane) 1 ∧
      1 - min δ 1 ≤ ‖t • u‖ ∧ ‖t • u‖ ≤ 1 := fun t ht => by
    have hn : ‖t • u‖ = t := by
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg ((norm_nonneg y).trans ht.1)]
    exact ⟨mem_closedBall_zero_iff.2 (hn.le.trans ht.2), hn.symm ▸ hy.trans ht.1,
      hn.le.trans ht.2⟩
  have hu1 : u ∈ closedBall (0 : Plane) 1 := mem_closedBall_zero_iff.2 hu.le
  have key : Fl' (u, v) = Fl (u, σ v) := by
    refine hp.eqOn_of_comp_eqOn (s := univ) isPreconnected_univ
      (g₁ := fun w : Plane => Fl' (u, w)) (g₂ := fun w => Fl (u, σ w))
      (hFl'.contMDiffOn.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun w _ => ⟨hu1, mem_univ _⟩)
      (hFl.contMDiffOn.continuousOn.comp (continuous_const.prodMk hσ).continuousOn
        fun w _ => ⟨hu1, mem_univ _⟩) (fun w _ => ?_) (mem_univ 0) ?_ (mem_univ v)
    · show p (Fl' (u, w)) = p (Fl (u, σ w))
      rw [hF' u hu1, hF u hu1, hnear u (by rw [hu]; linarith [min_le_right δ 1, norm_nonneg y])
        hu.le w]
    · show Fl' (u, 0) = Fl (u, σ 0)
      rw [hσ0, hFl.apply_zero u hu1, hFl'.apply_zero u hu1,
        hrim u (mem_sphere_zero_iff_norm.2 hu)]
  have h := hp.eqOn_of_comp_eqOn (isPreconnected_Icc (a := ‖y‖) (b := 1))
    (g₁ := fun t => Fl' (t • u, v)) (g₂ := fun t => Fl (t • u, σ v))
    (hFl'.contMDiffOn.continuousOn.comp (hcont.prodMk continuous_const).continuousOn
      fun t ht => ⟨(hmem t ht).1, mem_univ _⟩)
    (hFl.contMDiffOn.continuousOn.comp (hcont.prodMk continuous_const).continuousOn
      fun t ht => ⟨(hmem t ht).1, mem_univ _⟩)
    (fun t ht => ?_) (a := 1) ⟨hy1, le_rfl⟩ (by simpa using key)
  · have := h (left_mem_Icc.2 hy1)
    simpa [← hyu] using this
  · show p (Fl' (t • u, v)) = p (Fl (t • u, σ v))
    rw [hF' _ (hmem t ht).1, hF _ (hmem t ht).1, hnear _ (hmem t ht).2.1 (hmem t ht).2.2]

end Charted

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {E : Type*} [TopologicalSpace E] {p : E → M}
  {G : Type*} [Group G] [MulAction G E]
  {f f' : Plane → M} {H : ℝ × Plane → M} {K : Set Plane}
  {fl fl' : Plane → E}

/-- **A disc and a sphere keep their count on every sheet.** -/
theorem IsDiscMotion.sheetNumber_sphere_eq (hp : IsQuotientCoveringMap p G)
    (h : IsDiscMotion f f' H K) {F F' : Plane × Plane → M}
    (hF : Manifold.IsNormalThickening f F) (hF' : Manifold.IsNormalThickening f' F')
    (hfl : ContinuousOn fl (closedBall 0 1))
    (hf : ∀ x ∈ closedBall (0 : Plane) 1, p (fl x) = f x)
    (hfl' : ContinuousOn fl' (closedBall 0 1))
    (hf' : ∀ x ∈ closedBall (0 : Plane) 1, p (fl' x) = f' x)
    (hrim : ∀ x ∈ Metric.sphere (0 : Plane) 1, fl' x = fl x)
    {T : TwoSphere × Plane → M} (hT : IsSphereTube T)
    {Hg : ℝ × TwoSphere → M} (hHg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 4) ∞ Hg)
    (hg₀ : ∀ b, Hg (0, b) = T (b, 0)) (hint : ∀ q, Hg q ∈ (𝓡∂ 4).interior M)
    {Hgl : ℝ × TwoSphere → E} (hgl : Continuous Hgl) (hg : ∀ q, p (Hgl q) = Hg q)
    (o : Manifold.Orientation (𝓡∂ 4) M) (x : G)
    (htr₀ : ∀ a b, fl (univUnitBall a) = x • Hgl (0, b) → Surjective
        (Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4)
      (f ∘ univUnitBall) (fun b => Hg (0, b)) a b))
    (htr₁ : ∀ a b, fl' (univUnitBall a) = x • Hgl (1, b) → Surjective
        (Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4)
      (f' ∘ univUnitBall) (fun b => Hg (1, b)) a b)) :
    sheetNumber (euclidean 2) (Manifold.sphereOrientation 2) o (f ∘ univUnitBall)
        (fun b => Hg (0, b)) (fl ∘ univUnitBall) (fun b => Hgl (0, b)) x =
      sheetNumber (euclidean 2) (Manifold.sphereOrientation 2) o (f' ∘ univUnitBall)
          (fun b => Hg (1, b)) (fl' ∘ univUnitBall) (fun b => Hgl (1, b)) x := by
  have hloc := hp.isCoveringMap.isLocalHomeomorph
  let _ : ChartedSpace (EuclideanHalfSpace 4) E := hloc.pullbackChartedSpace
  have := hloc.isManifold_pullbackChartedSpace (𝓡∂ 4) ∞
  have := hp.isCoveringMap.t2Space
  have hd := hloc.isLocalDiffeomorph_pullbackChartedSpace (𝓡∂ 4) ∞
  have hc : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 p := hd.contMDiff.of_le (by simp)
  have hb := IsLocalDiffeomorph.bijective_mfderiv hd
  obtain ⟨e, e', Hl, hm, hee, hee'⟩ := h.exists_lift hp.isCoveringMap hd hfl hf hfl' hf' hrim
  obtain ⟨Fl', hFl', -⟩ := exists_lift_thickening_of_lift hp.isCoveringMap hd hF'
    (hfl'.congr hee') fun y hy => by rw [hee' hy]; exact hf' y hy
  have hcg : Continuous fun b => x • Hgl (0, b) :=
    (hp.continuous_const_smul x).comp (hgl.comp (continuous_const.prodMk continuous_id))
  obtain ⟨Tl, hTl, hTl0, -⟩ := exists_lift_sphereTube hp.isCoveringMap hd hT hcg fun b => by
    rw [hp.map_smul, hg, hg₀]
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 4) ∞ fun q => x • Hgl q :=
    (hd.contMDiff_comp_iff_left (f := fun q => x • Hgl q)
      ((hp.continuous_const_smul x).comp hgl)).1 (by
      rwa [show (p ∘ fun q => x • Hgl q) = Hg from funext fun q => (hp.map_smul x).trans (hg q)])
  have hU : ∀ a, univUnitBall a ∈ closedBall (0 : Plane) 1 := fun a =>
    ball_subset_closedBall (univUnitBall_mem_ball a)
  have hfd := mdifferentiableAt_smul_lift hp hd hF hfl hf
  have hfd' := mdifferentiableAt_smul_lift hp hd hF' hfl' hf'
  have hgd : ∀ (y : G) (t : ℝ) b, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fun b => y • Hgl (t, b)) b :=
    fun y t b => (((hd.contMDiff_comp_iff_left (f := fun b => y • Hgl (t, b))
      ((hp.continuous_const_smul y).comp
      (hgl.comp (continuous_const.prodMk continuous_id)))).1 (by
        rw [show (p ∘ fun b => y • Hgl (t, b)) = fun b => Hg (t, b) from
          funext fun b => (hp.map_smul y).trans (hg _)]
        exact hHg.comp (contMDiff_const.prodMk contMDiff_id))) b).mdifferentiableAt (by simp)
  have he0 : e ∘ univUnitBall = fl ∘ univUnitBall := funext fun a => hee (hU a)
  have he1 : e' ∘ univUnitBall = fl' ∘ univUnitBall := funext fun a => hee' (hU a)
  have hfd1 : ∀ a, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fl ∘ univUnitBall) a := fun a => by
    simpa only [one_smul] using! hfd 1 a
  have hfd1' : ∀ a, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fl' ∘ univUnitBall) a := fun a => by
    simpa only [one_smul] using! hfd' 1 a
  rw [sheetNumber_eq_intersectionNumber (f := f ∘ univUnitBall) (g := fun b => Hg (0, b)) hp hc hb o
      hfd1
      (fun y b => hgd y 0 b) (fun a => hf _ (hU a)) (fun b => hg _) x,
    sheetNumber_eq_intersectionNumber (f := f' ∘ univUnitBall) (g := fun b => Hg (1, b)) hp hc hb o
        hfd1'
      (fun y b => hgd y 1 b) (fun a => hf' _ (hU a)) (fun b => hg _) x, ← he0, ← he1]
  refine hm.intersectionNumber_sphere_eq hFl' hTl (Hg := fun q => x • Hgl q) hsm
    (fun b => (hTl0 b).symm) (fun q => ?_) _ ?_ ?_
  · rw [← ModelWithCorners.compl_boundary, mem_compl_iff, mem_boundary_lift_iff hd, hp.map_smul,
      hg, ← mem_compl_iff, ModelWithCorners.compl_boundary]
    exact hint q
  · intro a b hab
    rw [he0] at hab ⊢
    refine (surjective_sumDeriv_lift_iff (gl := fun b => x • Hgl (0, b)) hc hb hab
      (hfd1 a) (hgd x 0 b)).1 ?_
    rw [show p ∘ (fl ∘ univUnitBall) = f ∘ univUnitBall from funext fun a => hf _ (hU a),
      show (p ∘ fun b => x • Hgl (0, b)) = fun b => Hg (0, b) from
        funext fun b => (hp.map_smul x).trans (hg _)]
    exact htr₀ a b hab
  · intro a b hab
    rw [he1] at hab ⊢
    refine (surjective_sumDeriv_lift_iff (gl := fun b => x • Hgl (1, b)) hc hb hab
      (hfd1' a) (hgd x 1 b)).1 ?_
    rw [show p ∘ (fl' ∘ univUnitBall) = f' ∘ univUnitBall from funext fun a => hf' _ (hU a),
      show (p ∘ fun b => x • Hgl (1, b)) = fun b => Hg (1, b) from
        funext fun b => (hp.map_smul x).trans (hg _)]
    exact htr₁ a b hab

/-- **Two discs keep their count on every sheet** on which their lifted rims are disjoint. -/
theorem IsDiscMotion.sheetNumber_disc_eq (hp : IsQuotientCoveringMap p G)
    (h : IsDiscMotion f f' H K) {F F' : Plane × Plane → M}
    (hF : Manifold.IsNormalThickening f F) (hF' : Manifold.IsNormalThickening f' F')
    (hfl : ContinuousOn fl (closedBall 0 1))
    (hf : ∀ x ∈ closedBall (0 : Plane) 1, p (fl x) = f x)
    (hfl' : ContinuousOn fl' (closedBall 0 1))
    (hf' : ∀ x ∈ closedBall (0 : Plane) 1, p (fl' x) = f' x)
    (hrim : ∀ x ∈ Metric.sphere (0 : Plane) 1, fl' x = fl x)
    {e e' : Plane → M} {He : ℝ × Plane → M} {Ke : Set Plane} (he : IsDiscMotion e e' He Ke)
    {D D' : Plane × Plane → M} (hD : Manifold.IsNormalThickening e D)
    (hD' : Manifold.IsNormalThickening e' D') {el el' : Plane → E}
    (hel : ContinuousOn el (closedBall 0 1))
    (hel₀ : ∀ x ∈ closedBall (0 : Plane) 1, p (el x) = e x)
    (hel' : ContinuousOn el' (closedBall 0 1))
    (hel₁ : ∀ x ∈ closedBall (0 : Plane) 1, p (el' x) = e' x)
    (herim : ∀ x ∈ Metric.sphere (0 : Plane) 1, el' x = el x) (x : G)
    (hdisj : ∀ r ∈ Metric.sphere (0 : Plane) 1, ∀ r' ∈ Metric.sphere (0 : Plane) 1,
      fl r ≠ x • el r')
    (o : Manifold.Orientation (𝓡∂ 4) M)
    (htr₀ : ∀ a b, fl (univUnitBall a) = x • el (univUnitBall b) →
      Surjective (Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) (f ∘ univUnitBall) (e ∘ univUnitBall) a b))
    (htr₁ : ∀ a b, fl' (univUnitBall a) = x • el' (univUnitBall b) →
      Surjective (Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) (f' ∘ univUnitBall) (e' ∘ univUnitBall) a b))
          :
    sheetNumber (euclidean 2) (euclidean 2) o (f ∘ univUnitBall) (e ∘ univUnitBall)
        (fl ∘ univUnitBall) (el ∘ univUnitBall) x =
      sheetNumber (euclidean 2) (euclidean 2) o (f' ∘ univUnitBall) (e' ∘ univUnitBall)
          (fl' ∘ univUnitBall) (el' ∘ univUnitBall) x := by
  have hloc := hp.isCoveringMap.isLocalHomeomorph
  let _ : ChartedSpace (EuclideanHalfSpace 4) E := hloc.pullbackChartedSpace
  have := hloc.isManifold_pullbackChartedSpace (𝓡∂ 4) ∞
  have := hp.isCoveringMap.t2Space
  have hd := hloc.isLocalDiffeomorph_pullbackChartedSpace (𝓡∂ 4) ∞
  have hc : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 p := hd.contMDiff.of_le (by simp)
  have hb := IsLocalDiffeomorph.bijective_mfderiv hd
  obtain ⟨φ, φ', Hl, hm, hφ, hφ'⟩ := h.exists_lift hp.isCoveringMap hd hfl hf hfl' hf' hrim
  obtain ⟨ψ, ψ', Hl', hm', hψ, hψ'⟩ := he.exists_lift hp.isCoveringMap hd
    (fl := fun r => x • el r) ((hp.continuous_const_smul x).comp_continuousOn hel)
    (fun r hr => (hp.map_smul x).trans (hel₀ r hr))
    (fl' := fun r => x • el' r) ((hp.continuous_const_smul x).comp_continuousOn hel')
    (fun r hr => (hp.map_smul x).trans (hel₁ r hr))
    fun r hr => congrArg (x • ·) (herim r hr)
  obtain ⟨Fl', hFl', -⟩ := exists_lift_thickening_of_lift hp.isCoveringMap hd hF'
    (hfl'.congr hφ') fun r hr => by rw [hφ' hr]; exact hf' r hr
  obtain ⟨Dl, hDl, -⟩ := exists_lift_thickening_of_lift hp.isCoveringMap hd hD
    (((hp.continuous_const_smul x).comp_continuousOn hel).congr hψ) fun r hr => by
      rw [hψ hr]; exact (hp.map_smul x).trans (hel₀ r hr)
  have hU : ∀ a, univUnitBall a ∈ closedBall (0 : Plane) 1 := fun a =>
    ball_subset_closedBall (univUnitBall_mem_ball a)
  have hfd : ∀ a, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fl ∘ univUnitBall) a := fun a => by
    simpa only [one_smul] using! mdifferentiableAt_smul_lift hp hd hF hfl hf 1 a
  have hfd' : ∀ a, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fl' ∘ univUnitBall) a := fun a => by
    simpa only [one_smul] using! mdifferentiableAt_smul_lift hp hd hF' hfl' hf' 1 a
  have hed := mdifferentiableAt_smul_lift hp hd hD hel hel₀
  have hed' := mdifferentiableAt_smul_lift hp hd hD' hel' hel₁
  have e0 : φ ∘ univUnitBall = fl ∘ univUnitBall := funext fun a => hφ (hU a)
  have e1 : φ' ∘ univUnitBall = fl' ∘ univUnitBall := funext fun a => hφ' (hU a)
  have d0 : ψ ∘ univUnitBall = fun b => x • (el ∘ univUnitBall) b := funext fun a => hψ (hU a)
  have d1 : ψ' ∘ univUnitBall = fun b => x • (el' ∘ univUnitBall) b := funext fun a => hψ' (hU a)
  rw [sheetNumber_eq_intersectionNumber (f := f ∘ univUnitBall) (g := e ∘ univUnitBall)
      (gl := el ∘ univUnitBall) hp hc hb o
      hfd (fun y b => hed y b) (fun a => hf _ (hU a)) (fun b => hel₀ _ (hU b)) x,
    sheetNumber_eq_intersectionNumber (f := f' ∘ univUnitBall) (g := e' ∘ univUnitBall)
        (gl := el' ∘ univUnitBall) hp hc hb o
      hfd' (fun y b => hed' y b) (fun a => hf' _ (hU a)) (fun b => hel₁ _ (hU b)) x,
    ← e0, ← e1, ← d0, ← d1]
  refine hm.intersectionNumber_disc_eq hFl' hm' hDl (fun r hr r' hr' => ?_) _ ?_ ?_
  · rw [hφ (sphere_subset_closedBall hr), hψ (sphere_subset_closedBall hr')]
    exact hdisj r hr r' hr'
  · intro a b hab
    rw [e0, d0] at hab ⊢
    refine (surjective_sumDeriv_lift_iff (gl := fun b => x • (el ∘ univUnitBall) b) hc hb hab
      (hfd a) (hed x b)).1 ?_
    rw [show p ∘ (fl ∘ univUnitBall) = f ∘ univUnitBall from funext fun a => hf _ (hU a),
      show (p ∘ fun b => x • (el ∘ univUnitBall) b) = e ∘ univUnitBall from
        funext fun b => (hp.map_smul x).trans (hel₀ _ (hU b))]
    exact htr₀ a b hab
  · intro a b hab
    rw [e1, d1] at hab ⊢
    refine (surjective_sumDeriv_lift_iff (gl := fun b => x • (el' ∘ univUnitBall) b) hc hb hab
      (hfd' a) (hed' x b)).1 ?_
    rw [show p ∘ (fl' ∘ univUnitBall) = f' ∘ univUnitBall from funext fun a => hf' _ (hU a),
      show (p ∘ fun b => x • (el' ∘ univUnitBall) b) = e' ∘ univUnitBall from
        funext fun b => (hp.map_smul x).trans (hel₁ _ (hU b))]
    exact htr₁ a b hab

/-- **A disc keeps its count with itself on the sheet `1`.** -/
theorem IsDiscMotion.sheetNumber_self_eq (hp : IsQuotientCoveringMap p G)
    (h : IsDiscMotion f f' H K) {F F' : Plane × Plane → M}
    (hF : Manifold.IsNormalThickening f F) (hF' : Manifold.IsNormalThickening f' F')
    (hres : IsRescaledNearRim F F') (hinj : InjOn f (Metric.sphere 0 1))
    (hfl : ContinuousOn fl (closedBall 0 1))
    (hf : ∀ x ∈ closedBall (0 : Plane) 1, p (fl x) = f x)
    (hfl' : ContinuousOn fl' (closedBall 0 1))
    (hf' : ∀ x ∈ closedBall (0 : Plane) 1, p (fl' x) = f' x)
    (hrim : ∀ x ∈ Metric.sphere (0 : Plane) 1, fl' x = fl x)
    (o : Manifold.Orientation (𝓡∂ 4) M)
    (htr : ∀ x ∈ ball (0 : Plane) 1, ∀ y ∈ ball (0 : Plane) 1, x ≠ y → fl x = fl y →
      Surjective (Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) f f x y))
    (htr' : ∀ x ∈ ball (0 : Plane) 1, ∀ y ∈ ball (0 : Plane) 1, x ≠ y → fl' x = fl' y →
      Surjective (Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) f' f' x y)) :
    sheetNumber (euclidean 2) (euclidean 2) o (f ∘ univUnitBall) (f ∘ univUnitBall)
        (fl ∘ univUnitBall) (fl ∘ univUnitBall) (1 : G) =
      sheetNumber (euclidean 2) (euclidean 2) o (f' ∘ univUnitBall) (f' ∘ univUnitBall)
          (fl' ∘ univUnitBall) (fl' ∘ univUnitBall) (1 : G) := by
  have hloc := hp.isCoveringMap.isLocalHomeomorph
  let _ : ChartedSpace (EuclideanHalfSpace 4) E := hloc.pullbackChartedSpace
  have := hloc.isManifold_pullbackChartedSpace (𝓡∂ 4) ∞
  have := hp.isCoveringMap.t2Space
  have hd := hloc.isLocalDiffeomorph_pullbackChartedSpace (𝓡∂ 4) ∞
  have hc : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 p := hd.contMDiff.of_le (by simp)
  have hb := IsLocalDiffeomorph.bijective_mfderiv hd
  obtain ⟨φ, φ', Hl, hm, hφ, hφ'⟩ := h.exists_lift hp.isCoveringMap hd hfl hf hfl' hf' hrim
  have hpφ : ∀ r ∈ closedBall (0 : Plane) 1, p (φ r) = f r := fun r hr => by
    rw [hφ hr]; exact hf r hr
  have hpφ' : ∀ r ∈ closedBall (0 : Plane) 1, p (φ' r) = f' r := fun r hr => by
    rw [hφ' hr]; exact hf' r hr
  obtain ⟨Fl, hFl, hlF⟩ := exists_lift_thickening_of_lift hp.isCoveringMap hd hF
    (hfl.congr hφ) hpφ
  obtain ⟨Fl', hFl', hlF'⟩ := exists_lift_thickening_of_lift hp.isCoveringMap hd hF'
    (hfl'.congr hφ') hpφ'
  obtain ⟨δ, σ, hδ, hσ, hσi, hσr, hnear⟩ := hres
  have hσ0 : σ 0 = 0 := by
    obtain ⟨a, -, ha⟩ := hσr 0
    rw [ha, smul_zero]
  -- the lifted thickenings are rescaled near the rim
  have hres' : IsRescaledNearRim Fl Fl' := by
    refine ⟨min δ 1, σ, lt_min hδ one_pos, hσ, hσi, hσr, fun y hy hy1 v => ?_⟩
    exact eq_near_rim hp.isCoveringMap hFl hFl' hlF hlF' hσ.continuous hσ0
      (fun r hr => by rw [hφ' (sphere_subset_closedBall hr), hφ (sphere_subset_closedBall hr),
        hrim r hr])
      (fun z hz hz1 => hnear z (by linarith [min_le_left δ 1]) hz1) hy hy1 v
  have hU : ∀ a, univUnitBall a ∈ closedBall (0 : Plane) 1 := fun a =>
    ball_subset_closedBall (univUnitBall_mem_ball a)
  have hfd := mdifferentiableAt_smul_lift hp hd hF hfl hf
  have hfd' := mdifferentiableAt_smul_lift hp hd hF' hfl' hf'
  have hfd1 : ∀ a, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fl ∘ univUnitBall) a := fun a => by
    simpa only [one_smul] using! hfd 1 a
  have hfd1' : ∀ a, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fl' ∘ univUnitBall) a := fun a => by
    simpa only [one_smul] using! hfd' 1 a
  rw [sheetNumber_self_one (f := f ∘ univUnitBall) hp hc hb (by simp) o hfd1 (fun y a => hfd y a)
      fun a => hf _ (hU a),
    sheetNumber_self_one (f := f' ∘ univUnitBall) hp hc hb (by simp) o hfd1' (fun y a => hfd' y a)
      fun a => hf' _ (hU a),
    show fl ∘ univUnitBall = φ ∘ univUnitBall from funext fun a => (hφ (hU a)).symm,
    show fl' ∘ univUnitBall = φ' ∘ univUnitBall from funext fun a => (hφ' (hU a)).symm]
  congr 1
  refine hm.selfIntersectionNumber_eq hFl hFl' hres' (fun r hr r' hr' he => ?_) _ ?_ ?_
  · refine hinj hr hr' ?_
    rw [← hpφ r (sphere_subset_closedBall hr), he, hpφ r' (sphere_subset_closedBall hr')]
  · intro r hr r' hr' hne he
    have hrb := ball_subset_closedBall hr
    have hrb' := ball_subset_closedBall hr'
    have h1 := (surjective_sumDeriv_lift_iff hc hb he
      ((contMDiffAt_of_mem_ball hFl hr).mdifferentiableAt (by simp))
      ((contMDiffAt_of_mem_ball hFl hr').mdifferentiableAt (by simp))).1
    refine h1 ?_
    unfold Manifold.sumDeriv
    rw [Filter.EventuallyEq.mfderiv_eq (eventually_of_mem (isOpen_ball.mem_nhds hr)
        fun z hz => hpφ z (ball_subset_closedBall hz) : p ∘ φ =ᶠ[𝓝 r] f),
      Filter.EventuallyEq.mfderiv_eq (eventually_of_mem (isOpen_ball.mem_nhds hr')
        fun z hz => hpφ z (ball_subset_closedBall hz) : p ∘ φ =ᶠ[𝓝 r'] f)]
    exact htr r hr r' hr' hne (by rwa [hφ hrb, hφ hrb'] at he)
  · intro r hr r' hr' hne he
    have hrb := ball_subset_closedBall hr
    have hrb' := ball_subset_closedBall hr'
    have h1 := (surjective_sumDeriv_lift_iff hc hb he
      ((contMDiffAt_of_mem_ball hFl' hr).mdifferentiableAt (by simp))
      ((contMDiffAt_of_mem_ball hFl' hr').mdifferentiableAt (by simp))).1
    refine h1 ?_
    unfold Manifold.sumDeriv
    rw [Filter.EventuallyEq.mfderiv_eq (eventually_of_mem (isOpen_ball.mem_nhds hr)
        fun z hz => hpφ' z (ball_subset_closedBall hz) : p ∘ φ' =ᶠ[𝓝 r] f'),
      Filter.EventuallyEq.mfderiv_eq (eventually_of_mem (isOpen_ball.mem_nhds hr')
        fun z hz => hpφ' z (ball_subset_closedBall hz) : p ∘ φ' =ᶠ[𝓝 r'] f')]
    exact htr' r hr r' hr' hne (by rwa [hφ' hrb, hφ' hrb'] at he)

end DiscEmbedding

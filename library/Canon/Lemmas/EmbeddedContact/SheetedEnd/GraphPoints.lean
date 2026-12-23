/-
Holomorphic curves whose image is a graph near the cylinder over a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Local.EmbeddedPoints
import Canon.Lemmas.EmbeddedContact.Nearby.SurfaceDisc
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartMap
import Canon.Lemmas.EmbeddedContact.SheetedEnd.GlobalSheets

/-!
# Curves whose image is a graph

If the image of a somewhere injective holomorphic curve is near a point, in a fibred chart, the
graph of a function, then the curve takes this value only once, and it is immersed there.  Its
tangent plane is that of the graph.

## Main results

* `EmbeddedContact.Ends.IsFibredChart.injective_of_eventually`
* `EmbeddedContact.Ends.IsFibredChart.exists_sheet`: the same for several functions with disjoint
  graphs.
-/

open Complex Filter Function Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {σ : ℤˣ} {C : Set M}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M} {u : Parametrisation M}

/-- **Curves whose image is a graph** near a point take this value only once, and they are tangent
to the graph. -/
theorem IsFibredChart.injective_of_eventually (hΦ : IsFibredChart α X σ C K Φ)
    (hX : IsInvariantStructure X) (hu : u.IsTamedCurve α X) {f : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hfK : ∀ x ∈ U, ‖f x‖ < 1 ∧ IsComplexSlope K (x.2, f x) (fderiv ℝ f x)) {x : ℝ × ℝ} (hx : x ∈ U)
    (hxu : ∀ᶠ p in 𝓝 (x.1, x.2, f x), Φ p ∈ u.image → p.2.2 = f (p.1, p.2.1)) {ζ : u.Domain}
    (hζ : ζ ∈ u.interior) (h : u.map ζ = Φ (x.1, x.2, f x)) :
    (∀ ζ' ∈ u.interior, u.map ζ' = u.map ζ → ζ' = ζ) ∧ ∀ v ≠ 0, ∃ a : ℝ × ℝ, a ≠ 0 ∧
      curveDeriv u ζ v = chartDeriv Φ (x.1, x.2, f x) (a.1, a.2, fderiv ℝ f x a) := by
  let e := equivRealProdCLM
  let F (w : ℂ) : ℝ × ℝ × ℂ := (w.re, w.im, f (e w))
  have hO : IsOpen (e ⁻¹' U) := hU.preimage e.continuous
  have hF : ContDiffOn ℝ ∞ F (e ⁻¹' U) := reCLM.contDiff.contDiffOn.prodMk
    (imCLM.contDiff.contDiffOn.prodMk (hf.comp e.contDiff.contDiffOn fun w hw => hw))
  have hFd {w : ℂ} (hw : w ∈ e ⁻¹' U) (v : ℂ) :
      fderiv ℝ F w v = (v.re, v.im, fderiv ℝ f (e w) (e v)) := by
    have h1 : HasFDerivAt F _ w := reCLM.hasFDerivAt.prodMk (imCLM.hasFDerivAt.prodMk
      (((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hw)).hasFDerivAt.comp w
        e.hasFDerivAt))
    rw [h1.fderiv]
    rfl
  obtain ⟨b, hb, hbO, -, hb0, hbm, hbJ⟩ := exists_holomorphic_coordinate hO hF
    (K := fun w => K (F w).2) (hΦ.contDiff.comp_contDiffOn (contDiff_snd.comp_contDiffOn hF))
    (fun w _ v => hΦ.apply_apply _ v) (fun w hw v v' h1 => by
      rw [hFd hw, hFd hw] at h1
      exact Complex.ext (congrArg Prod.fst h1) (congrArg (fun p => p.2.1) h1)) (fun w hw v => by
      obtain ⟨v', hv'⟩ := (hfK _ hw).2 (e v)
      refine ⟨e.symm v', ?_⟩
      rw [hFd hw, hFd hw, e.apply_symm_apply]
      exact hv') (a := e.symm x) (by rwa [mem_preimage, e.apply_symm_apply])
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have hFb {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
      HasFDerivAt (fun w => F (b w)) ((fderiv ℝ F (b w)).comp (fderiv ℝ b w)) w :=
    ((hF.differentiableOn (by simp)).differentiableAt (hO.mem_nhds (hbO hw))).hasFDerivAt.comp w
      ((hb.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hw)).hasFDerivAt
  have hbI {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (v : ℂ) :
      fderiv ℝ (fun w => F (b w)) w (I * v) = K (F (b w)).2 (fderiv ℝ (fun w => F (b w)) w v) := by
    rw [(hFb hw).fderiv]
    exact (hbJ w hw).2 v
  have hD : IsHolomorphicMap X (ball 0 1) fun w => Φ (F (b w)) :=
    hΦ.isHolomorphicMap isOpen_ball (hF.comp hb hbO) (fun w hw => (hfK _ (hbO hw)).1)
      fun w hw => by rw [← hbI hw, mul_one]
  have hF0 : F (b 0) = (x.1, x.2, f x) := by
    rw [hb0]
    change ((e (e.symm x)).1, (e (e.symm x)).2, f (e (e.symm x))) = _
    rw [e.apply_symm_apply]
  have hDd (v : ℂ) : curveDeriv (planeMap ∅ fun w => Φ (F (b w))) (0 : ℂ) v =
      chartDeriv Φ (x.1, x.2, f x) ((fderiv ℝ b 0 v).re, (fderiv ℝ b 0 v).im,
        fderiv ℝ f x (e (fderiv ℝ b 0 v))) := by
    refine (hΦ.pairDeriv_comp (hFb h0).differentiableAt v).trans ?_
    rw [hF0, (hFb h0).fderiv]
    refine congrArg _ ((hFd (hbO h0) _).trans ?_)
    rw [hb0, e.apply_symm_apply]
    rfl
  have hbi {v : ℂ} (hv : v ≠ 0) : fderiv ℝ b 0 v ≠ 0 := fun h1 => by
    have h2 : fderiv ℝ F (b 0) (fderiv ℝ b 0 (I * v)) = 0 := by
      rw [(hbJ 0 h0).2, h1, map_zero, map_zero]
    rw [hFd (hbO h0)] at h2
    have h3 : fderiv ℝ b 0 (I * v) = 0 :=
      Complex.ext (congrArg Prod.fst h2) (congrArg (fun p => p.2.1) h2)
    refine (hbJ 0 h0).1 (ContinuousLinearMap.ext fun w => ?_)
    have h4 : w = (w / v).re • v + (w / v).im • (I * v) := by
      rw [real_smul, real_smul, ← mul_assoc, ← add_mul, re_add_im, div_mul_cancel₀ _ hv]
    rw [h4, map_add, map_smul, map_smul, h1, h3]
    simp
  obtain ⟨h1, c, hc, h2⟩ := hu.injective_of_nhdsWithin_le hX hD isOpen_ball h0 (fun h1 => by
    have h2 := hDd 1
    rw [h1] at h2
    have h3 := hΦ.injective_chartDeriv _ (hfK x hx).1 (h2.symm.trans (map_zero _).symm)
    exact hbi one_ne_zero (Complex.ext (congrArg Prod.fst h3) (congrArg (fun p => p.2.1) h3)))
    (fun s hs => by
      have h2 : ∀ᶠ w in 𝓝 (e.symm x), Φ (F w) ∈ s := by
        rw [← hbm]
        exact hs
      have h3 : Tendsto (fun p : ℝ × ℝ × ℂ => e.symm (p.1, p.2.1)) (𝓝 (x.1, x.2, f x))
          (𝓝 (e.symm x)) := Continuous.tendsto' (by fun_prop) _ _ rfl
      rw [hF0, mem_nhdsWithin_iff_eventually, ← hΦ.map_nhds_eq (hfK x hx).1, eventually_map]
      filter_upwards [h3.eventually h2, hxu] with p h4 h5 h6
      have h7 : F (e.symm (p.1, p.2.1)) = p := by
        change ((e (e.symm (p.1, p.2.1))).1, (e (e.symm (p.1, p.2.1))).2,
          f (e (e.symm (p.1, p.2.1)))) = p
        rw [e.apply_symm_apply, ← h5 h6]
      rwa [h7] at h4) hζ (h.trans (congrArg Φ hF0.symm))
  refine ⟨h1, fun v hv => ⟨e (fderiv ℝ b 0 (c * v)), ?_, (h2 v).trans (hDd _)⟩⟩
  exact e.map_ne_zero_iff.2 (hbi (mul_ne_zero hc hv))

/-- **The sheets of a curve.** Where the image of a somewhere injective curve is the union of the
graphs of different functions, the curve is an embedding, and each of its points lies on one
graph. -/
theorem IsFibredChart.exists_sheet (hΦ : IsFibredChart α X σ C K Φ) (hX : IsInvariantStructure X)
    (hu : u.IsTamedCurve α X) {r s₀ : ℝ} (hr : r ≤ 1) {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ}
    {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ} (hy : IsSheeted K s₀ y y') {V : Set (ℝ × ℝ)}
    (hV : IsOpen V) (hVc : Convex ℝ V) (hyu : ∀ x ∈ V, s₀ < x.1 ∧ Injective (y x) ∧
      {z | ‖z‖ < r ∧ Φ (x.1, x.2, z) ∈ u.image} = range (y x)) {p : ℝ × ℝ × ℂ}
    (hp : (p.1, p.2.1) ∈ V) (hpr : ‖p.2.2‖ < r) {ζ : u.Domain} (hζ : ζ ∈ u.interior)
    (h : u.map ζ = Φ p) : ∃ f : ℝ × ℝ → ℂ, ContDiffOn ℝ ∞ f V ∧
      (∀ x ∈ V, f x ∈ range (y x) ∧ IsComplexSlope K (x.2, f x) (fderiv ℝ f x)) ∧
      (∀ ζ' ∈ u.interior, u.map ζ' = u.map ζ → ζ' = ζ) ∧ ∀ v ≠ 0, ∃ a : ℝ × ℝ, a ≠ 0 ∧
        curveDeriv u ζ v = chartDeriv Φ p (a.1, a.2, fderiv ℝ f (p.1, p.2.1) a) := by
  obtain ⟨f, hf, hfy⟩ := hy.exists_sheets_of_convex hV hVc fun x hx =>
    ⟨(hyu x hx).1, (hyu x hx).2.1⟩
  have hval {q : ℝ × ℝ × ℂ} (hq : (q.1, q.2.1) ∈ V) (hqr : ‖q.2.2‖ < r) (hqu : Φ q ∈ u.image) :
      ∃ k, f k (q.1, q.2.1) = q.2.2 := by
    obtain ⟨i, hi⟩ := (hyu _ hq).2.2.subset (show q.2.2 ∈ _ from ⟨hqr, hqu⟩)
    obtain ⟨τ, hτ⟩ := hfy _ hq
    exact ⟨τ.symm i, by rw [← (hτ _).1, τ.apply_symm_apply, hi]⟩
  have hfK (j : Fin n) (x : ℝ × ℝ) (hx : x ∈ V) :
      f j x ∈ range (y x) ∧ IsComplexSlope K (x.2, f j x) (fderiv ℝ (f j) x) := by
    obtain ⟨τ, hτ⟩ := hfy x hx
    rw [← (hτ j).1, ← (hτ j).2]
    exact ⟨mem_range_self _, hy.isComplexSlope x _ (hyu x hx).1 (hyu x hx).2.1⟩
  obtain ⟨j, hj⟩ := hval hp hpr (h ▸ mem_image_of_mem _ hζ)
  have hp' : (p.1, p.2.1, f j (p.1, p.2.1)) = p := by rw [hj]
  have hc : ContinuousAt (fun q : ℝ × ℝ × ℂ => (q.1, q.2.1)) p := by fun_prop
  have hfc (k : Fin n) : ContinuousAt (fun q : ℝ × ℝ × ℂ => f k (q.1, q.2.1)) p :=
    ContinuousAt.comp (g := f k) (f := fun q : ℝ × ℝ × ℂ => (q.1, q.2.1)) (x := p)
      ((hf k).continuousOn.continuousAt (hV.mem_nhds hp)) hc
  -- near the point the other graphs are away from it
  have hne : ∀ᶠ q in 𝓝 p, ∀ k, k ≠ j → q.2.2 ≠ f k (q.1, q.2.1) := by
    refine eventually_all.2 fun k => eventually_imp_distrib_left.2 fun hk => ?_
    refine (ContinuousAt.ne_iff_eventually_ne (by fun_prop) (hfc k)).1 fun h1 => hk ?_
    obtain ⟨τ, hτ⟩ := hfy _ hp
    exact τ.injective ((hyu _ hp).2.1 (by rw [(hτ k).1, (hτ j).1, hj]; exact h1.symm))
  have hev : ∀ᶠ q in 𝓝 p, Φ q ∈ u.image → q.2.2 = f j (q.1, q.2.1) := by
    filter_upwards [hne, hc (hV.mem_nhds hp), (by fun_prop : ContinuousAt (fun q : ℝ × ℝ × ℂ =>
      ‖q.2.2‖) p).eventually_lt_const hpr] with q h1 h2 h3 h4
    obtain ⟨k, hk⟩ := hval h2 h3 h4
    rw [← hk, not_not.1 fun h5 => h1 k h5 hk.symm]
  obtain ⟨h1, h2⟩ := hΦ.injective_of_eventually hX hu hV (hf j) (fun x hx => ⟨by
    obtain ⟨i, hi⟩ := (hfK j x hx).1
    rw [← hi]
    exact ((hyu x hx).2.2.superset (mem_range_self i)).1.trans_le hr, (hfK j x hx).2⟩) hp
    (by simpa only [hp'] using hev) hζ (h.trans (congrArg Φ hp'.symm))
  refine ⟨f j, hf j, hfK j, h1, ?_⟩
  rwa [hp'] at h2

end EmbeddedContact.Ends

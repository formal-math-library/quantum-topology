/-
Sliding a surface off its boundary along a collar, in a smooth family.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.DefectTQFT.FRS.Existence.Collar

/-!
# Sliding a surface off its boundary

A collar of the boundary of a compact surface gives a smooth family `slide u` of embeddings of the
surface into itself, for `u² ≤ 1`, which move the points of the collar inwards along its lines.
For `u = 0` it is the identity, and for `u = 1` it moves the boundary to the depth `1 / 8`.

## Main definitions

* `DefectTQFT.FRS.BoundaryCollar.slide`: the family.

## Main results

* `Manifold.contMDiff_collarTwist_family`: smooth families of twists of a collar.
* `DefectTQFT.FRS.BoundaryCollar.contMDiff_slide`, `DefectTQFT.FRS.BoundaryCollar.injective_slide`,
  `DefectTQFT.FRS.BoundaryCollar.injective_mfderiv_slide`: a smooth family of embeddings.
-/

open Set Filter Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {c : EuclideanHalfSpace 1 × N → W}

/-- The twists of a collar over a compact manifold by a smooth family of functions which are
nonnegative on `[0, ∞)` and the identity on `[R, ∞)` form a smooth family. -/
theorem contMDiff_collarTwist_family [T2Space W] [CompactSpace N]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Function.Injective c)
    {φ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ => φ p.1 p.2)
    (h0 : ∀ s t, 0 ≤ t → 0 ≤ φ s t) {R : ℝ} (hR : ∀ s t, R ≤ t → φ s t = t) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) I ∞ fun p : W × ℝ => collarTwist c (φ p.2) p.1 := by
  rintro ⟨w, s⟩
  by_cases hw : w ∈ range c
  · obtain ⟨q, rfl⟩ := hw
    have hq := hc q
    have h1 : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod J).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : W × ℝ => (hq.localInverse p.1, p.2)) (c q, s) :=
      (hq.localInverse_contMDiffAt.comp (c q, s) contMDiffAt_fst).prodMk contMDiffAt_snd
    have h2 : ContMDiff (((𝓡∂ 1).prod J).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod J) ∞
        fun p : (EuclideanHalfSpace 1 × N) × ℝ => (halfLineMap (φ p.2) p.1.1, p.1.2) :=
      (contMDiff_halfLineMk_comp (hφ.contMDiff.comp (contMDiff_snd.prodMk_space
        (contMDiff_halfLineCoord.comp (contMDiff_fst.comp contMDiff_fst))))
        fun p => h0 _ _ (halfLineCoord_nonneg _)).prodMk (contMDiff_snd.comp contMDiff_fst)
    refine ((hc.contMDiff.comp h2).contMDiffAt.comp (c q, s) h1).congr_of_eventuallyEq ?_
    filter_upwards [(hq.localInverse.open_source.preimage continuous_fst).mem_nhds
      (show (c q, s) ∈ Prod.fst ⁻¹' hq.localInverse.source from hq.localInverse_mem_source)]
      with p hp
    have h4 : c (hq.localInverse p.1) = p.1 := hq.localInverse_right_inv hp
    conv_lhs => rw [← h4]
    rw [collarTwist_apply hinj]
    rfl
  · have hcl : IsClosed (c '' {q | halfLineCoord q.1 ≤ R}) :=
      isClosed_image_halfLineCoord_le hc.contMDiff.continuous R
    have hw' : w ∉ c '' {q | halfLineCoord q.1 ≤ R} := fun ⟨q, _, h⟩ => hw ⟨q, h⟩
    refine contMDiffAt_fst.congr_of_eventuallyEq ?_
    filter_upwards [(hcl.isOpen_compl.preimage continuous_fst).mem_nhds
      (show (w, s) ∈ Prod.fst ⁻¹' (c '' {q | halfLineCoord q.1 ≤ R})ᶜ from hw')] with p hp
    exact collarTwist_of_notMem_image hinj (hR p.2) hp

end Manifold

namespace DefectTQFT.FRS.BoundaryCollar

/-- The depth to which a point of depth `w` slides at the time `u`. -/
def slideDepth (u w : ℝ) : ℝ :=
  w + u ^ 2 / 8 * (1 - Real.smoothTransition (2 * w))

theorem contDiff_slideDepth : ContDiff ℝ ∞ fun p : ℝ × ℝ => slideDepth p.1 p.2 := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition (2 * p.2) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_snd)
  unfold slideDepth
  fun_prop

theorem slideDepth_of_ge (u : ℝ) {w : ℝ} (hw : 1 / 2 ≤ w) : slideDepth u w = w := by
  rw [slideDepth, Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero, add_zero]

theorem slideDepth_of_le (u : ℝ) {w : ℝ} (hw : w ≤ 0) : slideDepth u w = w + u ^ 2 / 8 := by
  rw [slideDepth, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one]

theorem le_slideDepth (u w : ℝ) : w ≤ slideDepth u w :=
  le_add_of_nonneg_right (mul_nonneg (by positivity)
    (sub_nonneg.2 (Real.smoothTransition.le_one _)))

theorem hasDerivAt_cutoff (w : ℝ) : HasDerivAt (fun w : ℝ => 1 - Real.smoothTransition (2 * w))
    (-(2 * deriv Real.smoothTransition (2 * w))) w := by
  refine ((((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (2 * w)).hasDerivAt.comp w ((hasDerivAt_id w).const_mul 2)).const_sub 1).congr_deriv ?_
  ring

/-- The derivative of the depth `slideDepth u w` in `w`. -/
def slideRate (u w : ℝ) : ℝ :=
  1 - u ^ 2 / 4 * deriv Real.smoothTransition (2 * w)

theorem hasDerivAt_slideDepth (u w : ℝ) : HasDerivAt (slideDepth u) (slideRate u w) w := by
  refine ((hasDerivAt_id w).add ((hasDerivAt_cutoff w).const_mul (u ^ 2 / 8))).congr_deriv ?_
  rw [slideRate]
  ring

theorem slideRate_pos {u : ℝ} (hu : u ^ 2 ≤ 1) (w : ℝ) : 0 < slideRate u w := by
  have h1 := Real.deriv_smoothTransition_le_two (2 * w)
  have h2 := Real.deriv_smoothTransition_nonneg (2 * w)
  unfold slideRate
  nlinarith

theorem strictMono_slideDepth {u : ℝ} (hu : u ^ 2 ≤ 1) : StrictMono (slideDepth u) :=
  strictMono_of_deriv_pos fun w => (hasDerivAt_slideDepth u w).deriv ▸ slideRate_pos hu w

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  (c : BoundaryCollar X)

/-- The embedding of the surface in itself which moves the boundary inwards, at the time `u`. -/
def slide (u : ℝ) : X → X := collarTwist c.map (slideDepth u)

theorem slide_point {w : ℝ} (hw : 0 ≤ w) (u : ℝ) (m : c.base.carrier) :
    c.slide u (c.point w m) = c.point (slideDepth u w) m := by
  rw [slide, point, collarTwist_apply c.injective, halfLineMap_mk _ hw]
  rfl

theorem slide_zero (x : X) : c.slide 0 x = x := by
  rw [slide, show slideDepth 0 = id from funext fun w => by simp [slideDepth],
    collarTwist_id c.injective, id]

theorem slide_of_depth_ge {x : X} (hx : 1 / 2 ≤ c.depth x) (u : ℝ) : c.slide u x = x := by
  by_cases h : x ∈ range c.map
  · obtain ⟨p, rfl⟩ := h
    refine collarTwist_apply_of_eq c.injective (slideDepth_of_ge u (not_lt.1 fun h => ?_))
    refine hx.not_gt (lt_of_eq_of_lt ?_ h)
    rw [← show c.point (halfLineCoord p.1) p.2 = c.map p from
      congrArg c.map (Prod.ext (halfLineMk_coord _) rfl),
      c.depth_point (halfLineCoord_nonneg _) (by linarith)]
  · exact collarTwist_of_notMem_range h _

theorem depth_slide {u : ℝ} (hu : u ^ 2 ≤ 2) (x : X) :
    c.depth (c.slide u x) = slideDepth u (c.depth x) := by
  rcases le_total (1 / 2) (c.depth x) with h | h
  · rw [c.slide_of_depth_ge h, slideDepth_of_ge u h]
  · obtain ⟨w, hw, m, rfl⟩ := c.exists_point_eq (by norm_num) h
    rw [c.slide_point hw.1, c.depth_point hw.1 (by linarith [hw.2]),
      c.depth_point (hw.1.trans (le_slideDepth u w))]
    have h1 := Real.smoothTransition.nonneg (2 * w)
    have h2 := Real.smoothTransition.le_one (2 * w)
    unfold slideDepth
    nlinarith [hw.2, sq_nonneg u]

theorem injective_slide {u : ℝ} (hu : u ^ 2 ≤ 1) : Function.Injective (c.slide u) :=
  injective_collarTwist c.injective (fun w hw => hw.trans (le_slideDepth u w))
    (strictMono_slideDepth hu).injective.injOn

theorem proj_slide {x : X} (hx : c.depth x ≤ 1) (u : ℝ) : c.proj (c.slide u x) = c.proj x := by
  obtain ⟨w, hw, m, rfl⟩ := c.exists_point_eq one_lt_two hx
  rw [c.slide_point hw.1, c.proj_point, c.proj_point]

variable [T2Space X]

theorem contMDiff_slide :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ fun p : X × ℝ => c.slide p.2 p.1 :=
  contMDiff_collarTwist_family c.isLocalDiffeomorph c.injective contDiff_slideDepth
    (fun u w hw => hw.trans (le_slideDepth u w)) fun u _ => slideDepth_of_ge u

theorem contMDiff_slide_left (u : ℝ) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (c.slide u) :=
  c.contMDiff_slide.comp (f := fun x : X => (x, u)) (contMDiff_id.prodMk contMDiff_const)

theorem mfderiv_slide_left (x : X) (u : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) (fun p : X × ℝ => c.slide p.2 p.1) (x, u) (v, (0 : ℝ)) :
      EuclideanSpace ℝ (Fin 2)) = mfderiv (𝓡∂ 2) (𝓡∂ 2) (c.slide u) x v := by
  refine (mfderiv_prod_eq_add_apply (p := (x, u))
    (v := ((v, (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ))
    (c.contMDiff_slide.mdifferentiableAt (by simp))).trans ?_
  exact (congrArg (_ + ·) (map_zero _)).trans (add_zero _)

theorem injective_mfderiv_slide {u : ℝ} (hu : u ^ 2 ≤ 1) (x : X) :
    Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (c.slide u) x) := by
  have hs := ((c.contMDiff_slide_left u).mdifferentiableAt (by simp) (x := x)).hasMFDerivAt
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rcases lt_or_ge (1 / 2) (c.depth x) with hx | hx
  · have hev : c.slide u =ᶠ[𝓝 x] id := by
      filter_upwards [(isOpen_lt continuous_const c.contMDiff_depth.continuous).mem_nhds hx]
        with y hy
      exact c.slide_of_depth_ge (le_of_lt hy) u
    rw [hev.mfderiv_eq, mfderiv_id] at hv
    exact hv
  · have hx1 : c.depth x < 1 := by linarith
    have hd := fun y => (c.contMDiff_depth.mdifferentiableAt (by simp) (x := y)).hasMFDerivAt
    have hsx : c.depth (c.slide u x) ≤ 1 := by
      rw [c.depth_slide (by linarith), ← slideDepth_of_ge u (by norm_num : (1 : ℝ) / 2 ≤ 1)]
      exact (strictMono_slideDepth hu).monotone hx1.le
    refine c.isCollar.2.2.2.1 x hx1.le v ?_ ?_
    · have h1 := (hd (c.slide u x)).comp x hs
      rw [show c.depth ∘ c.slide u = slideDepth u ∘ c.depth from
        funext fun y => c.depth_slide (by linarith) y] at h1
      have h2 := congrArg (fun L => L v) (hasMFDerivAt_unique h1
        ((hasDerivAt_slideDepth u (c.depth x)).hasFDerivAt.hasMFDerivAt.comp x (hd x)))
      let b : ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) c.depth x v
      have h3 : 0 = b * slideRate u (c.depth x) := by
        refine Eq.trans ?_ h2
        exact ((congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) c.depth (c.slide u x)) hv).trans
          (map_zero _)).symm
      exact (mul_eq_zero.1 h3.symm).resolve_right (slideRate_pos hu _).ne'
    · have hp := fun y (hy : c.depth y ≤ 1) =>
        ((c.isCollar.2.1 y hy).mdifferentiableAt (by simp)).hasMFDerivAt
      have h1 := ((hp _ hsx).comp x hs).congr_of_eventuallyEq (f₁ := c.proj) (by
        filter_upwards [(isOpen_lt c.contMDiff_depth.continuous continuous_const).mem_nhds hx1]
          with y hy
        exact (c.proj_slide (le_of_lt hy) u).symm)
      rw [h1.mfderiv]
      exact (congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) c.proj (c.slide u x)) hv).trans (map_zero _)

theorem preservesAt_slide [IsManifold (𝓡∂ 2) 1 X] (o : Manifold.Orientation (𝓡∂ 2) X) {u : ℝ}
    (hu : u ^ 2 ≤ 1) {x : X} (hx : x ∉ (𝓡∂ 2).boundary X) : o.PreservesAt o (c.slide u) x := by
  have hd : ∀ w, 0 < deriv (slideDepth u) w := fun w =>
    (hasDerivAt_slideDepth u w).deriv ▸ slideRate_pos hu w
  exact o.preservesAt_collarTwist_of_notMem_zero c.isLocalDiffeomorph c.injective
    (SmoothReparam.diffeomorph (slideDepth u)
      (contDiff_slideDepth.comp (contDiff_const.prodMk contDiff_id)) hd
      (SmoothReparam.tendsto_atTop_of_eq_affine (b := 1 / 2) (β := 0) one_pos fun w hw => by
        rw [slideDepth_of_ge u hw]
        ring)
      (SmoothReparam.tendsto_atBot_of_eq_affine (a := 0) (β := u ^ 2 / 8) one_pos fun w hw => by
        rw [slideDepth_of_le u hw, one_mul]))
    (strictMono_slideDepth hu) (le_slideDepth u 0) (fun w => slideDepth_of_ge u)
    (c.boundary_eq ▸ hx)

end DefectTQFT.FRS.BoundaryCollar

end

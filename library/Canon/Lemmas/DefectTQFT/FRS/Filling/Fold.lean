/-
The connecting region of a double as a smooth quotient of the product of the double and an interval.
-/
import Canon.Lemmas.DefectTQFT.FRS.Filling.Slide
import Canon.Lemmas.DefectTQFT.FRS.Filling.Manifold

/-!
# The connecting region as a quotient of a product

Let `ι` embed the double of a surface `X` into `X × ℝ` onto `t² = d x`, for the depth `d` in a
collar of the boundary.  The fold maps the product of the double and `[-1, 1]` onto the region
`t² ≤ d x`: it multiplies the height by `t`, and as `t` goes from `±1` to `0` it slides the points
near the boundary inwards.  It identifies `(s, t)` with `(σ s, -t)`, where `σ` exchanges the sheets
of the double, and no other points.

## Main definitions

* `DefectTQFT.FRS.BoundaryCollar.fold`

## Main results

* `DefectTQFT.FRS.BoundaryCollar.preservesAt_fold`: inside, off the fold lines, it preserves
  orientation.
* `DefectTQFT.FRS.BoundaryCollar.fold_eq_fold_iff`: the points it identifies.
* `DefectTQFT.FRS.BoundaryCollar.image_fold`: its image.
-/

open Set Filter Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS.BoundaryCollar

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  (c : BoundaryCollar X) {S : Type}

/-- The map which folds the product of the double and the interval onto the region: it multiplies
the height by `t`, and slides the points over the boundary inwards. -/
def fold (ι : S → X × ℝ) (z : S × ℝ) : X × ℝ :=
  (c.slide (1 - z.2 ^ 2) (ι z.1).1, z.2 * (ι z.1).2)

section Smooth

variable [T2Space X] [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {ι : S → X × ℝ}

theorem contMDiff_fold (hι : ContMDiff (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ ι) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (c.fold ι) :=
  (c.contMDiff_slide.comp (f := fun z : S × ℝ => ((ι z.1).1, 1 - z.2 ^ 2))
    ((contMDiff_fst.comp (hι.comp contMDiff_fst)).prodMk
      (contMDiff_const.sub (contMDiff_snd.pow 2)))).prodMk
    (ContMDiff.mul contMDiff_snd (contMDiff_snd.comp (hι.comp contMDiff_fst)))

/-- The differential of the fold. -/
theorem mfderiv_fold (hι : ContMDiff (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ ι) (s : S) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    let w : EuclideanSpace ℝ (Fin 2) × ℝ := mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ι s v
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (c.fold ι) (s, t) (v, τ) :
        EuclideanSpace ℝ (Fin 2) × ℝ) =
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) (fun p : X × ℝ => c.slide p.2 p.1)
        ((ι s).1, 1 - t ^ 2) (w.1, -(2 * t) * τ), t * w.2 + (ι s).2 * τ) := by
  intro w
  have hdι := (hι.mdifferentiableAt (by simp) (x := s)).hasMFDerivAt
  have hfst : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 2) (Prod.fst : S × ℝ → S) (s, t)
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) := hasMFDerivAt_fst (s, t)
  have hsnd : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (Prod.snd : S × ℝ → ℝ) (s, t)
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) := hasMFDerivAt_snd (s, t)
  have hι' := hdι.comp (s, t) hfst
  have h1 := HasMFDerivAt.comp (g := Prod.fst) (s, t) (hasMFDerivAt_fst (ι s)) hι'
  have h2 := HasMFDerivAt.comp (g := Prod.snd) (s, t) (hasMFDerivAt_snd (ι s)) hι'
  have hu : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * t)) t := by
    simpa using ((hasDerivAt_id t).pow 2).const_sub 1
  have h3 := HasMFDerivAt.comp (f := fun z : S × ℝ => ((ι z.1).1, 1 - z.2 ^ 2)) (s, t)
    (c.contMDiff_slide.mdifferentiableAt (by simp) (x := ((ι s).1, 1 - t ^ 2))).hasMFDerivAt
    (h1.prodMk (hu.hasFDerivAt.hasMFDerivAt.comp (s, t) hsnd))
  refine (congrArg (fun T => T (v, τ)) (h3.prodMk (hsnd.mul h2)).mfderiv).trans (Prod.ext ?_ ?_)
  · refine congrArg (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) (fun p : X × ℝ => c.slide p.2 p.1)
      ((ι s).1, 1 - t ^ 2)) (Prod.ext rfl ?_)
    exact mul_comm _ _
  · rfl

/-- Off the fold lines the fold is regular. -/
theorem injective_mfderiv_fold (hι : ContMDiff (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ ι)
    (hd : ∀ s, Function.Injective (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ι s))
    (hlevel : ∀ s, (ι s).2 ^ 2 = c.depth (ι s).1) {s : S} {t : ℝ} (ht : t ^ 2 < 1)
    (hst : (ι s).2 ≠ 0 ∨ t ≠ 0) :
    Function.Injective
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (c.fold ι) (s, t)) := by
  have hu : (1 - t ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
  set x := (ι s).1
  set V := (ι s).2 with hVdef
  let dι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ι s
  let L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (c.fold ι) (s, t)
  have hL := ((c.contMDiff_fold hι).mdifferentiableAt (by simp) (x := (s, t))).hasMFDerivAt
  -- the depth of the image
  have hV : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun z : S × ℝ => (ι z.1).2) (s, t)
      (((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp dι).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) :=
    HasMFDerivAt.comp (g := fun s => (ι s).2) (f := Prod.fst) (s, t)
      ((hasMFDerivAt_snd (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (ι s)).comp s
        (hι.mdifferentiableAt (by simp)).hasMFDerivAt) (hasMFDerivAt_fst (s, t))
  have hsnd : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (Prod.snd : S × ℝ → ℝ) (s, t)
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) := hasMFDerivAt_snd (s, t)
  have hβ : HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ 2 / 8) (-(t * (1 - t ^ 2) / 2)) t := by
    refine ((((hasDerivAt_id t).pow 2).const_sub 1).pow 2 |>.div_const 8).congr_deriv ?_
    simp
    ring
  have h1 := (c.contMDiff_depth.mdifferentiableAt (by simp)).hasMFDerivAt.comp (s, t)
    ((hasMFDerivAt_fst (c.fold ι (s, t))).comp (s, t) hL)
  have h2 := (hV.mul hV).add ((hβ.hasFDerivAt.hasMFDerivAt.comp (s, t) hsnd).mul
    ((hasDerivAt_cutoff (V * V)).hasFDerivAt.hasMFDerivAt.comp (s, t) (hV.mul hV)))
  refine (injective_iff_map_eq_zero L).2 fun p hp => ?_
  obtain ⟨v, τ⟩ := p
  set a := (dι v).2 with ha
  have e1 : 0 = (V * a + V * a) + ((1 - t ^ 2) ^ 2 / 8 * ((V * a + V * a) *
      -(2 * deriv Real.smoothTransition (2 * (V * V)))) +
        (1 - Real.smoothTransition (2 * (V * V))) * (τ * -(t * (1 - t ^ 2) / 2))) := by
    refine Eq.trans ?_ (congrArg (fun T => T (v, τ)) (hasMFDerivAt_unique h1
      (h2.congr_of_eventuallyEq ?_)))
    · exact ((congrArg (fun q => mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) c.depth (c.fold ι (s, t)).1 q.1)
        hp).trans (map_zero _)).symm
    · filter_upwards [(isOpen_lt (continuous_snd.pow 2) continuous_const).mem_nhds
        (show (s, t).2 ^ 2 < (2 : ℝ) by show t ^ 2 < 2; linarith)] with z hz
      have hz' : z.2 ^ 2 < 2 := hz
      show c.depth (c.slide (1 - z.2 ^ 2) (ι z.1).1) = (ι z.1).2 * (ι z.1).2 +
        (1 - z.2 ^ 2) ^ 2 / 8 * (1 - Real.smoothTransition (2 * ((ι z.1).2 * (ι z.1).2)))
      rw [c.depth_slide (by nlinarith [sq_nonneg z.2]), ← hlevel, slideDepth, ← pow_two]
  have hfold := (c.mfderiv_fold hι s t v τ).symm.trans hp
  have e2 : t * a + V * τ = 0 := congrArg Prod.snd hfold
  have hP := slideRate_pos hu (V ^ 2)
  have hγ := sub_nonneg.2 (Real.smoothTransition.le_one (2 * V ^ 2))
  rw [← pow_two] at e1
  set γ := 1 - Real.smoothTransition (2 * V ^ 2) with hγdef
  have e3 : 2 * slideRate (1 - t ^ 2) (V ^ 2) * (V * a) = γ * τ * (t * (1 - t ^ 2) / 2) := by
    rw [slideRate]
    linear_combination -e1
  have hpos : 0 < 2 * slideRate (1 - t ^ 2) (V ^ 2) * V ^ 2 + γ * (t ^ 2 * (1 - t ^ 2) / 2) := by
    have h3 := mul_nonneg (sq_nonneg t) (sub_pos.2 ht).le
    rcases eq_or_ne V 0 with h0 | h0
    · have hγ1 : γ = 1 := by
        rw [hγdef, h0, Real.smoothTransition.zero_of_nonpos (by simp), sub_zero]
      have h4 := mul_pos (pow_pos (abs_pos.2 (hst.resolve_left (not_not.2 h0))) 2) (sub_pos.2 ht)
      rw [sq_abs] at h4
      rw [h0, hγ1]
      linarith
    · have h4 : 0 < 2 * slideRate (1 - t ^ 2) (V ^ 2) * V ^ 2 := by positivity
      have h5 : 0 ≤ γ * (t ^ 2 * (1 - t ^ 2) / 2) := mul_nonneg hγ (by linarith)
      linarith
  obtain rfl : τ = 0 := by
    refine (mul_eq_zero.1 (?_ : τ * (2 * slideRate (1 - t ^ 2) (V ^ 2) * V ^ 2 +
      γ * (t ^ 2 * (1 - t ^ 2) / 2)) = 0)).resolve_right hpos.ne'
    linear_combination (-t) * e3 + 2 * slideRate (1 - t ^ 2) (V ^ 2) * V * e2
  have ha0 : a = 0 := by
    rcases hst with h | h
    · refine (mul_eq_zero.1 (?_ : (2 * slideRate (1 - t ^ 2) (V ^ 2) * V) * a = 0)).resolve_left
        (mul_ne_zero (by positivity) h)
      linear_combination e3
    · exact (mul_eq_zero.1 (show t * a = 0 by linear_combination e2)).resolve_left h
  have hx0 : (dι v).1 = 0 := c.injective_mfderiv_slide hu x <| by
    refine Eq.trans ?_ ((congrArg Prod.fst hfold).trans (map_zero _).symm)
    rw [mul_zero]
    exact (c.mfderiv_slide_left _ _ _).symm
  have hv : v = 0 := hd s ((Prod.ext hx0 ha0 : dι v = 0).trans (map_zero _).symm)
  exact Prod.ext hv rfl

/-- In the middle the fold is, to first order, a product. -/
theorem preservesAt_fold_zero [IsManifold (𝓡∂ 2) 1 X] [IsManifold (𝓡 2) 1 S]
    {oS : Manifold.Orientation (𝓡 2) S} {oX : Manifold.Orientation (𝓡∂ 2) X}
    (hι : ContMDiff (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ ι) {s : S}
    (hx : (ι s).1 ∉ (𝓡∂ 2).boundary X)
    (hside : (0 < (ι s).2 ∧ oS.PreservesAt oX (fun z => (ι z).1) s) ∨
      ((ι s).2 < 0 ∧ oS.PreservesAt (-oX) (fun z => (ι z).1) s)) :
    (oS.prod realLine).PreservesAt (oX.prod realLine) (c.fold ι) (s, 0) := by
  set u : ℝ := 1 - 0 ^ 2 with hu
  have hs := (c.contMDiff_slide_left u).mdifferentiableAt (by simp) (x := (ι s).1)
  have hdι := (hι.mdifferentiableAt (by simp) (x := s)).hasMFDerivAt
  have hι1 := HasMFDerivAt.comp (g := Prod.fst) s (hasMFDerivAt_fst (ι s)) hdι
  have hf := HasMFDerivAt.comp (g := c.slide u) (f := fun z => (ι z).1) s hs.hasMFDerivAt hι1
  have hg : HasDerivAt (fun t : ℝ => t * (ι s).2) (ι s).2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (ι s).2
  have hprod : (oS.prod realLine).PreservesAt (oX.prod realLine)
      (Prod.map (fun z => c.slide u (ι z).1) fun t : ℝ => t * (ι s).2) (s, 0) := by
    have hc := c.preservesAt_slide oX (by norm_num [hu] : u ^ 2 ≤ 1) hx
    rcases hside with ⟨hV, ho⟩ | ⟨hV, ho⟩
    · exact Orientation.PreservesAt.prodMap (p := (s, (0 : ℝ)))
        (Orientation.PreservesAt.comp (f := fun z => (ι z).1) (x := s) hc ho hs
          hι1.mdifferentiableAt)
        (Orientation.preservesAt_ofModel_of_hasDerivAt_pos hg hV _) hf.mdifferentiableAt
        hg.differentiableAt.mdifferentiableAt
    · rw [← Orientation.neg_prod_neg oX]
      exact Orientation.PreservesAt.prodMap (p := (s, (0 : ℝ)))
        (Orientation.PreservesAt.comp (f := fun z => (ι z).1) (x := s)
          (Orientation.preservesAt_neg_neg_iff.2 hc) ho hs hι1.mdifferentiableAt)
        (Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hg hV _) hf.mdifferentiableAt
        hg.differentiableAt.mdifferentiableAt
  obtain ⟨A, hA, hAo⟩ := hprod
  refine ⟨A, fun v => (hA v).trans ?_, hAo⟩
  refine (congrArg (fun T => T v) (mfderiv_prodMap (p := (s, (0 : ℝ))) hf.mdifferentiableAt
    hg.differentiableAt.mdifferentiableAt)).trans
      (Eq.trans (Prod.ext ?_ ?_) (c.mfderiv_fold hι s 0 v.1 v.2).symm)
  · refine (congrArg (fun T => T v.1) hf.mfderiv).trans ((c.mfderiv_slide_left _ u _).symm.trans ?_)
    refine congrArg (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) (fun p : X × ℝ => c.slide p.2 p.1)
      ((ι s).1, u)) (Prod.ext rfl ?_)
    show (0 : ℝ) = -(2 * 0) * v.2
    ring
  · refine (congrArg (fun T => T v.2) hg.hasFDerivAt.hasMFDerivAt.mfderiv).trans ?_
    show v.2 * (ι s).2 = 0 * _ + (ι s).2 * v.2
    ring

/-- **Off the fold lines the fold preserves the product orientations.** -/
theorem preservesAt_fold [IsManifold (𝓡∂ 2) ∞ X] [IsManifold (𝓡 2) 1 S]
    {oS : Manifold.Orientation (𝓡 2) S} {oX : Manifold.Orientation (𝓡∂ 2) X}
    (hι : ContMDiff (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ ι)
    (hd : ∀ s, Function.Injective (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ι s))
    (hlevel : ∀ s, (ι s).2 ^ 2 = c.depth (ι s).1)
    (hup : ∀ s, 0 < (ι s).2 → oS.PreservesAt oX (fun z => (ι z).1) s)
    (hdown : ∀ s, (ι s).2 < 0 → oS.PreservesAt (-oX) (fun z => (ι z).1) s) {s : S} {t : ℝ}
    (ht : t ^ 2 < 1) (hst : (ι s).2 ≠ 0 ∨ t ≠ 0) :
    (oS.prod realLine).PreservesAt (oX.prod realLine) (c.fold ι) (s, t) := by
  have hsm : ∀ z, ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 1 (c.fold ι) z :=
    fun z => (c.contMDiff_fold hι z).of_le (by simp)
  have hbij : ∀ {s : S} {t : ℝ}, t ^ 2 < 1 → (ι s).2 ≠ 0 ∨ t ≠ 0 → Function.Bijective
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (c.fold ι) (s, t)) :=
    fun {s t} ht hst => by
      let L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (c.fold ι) (s, t)
      have hL : Function.Injective L := c.injective_mfderiv_fold hι hd hlevel ht hst
      have hL' : Function.Surjective L :=
        LinearMap.injective_iff_surjective.1 (show Function.Injective L.toLinearMap from hL)
      exact ⟨hL, hL'⟩
  -- over a sheet the point is joined to the middle
  have key : ∀ s, (ι s).2 ≠ 0 → (oS.prod realLine).PreservesAt (oX.prod realLine) (c.fold ι)
      (s, t) := fun s hs => by
    have hx : (ι s).1 ∉ (𝓡∂ 2).boundary X := fun hb => hs <| by
      have := hlevel s
      rw [(c.isCollar.1.eq_zero_iff _).2 hb] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have h0 := c.preservesAt_fold_zero hι hx ((lt_or_gt_of_ne hs).elim
      (fun h => Or.inr ⟨h, hdown s h⟩) fun h => Or.inl ⟨h, hup s h⟩)
    refine h0.of_isPreconnected (U := (fun t : ℝ => (s, t)) '' Ioo (-1) 1)
      (isPreconnected_Ioo.image _ (Continuous.prodMk_right s).continuousOn) (fun z _ => hsm z) ?_
      ⟨0, by norm_num, rfl⟩ ⟨t, abs_lt.1 ((sq_lt_one_iff_abs_lt_one t).1 ht), rfl⟩
    rintro _ ⟨r, hr, rfl⟩
    exact hbij ((sq_lt_one_iff_abs_lt_one r).2 (abs_lt.2 hr)) (Or.inl hs)
  refine Orientation.preservesAt_of_mem_closure (hsm _) (hbij ht hst) ?_
  exact map_mem_closure (f := fun s => (s, t)) (by fun_prop)
    (HalfSpace.dense_setOf_snd_ne_zero c.contMDiff_depth (fun y => (c.isCollar.1.eq_zero_iff y).1)
      c.isCollar.1.mfderiv_ne_zero hι hd hlevel s) key

end Smooth

/-! ### The fold as a quotient map -/

theorem slideDepth_lt {t t' w w' : ℝ} (ht : t ^ 2 ≤ 1) (hw : 0 ≤ w) (hlt : w < w')
    (h : t ^ 2 * w = t' ^ 2 * w') : slideDepth (1 - t ^ 2) w < slideDepth (1 - t' ^ 2) w' := by
  have h1 : t' ^ 2 ≤ t ^ 2 := by
    refine le_of_mul_le_mul_right (h.symm.trans_le ?_) (hw.trans_lt hlt)
    exact mul_le_mul_of_nonneg_left hlt.le (sq_nonneg t)
  refine (strictMono_slideDepth (by nlinarith [sq_nonneg t]) hlt).trans_le ?_
  have h2 : (1 - t ^ 2) ^ 2 ≤ (1 - t' ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.2 ht) (by linarith) 2
  have h3 := sub_nonneg.2 (Real.smoothTransition.le_one (2 * w'))
  unfold slideDepth
  gcongr

theorem eq_of_slideDepth {t t' w w' : ℝ} (ht : t ^ 2 ≤ 1) (ht' : t' ^ 2 ≤ 1) (hw : 0 ≤ w)
    (hw' : 0 ≤ w') (h : t ^ 2 * w = t' ^ 2 * w')
    (he : slideDepth (1 - t ^ 2) w = slideDepth (1 - t' ^ 2) w') : w = w' ∧ t ^ 2 = t' ^ 2 := by
  obtain rfl : w = w' := le_antisymm
    (not_lt.1 fun hlt => (slideDepth_lt ht' hw' hlt h.symm).ne' he)
    (not_lt.1 fun hlt => (slideDepth_lt ht hw hlt h).ne he)
  refine ⟨rfl, ?_⟩
  rcases hw.eq_or_lt with rfl | hpos
  · rw [slideDepth_of_le _ le_rfl, slideDepth_of_le _ le_rfl] at he
    have := (sq_eq_sq₀ (sub_nonneg.2 ht) (sub_nonneg.2 ht')).1 (by linarith)
    linarith
  · exact mul_right_cancel₀ hpos.ne' h

/-- The fold identifies opposite points, and no others. -/
theorem fold_eq_fold_iff {ι : S → X × ℝ} (hinj : Function.Injective ι)
    (hlevel : ∀ s, (ι s).2 ^ 2 = c.depth (ι s).1) {z w : S × ℝ} (hz : z.2 ^ 2 ≤ 1)
    (hw : w.2 ^ 2 ≤ 1) : c.fold ι z = c.fold ι w ↔
      w = z ∨ ι w.1 = ((ι z.1).1, -(ι z.1).2) ∧ w.2 = -z.2 := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hd := congrArg c.depth h1
    rw [c.depth_slide (by nlinarith [sq_nonneg z.2]), c.depth_slide (by nlinarith [sq_nonneg w.2]),
      ← hlevel, ← hlevel] at hd
    obtain ⟨h3, h4⟩ := eq_of_slideDepth hz hw (sq_nonneg _) (sq_nonneg _)
      (by rw [← mul_pow, ← mul_pow, h2]) hd
    rw [h4] at h1
    have hx := c.injective_slide (by nlinarith [sq_nonneg w.2]) h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3.symm with hV | hV <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4.symm with ht | ht
    · exact Or.inl (Prod.ext (hinj (Prod.ext hx.symm hV)) ht)
    · rw [hV, ht] at h2
      rcases mul_eq_zero.1 (show z.2 * (ι z.1).2 = 0 by linarith) with h0 | h0
      · exact Or.inl (Prod.ext (hinj (Prod.ext hx.symm hV)) (by rw [ht, h0, neg_zero]))
      · exact Or.inr ⟨Prod.ext hx.symm (by rw [hV, h0, neg_zero]), ht⟩
    · rw [hV, ht] at h2
      rcases mul_eq_zero.1 (show z.2 * (ι z.1).2 = 0 by linarith) with h0 | h0
      · exact Or.inr ⟨Prod.ext hx.symm hV, by rw [ht, h0, neg_zero]⟩
      · exact Or.inl (Prod.ext (hinj (Prod.ext hx.symm (by rw [hV, h0, neg_zero]))) ht)
    · exact Or.inr ⟨Prod.ext hx.symm hV, ht⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · rfl
    · rw [fold, fold, h1, h2, neg_mul_neg, neg_sq]

theorem exists_slideDepth_eq {y d : ℝ} (hd : d ≤ 1 / 2) (hy : y ^ 2 ≤ d) :
    ∃ v, v ^ 2 ≤ 1 / 2 ∧ ∃ t ∈ Icc (-1 : ℝ) 1, t * v = y ∧
      slideDepth (1 - t ^ 2) (v ^ 2) = d := by
  have hd0 : 0 ≤ d := (sq_nonneg y).trans hy
  have hγ : Continuous fun w : ℝ => Real.smoothTransition (2 * w) :=
    Real.smoothTransition.continuous.comp (continuous_const.mul continuous_id)
  rcases eq_or_ne y 0 with rfl | hy0
  · rcases le_total (1 / 8) d with h | h
    · have hc : ContinuousOn (slideDepth 1) (Icc 0 (1 / 2)) := by
        unfold slideDepth
        fun_prop
      obtain ⟨w, hw, hwd⟩ := intermediate_value_Icc (by norm_num) hc
        (show d ∈ Icc (slideDepth 1 0) (slideDepth 1 (1 / 2)) by
          rw [slideDepth_of_ge 1 le_rfl, slideDepth_of_le 1 le_rfl]
          exact ⟨by linarith, hd⟩)
      exact ⟨√w, by rw [Real.sq_sqrt hw.1]; exact hw.2, 0, by norm_num, zero_mul _, by
        rw [Real.sq_sqrt hw.1, ← hwd]
        norm_num⟩
    · have h1 : √(8 * d) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
      have h2 : √(1 - √(8 * d)) ≤ 1 := Real.sqrt_le_one.2 (by linarith [Real.sqrt_nonneg (8 * d)])
      refine ⟨0, by norm_num, √(1 - √(8 * d)), ⟨by linarith [Real.sqrt_nonneg (1 - √(8 * d))], h2⟩,
        mul_zero _, ?_⟩
      rw [slideDepth_of_le _ (by simp), Real.sq_sqrt (by linarith), sub_sub_cancel,
        Real.sq_sqrt (by linarith)]
      ring
  · have hy2 : 0 < y ^ 2 := by positivity
    have hc : ContinuousOn (fun w => w + (1 - y ^ 2 / w) ^ 2 / 8 *
        (1 - Real.smoothTransition (2 * w))) (Icc (y ^ 2) (1 / 2)) :=
      continuousOn_id.add (((((continuousOn_const.sub (continuousOn_const.div continuousOn_id
        fun w hw => (hy2.trans_le hw.1).ne')).pow 2).div_const 8)).mul
          (continuousOn_const.sub hγ.continuousOn))
    obtain ⟨w, hw, hwd⟩ := intermediate_value_Icc (hy.trans hd) hc
      (show d ∈ Icc _ _ by
        refine ⟨?_, ?_⟩
        · simp only [div_self hy2.ne', sub_self]
          linarith
        · rw [Real.smoothTransition.one_of_one_le (by norm_num)]
          linarith)
    have hw0 : 0 < w := hy2.trans_le hw.1
    have hsq : (y / √w) ^ 2 = y ^ 2 / w := by rw [div_pow, Real.sq_sqrt hw0.le]
    refine ⟨√w, by rw [Real.sq_sqrt hw0.le]; exact hw.2, y / √w,
      abs_le.1 ((sq_le_one_iff_abs_le_one _).1 ?_), div_mul_cancel₀ _ (Real.sqrt_pos.2 hw0).ne', ?_⟩
    · rw [hsq, div_le_one hw0]
      exact hw.1
    · rw [slideDepth, hsq, Real.sq_sqrt hw0.le]
      exact hwd

/-- The fold covers the region. -/
theorem image_fold {ι : S → X × ℝ} (hrange : range ι = {p : X × ℝ | p.2 ^ 2 = c.depth p.1}) :
    c.fold ι '' {z | z.2 ∈ Icc (-1 : ℝ) 1} = {p | p.2 ^ 2 ≤ c.depth p.1} := by
  have hlevel : ∀ s, (ι s).2 ^ 2 = c.depth (ι s).1 := fun s => hrange.le (mem_range_self s)
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨⟨s, t⟩, ht, rfl⟩
    have ht2 : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_le.2 ht)
    show (t * (ι s).2) ^ 2 ≤ c.depth (c.slide (1 - t ^ 2) (ι s).1)
    rw [c.depth_slide (by nlinarith [sq_nonneg t]), ← hlevel, mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) ht2).trans (le_slideDepth _ _)
  · obtain ⟨x, y⟩ := p
    have hy : y ^ 2 ≤ c.depth x := hp
    rcases le_total (1 / 2) (c.depth x) with h | h
    · have hpos : 0 < √(c.depth x) := Real.sqrt_pos.2 (by linarith)
      obtain ⟨s, hs⟩ : (x, √(c.depth x)) ∈ range ι := by
        rw [hrange]
        exact Real.sq_sqrt (by linarith)
      refine ⟨(s, y / √(c.depth x)), abs_le.1 ?_, ?_⟩
      · rw [abs_div, abs_of_pos hpos, div_le_one hpos]
        exact Real.abs_le_sqrt hy
      · rw [fold, hs, c.slide_of_depth_ge h, div_mul_cancel₀ _ hpos.ne']
    · obtain ⟨d, hd, m, rfl⟩ := c.exists_point_eq (by norm_num) h
      rw [c.depth_point hd.1 (by linarith [hd.2])] at hy
      obtain ⟨v, hv, t, ht, htv, hvd⟩ := exists_slideDepth_eq hd.2 hy
      obtain ⟨s, hs⟩ : (c.point (v ^ 2) m, v) ∈ range ι := by
        rw [hrange]
        exact (c.depth_point (sq_nonneg v) (by linarith) m).symm
      refine ⟨(s, t), ht, ?_⟩
      rw [fold, hs, c.slide_point (sq_nonneg v), hvd, htv]

end DefectTQFT.FRS.BoundaryCollar

end

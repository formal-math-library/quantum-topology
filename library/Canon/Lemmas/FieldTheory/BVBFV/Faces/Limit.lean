/-
The limit at scale zero of the product of the forms of a collapsing subgraph.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.CollapseChart
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Frame

/-!
# The limit of the integrand of a face

At relative positions off the boundary with the ends of edges apart the product of the forms of a
collapsing subgraph has a limit at scale zero.  Read in the chart at a nearby boundary point it is
the product in the coordinates of the collapse at scale zero, up to the change of relative
positions and its determinant.

## Main results

* `BVBFV.exists_hasFDerivAt_normalise_collapse`, `BVBFV.tendsto_collapseFrame`: the differential of
  the normalised configuration and the limit of the frame of relative positions.
* `BVBFV.tendsto_collapseProduct`: **the limit.**
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k' m : ℕ} {P : PolarisedManifold n}

theorem heightLinear_injective {κ : ℝ} (hκ : κ ≠ 0)
    {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hT : Function.Injective T)
    (q : EuclideanSpace ℝ (Fin n)) : Function.Injective (heightLinear κ T q) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h0 : x 0 = 0 := by rw [← heightLinear_apply_zero κ T q x, hx]; rfl
  have h1 := congrArg horizontalPart hx
  simp only [heightLinear, add_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, h0,
    zero_smul, zero_add, ContinuousLinearMap.comp_apply, smul_apply,
    horizontalProj_eq_horizontalPart, horizontalPart_horizontalLift] at h1
  have h2 : T (horizontalPart x) = 0 := by
    have hz : horizontalPart (0 : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
      rw [← horizontalProj_eq_horizontalPart, map_zero]
    rw [hz] at h1
    exact (smul_eq_zero.1 h1).resolve_left (inv_ne_zero hκ)
  rw [← horizontalLift_horizontalPart h0, (injective_iff_map_eq_zero T).1 hT _ h2, map_zero]

theorem pointPosition_succ (v : Fin k') (z : ConfigurationVector n k' m) :
    pointPosition (Sum.inl v.succ) z = z.1 v := by
  simp [pointPosition, boundaryRelative]

variable {G : GaugeData n P.M P.N} {y₀ y : P.N}
  (hy : P.incl y ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).source) (hincl : G.incl = P.incl)
  {u : ConfigurationVector n k' m} (hu : ∀ v, 0 < u.1 v 0)

include hy hincl hu

/-- The rescaled height of the first point tends to the normal velocity. -/
theorem tendsto_collapseScale :
    Tendsto (fun t : ℝ => t⁻¹ * collapseCoord y₀ y G t (Sum.inl (0 : Fin (k' + 1)))
      ((0 : EuclideanSpace ℝ (Fin n)), u) 0) (𝓝[>] 0) (𝓝 (collapseHeight P y₀ y)) := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.tendsto _).comp
    (tendsto_collapseCoord hy hincl hu (Sum.inl 0))
  simpa [Function.comp_def, pointPosition, boundaryRelative] using h

/-- For small scales the first point is off the boundary. -/
theorem eventually_collapseScale_pos :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < collapseCoord y₀ y G t (Sum.inl (0 : Fin (k' + 1)))
      ((0 : EuclideanSpace ℝ (Fin n)), u) 0 := by
  filter_upwards [(tendsto_collapseScale hy hincl hu).eventually
    (eventually_gt_nhds (collapseHeight_pos hy)), self_mem_nhdsWithin] with t h (ht : 0 < t)
  exact pos_of_mul_pos_right h (inv_pos.2 ht).le

/-- The normalised configuration tends to the transported relative positions at scale zero. -/
theorem tendsto_normalise_collapse :
    Tendsto (fun t : ℝ => normalise (collapseCoord y₀ y G t) ((0 : EuclideanSpace ℝ (Fin n)), u))
      (𝓝[>] 0) (𝓝 (0, (boundaryCoord P y₀ y, collapseAction P y₀ y u))) := by
  set w : FaceSpace n k' m := ((0 : EuclideanSpace ℝ (Fin n)), u)
  set p := boundaryCoord P y₀ y
  set κ := collapseHeight P y₀ y
  have hκ := (collapseHeight_pos hy).ne'
  set A := heightLinear κ (boundaryFrame P y₀ y) (collapseDrift P y₀ y)
  let V : FacePoint k' m → ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun a t =>
    t⁻¹ • (collapseCoord y₀ y G t a w - horizontalLift n p)
  have hV : ∀ a, Tendsto (V a) (𝓝[>] 0) (𝓝 (κ • A (pointPosition a u))) :=
    fun a => tendsto_collapseCoord hy hincl hu a
  have hV0 : Tendsto (fun t => V (Sum.inl 0) t 0) (𝓝[>] 0) (𝓝 κ) := by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.tendsto _).comp
      (hV (Sum.inl 0))
    simpa [A, Function.comp_def, pointPosition, boundaryRelative] using h
  have hP : ∀ a, Tendsto (fun t => horizontalPart (V a t)) (𝓝[>] 0)
      (𝓝 (horizontalPart (κ • A (pointPosition a u)))) := fun a => by
    simpa [← horizontalProj_eq_horizontalPart, Function.comp_def, -map_smul] using
      ((horizontalProj n).continuous.tendsto _).comp (hV a)
  have hq : horizontalPart (κ • A (pointPosition (Sum.inl (0 : Fin (k' + 1))) u)) =
      collapseDrift P y₀ y := by
    have h : horizontalPart (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin (n + 1)) 1) = 0 := by
      ext l; simp [horizontalPart, Fin.succ_ne_zero]
    have hAe : A (pointPosition (Sum.inl (0 : Fin (k' + 1))) u) =
        EuclideanSpace.single 0 1 + horizontalLift n (κ⁻¹ • collapseDrift P y₀ y) := by
      simp [A, heightLinear, pointPosition, boundaryRelative, h]
    rw [hAe, ← horizontalProj_eq_horizontalPart, map_smul, map_add,
      horizontalProj_eq_horizontalPart, horizontalProj_eq_horizontalPart, h,
      horizontalPart_horizontalLift, zero_add, smul_inv_smul₀ hκ]
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have key : (fun t : ℝ => (t * V (Sum.inl 0) t 0, p + t • horizontalPart (V (Sum.inl 0) t),
      fun v : Fin k' => (V (Sum.inl 0) t 0)⁻¹ •
        (V (Sum.inl v.succ) t - horizontalLift n (horizontalPart (V (Sum.inl 0) t))),
      fun b : Fin m => (V (Sum.inl 0) t 0)⁻¹ •
        (horizontalPart (V (Sum.inr b) t) - horizontalPart (V (Sum.inl 0) t))))
      =ᶠ[𝓝[>] 0] fun t => normalise (collapseCoord y₀ y G t) w := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hX : ∀ a, collapseCoord y₀ y G t a w = horizontalLift n p + t • V a t := fun a => by
      rw [smul_inv_smul₀ ht.ne', add_sub_cancel]
    have hl : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
        horizontalPart (horizontalLift n p + t • x) = p + t • horizontalPart x := fun x => by
      simp only [← horizontalProj_eq_horizontalPart, map_add, map_smul]
      simp
    simp only [normalise, hX, hl, PiLp.add_apply, PiLp.smul_apply, horizontalLift_apply_zero,
      zero_add, smul_eq_mul, add_sub_add_left_eq_sub, map_add, map_smul, ← smul_sub, smul_smul]
    have h1 : (t * V (Sum.inl 0) t 0)⁻¹ * t = (V (Sum.inl 0) t 0)⁻¹ := by field_simp
    simp only [h1]
  refine Tendsto.congr' key ?_
  have hlim : ∀ a, Tendsto (fun t => (V (Sum.inl 0) t 0)⁻¹ •
      (V a t - horizontalLift n (horizontalPart (V (Sum.inl 0) t)))) (𝓝[>] 0)
      (𝓝 (pointPosition a (collapseAction P y₀ y u))) := fun a => by
    have h := (hV0.inv₀ hκ).smul ((hV a).sub (((horizontalLift n).continuous.tendsto _).comp
      (hP (Sum.inl 0))))
    rw [hq, smul_sub, inv_smul_smul₀ hκ, ← map_smul] at h
    rw [collapseAction, pointPosition_relativeAffine]
    exact h
  refine Tendsto.prodMk_nhds (by simpa using ht.mul hV0) (Tendsto.prodMk_nhds ?_
    (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun v => ?_) (tendsto_pi_nhds.2 fun b => ?_)))
  · simpa using (ht.smul (hP (Sum.inl 0))).const_add p
  · have h := hlim (Sum.inl v.succ)
    rwa [pointPosition_succ] at h
  · have h := ((horizontalProj n).continuous.tendsto _).comp (hlim (Sum.inr b))
    have hx : ∀ (x : EuclideanSpace ℝ (Fin (n + 1))) (z : EuclideanSpace ℝ (Fin n)),
        horizontalPart (x - horizontalLift n z) = horizontalPart x - z := fun x z => by
      rw [← horizontalProj_eq_horizontalPart, map_sub, horizontalProj_eq_horizontalPart,
        horizontalProj_eq_horizontalPart, horizontalPart_horizontalLift]
    have hs : ∀ (r : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))),
        horizontalPart (r • x) = r • horizontalPart x := fun r x => by
      rw [← horizontalProj_eq_horizontalPart, map_smul, horizontalProj_eq_horizontalPart]
    simp only [Function.comp_def, horizontalProj_eq_horizontalPart, hs, hx] at h
    rwa [show horizontalPart (pointPosition (Sum.inr b) (collapseAction P y₀ y u)) =
      (collapseAction P y₀ y u).2 b from horizontalPart_horizontalLift _] at h

/-- For small scales the normalised configuration lies in the region of the model and gives the
moving points. -/
theorem eventually_normalise_collapse (Γ : FaceGraph k' m P)
    (hedge : ∀ e, pointPosition (Γ.ends e).1 u ≠ pointPosition (Γ.ends e).2 u) :
    (0, (boundaryCoord P y₀ y, collapseAction P y₀ y u)) ∈ Γ.region y₀ ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      normalise (collapseCoord y₀ y G t) ((0 : EuclideanSpace ℝ (Fin n)), u) ∈ Γ.region y₀ := by
  set w : FaceSpace n k' m := ((0 : EuclideanSpace ℝ (Fin n)), u)
  have hA := heightLinear_injective (collapseHeight_pos hy).ne' (boundaryFrame_bijective hy).1
    (collapseDrift P y₀ y)
  have hpos : ∀ a, 0 ≤ pointPosition a u 0 := by
    rintro (v | b)
    · obtain rfl | ⟨v, rfl⟩ := v.eq_zero_or_eq_succ
      · simp [pointPosition, boundaryRelative]
      · rw [pointPosition_succ]; exact (hu v).le
    · simp [pointPosition]
  have hne : ∀ e, pointPosition (Γ.ends e).1 (collapseAction P y₀ y u) ≠
      pointPosition (Γ.ends e).2 (collapseAction P y₀ y u) := fun e h => by
    simp only [collapseAction, pointPosition_relativeAffine, sub_left_inj] at h
    exact hedge e (hA h)
  refine ⟨⟨le_rfl, ⟨fun a => ?_, hne⟩, fun a => ?_⟩, ?_⟩
  · simpa [collapseAction, pointPosition_relativeAffine] using hpos a
  · simp only [masterPoint, zero_smul, add_zero, ← extChartAt_incl hy]
    exact (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).map_source hy
  have hsep : ∀ e, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      pointPosition (Γ.ends e).1 (normalise (collapseCoord y₀ y G t) w).2.2 ≠
        pointPosition (Γ.ends e).2 (normalise (collapseCoord y₀ y G t) w).2.2 := fun e => by
    have hc : Continuous fun x : ℝ × FaceSpace n k' m =>
        pointPosition (Γ.ends e).1 x.2.2 - pointPosition (Γ.ends e).2 x.2.2 :=
      (((contDiff_pointPosition (r := 0) (Γ.ends e).1).sub
        (contDiff_pointPosition (r := 0) (Γ.ends e).2)).continuous
        ).comp (continuous_snd.comp continuous_snd)
    exact (((hc.tendsto _).comp (tendsto_normalise_collapse hy hincl hu)).eventually_ne
      (sub_ne_zero.2 (hne e))).mono fun t => sub_ne_zero.1
  have hline : Tendsto (fun t : ℝ => (t, w)) (𝓝[>] 0)
      (𝓝[{x : ℝ × FaceSpace n k' m | 0 < x.1}] (0, w)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_id.prodMk continuous_const).tendsto' _ _ rfl).mono_left
      nhdsWithin_le_nhds, self_mem_nhdsWithin⟩
  filter_upwards [eventually_all.2 hsep, eventually_collapseScale_pos hy hincl hu,
    hline.eventually (eventually_collapse hy hincl hu)] with t hsep' hscale hsrc
  have hb : ∀ b, collapseCoord y₀ y G t (Sum.inr b) w 0 = 0 := fun b => by
    have hs : P.incl (collapseBase y (w.1 + t • w.2.2 b)) ∈
        (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).source := hsrc.1 (Sum.inr b)
    rw [collapseCoord, collapseMap_inr, extChartAt_incl hs, horizontalLift_apply_zero]
  have hm := masterPoint_normalise (X := collapseCoord y₀ y G t) hscale.ne' hb
  refine ⟨hscale.le, ⟨fun a => ?_, hsep'⟩, fun a => ?_⟩
  · have h := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x 0) (hm a)
    simp only [masterPoint, PiLp.add_apply, PiLp.smul_apply, horizontalLift_apply_zero, zero_add,
      smul_eq_mul] at h
    refine nonneg_of_mul_nonneg_right ?_ hscale
    rw [show collapseCoord y₀ y G t (Sum.inl 0) w 0 = (normalise (collapseCoord y₀ y G t) w).1
      from rfl, h]
    exact Manifold.zero_le_extChartAt_apply_zero _ _
  · rw [hm a]
    exact (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).map_source (hsrc.1 a)

omit hy hincl hu in
/-- The differential of the normalised configuration of a collapse at a positive scale. -/
theorem exists_hasFDerivAt_normalise_collapse {t : ℝ}
    (hscale : collapseCoord y₀ y G t (Sum.inl (0 : Fin (k' + 1)))
      ((0 : EuclideanSpace ℝ (Fin n)), u) 0 ≠ 0)
    (A : FacePoint k' m → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hd1 : ∀ v, HasFDerivAt (collapseCoord y₀ y G t (Sum.inl v))
      ((A (Sum.inl v)).comp ((inclDeriv P y).comp (ContinuousLinearMap.fst ℝ _ _) +
        t • (collapseLift P y).comp
          ((pointLinear (Sum.inl v)).comp (ContinuousLinearMap.snd ℝ _ _))))
      ((0 : EuclideanSpace ℝ (Fin n)), u))
    (hd2 : ∀ b, HasFDerivAt (collapseCoord y₀ y G t (Sum.inr b))
      ((A (Sum.inr b)).comp ((horizontalLift n).comp (ContinuousLinearMap.fst ℝ _ _) +
        t • (pointLinear (Sum.inr b)).comp (ContinuousLinearMap.snd ℝ _ _)))
      ((0 : EuclideanSpace ℝ (Fin n)), u)) :
    ∃ DN : FaceSpace n k' m →L[ℝ] ℝ × FaceSpace n k' m,
      HasFDerivAt (normalise (collapseCoord y₀ y G t)) DN ((0 : EuclideanSpace ℝ (Fin n)), u) ∧
      (∀ z : FaceSpace n k' m,
        (DN z).1 = (A (Sum.inl (0 : Fin (k' + 1))) (inclDeriv P y z.1)) 0 ∧
          (DN z).2.1 = horizontalPart (A (Sum.inl (0 : Fin (k' + 1))) (inclDeriv P y z.1))) ∧
      ∀ b, DN (0, b) = (0, (0,
        fun j => ((collapseCoord y₀ y G t (Sum.inl (0 : Fin (k' + 1)))
            ((0 : EuclideanSpace ℝ (Fin n)), u) 0)⁻¹ * t) •
          A (Sum.inl j.succ) (collapseLift P y (b.1 j)),
        fun j => ((collapseCoord y₀ y G t (Sum.inl (0 : Fin (k' + 1)))
            ((0 : EuclideanSpace ℝ (Fin n)), u) 0)⁻¹ * t) •
          horizontalPart (A (Sum.inr j) (horizontalLift n (b.2 j))))) := by
  let D : FacePoint k' m → FaceSpace n k' m →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := fun a =>
    match a with
    | Sum.inl v => (A (Sum.inl v)).comp ((inclDeriv P y).comp (ContinuousLinearMap.fst ℝ _ _) +
        t • (collapseLift P y).comp
          ((pointLinear (Sum.inl v)).comp (ContinuousLinearMap.snd ℝ _ _)))
    | Sum.inr b => (A (Sum.inr b)).comp
        ((horizontalLift n).comp (ContinuousLinearMap.fst ℝ _ _) +
          t • (pointLinear (Sum.inr b)).comp (ContinuousLinearMap.snd ℝ _ _))
  have hD : ∀ a, HasFDerivAt (collapseCoord y₀ y G t a) (D a)
      ((0 : EuclideanSpace ℝ (Fin n)), u) := fun a => match a with
    | Sum.inl v => hd1 v
    | Sum.inr b => hd2 b
  obtain ⟨DN, hDN, hDNb⟩ := exists_hasFDerivAt_normalise hD hscale
  have h0 : ∀ z : FaceSpace n k' m,
      D (Sum.inl 0) z = A (Sum.inl (0 : Fin (k' + 1))) (inclDeriv P y z.1) := fun z => by
    simp [D, pointLinear]
  refine ⟨DN, hDN, fun z => ⟨by rw [(hDNb z).1, h0], by rw [(hDNb z).2.1, h0]⟩, fun b => ?_⟩
  have hb : D (Sum.inl 0) ((0 : EuclideanSpace ℝ (Fin n)), b) = 0 := by simp [h0]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [(hDNb _).1, hb]; rfl
  · rw [(hDNb _).2.1, hb, ← horizontalProj_eq_horizontalPart, map_zero]
  · rw [(hDNb _).2.2 hb]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [D, pointLinear, smul_smul]
    · simp only [D, ← horizontalProj_eq_horizontalPart]
      simp [pointLinear, smul_smul, -horizontalProj_eq_horizontalPart]

/-- The frame of relative positions at small scales tends to that of the change of charts. -/
theorem tendsto_collapseFrame {A : FacePoint k' m → ℝ →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hA : ∀ a, Tendsto (A a) (𝓝[>] 0) (𝓝 (A a 0)))
    (hA1 : ∀ v, A (Sum.inl v) 0 = collapseChange P y₀ y)
    (hA2 : ∀ b x, A (Sum.inr b) 0 x = horizontalLift n (boundaryFrame P y₀ y (horizontalPart x)))
    (b : ConfigurationVector n k' m) :
    Tendsto (fun t : ℝ => ((fun i => ((collapseCoord y₀ y G t (Sum.inl (0 : Fin (k' + 1)))
          ((0 : EuclideanSpace ℝ (Fin n)), u) 0)⁻¹ * t) •
        A (Sum.inl i.succ) t (collapseLift P y (b.1 i)),
      fun i => ((collapseCoord y₀ y G t (Sum.inl (0 : Fin (k' + 1)))
          ((0 : EuclideanSpace ℝ (Fin n)), u) 0)⁻¹ * t) •
        horizontalPart (A (Sum.inr i) t (horizontalLift n (b.2 i)))) : ConfigurationVector n k' m))
      (𝓝[>] 0) (𝓝 (relativeLinear k' m (collapseHeight P y₀ y) (boundaryFrame P y₀ y)
        (collapseDrift P y₀ y) b)) := by
  set κ := collapseHeight P y₀ y
  have hc : Tendsto (fun t : ℝ => (collapseCoord y₀ y G t (Sum.inl (0 : Fin (k' + 1)))
      ((0 : EuclideanSpace ℝ (Fin n)), u) 0)⁻¹ * t) (𝓝[>] 0) (𝓝 κ⁻¹) := by
    refine Tendsto.congr' ?_ ((tendsto_collapseScale hy hincl hu).inv₀ (collapseHeight_pos hy).ne')
    filter_upwards with t
    simp [mul_comm]
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun i => ?_) (tendsto_pi_nhds.2 fun i => ?_)
  · have h := hc.smul (((ContinuousLinearMap.apply ℝ _
      (collapseLift P y (b.1 i))).continuous.tendsto _).comp (hA (Sum.inl i.succ)))
    simp only [Function.comp_def, ContinuousLinearMap.apply_apply] at h
    rw [hA1, collapseChange_collapseLift hy, inv_smul_smul₀ (collapseHeight_pos hy).ne'] at h
    simpa [relativeLinear] using h
  · have h := hc.smul ((((horizontalProj n).comp
      (ContinuousLinearMap.apply ℝ _ (horizontalLift n (b.2 i)))).continuous.tendsto _).comp
        (hA (Sum.inr i)))
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, hA2, horizontalProj_eq_horizontalPart,
      horizontalPart_horizontalLift] at h
    simpa [relativeLinear, smul_apply] using h

omit hy hincl hu in
/-- The value at a small positive scale in the coordinates of the collapse. -/
theorem collapseProduct_eq (Γ : FaceGraph k' m P)
    {F : ∀ e, NearbyPair n → NearbyPair n [⋀^Fin (Γ.edgeDeg e)]→L[ℝ] ℝ}
    (hF : Γ.IsExtension F y₀) {t : ℝ}
    (hreg : normalise (collapseCoord y₀ y G t) ((0 : EuclideanSpace ℝ (Fin n)), u) ∈ Γ.region y₀)
    (hscale : 0 < collapseCoord y₀ y G t (Sum.inl (0 : Fin (k' + 1)))
      ((0 : EuclideanSpace ℝ (Fin n)), u) 0)
    (hsrc : ∀ᶠ w' in 𝓝 ((0 : EuclideanSpace ℝ (Fin n)), u), ∀ a,
      collapseMap y G t a w' ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).source)
    (A : FacePoint k' m → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hd1 : ∀ v, HasFDerivAt (collapseCoord y₀ y G t (Sum.inl v))
      ((A (Sum.inl v)).comp ((inclDeriv P y).comp (ContinuousLinearMap.fst ℝ _ _) +
        t • (collapseLift P y).comp
          ((pointLinear (Sum.inl v)).comp (ContinuousLinearMap.snd ℝ _ _))))
      ((0 : EuclideanSpace ℝ (Fin n)), u))
    (hd2 : ∀ b, HasFDerivAt (collapseCoord y₀ y G t (Sum.inr b))
      ((A (Sum.inr b)).comp ((horizontalLift n).comp (ContinuousLinearMap.fst ℝ _ _) +
        t • (pointLinear (Sum.inr b)).comp (ContinuousLinearMap.snd ℝ _ _)))
      ((0 : EuclideanSpace ℝ (Fin n)), u))
    {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin n))
    (fr : Basis (Fin (k' * (n + 1) + m * n)) ℝ (ConfigurationVector n k' m)) :
    wedgeValue (Γ.indexList.map fun j => (⟨Γ.degree j,
        Γ.actualForm (fun v w => (collapsePoints G y t w).1 v)
          (fun b w => (collapsePoints G y t w).2 b) j ((0 : EuclideanSpace ℝ (Fin n)), u)⟩ :
        HomForm (FaceSpace n k' m)))
        (Fin.append (fun i => (v i, 0)) fun i => (0, fr i)) =
      Γ.product y₀ F (q + (k' * (n + 1) + m * n))
        (normalise (collapseCoord y₀ y G t) ((0 : EuclideanSpace ℝ (Fin n)), u))
        (Fin.append (fun i => ((A (Sum.inl (0 : Fin (k' + 1))) (inclDeriv P y (v i))) 0,
          (horizontalPart (A (Sum.inl (0 : Fin (k' + 1))) (inclDeriv P y (v i))), 0)))
          fun i => (0, (0,
            fun j => ((collapseCoord y₀ y G t (Sum.inl (0 : Fin (k' + 1)))
                ((0 : EuclideanSpace ℝ (Fin n)), u) 0)⁻¹ * t) •
              A (Sum.inl j.succ) (collapseLift P y ((fr i).1 j)),
            fun j => ((collapseCoord y₀ y G t (Sum.inl (0 : Fin (k' + 1)))
                ((0 : EuclideanSpace ℝ (Fin n)), u) 0)⁻¹ * t) •
              horizontalPart (A (Sum.inr j) (horizontalLift n ((fr i).2 j)))))) := by
  set w : FaceSpace n k' m := ((0 : EuclideanSpace ℝ (Fin n)), u)
  obtain ⟨DN, hDN, hDNb, hvert⟩ := exists_hasFDerivAt_normalise_collapse hscale.ne' A hd1 hd2
  have hne : ∀ᶠ w' in 𝓝 w, collapseCoord y₀ y G t (Sum.inl (0 : Fin (k' + 1))) w' 0 ≠ 0 :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.continuousAt.comp
      (hd1 0).continuousAt).tendsto).eventually_ne hscale.ne'
  have hpt : ∀ a, ∀ᶠ w' in 𝓝 w,
      masterPoint a (normalise (collapseCoord y₀ y G t) w') ∈
          (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).target ∧
        collapseMap y G t a w' = (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).symm
          (masterPoint a (normalise (collapseCoord y₀ y G t) w')) := fun a => by
    filter_upwards [hsrc, hne] with w' hs hz
    have hb : ∀ b, collapseCoord y₀ y G t (Sum.inr b) w' 0 = 0 := fun b => by
      have hs' : P.incl (collapseBase y (w'.1 + t • w'.2.2 b)) ∈
          (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).source := hs (Sum.inr b)
      rw [collapseCoord, collapseMap_inr, extChartAt_incl hs', horizontalLift_apply_zero]
    rw [masterPoint_normalise hz hb a]
    exact ⟨(extChartAt _ _).map_source (hs a), ((extChartAt _ _).left_inv (hs a)).symm⟩
  have hlist : (Γ.indexList.map fun j => (⟨Γ.degree j,
        Γ.actualForm (fun v w => (collapsePoints G y t w).1 v)
          (fun b w => (collapsePoints G y t w).2 b) j w⟩ : HomForm (FaceSpace n k' m))) =
      (Γ.indexList.map fun j => (⟨Γ.degree j, Γ.modelForm y₀ F j
        (normalise (collapseCoord y₀ y G t) w)⟩ : HomForm (ℝ × FaceSpace n k' m))).map
        (fun f => HomForm.comp f DN) := by
    rw [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    rw [Γ.actualForm_eq _ _ hF hDN.differentiableAt hreg hscale hpt j, hDN.fderiv]
    rfl
  rw [hlist, wedgeValue_map_comp, ← wedgeForm_apply]
  let emb : ConfigurationVector n k' m →ₗ[ℝ] ℝ × FaceSpace n k' m :=
    (LinearMap.inr ℝ ℝ _).comp (LinearMap.inr ℝ _ _)
  have hS : finrank ℝ (LinearMap.range emb) ≤ k' * (n + 1) + m * n :=
    (LinearMap.finrank_range_le emb).trans (by rw [finrank_eq_card_basis fr, Fintype.card_fin])
  have hsplit : ⇑DN ∘ Fin.append (fun i => (v i, (0 : ConfigurationVector n k' m)))
        (fun i => ((0 : EuclideanSpace ℝ (Fin n)), fr i)) =
      Fin.append (fun i => DN (v i, 0)) (fun i => DN (0, fr i)) := by
    funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l <;> simp
  rw [hsplit]
  simp only [hvert]
  refine apply_append_congr _ (LinearMap.range emb) hS (fun i => ⟨_, rfl⟩)
    fun i => ⟨(DN (v i, 0)).2.2, ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [emb, (hDNb _).1, (hDNb _).2]

/-- **The limit at scale zero of the product of the forms of a collapsing subgraph.** -/
theorem tendsto_collapseProduct (Γ : FaceGraph k' m P)
    {F : ∀ e, NearbyPair n → NearbyPair n [⋀^Fin (Γ.edgeDeg e)]→L[ℝ] ℝ}
    (hF : Γ.IsExtension F y₀)
    (hedge : ∀ e, pointPosition (Γ.ends e).1 u ≠ pointPosition (Γ.ends e).2 u) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin n))
    (fr : Basis (Fin (k' * (n + 1) + m * n)) ℝ (ConfigurationVector n k' m)) :
    Tendsto (fun t : ℝ => wedgeValue
        (Γ.indexList.map fun j => (⟨Γ.degree j,
          Γ.actualForm (fun v w => (collapsePoints G y t w).1 v)
            (fun b w => (collapsePoints G y t w).2 b) j ((0 : EuclideanSpace ℝ (Fin n)), u)⟩ :
          HomForm (FaceSpace n k' m)))
        (Fin.append (fun i => (v i, 0)) fun i => (0, fr i)))
      (𝓝[>] 0)
      (𝓝 ((relativeLinear k' m (collapseHeight P y₀ y) (boundaryFrame P y₀ y)
          (collapseDrift P y₀ y)).det *
        Γ.product y₀ F (q + (k' * (n + 1) + m * n))
          (0, (boundaryCoord P y₀ y, collapseAction P y₀ y u))
          (Fin.append (fun i => (0, (boundaryFrame P y₀ y (v i), 0))) fun i => (0, (0, fr i))))) := by
  set w : FaceSpace n k' m := ((0 : EuclideanSpace ℝ (Fin n)), u)
  set κ := collapseHeight P y₀ y
  let c : ℝ → ℝ := fun t => (collapseCoord y₀ y G t (Sum.inl (0 : Fin (k' + 1))) w 0)⁻¹ * t
  obtain ⟨A, hA, hA1, hA2, hAd⟩ := exists_collapseDeriv hy hincl hu
  let M : ℝ → ConfigurationVector n k' m → ConfigurationVector n k' m := fun t b =>
    (fun i => c t • A (Sum.inl i.succ) t (collapseLift P y (b.1 i)),
      fun i => c t • horizontalPart (A (Sum.inr i) t (horizontalLift n (b.2 i))))
  obtain ⟨hreg0, hreg⟩ := eventually_normalise_collapse hy hincl hu Γ hedge
  have hM : ∀ b, Tendsto (fun t => M t b) (𝓝[>] 0)
      (𝓝 (relativeLinear k' m κ (boundaryFrame P y₀ y) (collapseDrift P y₀ y) b)) :=
    tendsto_collapseFrame hy hincl hu hA hA1 hA2
  -- the value at a small scale
  have hline : Tendsto (fun t : ℝ => (t, w)) (𝓝[>] 0)
      (𝓝[{x : ℝ × FaceSpace n k' m | 0 < x.1}] (0, w)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_id.prodMk continuous_const).tendsto' _ _ rfl).mono_left
      nhdsWithin_le_nhds, self_mem_nhdsWithin⟩
  have heq : (fun t : ℝ => Γ.product y₀ F (q + (k' * (n + 1) + m * n)) (normalise (collapseCoord y₀ y G t) w)
      (Fin.append (fun i => ((A (Sum.inl (0 : Fin (k' + 1))) t (inclDeriv P y (v i))) 0,
          (horizontalPart (A (Sum.inl (0 : Fin (k' + 1))) t (inclDeriv P y (v i))), 0)))
        fun i => (0, (0, M t (fr i))))) =ᶠ[𝓝[>] 0] fun t => wedgeValue
        (Γ.indexList.map fun j => (⟨Γ.degree j,
          Γ.actualForm (fun v w => (collapsePoints G y t w).1 v)
            (fun b w => (collapsePoints G y t w).2 b) j w⟩ : HomForm (FaceSpace n k' m)))
        (Fin.append (fun i => (v i, 0)) fun i => (0, fr i)) := by
    filter_upwards [hreg, hAd, eventually_collapseScale_pos hy hincl hu,
      hline.eventually ((eventually_nhdsWithin_eventually_nhds_iff_of_isOpen
        (isOpen_lt continuous_const continuous_fst)).2 (eventually_collapse hy hincl hu))]
      with t hreg hd hscale hsrc
    exact (collapseProduct_eq Γ hF hreg hscale
      ((Continuous.tendsto' (continuous_const.prodMk continuous_id) w (t, w) rfl).eventually
        (hsrc.mono fun x h => h.1)) (fun a => A a t) hd.1 hd.2 v fr).symm
  refine Tendsto.congr' heq ?_
  have hΘ : Tendsto (fun t => Γ.product y₀ F (q + (k' * (n + 1) + m * n)) (normalise (collapseCoord y₀ y G t) w))
      (𝓝[>] 0) (𝓝 (Γ.product y₀ F (q + (k' * (n + 1) + m * n)) (0, (boundaryCoord P y₀ y, collapseAction P y₀ y u)))) :=
    ((Γ.continuousOn_product hF _) _ hreg0).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_normalise_collapse hy hincl hu, hreg⟩)
  have hv : ∀ i, Tendsto (fun t => A (Sum.inl (0 : Fin (k' + 1))) t (inclDeriv P y (v i)))
      (𝓝[>] 0) (𝓝 (horizontalLift n (boundaryFrame P y₀ y (v i)))) := fun i => by
    have h := ((ContinuousLinearMap.apply ℝ _ (inclDeriv P y (v i))).continuous.tendsto _).comp
      (hA (Sum.inl (0 : Fin (k' + 1))))
    simp only [Function.comp_def, ContinuousLinearMap.apply_apply] at h
    rwa [hA1, collapseChange_inclDeriv hy] at h
  have hvec : Tendsto (fun t => Fin.append
        (fun i => ((A (Sum.inl (0 : Fin (k' + 1))) t (inclDeriv P y (v i))) 0,
          (horizontalPart (A (Sum.inl (0 : Fin (k' + 1))) t (inclDeriv P y (v i))),
            (0 : ConfigurationVector n k' m))))
        fun i => ((0 : ℝ), ((0 : EuclideanSpace ℝ (Fin n)), M t (fr i)))) (𝓝[>] 0)
      (𝓝 (Fin.append (fun i => ((0 : ℝ), (boundaryFrame P y₀ y (v i),
          (0 : ConfigurationVector n k' m))))
        fun i => ((0 : ℝ), ((0 : EuclideanSpace ℝ (Fin n)),
          relativeLinear k' m κ (boundaryFrame P y₀ y) (collapseDrift P y₀ y) (fr i))))) := by
    refine tendsto_pi_nhds.2 fun l => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · simp only [Fin.append_left]
      refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ tendsto_const_nhds)
      · simpa [Function.comp_def] using
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.tendsto _).comp (hv i)
      · simpa [Function.comp_def, horizontalProj_eq_horizontalPart] using
          ((horizontalProj n).continuous.tendsto _).comp (hv i)
    · simp only [Fin.append_right]
      exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hM (fr i)))
  have hlimit := (continuous_eval.tendsto _).comp (hΘ.prodMk_nhds hvec)
  let R : ConfigurationVector n k' m →ₗ[ℝ] ConfigurationVector n k' m :=
    relativeLinear k' m κ (boundaryFrame P y₀ y) (collapseDrift P y₀ y)
  exact hlimit.mono_right (le_of_eq (congrArg 𝓝 (apply_append_eq_det_mul
    (Γ.product y₀ F (q + (k' * (n + 1) + m * n))
      (0, (boundaryCoord P y₀ y, collapseAction P y₀ y u)))
    (fun i => ((0 : ℝ), (boundaryFrame P y₀ y (v i), (0 : ConfigurationVector n k' m))))
    ((LinearMap.inr ℝ ℝ (FaceSpace n k' m)).comp (LinearMap.inr ℝ _ _)) fr R)))

end BVBFV

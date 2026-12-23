/-
Maps that converge with their first derivatives, near a point.
-/
import Canon.Lemmas.BareCurves.HitCorner
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Maps that are close with their derivatives

## Main results

* `BareCurves.TendsC1.comp`, `BareCurves.tendsC1_of_contMDiff`: composites, and smooth families.
* `BareCurves.TendsC1.eventually_norm_sub_le`: near a point the maps are close to a linear map.
* `BareCurves.TendsC1.eventually_injective`, `BareCurves.TendsC1.eventually_eq_of_eq`: near a point
  where a map is an immersion, the maps near it are immersions and injective.
* `BareCurves.eventually_eq_of_mfderiv_eq`: two maps with different derivatives are equal at one
  point only.
-/

open Filter Manifold Metric Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H H' H'' : Type*}
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H''] {I : ModelWithCorners ℝ E H}
  {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''} {κ D Y Z : Type*}
  [TopologicalSpace D] [ChartedSpace H D] [IsManifold I 1 D] [TopologicalSpace Y]
  [ChartedSpace H' Y] [IsManifold I' 1 Y] [TopologicalSpace Z] [ChartedSpace H'' Z]
  [IsManifold I'' 1 Z] {l : Filter κ} {K : Set D}

/-- Convergence with derivatives is kept by a smooth map. -/
theorem TendsC1.comp {f' : κ → D → Y} {f : D → Y} (h : TendsC1 I I' l f' f K) {g : Y → Z}
    (hg : ContMDiff I' I'' 1 g) (hf' : ∀ k, MDifferentiable I I' (f' k))
    (hf : MDifferentiable I I' f) : TendsC1 I I'' l (fun k => g ∘ f' k) (g ∘ f) K := by
  intro ξ hξ
  have hg' := hg.mdifferentiable one_ne_zero
  simp only [tangentMap_comp hg' (hf' _), tangentMap_comp hg' hf]
  exact ((hg.continuous_tangentMap le_rfl).tendsto _).comp (h ξ hξ)

/-- The values converge locally uniformly, also for maps to a manifold. -/
theorem TendsC1.tendsto {f' : κ → D → Y} {f : D → Y} (h : TendsC1 I I' l f' f K) {p : D}
    (hp : p ∈ K) : Tendsto (fun q : κ × D => f' q.1 q.2) (l ×ˢ 𝓝 p) (𝓝 (f p)) :=
  (((FiberBundle.continuous_proj E' (TangentSpace I' (M := Y))).tendsto _).comp
    (h ⟨p, 0⟩ hp)).comp (tendsto_id.prodMap
      ((Bundle.contMDiff_zeroSection (IB := I) (n := 0) ℝ
        (TangentSpace I (M := D))).continuous.tendsto p))

/-- The maps of a smooth family converge with their derivatives. -/
theorem tendsC1_of_contMDiff {w : Z → D → Y}
    (hw : ContMDiff (I''.prod I) I' 1 fun q : Z × D => w q.1 q.2) (z : Z) :
    TendsC1 I I' (𝓝 z) w (w z) K := by
  intro ξ _
  have h1 : ∀ (z : Z) (ξ : TangentBundle I D), tangentMap I I' (w z) ξ =
      tangentMap (I''.prod I) I' (fun q : Z × D => w q.1 q.2)
        ((equivTangentBundleProd I'' Z I D).symm (⟨z, 0⟩, ξ)) := fun z ξ =>
    (tangentMap_comp_at (I' := I''.prod I) ξ (hw.mdifferentiable one_ne_zero (z, ξ.proj))
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)).trans
        (congrArg _ tangentMap_prod_right)
  simp only [h1]
  exact (((hw.continuous_tangentMap le_rfl).comp
    (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous).tendsto _).comp
      ((((Bundle.contMDiff_zeroSection (IB := I'') (n := 0) ℝ
        (TangentSpace I'' (M := Z))).continuous.tendsto z).comp tendsto_fst).prodMk_nhds
          tendsto_snd)

/-- The derivatives in a chart converge in the operator norm. -/
private theorem TendsC1.tendsto_comp [FiniteDimensional ℝ E] {f' : κ → D → E'} {f : D → E'}
    (h : TendsC1 I 𝓘(ℝ, E') l f' f K) {p : D} (hp : p ∈ K) :
    Tendsto (fun q : κ × E => (show E →L[ℝ] E' from
      (mfderiv I 𝓘(ℝ, E') (f' q.1) ((extChartAt I p).symm q.2)).comp
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) q.2)))
      (l ×ˢ 𝓝[range I] extChartAt I p p) (𝓝 (show E →L[ℝ] E' from mfderiv I 𝓘(ℝ, E') f p)) := by
  obtain ⟨C, hC, hC'⟩ := (Module.finBasis ℝ E).exists_opNorm_le (F := E')
  rw [← nhdsWithin_extChartAt_target_eq]
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_
  filter_upwards [eventually_all.2 fun j => (h.tendsto_mfderiv hp
    (Module.finBasis ℝ E j)).eventually (closedBall_mem_nhds _ (ε := ε / C) (by positivity))] with
    q hq
  exact mem_closedBall_iff_norm.2 ((hC' (M := ε / C) (by positivity) fun j =>
    mem_closedBall_iff_norm.1 (hq j)).trans_eq (mul_div_cancel₀ _ hC.ne'))

/-- The maps near a given one are, near a point, close to its derivative there. -/
theorem TendsC1.eventually_norm_sub_le [FiniteDimensional ℝ E] {f' : κ → D → E'} {f : D → E'}
    (h : TendsC1 I 𝓘(ℝ, E') l f' f K) (hf' : ∀ k, MDifferentiable I 𝓘(ℝ, E') (f' k)) {p : D}
    (hp : p ∈ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in l ×ˢ 𝓝 (p, p), ‖f' q.1 q.2.1 - f' q.1 q.2.2 - (show E →L[ℝ] E' from
      mfderiv I 𝓘(ℝ, E') f p) (extChartAt I p q.2.1 - extChartAt I p q.2.2)‖ ≤
        ε * ‖extChartAt I p q.2.1 - extChartAt I p q.2.2‖ := by
  set φ := extChartAt I p
  obtain ⟨U, hU, V, hV, hUV⟩ := eventually_prod_iff.1
    ((tendsto_snd.eventually (extChartAt_target_mem_nhdsWithin (I := I) p)).and
      ((h.tendsto_comp hp).eventually (closedBall_mem_nhds _ hε)))
  obtain ⟨r, hr, hrV⟩ := mem_nhdsWithin_iff.1 hV
  have h3 : ∀ᶠ x in 𝓝 p, x ∈ φ.source ∧ φ x ∈ ball (φ p) r ∩ range I := by
    filter_upwards [extChartAt_source_mem_nhds (I := I) p,
      (continuousAt_extChartAt (I := I) p).preimage_mem_nhds (ball_mem_nhds (φ p) hr)] with x hx hx'
      using ⟨hx, hx', mem_range_self _⟩
  filter_upwards [tendsto_fst.eventually hU, tendsto_snd.eventually
    ((continuous_fst.tendsto (p, p)).eventually h3), tendsto_snd.eventually
    ((continuous_snd.tendsto (p, p)).eventually h3)] with q hq hx hy
  have hs := (convex_ball (φ p) r).inter I.convex_range
  have h4 := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := f' q.1 ∘ φ.symm)
    (fun x hx => (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
      ((hf' q.1 _).hasMFDerivAt.comp_hasMFDerivWithinAt x (mdifferentiableWithinAt_extChartAt_symm
        (hUV hq (hrV hx)).1).hasMFDerivWithinAt)).mono inter_subset_right)
    (fun x hx => mem_closedBall_iff_norm.1 (hUV hq (hrV hx)).2) hy.2 hx.2
  rwa [Function.comp_apply, Function.comp_apply, φ.left_inv hx.1, φ.left_inv hy.1] at h4

section Immersion

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E' X] [IsManifold 𝓘(ℝ, E') ∞ X] [T2Space X]

/-- A smooth map to the model space whose derivative at `x` is the identity. -/
theorem exists_contMDiff_mfderiv_eq_id (x : X) : ∃ g : X → E', ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ g ∧
    mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') g x = ContinuousLinearMap.id ℝ E' := by
  obtain ⟨χ⟩ : Nonempty (SmoothBumpFunction 𝓘(ℝ, E') x) := inferInstance
  refine ⟨fun y => χ y • extChartAt 𝓘(ℝ, E') x y, χ.contMDiff_smul contMDiffOn_extChartAt, ?_⟩
  have h : (fun y => χ y • extChartAt 𝓘(ℝ, E') x y) =ᶠ[𝓝 x] extChartAt 𝓘(ℝ, E') x := by
    filter_upwards [χ.eventuallyEq_one] with y hy
    simp [hy]
  rw [h.mfderiv_eq, mfderiv_extChartAt_self]
  rfl

variable {f' : κ → D → X} {f : D → X} {p : D}

/-- Near a point where a map is an immersion, the maps near it are injective. -/
theorem TendsC1.eventually_eq_of_eq (h : TendsC1 I 𝓘(ℝ, E') l f' f K)
    (hf' : ∀ k, MDifferentiable I 𝓘(ℝ, E') (f' k)) (hf : MDifferentiable I 𝓘(ℝ, E') f)
    (hp : p ∈ K) (hfp : Function.Injective (mfderiv I 𝓘(ℝ, E') f p)) :
    ∀ᶠ q in l ×ˢ 𝓝 (p, p), f' q.1 q.2.1 = f' q.1 q.2.2 → q.2.1 = q.2.2 := by
  obtain ⟨g, hg, hg'⟩ := exists_contMDiff_mfderiv_eq_id (E' := E') (f p)
  have h1 : mfderiv I 𝓘(ℝ, E') (g ∘ f) p = mfderiv I 𝓘(ℝ, E') f p := by
    rw [mfderiv_comp p (hg.mdifferentiable (by simp) _) (hf p), hg']
    rfl
  obtain ⟨c, hc, hc'⟩ := LinearMap.exists_antilipschitzWith
    (show E →L[ℝ] E' from mfderiv I 𝓘(ℝ, E') f p).toLinearMap (LinearMap.ker_eq_bot.2 hfp)
  have hc0 : (0 : ℝ) < c := hc
  filter_upwards [(h.comp (hg.of_le (by simp)) hf' hf).eventually_norm_sub_le
    (fun k => (hg.mdifferentiable (by simp)).comp (hf' k)) hp (ε := (2 * c : ℝ)⁻¹) (by positivity),
    tendsto_snd.eventually ((continuous_fst.tendsto (p, p)).eventually
      (extChartAt_source_mem_nhds (I := I) p)), tendsto_snd.eventually
        ((continuous_snd.tendsto (p, p)).eventually (extChartAt_source_mem_nhds (I := I) p))]
    with q hq hx hy hxy
  refine (extChartAt I p).injOn hx hy (dist_le_zero.1 ?_)
  rw [Function.comp_apply, Function.comp_apply, hxy, sub_self, zero_sub, norm_neg, h1, map_sub,
    ← dist_eq_norm, ← dist_eq_norm] at hq
  have h2 := (hc'.le_mul_dist _ _).trans (mul_le_mul_of_nonneg_left hq hc0.le)
  rw [← mul_assoc, mul_inv, mul_left_comm, mul_inv_cancel₀ hc0.ne'] at h2
  linarith

/-- Near a point where a map is an immersion, so are the maps near it. -/
theorem TendsC1.eventually_injective (h : TendsC1 I 𝓘(ℝ, E') l f' f K)
    (hf' : ∀ k, MDifferentiable I 𝓘(ℝ, E') (f' k)) (hf : MDifferentiable I 𝓘(ℝ, E') f) (hp : p ∈ K)
    (hfp : Function.Injective (mfderiv I 𝓘(ℝ, E') f p)) :
    ∀ᶠ q in l ×ˢ 𝓝 p, Function.Injective (mfderiv I 𝓘(ℝ, E') (f' q.1) q.2) := by
  obtain ⟨g, hg, hg'⟩ := exists_contMDiff_mfderiv_eq_id (E' := E') (f p)
  have h1 : mfderiv I 𝓘(ℝ, E') (g ∘ f) p = mfderiv I 𝓘(ℝ, E') f p := by
    rw [mfderiv_comp p (hg.mdifferentiable (by simp) _) (hf p), hg']
    rfl
  have h2 := ((h.comp (hg.of_le (by simp)) hf' hf).tendsto_comp hp).eventually
    (ContinuousLinearMap.isOpen_injective.mem_nhds (show Function.Injective _ from h1 ▸ hfp))
  have h3 : Tendsto (fun q : κ × D => (q.1, extChartAt I p q.2)) (l ×ˢ 𝓝 p)
      (l ×ˢ 𝓝[range I] extChartAt I p p) :=
    tendsto_id.prodMap (tendsto_nhdsWithin_iff.2 ⟨(continuousAt_extChartAt p).tendsto,
      .of_forall fun x => mem_range_self _⟩)
  filter_upwards [h3.eventually h2, tendsto_snd.eventually (extChartAt_source_mem_nhds (I := I) p)]
    with q hq hx
  rw [← (extChartAt I p).left_inv hx]
  set x := (extChartAt I p).symm (extChartAt I p q.2)
  let B := (show E →L[ℝ] E from
    mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) (extChartAt I p q.2))
  have hB : Function.Surjective B := LinearMap.injective_iff_surjective.1
    (Function.Injective.of_comp (f := mfderiv I 𝓘(ℝ, E') (g ∘ f' q.1) x) hq)
  have h4 : Function.Injective (mfderiv I 𝓘(ℝ, E') (g ∘ f' q.1) x) :=
    Function.Injective.of_comp_right (g := B) hq hB
  rw [mfderiv_comp x (hg.mdifferentiable (by simp) _) (hf' q.1 x)] at h4
  exact Function.Injective.of_comp h4

omit [IsManifold I 1 D] in
/-- Two maps that are equal at `p`, and whose derivatives there are equal at `0` only, are equal
near `p` only at `p`. -/
theorem eventually_eq_of_mfderiv_eq {a b : D → X} (ha : MDifferentiableAt I 𝓘(ℝ, E') a p)
    (hb : MDifferentiableAt I 𝓘(ℝ, E') b p) (hab : a p = b p)
    (h : ∀ v, (show E' from mfderiv I 𝓘(ℝ, E') a p v) =
      (show E' from mfderiv I 𝓘(ℝ, E') b p v) → v = 0) : ∀ᶠ x in 𝓝 p, a x = b x → x = p := by
  obtain ⟨g, hg, hg'⟩ := exists_contMDiff_mfderiv_eq_id (E' := E') (a p)
  have hgd := hg.mdifferentiable (n := ∞) (by simp)
  have h1 := (hgd (a p)).hasMFDerivAt.comp p ha.hasMFDerivAt
  have h2 := (hgd (b p)).hasMFDerivAt.comp p hb.hasMFDerivAt
  rw [hg'] at h1
  rw [← hab, hg'] at h2
  let L := (show E →L[ℝ] E' from mfderiv I 𝓘(ℝ, E') a p) - (show E →L[ℝ] E' from
    mfderiv I 𝓘(ℝ, E') b p)
  have hL : L.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot'.2 fun v hv => h v (sub_eq_zero.1 hv)
  obtain ⟨c, -, hc⟩ := LinearMap.exists_antilipschitzWith _ hL
  have h3 := HasFDerivWithinAt.eventually_ne (f' := L) (c := 0) (h1.sub h2).2 ⟨c, hc⟩
  rw [eventually_nhdsWithin_iff] at h3
  filter_upwards [(continuousAt_extChartAt (I := I) p).eventually h3,
    extChartAt_source_mem_nhds (I := I) p] with x hx hxs hab'
  by_contra hne
  refine hx ⟨mem_range_self _, fun h4 => hne ((extChartAt I p).injOn hxs
    (mem_extChartAt_source p) h4)⟩ ?_
  change g (a ((extChartAt I p).symm (extChartAt I p x))) -
    g (b ((extChartAt I p).symm (extChartAt I p x))) = 0
  rw [(extChartAt I p).left_inv hxs, hab', sub_self]

end Immersion

end BareCurves

import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Setting
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleReparam
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The sign of the crossings of a sphere

As a sphere level contains meridian discs, the core crosses it transversally at each of their
common points, with a sign, and every longitude in the closed unit tube crosses there with the
same sign.

## Main definitions

* `Canon.SpherePair.SphereLevel.crossingSign`

## Main results

* `Canon.SpherePair.SphereLevel.crossing`
* `Canon.SpherePair.SphereLevel.eventually_pos_iff`
-/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.SpherePair.SphereLevel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {f : Circle × ℂ → M} (L : SphereLevel f)

/-- The core crosses the sphere transversally at their common points. -/
theorem crossing (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) {z : Circle}
    (hz : z ∈ L.points) : deriv (fun t => L.side (f (z * Circle.exp t, 0))) 0 ≠ 0 := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z
  set G : ℝ × ℂ → M := fun q => f (Circle.exp q.1, q.2)
  have hG : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ G (a, 0) := by
    have h := ((TQFT.isLocalDiffeomorph_circleExp.prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph) (a, (0 : ℂ))).comp _ _ (hf _)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  have h0 : L.side (G (a, 0)) = 0 := (L.tube_mem_iff _ 0 (by simp)).2 hz
  obtain ⟨y, hy⟩ := (L.side_eq_zero_iff _).1 h0
  set F : ℝ × ℂ → ℝ := fun q => L.side (G q)
  have hF : DifferentiableAt ℝ F (a, 0) :=
    (contMDiffAt_iff_contDiffAt.1 ((L.contMDiffAt_side ⟨(y, 0), hy⟩).comp (a, (0 : ℂ))
      hG.contMDiffAt)).differentiableAt hn
  -- the height grows along the collar
  set γ : ℝ → M := fun t => L.collar (y, t)
  have hγ0 : γ 0 = G (a, 0) := hy
  have hγs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ :=
    L.collar_isLocalDiffeomorph.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hk : DifferentiableAt ℝ (hG.localInverse ∘ γ) 0 := by
    refine (contMDiffAt_iff_contDiffAt.1 ?_).differentiableAt hn
    have h2 := hG.localInverse_contMDiffAt
    rw [← hγ0] at h2
    exact h2.comp 0 (hγs 0)
  have hev : F ∘ (hG.localInverse ∘ γ) =ᶠ[𝓝 0] fun t => t := by
    have ht : Tendsto γ (𝓝 0) (𝓝 (G (a, 0))) := hγ0 ▸ hγs.continuous.continuousAt
    filter_upwards [ht.eventually hG.localInverse_eventuallyEq_right] with t ht
    show L.side (G (hG.localInverse (γ t))) = t
    rw [show G (hG.localInverse (γ t)) = γ t from ht, side_collar]
  have hp0 : (hG.localInverse ∘ γ) 0 = (a, 0) := by
    show hG.localInverse (γ 0) = _
    rw [hγ0]
    exact hG.localInverse_left_inv hG.localInverse_mem_target
  have hne : fderiv ℝ F (a, 0) ≠ 0 := fun h => by
    have h1 := (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hk.hasDerivAt hp0.symm)
      |>.congr_of_eventuallyEq hev.symm |>.unique (hasDerivAt_id (0 : ℝ))
    rw [h] at h1
    simp at h1
  -- it stands still along the meridian disc
  have hdisc : ∀ u, fderiv ℝ F (a, 0) (0, u) = 0 := fun u => by
    have h1 := (hF.hasFDerivAt.comp (0 : ℂ) (hasFDerivAt_prodMk_right a 0)).unique
      ((hasFDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq (by
        filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with w hw
        exact (L.tube_mem_iff _ w (mem_closedBall_zero_iff.1 hw)).2 hz))
    exact DFunLike.congr_fun h1 u
  intro hd
  have hline : HasDerivAt (fun t => L.side (f (Circle.exp a * Circle.exp t, 0)))
      (fderiv ℝ F (a, 0) (1, 0)) 0 := by
    refine (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 (((hasDerivAt_id 0).const_add a).prodMk
      (hasDerivAt_const 0 (0 : ℂ))) (by simp)).congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp [F, G, Circle.exp_add]
  rw [hline.deriv] at hd
  refine hne (ContinuousLinearMap.ext fun ⟨t, u⟩ => ?_)
  rw [show ((t, u) : ℝ × ℂ) = t • (1, 0) + (0, u) by simp, map_add, map_smul, hd, hdisc]
  simp

open Classical in
/-- The sign with which the core crosses the sphere at a point, in the direction of the tube. It
is `-1` at parameters off the sphere whose derivative is not positive. -/
def crossingSign (z : Circle) : ℤˣ :=
  if 0 < deriv (fun t => L.side (f (z * Circle.exp t, 0))) 0 then 1 else -1

/-- Along the core the height has the sign of the crossing. -/
private theorem eventually_core_pos_iff (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    {z : Circle} (hz : z ∈ L.points) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (0 < L.side (f (z * Circle.exp t, 0)) ↔
      0 < ((L.crossingSign z : ℤ) : ℝ) * t) := by
  set g : ℝ → ℝ := fun t => L.side (f (z * Circle.exp t, 0))
  have hd := L.crossing hf hz
  have h0 : g 0 = 0 := by
    simpa [g] using (L.tube_mem_iff z 0 (by simp)).2 hz
  have hslope := hasDerivAt_iff_tendsto_slope.1
    (differentiableAt_of_deriv_ne_zero hd).hasDerivAt
  have hval : ∀ t, g t = t * slope g 0 t := fun t => by
    rcases eq_or_ne t 0 with rfl | ht
    · simp [h0]
    · simp [slope_def_field, h0, mul_div_cancel₀ _ ht]
  rw [← nhdsNE_sup_pure, eventually_sup]
  refine ⟨?_, eventually_pure.2 (by show 0 < g 0 ↔ _; simp [h0])⟩
  rcases lt_or_gt_of_ne hd with h | h
  · filter_upwards [hslope.eventually_lt_const h, self_mem_nhdsWithin] with t ht _
    have h1 : L.crossingSign z = -1 := if_neg h.not_gt
    show 0 < g t ↔ _
    rw [hval t, h1]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      Left.neg_pos_iff]
    exact ⟨fun hp => neg_of_mul_pos_left hp ht.le, fun hn => mul_pos_of_neg_of_neg hn ht⟩
  · filter_upwards [hslope.eventually_const_lt h, self_mem_nhdsWithin] with t ht _
    have h1 : L.crossingSign z = 1 := if_pos h
    show 0 < g t ↔ _
    rw [hval t, h1]
    simp only [Units.val_one, Int.cast_one, one_mul]
    exact ⟨fun hp => (pos_iff_pos_of_mul_pos hp).2 ht, fun hp => mul_pos hp ht⟩

/-- Every longitude in the closed unit tube crosses the sphere with the sign of the crossing of
the core. -/
theorem eventually_pos_iff (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) {a : ℝ}
    {z : Circle} (hz : z ∈ L.points) (ha : Circle.exp a = z) :
    ∀ᶠ t in 𝓝 a, ∀ w : ℂ, ‖w‖ ≤ 1 →
      (0 < L.side (f (Circle.exp t, w)) ↔ 0 < ((L.crossingSign z : ℤ) : ℝ) * (t - a)) := by
  classical
  have hfc : Continuous f := hf.contMDiff.continuous
  have honly : ∀ᶠ t in 𝓝 a, Circle.exp t ∈ L.points → t = a := by
    obtain ⟨P, hP, hPe⟩ := isLocalHomeomorph_circleExp a
    filter_upwards [P.open_source.mem_nhds hP, Circle.exp.continuous.continuousAt.eventually_mem
      (((L.points.erase z).finite_toSet.isClosed.isOpen_compl).mem_nhds
        (show Circle.exp a ∉ (↑(L.points.erase z) : Set Circle) by simp [ha]))] with t ht ht' hm
    refine P.injOn ht hP (hPe ▸ ?_)
    rw [ha]
    by_contra hne
    exact ht' (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hm⟩))
  have hshift : Tendsto (fun t : ℝ => t - a) (𝓝 a) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' _ _ (sub_self a)
  -- near the point the discs lie in the collar
  obtain ⟨U, V, hU, -, haU, hV, hUV⟩ := generalized_tube_lemma (isCompact_singleton (x := a))
    (isCompact_closedBall (0 : ℂ) 1) (L.collar_isOpenEmbedding.isOpen_range.preimage
      (hfc.comp (by fun_prop : Continuous fun q : ℝ × ℂ => (Circle.exp q.1, q.2))))
    fun q hq => L.mem_range_of_side_eq_zero ((L.tube_mem_iff _ _
      (mem_closedBall_zero_iff.1 hq.2)).2 (by rw [mem_singleton_iff.1 hq.1, ha]; exact hz))
  filter_upwards [honly, hshift.eventually (L.eventually_core_pos_iff hf hz),
    hU.mem_nhds (haU rfl)] with t ht hcore htU
  rw [← ha, ← Circle.exp_add, add_sub_cancel] at hcore
  intro w hw
  rcases eq_or_ne t a with rfl | hta
  · simp [(L.tube_mem_iff _ w hw).2 (ha ▸ hz)]
  -- beside the point the longitudes stay on one side
  rw [ha] at hcore
  rw [← hcore]
  have hnorm : ∀ s ∈ Icc (0 : ℝ) 1, ‖(s : ℂ) * w‖ ≤ 1 := fun s hs => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact mul_le_one₀ hs.2 (norm_nonneg _) hw
  have hcont : ContinuousOn (fun s : ℝ => L.side (f (Circle.exp t, (s : ℂ) * w))) (Icc 0 1) :=
    fun s hs => ((L.contMDiffAt_side (hUV (mk_mem_prod htU
      (hV (mem_closedBall_zero_iff.2 (hnorm s hs)))))).continuousAt.comp_of_eq
        ((hfc.comp (by fun_prop : Continuous fun s : ℝ => (Circle.exp t, (s : ℂ) *
            w))).continuousAt)
        rfl).continuousWithinAt
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, L.side (f (Circle.exp t, (s : ℂ) * w)) ≠ 0 := fun s hs h =>
    hta (ht ((L.tube_mem_iff _ _ (hnorm s hs)).1 h))
  constructor <;> intro hp <;> by_contra hn <;> push Not at hn
  · obtain ⟨s, hs, h0⟩ := intermediate_value_Icc zero_le_one hcont
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using hn, by simpa using hp.le⟩)
    exact hne s hs h0
  · obtain ⟨s, hs, h0⟩ := intermediate_value_Icc' zero_le_one hcont
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using hn, by simpa using hp.le⟩)
    exact hne s hs h0

end Canon.SpherePair.SphereLevel

end

/-
Decaying sections of a moving equation and of the reversed one along a path of frames.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameOrders
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingScale
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingSectionTransfer
import Canon.InstantonFloer.Closed.Proofs.Cylinder.SectionCokernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingCokernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.OrientationDecay

/-!
# Sections along a path of frames that rests early and late

An operator which the fields carry to a moving equation maps decaying sections to decaying
sections, and the fields of a section are a strong decaying solution with the fields of the value
as right hand side.  With gaps at both ends a bounded solution of the equation in reversed time,
with any term of order zero, is that of a decaying section.  So with the adjoint term such a
section, times the root of the density, is orthogonal to the range of the operator.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.exists_value_sections`: strong values.
* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.exists_isStrongPath_of_sections`: the
  fields of kernel sections.
* `FarTopology.InstantonClosed.Cylinder.exists_sections_eq_reversed_frames`: reversed solutions.
* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.integral_pairInner_eq_zero`: orthogonality.
-/

open Set Module Filter MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Topology RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F : ℝ → OrientedFrame o} (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  {a : ℝ} (ha : 0 ≤ a) (hFl : ∀ t, t ≤ -a → F t = F (-a)) (hFr : ∀ t, a ≤ t → F t = F a)

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] in
include ha hFl hFr in
/-- A path that rests outside an interval is the path clamped to it. -/
theorem frame_eq_clamp_of_rest (t : ℝ) : F t = F (max (-a) (min a t)) := by
  rcases le_total t (-a) with h | h
  · rw [max_eq_left ((min_le_right _ _).trans h), hFl t h]
  rcases le_total a t with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by linarith), hFr t h1]
  · rw [min_eq_right h1, max_eq_right h]

variable {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hK : IsZeroOrderPath isConnection_trivial K B)

include hF ha hFl hFr hK

/-- **The value on a decaying section** is one, and the fields of the section are a decaying
strong solution with those of the value as right hand side. -/
theorem IsMovingOperator.exists_value_sections {D : PairPath M → PairPath M}
    (hD : IsMovingOperator e F K D) {u : smoothPaths M} (hu : (u : PairPath M) ∈ sections e) :
    ∃ w : smoothPaths M, (w : PairPath M) ∈ sections e ∧ D u = w ∧
      (∀ t, HasDerivAt (fun s => (pathPairFields e F u s : Completion (PairFields e)))
        ((pathPairFields e F w t : Completion (PairFields e)) -
          (movingHessian e F t (pathPairFields e F u t) +
            B t (pathPairFields e F u t : Completion (PairFields e)))) t) ∧
      ∃ κ > 0, IsDecayingPath κ fun t => (pathPairFields e F u t : Completion (PairFields e)) := by
  obtain ⟨As, hAs, hAj, -⟩ := exists_orderPaths (e := e) F hF (frame_eq_clamp_of_rest ha hFl hFr)
  obtain ⟨δ, hδ, hb⟩ := mem_sections_iff.1 hu
  obtain ⟨w, hw, hwb, hweak⟩ := hD.exists_value hF hFl hFr hAs hAj hK hb
  have hb0 := (isBddPairPath_iff_pathPairFields hF hFl hFr (weightExponent 0 0) u).1
    (isBddPairPath_exp_smul_of_le (neg_nonpos.2 hδ.le) hδ.le hb)
  simp only [weightExponent, zero_mul, add_zero, Real.exp_zero, one_smul] at hb0
  obtain ⟨q, -, hqd, -⟩ := hb0.exists_deriv _ (exists_jetNorm_le_extendedHessian _)
  refine ⟨w, mem_sections_iff.2 ⟨δ, hδ, hwb⟩, hw, fun t => ?_, δ, hδ, ?_⟩
  · have hd : HasDerivAt (fun s => (pathPairFields e F u s : Completion (PairFields e)))
        (q t : Completion (PairFields e)) t := by
      simpa [SpectralFlow.SolvableOperator.embed_zero] using hqd 0 t
    refine hd.congr_deriv (ext_inner_right ℝ fun z => ?_)
    induction z using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih φ =>
      have h := (hweak φ t).unique (hd.inner ℝ (hasDerivAt_const t _))
      simp only [movingHessian, LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply,
        inner_zero_right, zero_add, inner_neg_right, hK.apply_coe, Completion.inner_coe] at h ⊢
      rw [← inner_frameHessian] at h
      simp only [inner_sub_left, inner_add_left, inner_neg_left, Completion.inner_coe]
      linarith
  · obtain ⟨-, ⟨C, hC⟩, C', hC'⟩ := mem_weightedBounded_weightExponent_iff.1
      (coe_pathPairFields_mem_weightedBounded hF hFl hFr hb)
    refine ⟨max C C', fun t => ?_⟩
    rcases le_total t 0 with h | h
    · refine (hC t h).trans (le_of_le_of_eq
        (mul_le_mul_of_nonneg_right (le_max_left C C') (Real.exp_pos _).le) ?_)
      rw [abs_of_nonpos h, neg_neg, neg_mul, mul_neg, neg_neg]
    · refine (hC' t h).trans (le_of_le_of_eq
        (mul_le_mul_of_nonneg_right (le_max_right C C') (Real.exp_pos _).le) ?_)
      rw [abs_of_nonneg h]

/-- **The fields of a kernel section** are a bounded strong solution. -/
theorem IsMovingOperator.exists_isStrongPath_of_sections {D : PairPath M → PairPath M}
    (hD : IsMovingOperator e F K D) {u : smoothPaths M} (hu : (u : PairPath M) ∈ sections e)
    (hDu : D u = 0) :
    ∃ x : ℝ →ᵇ Completion (PairFields e),
      (∀ t, x t = (pathPairFields e F u t : Completion (PairFields e))) ∧
        IsWeakPath toCompletion (movingHessian e F) B 0 x ∧
          IsStrongPath toCompletion (movingHessian e F) B x := by
  obtain ⟨w, -, hw, hd, κ, hκ, hdec⟩ := hD.exists_value_sections hF ha hFl hFr hK hu
  have hw0 : w = 0 := Subtype.ext (hw.symm.trans hDu)
  obtain ⟨C, hC⟩ := id hdec
  set x := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => (pathPairFields e F u t : Completion (PairFields e)))
    (continuous_iff_continuousAt.2 fun t => (hd t).continuousAt) |C| fun t =>
      (hC t).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
        (mul_le_of_le_one_right (abs_nonneg C)
          (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t]))))
  have hstrong : ∀ t, HasDerivAt x
      (-(movingHessian e F t (pathPairFields e F u t) + B t (x t))) t := fun t =>
    (hd t).congr_deriv (by simp [hw0, x, Completion.coe_zero])
  refine ⟨x, fun _ => rfl, fun φ t => ?_, ⟨κ, hκ, hdec⟩, pathPairFields e F u, fun _ => rfl,
    hstrong⟩
  refine ((hstrong t).inner ℝ (hasDerivAt_const t _)).congr_deriv ?_
  have hs := inner_movingHessian (e := e) F t (pathPairFields e F u t) φ
  simp only [toCompletion_apply] at hs
  simp only [x, BoundedContinuousFunction.coe_ofNormedAddCommGroup, inner_zero_right, zero_add,
    inner_neg_left, inner_add_left, Pi.zero_apply, inner_zero_left, toCompletion_apply, hs]
  ring

/-- **Bounded solutions in reversed time are decaying sections**, for any term of order zero with
exponential limits and gaps at both ends. -/
theorem exists_sections_eq_reversed_frames {Bp Bm : Completion (PairFields e) →L[ℝ]
      Completion (PairFields e)} {κ C μp μm : ℝ}
    (hκ : 0 < κ) (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
    (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t))
    (hp : IsEndGap toCompletion (movingHessian e F (-a)) Bp μp)
    (hm : IsEndGap toCompletion (movingHessian e F a) Bm μm)
    {x : ℝ →ᵇ Completion (PairFields e)}
    (hx : IsWeakPath toCompletion (fun t => movingHessian e F (-t)) B 0 x) :
    ∃ c : smoothPaths M, (c : PairPath M) ∈ sections e ∧
      ∀ t, (smoothField e c t : Completion (PairFields e)) = x (-t) := by
  set F' : ℝ → OrientedFrame o := fun t => F (-t)
  have hF' : ∀ i j, IsSmoothFamily fun t y => e.transition (F' t) y i j := fun i j =>
    ((hF i j).comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd) :)
  have hFl' : ∀ t, t ≤ -a → F' t = F' (-a) := fun t ht => by
    show F (-t) = F (-(-a))
    rw [neg_neg, hFr (-t) (by linarith)]
  have hFr' : ∀ t, a ≤ t → F' t = F' a := fun t ht => hFl (-t) (by linarith)
  obtain ⟨As, hAs, hAj, -⟩ :=
    exists_orderPaths (e := e) F' hF' (frame_eq_clamp_of_rest ha hFl' hFr')
  have hzero : (fun _ : ℝ => ((0 : PairFields e) : Completion (PairFields e))) = 0 :=
    funext fun _ => Completion.coe_zero
  have hx' : IsWeakPath toCompletion (movingHessian e F') B
      (fun t => ((0 : PairFields e) : Completion (PairFields e))) x := by
    rw [hzero]
    exact hx
  have hm' : IsEndGap toCompletion (movingHessian e F' (-a)) Bm μm := by
    have h : movingHessian e F' (-a) = movingHessian e F a := by
      simp only [movingHessian, F', neg_neg]
    rwa [h]
  obtain ⟨r, hr, -, hxr⟩ := exists_decay_path (i := toCompletion (S := PairFields e))
    (A := movingHessian e F') (x := ⇑x)
    (f := fun _ => ((0 : PairFields e) : Completion (PairFields e))) (a := a)
    (fun t ht => by rw [movingHessian, movingHessian, hFr' t ht])
    (fun t ht => by rw [movingHessian, movingHessian, hFl' t ht]) B.continuous hKp hKm hκ
    (show IsEndGap toCompletion (movingHessian e F' a) Bp μp from hp) hm' hx'
    x.continuous x.norm_coe_le_norm one_pos (by
      rw [hzero]
      exact zero_mem _)
  obtain ⟨p, hpb, hpx⟩ := exists_weightedFieldPath_of_isWeakPath (a := a) hFl' hFr' hAs hAj
    (exists_eigenScale_movingHessian F') hK (c := -r) (d := r) (q := fun _ => 0)
    (fun n j => by simpa only [smul_zero, map_zero] using
      isBddSmooth_const (0 : Completion (PairFields e)) j) hxr hx'
  have hc : IsBddPairPath e fun t => Real.exp (weightExponent (-r) r t) • toPair (p (-t)) := by
    convert (isBddPairPath_toPair isConnection_trivial hpb).reverse using 1
    funext t
    rw [map_smul, weightExponent_apply_neg, neg_neg]
  refine ⟨⟨fun t => toPair (p (-t)), mem_smoothPaths_of_exp_smul hc⟩,
    mem_sections_iff.2 ⟨r, hr, hc⟩, fun t => ?_⟩
  rw [← hpx (-t)]
  exact congrArg _ (toPair_injective (toPair_smoothField _ t))

omit ha hK in
/-- A decaying section times the root of the density decays. -/
theorem toPair_pathPairFields_mem_sections {c : smoothPaths M}
    (hc : (c : PairPath M) ∈ sections e) :
    (fun t => toPair (pathPairFields e F c t)) ∈ sections e := by
  obtain ⟨δ, hδ, hb⟩ := mem_sections_iff.1 hc
  refine mem_sections_iff.2 ⟨δ, hδ, ?_⟩
  simpa only [map_smul] using isBddPairPath_toPair isConnection_trivial
    ((isBddPairPath_iff_pathPairFields hF hFl hFr _ c).1 hb)

/-- **Orthogonality to the range.**  A decaying section whose fields, reversed in time, solve the
reversed equation with the adjoint term is, times the root of the density, orthogonal to the
values on the decaying sections. -/
theorem IsMovingOperator.integral_pairInner_eq_zero {D : PairPath M → PairPath M}
    (hD : IsMovingOperator e F K D)
    {B' : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) {x : ℝ →ᵇ Completion (PairFields e)}
    (hx : IsWeakPath toCompletion (fun t => movingHessian e F (-t)) B' 0 x)
    {c : smoothPaths M} (hc : (c : PairPath M) ∈ sections e)
    (hcx : ∀ t, (smoothField e c t : Completion (PairFields e)) = x (-t)) {u : PairPath M}
    (hu : u ∈ sections e) :
    ∫ t, ∫ z, pairInner (D u t) (toPair (pathPairFields e F c t)) z
      ∂Manifold.frameVolume e.toFun = 0 := by
  set us : smoothPaths M := ⟨u, ⟨⟨hu.1, hu.2.1⟩, hu.2.2.1⟩⟩
  obtain ⟨w, -, hw, hd, κ, hκ, hdec⟩ := hD.exists_value_sections hF ha hFl hFr hK (u := us) hu
  obtain ⟨δ, hδ, hb⟩ := mem_sections_iff.1 hc
  have hself : ∀ t, pathPairFields e (fun _ => e) c t = smoothField e c t := fun t =>
    FrameFields.ext' (funext fun z => by simp [pathPairFields_apply, rootDensity_self])
  have hxd : IsDecayingPath δ x := by
    obtain ⟨-, ⟨C, hC⟩, C', hC'⟩ := mem_weightedBounded_weightExponent_iff.1
      (coe_pathPairFields_mem_weightedBounded (F := fun _ => e) (a := a)
        (fun i j => (contMDiff_transition e e i j).comp contMDiff_snd) (fun _ _ => rfl)
        (fun _ _ => rfl) hb)
    refine ⟨max C C', fun t => ?_⟩
    have h := hcx (-t)
    rw [neg_neg] at h
    rw [← h, ← hself]
    rcases le_total (-t) 0 with ht | ht
    · refine (hC (-t) ht).trans (le_of_le_of_eq
        (mul_le_mul_of_nonneg_right (le_max_left C C') (Real.exp_pos _).le) ?_)
      rw [abs_of_nonneg (neg_nonpos.1 ht)]
      ring_nf
    · refine (hC' (-t) ht).trans (le_of_le_of_eq
        (mul_le_mul_of_nonneg_right (le_max_right C C') (Real.exp_pos _).le) ?_)
      rw [abs_of_nonpos (neg_nonneg.1 ht)]
  obtain ⟨Cu, hCu⟩ := hdec
  have h0 := integral_inner_eq_zero_of_reversed hadj hδ hxd hx (w := pathPairFields e F us) hd
    (C := |Cu|) (fun t => (hCu t).trans ((mul_le_mul_of_nonneg_right (le_abs_self Cu)
      (Real.exp_pos _).le).trans (mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])))))
    (fun t => (pathPairFields e F w t : Completion (PairFields e)))
    fun t => by simp only [toCompletion_apply]; abel
  refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans h0
  show _ = ⟪(pathPairFields e F w t : Completion (PairFields e)), x (-t)⟫
  rw [← hcx, Completion.inner_coe, FrameFields.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show pairInner (D us t) _ z = ⟪pathPairFields e F w t z, smoothField e c t z⟫
  rw [hw, pathPairFields_apply, real_inner_smul_left, ← real_inner_smul_right,
    ← pathPairFields_apply, Submodule.coe_inner, ← pairVec_toPair, ← pairVec_toPair,
    toPair_smoothField, inner_pairVec]
  rfl

end FarTopology.InstantonClosed.Cylinder

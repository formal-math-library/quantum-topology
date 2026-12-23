/-
The switched terms along families of paths of frames, with the centres moving too.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameFamilyLifts
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingLocallyFramed
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingPathModels

/-!
# Switched terms along moving frames

A switch operator with centres `(a, b)` is the translate by `a` of the deformed operator with the
switch at `b - a`, so it is a moving operator along the translated frames with the translated
deformed term.  Where frames move smoothly with a parameter and rest outside one interval and the
terms have lifts continuous in the parameter, so have the switched terms, jointly in the two
centres.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.translate`: translates.
* `FarTopology.InstantonClosed.exists_switchFamily_frames`: the switched terms.
* `FarTopology.InstantonClosed.exists_exp_rates_translate`: their rates.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- Exponential rates at both ends of a bounded path are kept by a translation of the time. -/
theorem exists_exp_rates_translate {E : Type*} [NormedAddCommGroup E] (B : ℝ →ᵇ E) {Xm Xp : E}
    {C κ : ℝ} (hκ : 0 ≤ κ) (hm : ∀ t, t ≤ 0 → ‖B t - Xm‖ ≤ C * Real.exp (κ * t))
    (hp : ∀ t, 0 ≤ t → ‖B t - Xp‖ ≤ C * Real.exp (-κ * t)) (a : ℝ) :
    ∃ C', (∀ t, t ≤ 0 → ‖B (t - a) - Xm‖ ≤ C' * Real.exp (κ * t)) ∧
      ∀ t, 0 ≤ t → ‖B (t - a) - Xp‖ ≤ C' * Real.exp (-κ * t) := by
  set N := |C| + (‖B‖ + ‖Xm‖ + ‖Xp‖)
  have hN : 0 ≤ N := by positivity
  have key : ∀ {x y : ℝ} {n : ℝ}, n ≤ N → y ≤ κ * |a| + x →
      n * Real.exp y ≤ N * Real.exp (κ * |a|) * Real.exp x := fun {x y n} hn hy => by
    rw [mul_assoc, ← Real.exp_add]
    exact (mul_le_mul_of_nonneg_right hn (Real.exp_pos y).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hy) hN)
  refine ⟨N * Real.exp (κ * |a|), fun t ht => ?_, fun t ht => ?_⟩
  · rcases le_total (t - a) 0 with h | h
    · refine ((hm _ h).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)).trans
        (key (le_add_of_nonneg_right (by positivity)) ?_)
      nlinarith [neg_abs_le a]
    · have hy : 0 ≤ κ * |a| + κ * t := by nlinarith [neg_abs_le a]
      refine le_trans ?_ (key (n := ‖B‖ + ‖Xm‖) (by linarith [abs_nonneg C, norm_nonneg Xp]) hy)
      rw [Real.exp_zero, mul_one]
      exact (norm_sub_le _ _).trans (add_le_add (B.norm_coe_le_norm _) le_rfl)
  · rcases le_total 0 (t - a) with h | h
    · refine ((hp _ h).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)).trans
        (key (le_add_of_nonneg_right (by positivity)) ?_)
      nlinarith [le_abs_self a]
    · have hy : 0 ≤ κ * |a| + -κ * t := by nlinarith [le_abs_self a]
      refine le_trans ?_ (key (n := ‖B‖ + ‖Xp‖) (by linarith [abs_nonneg C, norm_nonneg Xm]) hy)
      rw [Real.exp_zero, mul_one]
      exact (norm_sub_le _ _).trans (add_le_add (B.norm_coe_le_norm _) le_rfl)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- A translate of a smooth path of pairs is smooth. -/
theorem shift_mem_smoothPaths (c : ℝ) {u : PairPath M} (hu : u ∈ smoothPaths M) :
    shift c u ∈ smoothPaths M := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × M => (p.1 - c, p.2) :=
    ((contDiff_id.sub contDiff_const).comp_contMDiff contMDiff_fst).prodMk contMDiff_snd
  exact ⟨⟨hu.1.1.comp h, fun i => (hu.1.2 i).comp h⟩, fun t x => hu.2 (t - c) x⟩

omit [T2Space M] in
/-- **Translates of moving operators** are moving operators along the translated frames. -/
theorem Cylinder.IsMovingOperator.translate {F : ℝ → OrientedFrame o}
    {K : ℝ → End ℝ (PairFields e)} {D : PairPath M → PairPath M}
    (h : IsMovingOperator e F K D) (c : ℝ) :
    IsMovingOperator e (fun t => F (t - c)) (fun t => K (t - c))
      fun u => shift c (D (shift (-c) u)) := fun u t => by
  set v : smoothPaths M := ⟨shift (-c) u, shift_mem_smoothPaths (-c) u.2⟩
  obtain ⟨z, hz, hd⟩ := h v (t - c)
  have hv : ∀ s, pathPairFields e F v (s - c) = pathPairFields e (fun t => F (t - c)) u s :=
    fun s => FrameFields.ext' (funext fun x => by
      rw [pathPairFields_apply, pathPairFields_apply, show smoothField e v (s - c) =
        smoothField e u s from toPair_injective (by
          simp only [toPair_smoothField, v, shift, sub_neg_eq_add, sub_add_cancel])])
  refine ⟨z, hz, fun φ => ?_⟩
  have h' := (hd φ).comp_sub_const t c
  simp only [hv] at h'
  exact h'

/-- Lifts of deformed terms at two frames differ by those of the terms and of the parts of the
frames, without a weight. -/
theorem exists_norm_deformed_lift_sub_le_frames [ConnectedSpace M] {n : ℕ} (hn : 2 ≤ n) :
    ∃ C, 0 ≤ C ∧ ∀ (f g : OrientedFrame o) {K K' : End ℝ (PairFields e)} {σ : ℝ}
      {X X' X₀ X₀' Y : Completion (PairFields e) →L[ℝ] Completion (PairFields e)},
      σ ∈ Icc (0 : ℝ) 1 →
      (∀ u, X ((trivialScale e).embed n u) =
        (trivialScale e).embed n ((K + σ • deformIncrement e f K) u)) →
      (∀ u, X' ((trivialScale e).embed n u) =
        (trivialScale e).embed n ((K' + σ • deformIncrement e g K') u)) →
      (∀ u, X₀ ((trivialScale e).embed n u) = (trivialScale e).embed n (K u)) →
      (∀ u, X₀' ((trivialScale e).embed n u) = (trivialScale e).embed n (K' u)) →
      (∀ u, Y ((trivialScale e).embed n u) = (trivialScale e).embed n
        ((frameHessian e f - complexPart (pairIEnd e) (frameHessian e f)) u -
          (frameHessian e g - complexPart (pairIEnd e) (frameHessian e g)) u)) →
      ‖X - X'‖ ≤ C * ‖X₀ - X₀'‖ + ‖Y‖ := by
  obtain ⟨C, hC, hlip⟩ := exists_norm_deformed_lift_sub_le (e := e) hn
  refine ⟨C, hC, fun f g K K' σ X X' X₀ X₀' Y hσ hX hX' h₀ h₀' hY => ?_⟩
  have hZ : ∀ u, (X' + σ • Y) ((trivialScale e).embed n u) = (trivialScale e).embed n
      ((K' + σ • deformIncrement e f K') u) - (0 : ℝ) • (trivialScale e).embed n u := fun u => by
    rw [zero_smul, sub_zero, add_apply, smul_apply, hX', hY, ← map_smul, ← map_add,
      ← deformed_sub_frame f g K' σ u, add_sub_cancel]
  refine (norm_sub_le_norm_sub_add_norm_sub X (X' + σ • Y) X').trans
    (add_le_add (hlip f hσ (fun u => by rw [zero_smul, sub_zero, hX]) hZ h₀ h₀') ?_)
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hσ.2

/-- The switched terms along one member. -/
theorem exists_switchFamily_member [ConnectedSpace M] {F : ℝ → OrientedFrame o}
    (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {R : ℝ}
    (hl : ∀ t, t ≤ -R → F t = e) (hu : ∀ t, R ≤ t → F t = e) {K : ℝ → End ℝ (PairFields e)}
    {B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hK : IsZeroOrderPath isConnection_trivial K B₀) {s : ℝ → ℝ} (hs : ∀ j, IsBddSmooth j s) :
    ∃ B : ℝ × ℝ → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ p : ℝ × ℝ, IsZeroOrderPath isConnection_trivial
        (fun t => K (t - p.1) + s (t - p.2) • deformIncrement e (F (t - p.1)) (K (t - p.1)))
        (B p)) ∧
      ∀ n, 2 ≤ n →
        ∃ Bn : ℝ × ℝ → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
          Continuous Bn ∧ ∀ p t x, ((trivialScale e).inclusion ^ n) (Bn p t x) =
            B p t (((trivialScale e).inclusion ^ n) x) := by
  obtain ⟨_, hc⟩ := exists_isZeroOrderPath_complexLinearTerm hF (a := R)
    (fun t ht => (hl t ht).trans (hl _ le_rfl).symm)
    (fun t ht => (hu t ht).trans (hu _ le_rfl).symm) hK
  obtain ⟨_, hn⟩ := hK.exists_smul (s := fun _ => (-1 : ℝ)) (isBddSmooth_const _)
  obtain ⟨_, hi⟩ := hc.exists_add hn
  obtain ⟨B, hB, hBl⟩ := hK.exists_switchFamily hi hs
  refine ⟨B, fun p => ?_, hBl⟩
  convert hB p using 1
  funext t
  simp only [deformIncrement]
  module

/-- **The switched terms along moving frames.**  With a parameter in the unit interval put at a
second centre, the deformed terms moved to a first centre have lifts continuous in the parameter
and the two centres. -/
theorem exists_switchFamily_frames [ConnectedSpace M] {F : ℝ → ℝ → OrientedFrame o}
    (hF : ∀ i j, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 i j)
    {R : ℝ} (hl : ∀ q t, t ≤ -R → F q t = e) (hu : ∀ q t, R ≤ t → F q t = e)
    {Z : Type*} [TopologicalSpace Z] {r : Z → ℝ} (hr : Continuous r)
    {K : Z → ℝ → End ℝ (PairFields e)}
    {B₀ : Z → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hK : ∀ z, IsZeroOrderPath isConnection_trivial (K z) (B₀ z))
    (hlift : ∀ n, 2 ≤ n →
      ∃ Bn : Z → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
        Continuous Bn ∧ ∀ z t u,
          Bn z t ((trivialScale e).embed n u) = (trivialScale e).embed n (K z t u))
    {s : ℝ → ℝ} (hs : ∀ j, IsBddSmooth j s) (hs01 : ∀ t, s t ∈ Icc (0 : ℝ) 1) :
    ∃ B : Z × ℝ × ℝ → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ q : Z × ℝ × ℝ, IsZeroOrderPath isConnection_trivial
        (fun t => K q.1 (t - q.2.1) + s (t - q.2.2) •
          deformIncrement e (F (r q.1) (t - q.2.1)) (K q.1 (t - q.2.1))) (B q)) ∧
      ∀ n, 2 ≤ n →
        ∃ Bn : Z × ℝ × ℝ → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
          Continuous Bn ∧ ∀ q t x, ((trivialScale e).inclusion ^ n) (Bn q t x) =
            B q t (((trivialScale e).inclusion ^ n) x) := by
  have hz := fun z => exists_switchFamily_member
    (fun i j => isSmoothFamily_transition_family F hF (r z) i j) (fun t ht => hl _ t ht)
    (fun t ht => hu _ t ht) (hK z) hs
  choose B hB hBl using hz
  refine ⟨fun q => B q.1 q.2, fun q => hB q.1 q.2, fun n hn => ?_⟩
  choose Bn hBn hBnl using fun z => hBl z n hn
  obtain ⟨Kn, hKn, hKe⟩ := hlift n hn
  obtain ⟨C, hC, hlip⟩ := exists_norm_deformed_lift_sub_le_frames (e := e) hn
  obtain ⟨D, hD, hDG, hDend⟩ :=
    exists_mulField_eq_frameHessian_sub_complexPart (e := e) (fun q : ℝ × ℝ => F q.1 q.2) hF
  obtain ⟨LD, hLDc, hLD⟩ := exists_continuous_mulLifts (e := e) (Z := fun q t => D (q, t)) hD
    (R := R) (fun q t ht => hDend _ _ ((hl q t ht).trans (hl q _ le_rfl).symm))
    (fun q t ht => hDend _ _ ((hu q t ht).trans (hu q _ le_rfl).symm)) hn
  refine ⟨fun q => Bn q.1 q.2, continuous_of_dist_le_mul (f := Bn)
    (hKn.prodMk (hLDc.comp hr)) hBn (C := C + 1) fun z z' p => ?_, fun q => hBnl q.1 q.2⟩
  have hemb : ∀ z t u, Bn z p t ((trivialScale e).embed n u) = (trivialScale e).embed n
      ((K z (t - p.1) + s (t - p.2) •
        deformIncrement e (F (r z) (t - p.1)) (K z (t - p.1))) u) := fun z t u => by
    refine (trivialScale e).injective_inclusion_pow n ?_
    rw [hBnl, inclusion_pow_embed_self, inclusion_pow_embed_self, (hB z p).apply_coe]
  refine (BoundedContinuousFunction.dist_le (mul_nonneg (by linarith) dist_nonneg)).2 fun t => ?_
  rw [dist_eq_norm]
  have hY : ∀ u, (LD (r z) (t - p.1) - LD (r z') (t - p.1)) ((trivialScale e).embed n u) =
      (trivialScale e).embed n ((frameHessian e (F (r z) (t - p.1)) -
          complexPart (pairIEnd e) (frameHessian e (F (r z) (t - p.1)))) u -
        (frameHessian e (F (r z') (t - p.1)) -
          complexPart (pairIEnd e) (frameHessian e (F (r z') (t - p.1)))) u) := fun u => by
    rw [sub_apply, hLD, hLD, ← hDG (r z, t - p.1), ← hDG (r z', t - p.1), map_sub]
  refine ((hlip _ _ (hs01 _) (hemb z t) (hemb z' t) (hKe z _) (hKe z' _) hY).trans ?_).trans_eq
    (add_one_mul C _).symm
  exact add_le_add (mul_le_mul_of_nonneg_left ((dist_eq_norm _ _).symm.trans_le
      ((BoundedContinuousFunction.dist_coe_le_dist _).trans (le_max_left _ _))) hC)
    ((dist_eq_norm _ _).symm.trans_le
      ((BoundedContinuousFunction.dist_coe_le_dist _).trans (le_max_right _ _)))

end FarTopology.InstantonClosed

end

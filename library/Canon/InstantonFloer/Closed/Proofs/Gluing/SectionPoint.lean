/-
Weighted paths of the moving model as decaying pairs, with bounds in the supremum.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyOperator
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingSectionTransfer
import Canon.InstantonFloer.Closed.Proofs.Cylinder.SmoothKernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.FrameFamily
import Canon.Lemmas.InstantonFloer.Closed.FlatConnection
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.InstantonFloer.Closed.Proofs.Cylinder.PointwiseOrders

/-!
# Pairs of weighted paths of the model

A path of pairs in frames resting at both ends is read as a path of fields of the first frame.
From the third order of the scale the norm of the field bounds the components of the pair and
their derivatives along the first frame in the supremum, uniformly in time.  So a path whose fields
are a bounded path times a weight which decays exponentially at both ends has components bounded
by the weight and the bounded path, and so has the difference of two.

* `FarTopology.InstantonClosed.exists_norm_le_embed_pathPairFields_of_bound`: one constant for all
  paths of frames with one bound on their densities.
* `FarTopology.InstantonClosed.exists_norm_le_embed_pathPairFields`,
  `FarTopology.InstantonClosed.exists_norm_le_embed_movingField`: the bounds at one time.
* `FarTopology.InstantonClosed.exists_norm_le_weighted_pathPairFields`,
  `FarTopology.InstantonClosed.exists_norm_le_weighted_movingField`: the weighted bounds.
-/

open scoped Manifold ContDiff Quaternion Topology BoundedContinuousFunction
open Set UniformSpace InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- A component of the value of a field is at most the value. -/
theorem norm_toPair_le (q : PairFields e) (x : M) :
    ‖(toPair q).1 x‖ ≤ ‖q x‖ ∧ ∀ i, ‖(toPair q).2 i x‖ ≤ ‖q x‖ := by
  have h : ∀ k, ‖(q x).1 k‖ ≤ ‖q x‖ := fun k => PiLp.norm_apply_le (q x).1 k
  exact ⟨h 0, fun i => h i.succ⟩

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The derivative along the frame of a difference. -/
theorem deriv_fun_sub_apply {g g' : M → ℍ[ℝ]} {x : M}
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g x) (hg' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g' x)
    (i : Fin 3) : e.deriv i (fun y => g y - g' y) x = e.deriv i g x - e.deriv i g' x := by
  simp only [sub_eq_add_neg]
  rw [e.deriv_fun_add i (q := fun y => -g' y) hg hg'.neg]
  exact congrArg _
    (InstantonFloer.Closed.deriv_clm_comp e (-ContinuousLinearMap.id ℝ ℍ[ℝ]) hg' i)

/-- **The bounds at one time with one constant**: for all paths of frames whose inverse roots of
the densities are bounded by `K` with their derivatives along the first frame. -/
theorem exists_norm_le_embed_pathPairFields_of_bound (e : OrientedFrame o) {n : ℕ} (hn : 3 ≤ n)
    (K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ F : ℝ → OrientedFrame o,
      (∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) →
      (∀ t x, |(rootDensity e (F t) x)⁻¹| ≤ K ∧
        ∀ i, |Manifold.frameDeriv e.toFun i (fun y => (rootDensity e (F t) y)⁻¹) x| ≤ K) →
      ∀ (u : smoothPaths M) t x,
      ‖((u : PairPath M) t).1 x‖ ≤ C *
        ‖(solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (pathPairFields e F u t)‖ ∧
      ∀ i, ‖e.deriv i ((u : PairPath M) t).1 x‖ ≤ C *
          ‖(solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (pathPairFields e F u t)‖ ∧
        ‖((u : PairPath M) t).2 i x‖ ≤ C *
          ‖(solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (pathPairFields e F u t)‖ ∧
        ∀ a, ‖e.deriv a (((u : PairPath M) t).2 i) x‖ ≤ C *
          ‖(solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (pathPairFields e F u t)‖ := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e)
    (isConnection_trivial (M := M))
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  obtain ⟨a, ha, hle⟩ := exists_jetNorm_le_norm_shiftEquiv_pow inner_imaginarySymbol
    imaginarySymbol_clifford hY hD hT n
  obtain ⟨Cs, hCs, hsup⟩ := exists_norm_foldr_le_jetNorm (V := imaginaryValues) e.isFrame
    finrank_euclideanSpace_fin
  refine ⟨2 * |K| * (Cs * a), by positivity, fun F hF hb u t x => ?_⟩
  set r : ℝ → M → ℝ := fun t x => (rootDensity e (F t) x)⁻¹
  have hr : IsSmoothFamily r :=
    (isSmoothFamily_rootDensity (e := e) F hF).inv₀ fun p =>
      (rootDensity_pos e _ p.2).ne'
  set q := pathPairFields e F u t
  have hjet : ∀ w : List (Fin 3), w.length ≤ 1 →
      ‖w.foldr (Manifold.frameDeriv e.toFun) (⇑q) x‖ ≤ Cs * a * ‖hT.embed n q‖ := fun w hw => by
    rw [SolvableOperator.norm_embed, mul_assoc]
    exact (hsup w _ q.contMDiff x).trans
      (mul_le_mul_of_nonneg_left ((jetNorm_mono (by omega) _).trans (hle q)) hCs)
  have hval : ∀ y, r t y • q y = smoothField (F t) u t y := fun y => by
    show (rootDensity e (F t) y)⁻¹ •
      frameFields e (F t) (smoothField (F t) u t) y = _
    rw [frameFields_apply, inv_smul_smul₀ (rootDensity_pos e _ y).ne']
  have hpair := norm_toPair_le (smoothField (F t) u t) x
  rw [toPair_smoothField] at hpair
  have hrx : |r t x| ≤ |K| := (hb t x).1.trans (le_abs_self K)
  have hr'x : ∀ i, |Manifold.frameDeriv e.toFun i (r t) x| ≤ |K| := fun i =>
    ((hb t x).2 i).trans (le_abs_self K)
  set N := Cs * a * ‖hT.embed n q‖
  have hN : 2 * |K| * (Cs * a) * ‖hT.embed n q‖ = 2 * |K| * N := by simp only [N]; ring
  have hsize : ‖smoothField (F t) u t x‖ ≤ |K| * N := by
    rw [← hval, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hrx (hjet [] (by simp)) (norm_nonneg _) (by positivity)
  have hK2 : |K| * N ≤ 2 * |K| * N := by
    have : 0 ≤ |K| * N := (norm_nonneg _).trans hsize
    linarith
  rw [hN]
  -- the derivatives of the components
  have hder : ∀ (L : imaginaryValues →L[ℝ] ℍ[ℝ]) (g : M → ℍ[ℝ]), (∀ z, ‖L z‖ ≤ ‖z‖) →
      (∀ y, g y = r t y • L (q y)) → ∀ i, ‖e.deriv i g x‖ ≤ 2 * |K| * N := by
    intro L g hL hg i
    have hq : MDifferentiableAt (𝓡 3) 𝓘(ℝ, imaginaryValues) (⇑q) x :=
      q.contMDiff.mdifferentiableAt (by simp)
    have hLq : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => L (q y)) x :=
      (L.contMDiff.comp q.contMDiff).mdifferentiableAt (by simp)
    rw [funext hg, show e.deriv i = Manifold.frameDeriv e.toFun i from rfl,
      Manifold.frameDeriv_fun_smul e.toFun i ((contMDiff_slice hr t).mdifferentiableAt (by simp))
        hLq, Manifold.frameDeriv_clm_apply (e := e.toFun) (i := i) L hq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |r t x| * ‖L (Manifold.frameDeriv e.toFun i (⇑q) x)‖ ≤ |K| * N :=
      mul_le_mul hrx ((hL _).trans (hjet [i] (by simp))) (norm_nonneg _) (by positivity)
    have h2 : |Manifold.frameDeriv e.toFun i (r t) x| * ‖L (q x)‖ ≤ |K| * N :=
      mul_le_mul (hr'x i) ((hL _).trans (hjet [] (by simp))) (norm_nonneg _) (by positivity)
    linarith
  let L : Fin 4 → imaginaryValues →L[ℝ] ℍ[ℝ] := fun k =>
    (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) k).comp imaginaryValues.subtypeL
  have hL : ∀ k (z : imaginaryValues), ‖L k z‖ ≤ ‖z‖ := fun k z => PiLp.norm_apply_le z.1 k
  refine ⟨(hpair.1.trans hsize).trans hK2, fun i => ⟨hder (L 0) _ (hL 0) (fun y => ?_) i,
    ((hpair.2 i).trans hsize).trans hK2, fun a => hder (L i.succ) _ (hL i.succ) (fun y => ?_) a⟩⟩
  all_goals
    rw [← map_smul, hval, ← toPair_smoothField (e := F t) u t]
    rfl

section Frames

variable {F : ℝ → OrientedFrame o} (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  {R₀ : ℝ} (hFl : ∀ t, t ≤ -R₀ → F t = F (-R₀)) (hFr : ∀ t, R₀ ≤ t → F t = F R₀)
include hF hFl hFr

/-- **The bounds at one time along frames resting at both ends**: from the third order the field
of a pair in the frame of the time bounds the components of the pair and their derivatives along
the first frame, uniformly in time. -/
theorem exists_norm_le_embed_pathPairFields {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : smoothPaths M) t x,
      ‖((u : PairPath M) t).1 x‖ ≤ C *
        ‖(solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (pathPairFields e F u t)‖ ∧
      ∀ i, ‖e.deriv i ((u : PairPath M) t).1 x‖ ≤ C *
          ‖(solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (pathPairFields e F u t)‖ ∧
        ‖((u : PairPath M) t).2 i x‖ ≤ C *
          ‖(solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (pathPairFields e F u t)‖ ∧
        ∀ a, ‖e.deriv a (((u : PairPath M) t).2 i) x‖ ≤ C *
          ‖(solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (pathPairFields e F u t)‖ := by
  -- the inverse of the density and its derivatives are bounded
  set r : ℝ → M → ℝ := fun t x => (rootDensity e (F t) x)⁻¹
  have hr : IsSmoothFamily r :=
    (isSmoothFamily_rootDensity (e := e) F hF).inv₀ fun p =>
      (rootDensity_pos e _ p.2).ne'
  have hbd : ∀ {f : ℝ → M → ℝ}, IsSmoothFamily f → (∀ s t, F s = F t → f s = f t) →
      ∃ C : ℝ, ∀ t x, |f t x| ≤ C := fun {f} hf hcongr => by
    obtain ⟨C, hC⟩ := ((isCompact_uIcc (a := -R₀) (b := R₀)).prod
      (isCompact_univ (X := M))).exists_bound_of_continuousOn hf.continuous.continuousOn
    refine ⟨C, fun t x => ?_⟩
    obtain ⟨s, hs, hts⟩ : ∃ s ∈ uIcc (-R₀) R₀, F t = F s := by
      rcases le_or_gt t (-R₀) with h | h
      · exact ⟨-R₀, left_mem_uIcc, hFl t h⟩
      rcases le_or_gt R₀ t with h' | h'
      · exact ⟨R₀, right_mem_uIcc, hFr t h'⟩
      · exact ⟨t, Icc_subset_uIcc ⟨h.le, h'.le⟩, rfl⟩
    rw [hcongr t s hts]
    exact hC (s, x) ⟨hs, mem_univ x⟩
  obtain ⟨R, hR⟩ := hbd hr fun s t h => by simp only [r, h]
  choose R' hR' using fun i : Fin 3 =>
    hbd (f := fun t x => Manifold.frameDeriv e.toFun i (r t) x) (contMDiff_deriv_family e hr i)
      fun s t h => by simp only [r, h]
  obtain ⟨C, hC, hb⟩ :=
    exists_norm_le_embed_pathPairFields_of_bound e hn (|R| + ∑ i, |R' i|)
  exact ⟨C, hC, hb F hF fun t x => ⟨((hR t x).trans (le_abs_self R)).trans
      (le_add_of_nonneg_right (by positivity)),
    fun i => ((hR' i t x).trans (le_abs_self _)).trans ((Finset.single_le_sum
      (f := fun i => |R' i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (abs_nonneg R)))⟩⟩

/-- **The weighted bounds**: where the fields are bounded paths times a weight which decays
exponentially at both ends, the functions and their first derivatives along the first frame are
bounded by the paths with the weight, the forms by the paths, and so for the differences. -/
theorem exists_norm_le_weighted_pathPairFields {n : ℕ} (hn : 3 ≤ n) {φ : ℝ → ℝ} {δ c : ℝ}
    (hδ : 0 ≤ δ) (hφ : ∀ t, δ * |t| - c ≤ φ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u u' : smoothPaths M) (w w' : ℝ →ᵇ Completion (PairFields e)),
      (∀ t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (pathPairFields e F u t) = Real.exp (-φ t) • w t) →
      (∀ t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (pathPairFields e F u' t) = Real.exp (-φ t) • w' t) →
      ∀ t x, (‖((u : PairPath M) t).1 x‖ ≤ C * ‖w‖ * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i ((u : PairPath M) t).1 x‖ ≤ C * ‖w‖ * Real.exp (-δ * |t|) ∧
            ‖((u : PairPath M) t).2 i x‖ ≤ C * ‖w‖ ∧
            ∀ a, ‖e.deriv a (((u : PairPath M) t).2 i) x‖ ≤ C * ‖w‖) ∧
        ‖((u : PairPath M) t).1 x - ((u' : PairPath M) t).1 x‖ ≤
            C * ‖w - w'‖ * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i ((u : PairPath M) t).1 x - e.deriv i ((u' : PairPath M) t).1 x‖ ≤
              C * ‖w - w'‖ * Real.exp (-δ * |t|) ∧
            ‖((u : PairPath M) t).2 i x - ((u' : PairPath M) t).2 i x‖ ≤ C * ‖w - w'‖ ∧
            ∀ a, ‖e.deriv a (((u : PairPath M) t).2 i) x -
              e.deriv a (((u' : PairPath M) t).2 i) x‖ ≤ C * ‖w - w'‖ := by
  obtain ⟨C, hC, hb⟩ := exists_norm_le_embed_pathPairFields hF hFl hFr hn
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  refine ⟨C * Real.exp |c|, by positivity, fun u u' w w' hu hu' t x => ?_⟩
  have hexp : Real.exp (-φ t) ≤ Real.exp |c| * Real.exp (-δ * |t|) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [hφ t, le_abs_self c])
  have hle : ∀ (v : smoothPaths M) (z : ℝ →ᵇ Completion (PairFields e)),
      hT.embed n (pathPairFields e F v t) = Real.exp (-φ t) • z t →
      C * ‖hT.embed n (pathPairFields e F v t)‖ ≤
        C * Real.exp |c| * ‖z‖ * Real.exp (-δ * |t|) := by
    intro v z hv
    rw [hv, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hexp (z.norm_coe_le_norm t) (norm_nonneg _)
      (by positivity)) hC).trans_eq (by ring)
  have hflat : ∀ z : ℝ, 0 ≤ z → z * Real.exp (-δ * |t|) ≤ z := fun z hz =>
    mul_le_of_le_one_right hz (Real.exp_le_one_iff.2 (by
      nlinarith [mul_nonneg hδ (abs_nonneg t)]))
  have hd : hT.embed n (pathPairFields e F (u - u') t) = Real.exp (-φ t) • (w - w') t := by
    rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, smul_sub, ← hu, ← hu']
    simp [map_sub]
  obtain ⟨h1, h2⟩ := hb u t x
  obtain ⟨h3, h4⟩ := hb (u - u') t x
  have hu1 := hle u w (hu t)
  have hd1 := hle _ _ hd
  have hs := fun v : smoothPaths M => isSmoothPair_slice v.2 t
  refine ⟨⟨h1.trans hu1, fun i => ⟨(h2 i).1.trans hu1,
    ((h2 i).2.1.trans hu1).trans (hflat _ (by positivity)),
    fun a => (((h2 i).2.2 a).trans hu1).trans (hflat _ (by positivity))⟩⟩, h3.trans hd1,
    fun i => ⟨?_, ((h4 i).2.1.trans hd1).trans (hflat _ (by positivity)), fun a => ?_⟩⟩
  · rw [← deriv_fun_sub_apply ((hs u).1.mdifferentiableAt (by simp))
      ((hs u').1.mdifferentiableAt (by simp)) i]
    exact (h4 i).1.trans hd1
  · rw [← deriv_fun_sub_apply (((hs u).2.2 i).1.mdifferentiableAt (by simp))
      (((hs u').2.2 i).1.mdifferentiableAt (by simp)) a]
    exact (((h4 i).2.2 a).trans hd1).trans (hflat _ (by positivity))

end Frames

variable {e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')

/-- **The bounds at one time** for interpolating data. -/
theorem exists_norm_le_embed_movingField {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : smoothPaths M) t x,
      ‖((u : PairPath M) t).1 x‖ ≤ C *
        ‖(solvableOperator_extendedHessianEnd isConnection_trivial).embed n (movingField H u t)‖ ∧
      ∀ i, ‖e.deriv i ((u : PairPath M) t).1 x‖ ≤ C *
          ‖(solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (movingField H u t)‖ ∧
        ‖((u : PairPath M) t).2 i x‖ ≤ C *
          ‖(solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (movingField H u t)‖ ∧
        ∀ a, ‖e.deriv a (((u : PairPath M) t).2 i) x‖ ≤ C *
          ‖(solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (movingField H u t)‖ :=
  exists_norm_le_embed_pathPairFields H.smooth_frame (R₀ := 1)
    (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]) hn

/-- **The weighted bounds** for interpolating data. -/
theorem exists_norm_le_weighted_movingField {n : ℕ} (hn : 3 ≤ n) {φ : ℝ → ℝ} {δ c : ℝ}
    (hδ : 0 ≤ δ) (hφ : ∀ t, δ * |t| - c ≤ φ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u u' : smoothPaths M) (w w' : ℝ →ᵇ Completion (PairFields e)),
      (∀ t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (movingField H u t) = Real.exp (-φ t) • w t) →
      (∀ t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (movingField H u' t) = Real.exp (-φ t) • w' t) →
      ∀ t x, (‖((u : PairPath M) t).1 x‖ ≤ C * ‖w‖ * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i ((u : PairPath M) t).1 x‖ ≤ C * ‖w‖ * Real.exp (-δ * |t|) ∧
            ‖((u : PairPath M) t).2 i x‖ ≤ C * ‖w‖ ∧
            ∀ a, ‖e.deriv a (((u : PairPath M) t).2 i) x‖ ≤ C * ‖w‖) ∧
        ‖((u : PairPath M) t).1 x - ((u' : PairPath M) t).1 x‖ ≤
            C * ‖w - w'‖ * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i ((u : PairPath M) t).1 x - e.deriv i ((u' : PairPath M) t).1 x‖ ≤
              C * ‖w - w'‖ * Real.exp (-δ * |t|) ∧
            ‖((u : PairPath M) t).2 i x - ((u' : PairPath M) t).2 i x‖ ≤ C * ‖w - w'‖ ∧
            ∀ a, ‖e.deriv a (((u : PairPath M) t).2 i) x -
              e.deriv a (((u' : PairPath M) t).2 i) x‖ ≤ C * ‖w - w'‖ :=
  exists_norm_le_weighted_pathPairFields H.smooth_frame (R₀ := 1)
    (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]) hn hδ hφ

end FarTopology.InstantonClosed

end

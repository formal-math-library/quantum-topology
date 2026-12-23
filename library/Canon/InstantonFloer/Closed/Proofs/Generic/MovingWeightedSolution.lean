/-
Weighted solutions of a damped moving equation up to directions of perturbation.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingDirections
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.OrientationDecay

/-!
# Weighted solutions up to directions

If the right hand sides of a damped moving equation with the fields of a space of weighted
directions are all bounded paths, the 1-form row of the undamped operator reaches every weighted
path up to such a direction with a weighted path, for every weight below both gaps.

## Main results

* `FarTopology.InstantonClosed.exists_weighted_add_direction_eq`: the solution.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F : ℝ → OrientedFrame o}

/-- The difference of two paths weighted by one exponent is weighted by it. -/
theorem isBddPairPath_exp_smul_sub (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
    {a : ℝ} (hFl : ∀ t, t ≤ -a → F t = F (-a)) (hFr : ∀ t, a ≤ t → F t = F a) {φ : ℝ → ℝ}
    {u v : smoothPaths M}
    (hu : IsBddPairPath e fun t => Real.exp (φ t) • (u : PairPath M) t)
    (hv : IsBddPairPath e fun t => Real.exp (φ t) • (v : PairPath M) t) :
    IsBddPairPath e fun t => Real.exp (φ t) • ((u - v : smoothPaths M) : PairPath M) t := by
  rw [isBddPairPath_iff_pathPairFields hF hFl hFr φ] at hu hv ⊢
  intro n j
  simp only [map_sub, Pi.sub_apply, smul_sub]
  exact (hu n j).sub (hv n j)

/-- **Weighted solutions up to directions**: where the right hand sides and the fields of weighted
directions are all bounded paths, each weighted path is in the 1-forms a direction and a value of
the undamped operator on a weighted path, for every weight below both gaps. -/
theorem exists_weighted_add_direction_eq
    (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
    {a : ℝ} (ha : 0 ≤ a) (hFl : ∀ t, t ≤ -a → F t = F (-a)) (hFr : ∀ t, a ≤ t → F t = F a)
    {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {κ C μp μm : ℝ}
    (hκ : 0 < κ) (hp : IsEndGap toCompletion (movingHessian e F a) Bp μp)
    (hm : IsEndGap toCompletion (movingHessian e F (-a)) Bm μm)
    {K : ℝ → End ℝ (PairFields e)}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hK : IsZeroOrderPath isConnection_trivial K B)
    (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
    (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t))
    {G : ℝ → Form M → Form M} {A : ℝ → Form M} {d : ℝ → ℝ}
    (hD : IsMovingOperator e F K fun u t => pathLinearization e F G A u t - (d t • (u t).1, 0))
    {S : Submodule ℝ (smoothPaths M)} {s : ℝ} (hs : 0 < s) (hsp : s < μp) (hsm : s < μm)
    (hS : ∀ v ∈ S, IsBddPairPath e fun t =>
      Real.exp (weightExponent (-s) s t) • ((v : smoothPaths M) : PairPath M) t)
    (htop : pathRightHandSides toCompletion (movingHessian e F) B ⊔ fieldDirections e F S = ⊤)
    {g : smoothPaths M}
    (hg : IsBddPairPath e fun t => Real.exp (weightExponent (-s) s t) • (g : PairPath M) t) :
    ∃ v ∈ S, ∃ u : smoothPaths M,
      IsBddPairPath e (fun t => Real.exp (weightExponent (-s) s t) • (u : PairPath M) t) ∧
        ∀ t, (pathLinearization e F G A u t).2 + ((v : PairPath M) t).2 =
          ((g : PairPath M) t).2 := by
  obtain ⟨f, hf⟩ := exists_boundedFields_frames hF hFl hFr (u := g)
    (mem_sections_iff.2 ⟨s, hs, hg⟩)
  obtain ⟨x, hx, k, ⟨v, hv, hk⟩, hfk⟩ :=
    Submodule.mem_sup.1 (htop.symm ▸ Submodule.mem_top : f ∈ pathRightHandSides toCompletion
      (movingHessian e F) B ⊔ fieldDirections e F S)
  obtain ⟨y, hy⟩ := mem_pathRightHandSides.1 hx
  have hval : (x : ℝ → Completion (PairFields e)) =
      fun t => (pathPairFields e F (g - v) t : Completion (PairFields e)) := funext fun t => by
    simp only [map_sub, Pi.sub_apply, Completion.coe_sub, ← hf, ← hk, ← hfk]
    simp
  rw [hval] at hy
  have hgv := isBddPairPath_exp_smul_sub hF hFl hFr hg (hS v hv)
  obtain ⟨hc, ⟨Dm, hDm⟩, Dp, hDp⟩ := mem_weightedBounded_weightExponent_iff.1
    (coe_pathPairFields_mem_weightedBounded hF hFl hFr hgv)
  obtain ⟨Cp, hCp⟩ := exists_norm_le_exp_path_atTop (g := 0) (s := 0) (r := s) (μ := μp)
    (A₀ := movingHessian e F a) hκ B.continuous hc
    y.continuous (by rw [sub_zero, abs_zero]; linarith) (by rwa [sub_zero, abs_of_pos hs])
    (by simpa using hp) (fun t ht => by rw [movingHessian, movingHessian, hFr t ht]) hy hKp
    (C := ‖y‖) (fun t _ => by simpa using y.norm_coe_le_norm t) hDp
  obtain ⟨Cm, hCm⟩ := exists_norm_le_exp_path_atBot (g := 0) (s := 0) (r := -s) (μ := μm)
    (A₀ := movingHessian e F (-a)) hκ B.continuous hc
    y.continuous (by rw [sub_zero, abs_zero]; linarith)
    (by rwa [sub_zero, abs_neg, abs_of_pos hs])
    (by simpa using hm) (fun t ht => by rw [movingHessian, movingHessian, hFl t ht]) hy hKm
    (C := ‖y‖) (fun t _ => by simpa using y.norm_coe_le_norm t) hDm
  obtain ⟨As, hAs, hAj, -⟩ :=
    exists_orderPaths (e := e) F hF (frame_eq_clamp_of_rest ha hFl hFr)
  obtain ⟨u, hu, hDu, -⟩ := hD.exists_weightedSolution hF hFl hFr hAs hAj
    (exists_eigenScale_movingHessian F) hK hgv
    (mem_weightedBounded_weightExponent_iff.2 ⟨y.continuous, ⟨Cm, hCm⟩, Cp, hCp⟩) hy
  refine ⟨v, hv, u, hu, fun t => ?_⟩
  have := congrArg Prod.snd (congrFun hDu t)
  simp only [Prod.snd_sub, sub_zero] at this
  rw [this]
  simp

end FarTopology.InstantonClosed

end

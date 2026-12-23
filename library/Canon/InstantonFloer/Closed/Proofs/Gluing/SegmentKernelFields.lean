/-
The fields of kernel pairs along paths on a segment of two gradients.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.KernelConcentration
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentAdjoint
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentExceptionalPiece
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentGluedPieces
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentPieceBorder

/-!
# The fields of kernel pairs along a segment

Along fixed frames resting outside an interval let two gradients move with a parameter.  The fields
of a pair of a parameter and a decaying section in the kernel of the linearisation at a solution
solve in an order the equation of the two derivatives of the maps of the segment, with the multiple
of the column as data.  From the second order these fields bound the values, and the derivatives
are uniformly continuous in the parameter and the fields on balls.

## Main results

* `FarTopology.InstantonClosed.exists_frameFormLifts`: the fields in the frames of the times.
* `FarTopology.InstantonClosed.exists_segmentColumn`: the column as the fields of a section.
* `FarTopology.InstantonClosed.exists_fields_of_parameterKernel`: the equation of kernel pairs.
* `FarTopology.InstantonClosed.exists_norm_pairFields_le`: the values.
* `FarTopology.InstantonClosed.exists_radius_segmentBorder`: the continuity.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- **Near parameters and positions have near borders**: the derivatives in the position and in
the parameter of the maps of a segment are uniformly continuous on balls, uniformly in time. -/
theorem exists_radius_segmentBorder {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Φ : ℝ × (ℝ × X) → X} (hΦ : IsTimeMap Φ) {Λ : ℝ → X →L[ℝ] X →L[ℝ] X}
    (hΛ : ∀ j, IsBddSmooth j Λ) (R : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ η > 0, ∀ (t r r' : ℝ) (x x' : X), |r'| ≤ R → ‖x'‖ ≤ R → |r - r'| ≤ η → ‖x - x'‖ ≤ η →
      ‖-(fderiv ℝ (fun y => Φ (t, (r, y))) x + Λ t x) -
          -(fderiv ℝ (fun y => Φ (t, (r', y))) x' + Λ t x')‖ ≤ ξ ∧
        ‖-fderiv ℝ Φ (t, (r, x)) (0, (1, 0)) - -fderiv ℝ Φ (t, (r', x')) (0, (1, 0))‖ ≤ ξ := by
  obtain ⟨-, -, hlip⟩ := exists_lipschitz_segmentMaps hΦ (hΛ 0)
  obtain ⟨k, hk, hk'⟩ := hlip (R + 1)
  refine ⟨min 1 (ξ / (2 * k + 1)), lt_min one_pos (by positivity), fun t r r' x x' hr' hx' hr hx =>
    ?_⟩
  have hη : min 1 (ξ / (2 * k + 1)) ≤ 1 := min_le_left _ _
  have hk1 : 2 * k * min 1 (ξ / (2 * k + 1)) ≤ ξ := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  have hd : ‖((r, x) : ℝ × X) - (r', x')‖ ≤ min 1 (ξ / (2 * k + 1)) :=
    norm_prod_le_iff.2 ⟨hr, hx⟩
  have hn : ‖((r', x') : ℝ × X)‖ ≤ R := norm_prod_le_iff.2 ⟨hr', hx'⟩
  obtain ⟨-, h1, h2⟩ := hk' t (r, x) (r', x')
    ((norm_le_norm_add_norm_sub' _ _).trans (add_le_add hn (hd.trans hη))) (by linarith)
  have hd' := mul_le_mul_of_nonneg_left hd hk
  have hparts := fderiv_slice_parts (hΦ.contDiff.differentiable (by simp))
  rw [← (hparts t r x).1, ← (hparts t r' x').1, ← (hparts t r x).2, ← (hparts t r' x').2]
  refine ⟨?_, ?_⟩
  · rw [neg_sub_neg, norm_sub_rev, add_sub_add_comm, ← ContinuousLinearMap.sub_comp]
    refine (norm_add_le _ _).trans ((add_le_add (b := k * min 1 (ξ / (2 * k + 1)))
      (d := k * min 1 (ξ / (2 * k + 1))) ?_ ?_).trans (le_trans (le_of_eq (by ring)) hk1))
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans ((mul_one _).trans_le
        (h1.trans hd'))
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
    · exact h2.trans (mul_le_mul_of_nonneg_left hx hk)
  · rw [neg_sub_neg, norm_sub_rev, ← sub_apply]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_).trans hk1
    have : ‖((1, 0) : ℝ × X)‖ ≤ 1 := by simp
    refine (mul_le_mul (h1.trans hd') this (norm_nonneg _) (by positivity)).trans ?_
    have : 0 ≤ k * min 1 (ξ / (2 * k + 1)) := by positivity
    linarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {F : ℝ → OrientedFrame o}
  (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ} (ha : 0 ≤ a)
  (hFe : ∀ t, a ≤ |t| → F t = e)

/-- From the second order, where the frame is the first, the distance of the fields of a pair to a
multiple of those of a form bounds that of its values. -/
theorem exists_norm_pairFields_le {n : ℕ} (hn : 2 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (u : smoothPaths M) (V : Form M) (hV : IsConnection V) (t l : ℝ), F t = e → ∀ y,
      ‖((u : PairPath M) t).1 y‖ ≤ C * ‖(trivialScale e).embed n (pathPairFields e F u t) -
        l • (trivialScale e).embed n (formField e V hV)‖ ∧
      ∀ i, ‖((u : PairPath M) t).2 i y - l • V i y‖ ≤
        C * ‖(trivialScale e).embed n (pathPairFields e F u t) -
          l • (trivialScale e).embed n (formField e V hV)‖ := by
  obtain ⟨C, hC, hsup⟩ := exists_norm_apply_le_embed_frameFields (e := e) hn e
  refine ⟨C, hC, fun u V hV t l ht y => ?_⟩
  have hp : pathPairFields e F u t = smoothField e u t := by
    show frameFields e (F t) (smoothField (F t) u t) = _
    rw [ht, frameFields_self]
  obtain ⟨h1, h2⟩ := norm_toPair_le (smoothField e u t - l • formField e V hV) y
  have hd := hsup (smoothField e u t - l • formField e V hV) y
  rw [frameFields_self, map_sub, map_smul, ← hp] at hd
  simp only [map_sub, map_smul, toPair_smoothField, toPair_formField, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_zero,
    sub_zero, hp] at h1 h2 hd
  rw [hp]
  exact ⟨h1.trans hd, fun i => (h2 i).trans hd⟩

include hF ha hFe

/-- **The fields of a form in the frame of the time** are bounded, uniformly in time, linear
images of those in the first frame, in every order from the second. -/
theorem exists_frameFormLifts {n : ℕ} (hn : 2 ≤ n) :
    ∃ (U : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)) (C : ℝ), 0 ≤ C ∧
      (∀ t, ‖U t‖ ≤ C) ∧ ∀ t (b : Form M) (hb : IsConnection b),
        U t ((trivialScale e).embed n (formField e b hb)) =
          (trivialScale e).embed n (frameFields e (F t) (formField (F t) b hb)) := by
  have hZ : IsSmoothFamily fun t x =>
      rootDensity e (F t) x • ContinuousLinearMap.id ℝ imaginaryValues :=
    (isSmoothFamily_rootDensity (e := e) F hF).smul contMDiff_const
  obtain ⟨U, -, hU, ⟨C, hC⟩, -, -⟩ := exists_multiplier_lifts (e := e) hn (R := a) hZ
    (fun t ht => funext fun x => by rw [rest_left ha hFe t ht])
    fun t ht => funext fun x => by rw [rest_right hFe t ht]
  refine ⟨U, C, (norm_nonneg _).trans (hC 0), hC, fun t b hb => (hU t _).trans (congrArg _ ?_)⟩
  rw [frameFields_formField]
  exact FrameFields.ext' <| funext fun x => by simp [coe_formField, mulField_apply, smul_add]

variable {σ : ℝ × ℝ → P.Element} (hσ : ContDiff ℝ ∞ σ) (hσa : ∀ r t, a ≤ |t| → σ (r, t) = π)
  {σ' : ℝ × ℝ → P'.Element} (hσ' : ContDiff ℝ ∞ σ') (hσ'a : ∀ r t, a ≤ |t| → σ' (r, t) = 0)
  {G : ℝ → ℝ → Form M → Form M}
  (hG : ∀ r t X, IsConnection X → G r t X = P.gradient (σ (r, t)) X +
    matForm (cofactorField e' e) (P'.gradient (σ' (r, t)) (matForm (e.transition e') X)))

include hσ hσa hσ' hσ'a hG

/-- **The column of a path on a segment** is a decaying section whose fields are minus the
derivatives in the parameter of the maps. -/
theorem exists_segmentColumn {n : ℕ}
    {Φ : ℝ × (ℝ × Completion (PairFields e)) → Completion (PairFields e)}
    (hcolΦ : ∀ t r {A : Form M} (hA : IsConnection A), ∃ hY : IsConnection fun i x =>
        deriv (fun q => pathField e F (G q) t A i x) r,
      fderiv ℝ Φ (t, (r, (trivialScale e).embed n (frameFields e (F t) (formField (F t) A hA))))
          (0, (1, 0)) =
        (trivialScale e).embed n (frameFields e (F t) (formField (F t) _ hY)))
    {r : ℝ} {α β : Form M} (hα : IsConnection α) (hβ : IsConnection β) {A : ℝ → Form M}
    (hA : IsPathSolution e F (G r) α β A) {p : ℝ → Completion (PairFields e)}
    (hp : ∀ t, p t = (trivialScale e).embed n
      (frameFields e (F t) (formField (F t) (A t) (hA.1 t)))) :
    ∃ c : smoothPaths M, (c : PairPath M) = parameterColumn e (fun _ => F) G r A ∧
      (c : PairPath M) ∈ sections e ∧ ∀ t,
        -fderiv ℝ Φ (t, (r, p t)) (0, (1, 0)) =
          (trivialScale e).embed n (pathPairFields e F c t) := by
  have hbd : IsBddPairPath e fun t => (0, A t) := by
    simpa using isBddPairPath_sub_of_ends hA.1 hA.2.1 hA.2.2.2.1 hA.2.2.2.2 hα hβ
      isConnection_trivial
  have hs := parameterColumn_twoSegment_mem_sections hF hσ hσa hσ' hσ'a hG ha hFe r hA.1 hbd
  refine ⟨⟨_, ⟨hs.1, hs.2.1⟩, hs.2.2.1⟩, rfl, hs, fun t => ?_⟩
  obtain ⟨hY, hd⟩ := hcolΦ t r (hA.1 t)
  rw [hp, hd, ← map_neg, ← map_neg]
  refine congrArg _ (congrArg (frameFields e (F t)) (toPair_injective ?_))
  rw [map_neg, toPair_formField, toPair_smoothField]
  rfl

/-- **The fields of kernel pairs** solve the equation of the derivatives with the multiple of the
column as data. -/
theorem exists_fields_of_parameterKernel {n : ℕ}
    {Φ : ℝ × (ℝ × Completion (PairFields e)) → Completion (PairFields e)}
    {Λ : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hdΦ : ∀ t r {A : Form M} (hA : IsConnection A) (v : PairFields e),
      fderiv ℝ (fun x => Φ (t, (r, x)))
          ((trivialScale e).embed n (frameFields e (F t) (formField (F t) A hA)))
          ((trivialScale e).embed n v) +
        Λ t ((trivialScale e).embed n (frameFields e (F t) (formField (F t) A hA)))
          ((trivialScale e).embed n v) =
      (trivialScale e).embed n
        (-movingPathTerm P P' F hF (fun s => σ (r, s)) (fun s => σ' (r, s)) t hA v))
    (hcolΦ : ∀ t r {A : Form M} (hA : IsConnection A), ∃ hY : IsConnection fun i x =>
        deriv (fun q => pathField e F (G q) t A i x) r,
      fderiv ℝ Φ (t, (r, (trivialScale e).embed n (frameFields e (F t) (formField (F t) A hA))))
          (0, (1, 0)) =
        (trivialScale e).embed n (frameFields e (F t) (formField (F t) _ hY)))
    {r : ℝ} {α β : Form M} (hα : IsConnection α) (hβ : IsConnection β) {A : ℝ → Form M}
    (hA : IsPathSolution e F (G r) α β A) {p : ℝ → Completion (PairFields e)}
    (hp : ∀ t, p t = (trivialScale e).embed n
      (frameFields e (F t) (formField (F t) (A t) (hA.1 t))))
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : ∀ t v, B t v = -(fderiv ℝ (fun x => Φ (t, (r, x))) (p t) v + Λ t (p t) v))
    {col : ℝ →ᵇ Completion (PairFields e)}
    (hcol : ∀ t, col t = -fderiv ℝ Φ (t, (r, p t)) (0, (1, 0)))
    {μ : ℝ} {k : PairPath M} (hk : k ∈ sections e)
    (hker : parametrisedLinearization e (fun _ => F) G r A μ k = 0) :
    ∃ (u : smoothPaths M) (v : ℝ →ᵇ Completion (PairFields e)), (u : PairPath M) = k ∧
      (∀ t, v t = (trivialScale e).embed n (pathPairFields e F u t)) ∧
      IsWeakPath toCompletion (movingOrderHessian e F n) B ⇑(-(μ • col)) v := by
  obtain ⟨cc, hcc, hcs, hcv⟩ :=
    exists_segmentColumn hF ha hFe hσ hσa hσ' hσ'a hG hcolΦ hα hβ hA hp
  have hl := rest_left ha hFe
  have hr := rest_right hFe
  have hη : ∀ j, IsBddSmooth j fun t => σ (r, t) := fun j => by
    simpa using isBddSmooth_add_of_support π (ρ := fun t => σ (r, t) - π)
      ((hσ.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const) (a := a)
      (fun t ht => by rw [hσa r t ht, sub_self]) j
  have hη' : ∀ j, IsBddSmooth j fun t => σ' (r, t) := fun j => by
    simpa using isBddSmooth_add_of_support (0 : P'.Element) (ρ := fun t => σ' (r, t))
      (hσ'.comp (contDiff_const.prodMk contDiff_id)) (a := a) (fun t ht => hσ'a r t ht) j
  obtain ⟨B₀, -, -, -, hB₀, -⟩ := exists_movingPath P P' F hF (fun t => σ (r, t))
    (fun t => σ' (r, t)) ha hFe hη hη' (π := π) (fun t ht => hσa r t ht.le)
    (fun t ht => hσ'a r t ht.le) hα hβ hA
  have hD := isMovingOperator_pathLinearization P P' F hF (fun t => σ (r, t)) (fun t => σ' (r, t))
    (G := G r) (fun t X hX => hG r t X hX) hA.1
  obtain ⟨col₀, hcol₀⟩ := exists_boundedPath_fields hF hl hr hcs
  let u : smoothPaths M := ⟨k, ⟨hk.1, hk.2.1⟩, hk.2.2.1⟩
  obtain ⟨k₀, hk₀w, hk₀⟩ := exists_isWeakPath_of_section hF ha hl hr hB₀ hD hcol₀ (u := u) hk
    (τ := μ) (by
      rw [parametrisedLinearization_eq_add, ← hcc] at hker
      exact congrFun hker)
  have hincl := inclusion_pow_apply_of_embed (n := n) hB₀.apply_coe (B' := B) fun t v => by
    rw [hB, hp, hdΦ, map_neg, neg_neg]
  set i := (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n
    with hi
  have hic : ∀ t, i (col t) = col₀ t := fun t => by
    rw [hcol, hcv, hcol₀, hi]
    exact inclusion_pow_embed_self _ n _
  rw [← (map_sub_smul_column hic μ 0).2] at hk₀w
  obtain ⟨v, hv, hvw⟩ := exists_lift_order hF ha (frame_eq_clamp_of_rest ha hl hr) hincl
    (f := -(μ • col)) (v := k₀) hk₀w
  refine ⟨u, v, rfl, fun t => (solvableOperator_extendedHessianEnd (e := e)
    isConnection_trivial).injective_inclusion_pow n ?_, hvw⟩
  rw [hv, ← hk₀]
  exact (inclusion_pow_embed_self _ n _).symm

end FarTopology.InstantonClosed

end

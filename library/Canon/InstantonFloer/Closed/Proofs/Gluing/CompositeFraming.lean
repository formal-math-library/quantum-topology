/-
Paths near a spliced pair have framings without unknowns and equations.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingTermLipschitz
import Canon.InstantonFloer.Closed.Proofs.Generic.IrreducibleOpen
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeSign
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearFraming
import Canon.InstantonFloer.Closed.Proofs.Grading.CompositeValue
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedComposite

/-!
# Framings near a spliced pair

Spliced paths come uniformly near each of the two solutions up to any distance past the middle.
So along any path near them the term of the composite is near those of the two solutions on their
sides, and where their equations have one bounded solution for every bounded right hand side, so
has the composite equation of a long neck.  Between non-degenerate ends it then has a framing
without unknowns and equations.

* `FarTopology.InstantonClosed.eventually_norm_compositePath_sub_le`: the spliced paths.
* `FarTopology.InstantonClosed.eventually_compositeTerm_near`: the terms on both sides.
* `FarTopology.InstantonClosed.exists_radius_solvable_composite`: the equations of long necks.
* `FarTopology.InstantonClosed.exists_radius_isPathFraming_composite`: the framing.
-/

open Set Filter Module Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')
  (K : Homotopy P' π' P π) (d : OrientationData P π) (d' : OrientationData P' π')
  {a z : IrreducibleCriticalClass P π} {b : IrreducibleCriticalClass P' π'} {L L' : ℝ → Form M}
  {h k : M → ℍ[ℝ]}

omit [CompactSpace M] [T2Space M] in
/-- At lengths at least one the composite frames are those of the second data from the middle
on. -/
theorem compositeFrame_of_nonneg {T : ℝ} (hT : 1 ≤ T) {t : ℝ} (ht : 0 ≤ t) :
    compositeFrame H K T t = K.frame (t - T) := by
  rcases ht.eq_or_lt with rfl | h
  · rw [compositeFrame, if_pos le_rfl, H.frame_right _ (by linarith),
      K.frame_left _ (by linarith)]
  · exact if_neg h.not_ge

/-- The second solution of a pair, moved to the end of the first, joins that end to the late one. -/
theorem isEndPath_movedSolution (hL : (L, h) ∈ H.indexZeroSolutions d d' a b)
    (hL' : (L', k) ∈ K.indexZeroSolutions d' d b z) :
    IsEndPath e (gaugeTransform e' h (d'.rep b))
      (gaugeTransform e (fun x => k x * h x) (d.rep z))
      fun t => gaugeTransform (K.frame t) h (L' t) := by
  have hb := isConnection_rep d' b
  have hz := isConnection_rep d z
  have hK := homotopy_isFlowLine_gaugeTransform K hL.1 hb
    (isConnection_gaugeTransform e hL'.1 hz) hL'.2.1
  rw [← gaugeTransform_mul e hL'.1 hL.1] at hK
  exact ⟨hK.1, hK.2.1,
    isExpSmall_frame e hK.2.1 (isConnection_gaugeTransform e' hL.1 hb) hK.2.2.2.1,
    isExpSmall_frame e hK.2.1
      (isConnection_gaugeTransform e (mul_mem_gaugeGroup hL'.1 hL.1) hz) hK.2.2.2.2⟩

/-- **Spliced paths are uniformly near their pieces**, up to any distance past the middle. -/
theorem eventually_norm_compositePath_sub_le (hL : (L, h) ∈ H.indexZeroSolutions d d' a b)
    (hL' : (L', k) ∈ K.indexZeroSolutions d' d b z) (l : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop,
      (∀ t ≤ l, ∀ i x, ‖compositePath K d' b h L L' T t i x - L (t + T) i x‖ ≤ ε) ∧
      ∀ t, -l ≤ t → ∀ i x, ‖compositePath K d' b h L L' T t i x -
        gaugeTransform (K.frame (t - T)) h (L' (t - T)) i x‖ ≤ ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0)
    tendsto_abs_atTop_atTop hL.2.1.2.2.2.2 (half_pos hε))
  obtain ⟨N', hN'⟩ := eventually_atBot.1 (eventually_norm_sub_le_of_isExpSmall (Iic_mem_atBot 0)
    tendsto_abs_atBot_atTop (isEndPath_movedSolution H K d d' hL hL').2.2.1 (half_pos hε))
  filter_upwards [eventually_ge_atTop (max N (-N') + |l| + 1)] with T hT
  set β := gaugeTransform e' h (d'.rep b)
  set Z : ℝ → Form M := fun t => gaugeTransform (K.frame t) h (L' t)
  have hmid : ∀ t, t ∈ Icc (-|l| - 1) (|l| + 1) → ∀ i x,
      ‖(L (t + T) i x - β i x) - (Z (t - T) i x - β i x)‖ ≤ ε := fun t ht i x => by
    refine (norm_sub_le _ _).trans ((add_le_add (hN _ ?_ i x) (hN' _ ?_ i x)).trans_eq
      (add_halves ε))
    · linarith [ht.1, le_max_left N (-N')]
    · linarith [ht.2, le_max_right N (-N')]
  refine ⟨fun t ht i x => ?_, fun t ht i x => ?_⟩
  · have he : compositePath K d' b h L L' T t i x - L (t + T) i x =
        -((1 - spliceCutOff t) • ((L (t + T) i x - β i x) - (Z (t - T) i x - β i x))) := by
      simp only [compositePath, preglue, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, β, Z]
      module
    rw [he, norm_neg, norm_smul, Real.norm_eq_abs]
    rcases le_or_gt t (-1) with h1 | h1
    · simp [spliceCutOff_of_le h1, hε.le]
    · exact (mul_le_mul (abs_le.2 ⟨by linarith [(spliceCutOff_mem t).2],
        by linarith [(spliceCutOff_mem t).1]⟩) (hmid t ⟨by linarith [abs_nonneg l],
          by linarith [le_abs_self l]⟩ i x) (norm_nonneg _) zero_le_one).trans_eq (one_mul ε)
  · have he : compositePath K d' b h L L' T t i x - Z (t - T) i x =
        spliceCutOff t • ((L (t + T) i x - β i x) - (Z (t - T) i x - β i x)) := by
      simp only [compositePath, preglue, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, β, Z]
      module
    rw [he, norm_smul, Real.norm_eq_abs]
    rcases le_or_gt 1 t with h1 | h1
    · simp [spliceCutOff_of_ge h1, hε.le]
    · exact (mul_le_mul (abs_le.2 ⟨by linarith [(spliceCutOff_mem t).1],
        (spliceCutOff_mem t).2⟩) (hmid t ⟨by linarith [le_abs_self l],
          by linarith [abs_nonneg l]⟩ i x) (norm_nonneg _) zero_le_one).trans_eq (one_mul ε)

variable [ConnectedSpace M]

omit [ConnectedSpace M] in
/-- **The terms of the composite near a spliced pair** are near those of the two solutions on
their sides, with one radius for all long necks. -/
theorem eventually_compositeTerm_near (hL : (L, h) ∈ H.indexZeroSolutions d d' a b)
    (hL' : (L', k) ∈ K.indexZeroSolutions d' d b z)
    {B₀ B₁ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB₀ : IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P' H.frame
      H.smooth_frame (fun s => (1 - Real.smoothTransition s) • π + coeffElement H s)
      (fun s => Real.smoothTransition s • π') t (hL.2.1.1 t)) B₀)
    (hB₁ : IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P' K.frame
      (isSmoothFamily_reversedFrame K) (fun s => Real.smoothTransition s • π)
      (fun s => (1 - Real.smoothTransition s) • π' + coeffElement K s) t
      ((isEndPath_movedSolution H K d d' hL hL').1 t)) B₁)
    (l : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ᶠ T in atTop, ∀ (hT : 1 ≤ T) (C : ℝ → Form M) (hC : ∀ t, IsConnection (C t)),
      (∀ t i x, ‖C t i x - compositePath K d' b h L L' T t i x‖ ≤ ρ) →
      ∀ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
        IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P' (compositeFrame H K T)
          (isSmoothFamily_compositeFrame H K (fun _ ht => if_pos ht)
            (fun _ hs => compositeFrame_of_nonneg H K hT hs) hT)
          (fun s => (1 - Real.smoothTransition (s + T) + Real.smoothTransition (s - T)) • π +
            coeffElement H (s + T))
          (fun s => (Real.smoothTransition (s + T) - Real.smoothTransition (s - T)) • π' +
            coeffElement K (s - T)) t (hC t)) B →
        (∀ t, t ≤ l → ‖B t - B₀ (t + T)‖ ≤ ε) ∧ ∀ t, -l ≤ t → ‖B t - B₁ (t - T)‖ ≤ ε := by
  have hbd : ∀ {V : Type _} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : ℝ → V},
      IsBddSmooth 0 u → ∃ C, ∀ t, ‖u t‖ ≤ C := fun h => h.2
  have hσ : ∀ j, IsBddSmooth j Real.smoothTransition :=
    isBddSmooth_of_eventually_const Real.smoothTransition.contDiff
      (fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith : t ≤ 0))
      (fun t ht => Real.smoothTransition.one_of_one_le (le_of_lt ht))
  obtain ⟨N₀, hN₀⟩ := hbd ((((isBddSmooth_const (1 : ℝ) 0).sub (hσ 0)).map
    ((ContinuousLinearMap.id ℝ ℝ).smulRight π)).add (isBddSmooth_coeffElement H 0))
  obtain ⟨N₀', hN₀'⟩ := hbd ((hσ 0).map ((ContinuousLinearMap.id ℝ ℝ).smulRight π'))
  obtain ⟨N₁, hN₁⟩ := hbd ((hσ 0).map ((ContinuousLinearMap.id ℝ ℝ).smulRight π))
  obtain ⟨N₁', hN₁'⟩ := hbd ((((isBddSmooth_const (1 : ℝ) 0).sub (hσ 0)).map
    ((ContinuousLinearMap.id ℝ ℝ).smulRight π')).add (isBddSmooth_coeffElement K 0))
  have hl₀ : ∀ t, t ≤ -(1 : ℝ) → H.frame t = H.frame (-1) := fun t ht => by
    rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)]
  have hr₀ : ∀ t, (1 : ℝ) ≤ t → H.frame t = H.frame 1 := fun t ht => by
    rw [H.frame_right t ht, H.frame_right 1 le_rfl]
  have hl₁ : ∀ t, t ≤ -(1 : ℝ) → K.frame t = K.frame (-1) := fun t ht => by
    rw [K.frame_left t (by linarith), K.frame_left (-1) (by norm_num)]
  have hr₁ : ∀ t, (1 : ℝ) ≤ t → K.frame t = K.frame 1 := fun t ht => by
    rw [K.frame_right t ht, K.frame_right 1 le_rfl]
  obtain ⟨C₀, hC₀, hlip₀⟩ := exists_norm_movingPath_sub_le P P' (F := H.frame) H.smooth_frame
    (fun s => (1 - Real.smoothTransition s) • π + coeffElement H s)
    (fun s => Real.smoothTransition s • π') zero_le_one hl₀ hr₀ (N := max N₀ N₀')
    (fun t => (hN₀ t).trans (le_max_left _ _)) (fun t => (hN₀' t).trans (le_max_right _ _))
  obtain ⟨C₁, hC₁, hlip₁⟩ := exists_norm_movingPath_sub_le P P' (F := K.frame)
    (isSmoothFamily_reversedFrame K) (fun s => Real.smoothTransition s • π)
    (fun s => (1 - Real.smoothTransition s) • π' + coeffElement K s) zero_le_one hl₁ hr₁
    (N := max N₁ N₁')
    (fun t => (hN₁ t).trans (le_max_left _ _)) (fun t => (hN₁' t).trans (le_max_right _ _))
  set ρ := ε / (2 * (C₀ + C₁ + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hCρ : ∀ {C : ℝ}, C ≤ C₀ + C₁ → C * (2 * ρ) ≤ ε := fun {C} hC => by
    rw [show C * (2 * ρ) = C / (C₀ + C₁ + 1) * ε by rw [hρ]; field_simp]
    exact mul_le_of_le_one_left hε.le ((div_le_one (by positivity)).2 (by linarith))
  refine ⟨ρ, hρ0, ?_⟩
  filter_upwards [eventually_norm_compositePath_sub_le H K d d' hL hL' l hρ0,
    eventually_gt_atTop (|l| + 1)] with T hTn hTl hT C hC hCn B hB
  have hne : ∀ (t : ℝ) (A : Form M), (∀ i x, ‖compositePath K d' b h L L' T t i x - A i x‖ ≤ ρ) →
      ∀ i x, ‖C t i x - A i x‖ ≤ 2 * ρ := fun t A h' i x => by
    linarith [norm_sub_le_norm_sub_add_norm_sub (C t i x) (compositePath K d' b h L L' T t i x)
      (A i x), hCn t i x, h' i x]
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have hFF : ∀ᶠ s in 𝓝 t, compositeFrame H K T s = H.frame (s + T) := by
      filter_upwards [eventually_lt_nhds (show t < T - 1 by linarith [le_abs_self l])] with s hs
      rcases le_or_gt s 0 with h0 | h0
      · exact if_pos h0
      · rw [compositeFrame, if_neg h0.not_ge, K.frame_left _ (by linarith),
          H.frame_right _ (by linarith)]
    have htT : t - T ≤ 0 := by linarith [le_abs_self l]
    refine (hlip₀ (t + T) (hL.2.1.1 _) (hC t) _ (by positivity) (hne t _ (hTn.1 t ht)) (B₀ (t + T))
      (B t) (fun u => hB₀.apply_coe _ u) fun u => ?_).trans
        (hCρ (le_add_of_nonneg_right hC₁))
    rw [hB.apply_coe, movingPathTerm_comp_add P P' _ H.smooth_frame _
      (fun s => (1 - Real.smoothTransition s) • π + coeffElement H s) _
      (fun s => Real.smoothTransition s • π') hFF]
    · simp [Real.smoothTransition.zero_of_nonpos htT]
    · simp [Real.smoothTransition.zero_of_nonpos htT,
        coeffElement_eq_zero_of_notMem_Ioo K (t := t - T) fun h => htT.not_gt h.1]
  · have hFF : ∀ᶠ s in 𝓝 t, compositeFrame H K T s = K.frame (s + -T) := by
      filter_upwards [eventually_gt_nhds (show -T + 1 < t by linarith [le_abs_self l])] with s hs
      rw [← sub_eq_add_neg]
      rcases le_or_gt s 0 with h0 | h0
      · rw [compositeFrame, if_pos h0, H.frame_right _ (by linarith),
          K.frame_left _ (by linarith)]
      · exact if_neg h0.not_ge
    have htT : 1 ≤ t + T := by linarith [le_abs_self l]
    refine (hlip₁ (t - T) ((isEndPath_movedSolution H K d d' hL hL').1 _) (hC t) _ (by positivity)
      (hne t _ (hTn.2 t ht)) (B₁ (t - T)) (B t) (fun u => hB₁.apply_coe _ u) fun u => ?_).trans
        (hCρ (le_add_of_nonneg_left hC₀))
    rw [hB.apply_coe, movingPathTerm_comp_add P P' _ (isSmoothFamily_reversedFrame K) _
      (fun s => Real.smoothTransition s • π) _
      (fun s => (1 - Real.smoothTransition s) • π' + coeffElement K s) hFF]
    · simp only [← sub_eq_add_neg]
    · simp [← sub_eq_add_neg, Real.smoothTransition.one_of_one_le htT,
        coeffElement_eq_zero_of_notMem_Ioo H (t := t + T) fun h => htT.not_gt h.2]
    · simp [← sub_eq_add_neg, Real.smoothTransition.one_of_one_le htT]

/-- **The equations of long necks near a spliced pair**: where those of the two solutions have
one bounded solution for every bounded right hand side, so has the composite equation along every
path near the spliced one, with one bound for all long necks. -/
theorem exists_radius_solvable_composite
    (hL : (L, h) ∈ H.indexZeroSolutions d d' a b) (hL' : (L', k) ∈ K.indexZeroSolutions d' d b z)
    (hfirst : ∀ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P' H.frame
        H.smooth_frame (fun s => (1 - Real.smoothTransition s) • π + coeffElement H s)
        (fun s => Real.smoothTransition s • π') t (hL.2.1.1 t)) B →
      ∀ f : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B f v)
    (hsecond : ∀ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P' K.frame
        (isSmoothFamily_reversedFrame K) (fun s => Real.smoothTransition s • π)
        (fun s => (1 - Real.smoothTransition s) • π' + coeffElement K s) t
        ((isEndPath_movedSolution H K d d' hL hL').1 t)) B →
      ∀ f : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (Cylinder.movingHessian e K.frame) B f v) :
    ∃ c, 0 ≤ c ∧ ∃ ρ > 0, ∀ᶠ T in atTop, ∀ (hT : 1 ≤ T) (C : ℝ → Form M)
      (hC : ∀ t, IsConnection (C t)),
      (∀ t i x, ‖C t i x - compositePath K d' b h L L' T t i x‖ ≤ ρ) →
      ∀ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
        IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P' (compositeFrame H K T)
          (isSmoothFamily_compositeFrame H K (fun _ ht => if_pos ht)
            (fun _ hs => compositeFrame_of_nonneg H K hT hs) hT)
          (fun s => (1 - Real.smoothTransition (s + T) + Real.smoothTransition (s - T)) • π +
            coeffElement H (s + T))
          (fun s => (Real.smoothTransition (s + T) - Real.smoothTransition (s - T)) • π' +
            coeffElement K (s - T)) t (hC t)) B →
        (∀ v : ℝ →ᵇ Completion (PairFields e), IsWeakPath toCompletion
          (Cylinder.movingHessian e (compositeFrame H K T)) B 0 v → v = 0) ∧
        ∀ f : ℝ →ᵇ Completion (PairFields e), ∃ v : ℝ →ᵇ Completion (PairFields e),
          IsWeakPath toCompletion (Cylinder.movingHessian e (compositeFrame H K T)) B f v ∧
            ‖v‖ ≤ c * ‖f‖ := by
  have ha := rep_mem_criticalSet d a
  have hgz := mul_mem_gaugeGroup hL'.1 hL.1
  have hη := isConnection_gaugeTransform e' hL.1 (isConnection_rep d' b)
  have hγ := isConnection_gaugeTransform e hgz (isConnection_rep d z)
  have hA : IsEndPath e (d.rep a) (gaugeTransform e' h (d'.rep b)) L :=
    isEndPath_of_homotopy_isFlowLine hL.2.1
  have hZ := isEndPath_movedSolution H K d d' hL hL'
  -- the two pieces
  have hbdd : ∀ {α β : Form M} {A : ℝ → Form M}, IsEndPath e α β A → IsConnection α →
      IsConnection β → IsBddPairPath e fun t => (0, A t) := fun hA hα hβ => by
    simpa using isBddPairPath_sub_of_ends hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 hα hβ isConnection_trivial
  have hσ : ∀ j, IsBddSmooth j Real.smoothTransition :=
    isBddSmooth_of_eventually_const Real.smoothTransition.contDiff
      (fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith : t ≤ 0))
      (fun t ht => Real.smoothTransition.one_of_one_le (le_of_lt ht))
  obtain ⟨B₀, hB₀⟩ := exists_isZeroOrderPath_movingPathTerm P P' H.frame H.smooth_frame
    (fun s => (1 - Real.smoothTransition s) • π + coeffElement H s)
    (fun s => Real.smoothTransition s • π') (R := 1)
    (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl])
    (fun j => (((isBddSmooth_const (1 : ℝ) j).sub (hσ j)).map
      ((ContinuousLinearMap.id ℝ ℝ).smulRight π)).add (isBddSmooth_coeffElement H j))
    (fun j => (hσ j).map ((ContinuousLinearMap.id ℝ ℝ).smulRight π'))
    hL.2.1.1 (hbdd hA ha.1 hη)
  obtain ⟨B₁, hB₁⟩ := exists_isZeroOrderPath_movingPathTerm P P' K.frame
    (isSmoothFamily_reversedFrame K) (fun s => Real.smoothTransition s • π)
    (fun s => (1 - Real.smoothTransition s) • π' + coeffElement K s) (R := 1)
    (fun t ht => by rw [K.frame_left t (by linarith), K.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [K.frame_right t ht, K.frame_right 1 le_rfl])
    (fun j => (hσ j).map ((ContinuousLinearMap.id ℝ ℝ).smulRight π))
    (fun j => (((isBddSmooth_const (1 : ℝ) j).sub (hσ j)).map
      ((ContinuousLinearMap.id ℝ ℝ).smulRight π')).add (isBddSmooth_coeffElement K j))
    hZ.1 (hbdd hZ hη hγ)
  obtain ⟨R₀, hR₀⟩ := exists_movingSolutionOperator (fun φ => continuous_apply_of_relative
    (Cylinder.eventually_norm_movingHessian_sub_le _ H.smooth_frame) φ) B₀ (hfirst B₀ hB₀)
  obtain ⟨R₁, hR₁⟩ := exists_movingSolutionOperator (fun φ => continuous_apply_of_relative
    (Cylinder.eventually_norm_movingHessian_sub_le _ (isSmoothFamily_reversedFrame K)) φ) B₁
      (hsecond B₁ hB₁)
  obtain ⟨c, l, ε, hc, -, hε, hborder⟩ := exists_centredBorder
    (A₂ := Cylinder.movingHessian e H.frame 1)
    (fun s hs => by simp only [Cylinder.movingHessian, H.frame_right s hs, H.frame_right 1 le_rfl])
    (fun s hs => by
      simp only [Cylinder.movingHessian, K.frame_left s (by linarith : s ≤ 0),
        H.frame_right 1 le_rfl])
    hR₀ hR₁
  obtain ⟨ρ, hρ, hterm⟩ := eventually_compositeTerm_near H K d d' hL hL' hB₀ hB₁ l hε
  refine ⟨c, hc, ρ, hρ, ?_⟩
  filter_upwards [hterm, eventually_ge_atTop (l + 1)] with T hT hTl hT1 C hC hCn B hB
  obtain ⟨hn₀, hn₁⟩ := hT hT1 C hC hCn B hB
  obtain ⟨hlow, hex⟩ := hborder T hTl B hn₀ hn₁
  have hglue : gluedField (Cylinder.movingHessian e H.frame) (Cylinder.movingHessian e K.frame) T =
      Cylinder.movingHessian e (compositeFrame H K T) := funext fun t => by
    simp only [gluedField, Cylinder.movingHessian, compositeFrame]
    split <;> rfl
  rw [hglue] at hlow hex
  exact ⟨fun v hv => norm_le_zero_iff.1 (by simpa using hlow 0 v hv),
    fun f => (hex f).imp fun v hv => ⟨hv, hlow f v hv⟩⟩

/-- **Framings near a spliced pair**: where the equations of the two solutions have one bounded
solution for every bounded right hand side, on long necks every path near the spliced one between
critical points has a framing without unknowns and equations. -/
theorem exists_radius_isPathFraming_composite
    (hnd : ∀ c ∈ criticalSet P π, IsIrreducible e c → IsNondegenerate P π c)
    (hL : (L, h) ∈ H.indexZeroSolutions d d' a b) (hL' : (L', k) ∈ K.indexZeroSolutions d' d b z)
    (hfirst : ∀ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P' H.frame
        H.smooth_frame (fun s => (1 - Real.smoothTransition s) • π + coeffElement H s)
        (fun s => Real.smoothTransition s • π') t (hL.2.1.1 t)) B →
      ∀ f : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B f v)
    (hsecond : ∀ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P' K.frame
        (isSmoothFamily_reversedFrame K) (fun s => Real.smoothTransition s • π)
        (fun s => (1 - Real.smoothTransition s) • π' + coeffElement K s) t
        ((isEndPath_movedSolution H K d d' hL hL').1 t)) B →
      ∀ f : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (Cylinder.movingHessian e K.frame) B f v) :
    ∃ ρ > 0, ∀ᶠ T in atTop, ∀ q ∈ criticalSet P π, ∀ C, IsEndPath e (d.rep a) q C →
      (∀ t i x, ‖C t i x - compositePath K d' b h L L' T t i x‖ ≤ ρ) →
        ∃ c, c.m = 0 ∧ c.n = 0 ∧ IsPathFraming e (fun t => pathOperatorAt e (compositeFrame H K T)
          (concatGradient H K T) t (C t)) c := by
  have ha := rep_mem_criticalSet d a
  have hgz := mul_mem_gaugeGroup hL'.1 hL.1
  have hγ := isConnection_gaugeTransform e hgz (isConnection_rep d z)
  obtain ⟨_, -, ρ, hρ, hterm⟩ := exists_radius_solvable_composite H K d d' hL hL' hfirst hsecond
  -- irreducible ends
  obtain ⟨r, hr, hirr⟩ := exists_radius_isIrreducible hγ
    (isIrreducible_gaugeTransform (isIrreducible_rep d z) hgz)
  obtain ⟨_, hend⟩ := exists_isEndPath_compositePath H K d d' hL hL'
  refine ⟨min ρ (r / 4), lt_min hρ (by positivity), ?_⟩
  filter_upwards [hterm, eventually_ge_atTop 1] with T hT hT1 q hq C hC hCn
  have hqi : IsIrreducible e q := hirr q hq.1 <| by
    refine lt_of_le_of_lt (GaugeSpace.dist_point_le hq.1 hγ (by positivity) fun i x => ?_)
      (show 3 * (r / 4) < r by linarith)
    obtain ⟨t, h₁, h₂⟩ := ((eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0)
      tendsto_abs_atTop_atTop hC.2.2.2 (show 0 < r / 4 by positivity)).and
      (eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
        (hend T).1.2.2.2 (show 0 < r / 4 by positivity))).exists
    have e1 := norm_sub_le_norm_sub_add_norm_sub (q i x) (C t i x)
      (gaugeTransform e (fun x => k x * h x) (d.rep z) i x)
    have e2 := norm_sub_le_norm_sub_add_norm_sub (C t i x) (compositePath K d' b h L L' T t i x)
      (gaugeTransform e (fun x => k x * h x) (d.rep z) i x)
    have e3 := (hCn t i x).trans (min_le_right _ _)
    linarith [h₁ i x, h₂ i x, norm_sub_rev (q i x) (C t i x)]
  set F := compositeFrame H K T
  have hFe : ∀ t, T + 1 ≤ |t| → F t = e := fun t ht =>
    compositeFrame_eq H K (fun _ hs => if_pos hs)
      (fun s hs => compositeFrame_of_nonneg H K hT1 hs) ht
  have hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j :=
    isSmoothFamily_compositeFrame H K (fun _ hs => if_pos hs)
      (fun s hs => compositeFrame_of_nonneg H K hT1 hs) hT1
  obtain ⟨hη₁, hη₂, hηπ, hη0⟩ := composite_coefficients H K hT1
  obtain ⟨B, C', κ, hκ, hB, hm, hp, -, -⟩ := exists_movingPath_of_ends P P' F hF _ _
    (by linarith : (0 : ℝ) ≤ T + 1) hFe hη₁ hη₂ (π := π) hηπ hη0 ha.1 hq.1 hC.1 hC.2.1 hC.2.2.1
    hC.2.2.2
  obtain ⟨hzero, hex⟩ := hT hT1 C hC.1 (fun t i x => (hCn t i x).trans (min_le_left _ _)) B hB
  have hD := isMovingOperator_pathLinearization P P' F hF _ _
    (fun t D hD => concatGradient_eq_twoGradient H K hT1 t hD) hC.1
  rw [← pathOperator_pathOperatorAt_zero] at hD
  refine exists_level_zero_isPathFraming_of_unique hF (by linarith : (0 : ℝ) ≤ T + 1)
    (fun t ht => hFe t (le_abs.2 (Or.inr (by linarith))))
    (fun t ht => hFe t (le_abs.2 (Or.inl ht))) ha.1 hq.1
    (injective_hessianEnd_of_isNondegenerate ha.1 (isIrreducible_rep d a)
      (hnd _ ha (isIrreducible_rep d a)))
    (injective_hessianEnd_of_isNondegenerate hq.1 hqi (hnd q hq hqi)) hD hB hκ hm hp fun f => ?_
  obtain ⟨v, hv, -⟩ := hex f
  exact ⟨v, hv, fun w hw => sub_eq_zero.1 (hzero (w - v) (by simpa using hw.sub hv))⟩

end FarTopology.InstantonClosed

end

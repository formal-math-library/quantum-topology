/-
The derivative of the model map at a trajectory has dense range with the perturbations.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityTargets
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityRangeReduction

/-!
# The dense range at a trajectory

At a reading of a trajectory with different non-degenerate ends, bumps of the time with values in
the smooth fields are values of the derivative of the model map in the perturbation and the
point, for small weights.  As these targets and the range of the derivative in the point fill
the target, the derivative together with the directions of the perturbations has dense range.

## Main results

* `FarTopology.InstantonClosed.exists_eigen_gap`: the gap of the shifted ends.
* `FarTopology.InstantonClosed.exists_range_dense`: the dense range.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

section Abstract

variable {E F G G' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G']
  [NormedSpace ℝ G'] (L : E × F →L[ℝ] G × G')

/-- The values of a derivative in two variables lie in the range in the second variable together
with the values in the directions of the first. -/
theorem mem_closure_range_sup {d : E × F} {f : G} (h₁ : (L d).1 = f) (h₂ : (L d).2 = 0) :
    (f, (0 : G')) ∈ ((L.comp (ContinuousLinearMap.inr ℝ E F)).range ⊔
      (Submodule.span ℝ (Set.univ : Set E)).map
        (L.comp (ContinuousLinearMap.inl ℝ E F) : E →ₗ[ℝ] G × G')).topologicalClosure := by
  refine Submodule.le_topologicalClosure _ ?_
  rw [show (f, (0 : G')) = L (0, d.2) + L (d.1, 0) by
    rw [← map_add, Prod.mk_add_mk, zero_add, add_zero, ← h₁, ← h₂]]
  exact Submodule.add_mem_sup ⟨d.2, rfl⟩ ⟨d.1, Submodule.subset_span (mem_univ _), rfl⟩

end Abstract

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [ConnectedSpace M] in
/-- **The gap of the shifted ends.**  At a non-degenerate point the eigenvalues of the end shifted
by a small `p` in the functions are at least `|p|` in size. -/
theorem exists_eigen_gap {P : PerturbationFamily e} {π : P.Element} {c : Form M}
    (hc : IsConnection c) (hnd : IsNondegenerate P π c) :
    ∃ μ > 0, ∀ p : ℝ, |p| < μ → ∀ (ν : ℝ) (u : PairFields e),
      shiftedHessianEnd P π hc p 0 u = ν • u → u ≠ 0 → |p| ≤ |ν| := by
  obtain ⟨μ, hμ, h⟩ := exists_shiftedEndBasis P π hc hnd
  refine ⟨μ / 2, half_pos hμ, fun p hp ν u hu hu0 => ?_⟩
  obtain ⟨ι, b, ev, lam, hb, heig, hgap, -⟩ :=
    h p 0 |p| le_rfl (by rw [abs_zero]; exact abs_nonneg p)
  have hs : (shiftedHessianEnd P π hc p 0).IsSymmetric :=
    (solvableOperator_shiftedHessianEnd hc p 0).isSymmetric
  obtain ⟨k, hk⟩ : ∃ k, ⟪ev k, u⟫ ≠ 0 := by
    by_contra! h0
    refine hu0 (Completion.coe_eq_zero_iff.1 (b.repr.map_eq_zero_iff.1
      (lp.ext (funext fun k => ?_))))
    rw [HilbertBasis.repr_apply_apply, ← hb k, toCompletion_apply, Completion.inner_coe, h0 k]
    rfl
  have hlam : lam k = ν := by
    have h1 := hs (ev k) u
    rw [heig, hu, real_inner_smul_left, real_inner_smul_right] at h1
    exact mul_right_cancel₀ hk h1
  rcases hgap k with h2 | h2 <;> rw [hlam] at h2
  · rw [h2]
  · linarith

variable {P : PerturbationSpace e} {π : P.toPerturbationFamily.Element} {α β : Form M}
  {A : ℝ → Form M}

/-- **Bump targets are in the closure of the range.** -/
theorem exists_mem_closure_bump (hred : HasOnlyTrivialReducible P.toPerturbationFamily π)
    (hα : α ∈ criticalSet P.toPerturbationFamily π)
    (hβ : β ∈ criticalSet P.toPerturbationFamily π)
    (hαn : IsNondegenerate P.toPerturbationFamily π α)
    (hβn : IsNondegenerate P.toPerturbationFamily π β) (hne : α ≠ β)
    (h : IsFlowLine P.toPerturbationFamily π α β A) {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : 0 < s)
    (hs₂ : s < 2 * r) (hs' : s ≤ 2) (hrs : r ≤ s)
    (hwm : IsBddPairPath e fun t => Real.exp (weightExponent (-s) 0 t) • (0, A t - α))
    (hwp : IsBddPairPath e fun t => Real.exp (weightExponent 0 s t) • (0, A t - β))
    (hgapm : ∀ (ν : ℝ) (u : PairFields e),
      shiftedHessianEnd P.toPerturbationFamily π hα.1 (2 * r) 0 u = ν • u → u ≠ 0 → 2 * r ≤ |ν|)
    (hgapp : ∀ (ν : ℝ) (u : PairFields e),
      shiftedHessianEnd P.toPerturbationFamily π hβ.1 (-2 * r) 0 u = ν • u → u ≠ 0 → 2 * r ≤ |ν|)
    (hm : Function.Injective (shiftedHessianEnd P.toPerturbationFamily π hα.1 r (-r)))
    (hp : Function.Injective (shiftedHessianEnd P.toPerturbationFamily π hβ.1 (-r) r))
    (hv : IsBddPairPath e fun t => Real.exp (weightExponent (-s) s t) •
      ((0 : M → ℍ[ℝ]), vectorField P.toPerturbationFamily π (A t)))
    {m : VelocityModel P.toPerturbationFamily hα.1 r}
    {w : Completion (PairFields e) × VelocityPaths e} (hw : m.Reads A h.1 w)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (v : PairFields e) :
    ∃ f, (∀ t, f t = χ t • (solvableOperator_extendedHessianEnd hα.1).embed 2 v) ∧
      (f, 0) ∈ (((fderiv ℝ m.map (π, w)).comp (ContinuousLinearMap.inr ℝ _ _)).range ⊔
        (Submodule.span ℝ (Set.univ : Set P.toPerturbationFamily.Element)).map
          ((fderiv ℝ m.map (π, w)).comp (ContinuousLinearMap.inl ℝ _ _) :
            P.toPerturbationFamily.Element →ₗ[ℝ] _)).topologicalClosure :=
  (exists_tangent_bump hred hα hβ hαn hβn hne h hr hs hs₂ hs' hwm hwp hgapm hgapp hrs hm hp hv
    hw hχ hc v).elim fun _ hd => ⟨_, hd.1, mem_closure_range_sup _ rfl hd.2⟩

/-- **The range is dense**, at a small weight. -/
theorem range_dense_of_weight (hred : HasOnlyTrivialReducible P.toPerturbationFamily π)
    (hα : α ∈ criticalSet P.toPerturbationFamily π)
    (hβ : β ∈ criticalSet P.toPerturbationFamily π)
    (hαn : IsNondegenerate P.toPerturbationFamily π α)
    (hβn : IsNondegenerate P.toPerturbationFamily π β) (hne : α ≠ β)
    (h : IsFlowLine P.toPerturbationFamily π α β A) {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : 0 < s)
    (hs₂ : s < 2 * r) (hs' : s ≤ 2) (hrs : r ≤ s)
    (hwm : IsBddPairPath e fun t => Real.exp (weightExponent (-s) 0 t) • (0, A t - α))
    (hwp : IsBddPairPath e fun t => Real.exp (weightExponent 0 s t) • (0, A t - β))
    (hgapm : ∀ (ν : ℝ) (u : PairFields e),
      shiftedHessianEnd P.toPerturbationFamily π hα.1 (2 * r) 0 u = ν • u → u ≠ 0 → 2 * r ≤ |ν|)
    (hgapp : ∀ (ν : ℝ) (u : PairFields e),
      shiftedHessianEnd P.toPerturbationFamily π hβ.1 (-2 * r) 0 u = ν • u → u ≠ 0 → 2 * r ≤ |ν|)
    (h₂ : Function.Injective (shiftedHessianEnd P.toPerturbationFamily π hα.1 (2 * r) 0))
    (hm : Function.Injective (shiftedHessianEnd P.toPerturbationFamily π hα.1 r (-r)))
    (hp : Function.Injective (shiftedHessianEnd P.toPerturbationFamily π hβ.1 (-r) r))
    (hv : IsBddPairPath e fun t => Real.exp (weightExponent (-s) s t) •
      ((0 : M → ℍ[ℝ]), vectorField P.toPerturbationFamily π (A t)))
    {m : VelocityModel P.toPerturbationFamily hα.1 r}
    {w : Completion (PairFields e) × VelocityPaths e} (hw : m.Reads A h.1 w) :
    (((fderiv ℝ m.map (π, w)).comp (ContinuousLinearMap.inr ℝ _ _)).range ⊔
      (Submodule.span ℝ (Set.univ : Set P.toPerturbationFamily.Element)).map
        ((fderiv ℝ m.map (π, w)).comp (ContinuousLinearMap.inl ℝ _ _) :
          P.toPerturbationFamily.Element →ₗ[ℝ] _)).topologicalClosure = ⊤ :=
  hw.eq_top_of_targets h hβ.1 hαn hβn h₂ hm hp (Submodule.isClosed_topologicalClosure _)
    (le_sup_left.trans (Submodule.le_topologicalClosure _)) fun _ hχ hc v =>
      exists_mem_closure_bump hred hα hβ hαn hβn hne h hr hs hs₂ hs' hrs hwm hwp hgapm hgapp
        hm hp hv hw hχ hc v

omit [ConnectedSpace M] in
/-- **Small weights** meet every condition on the ends. -/
theorem exists_weight_bound (hα : α ∈ criticalSet P.toPerturbationFamily π)
    (hβ : β ∈ criticalSet P.toPerturbationFamily π)
    (hαn : IsNondegenerate P.toPerturbationFamily π α)
    (hβn : IsNondegenerate P.toPerturbationFamily π β)
    (h : IsFlowLine P.toPerturbationFamily π α β A) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → r ≤ 1 ∧
      IsBddPairPath e (fun t => Real.exp (weightExponent (-(3 / 2 * r)) 0 t) • (0, A t - α)) ∧
      IsBddPairPath e (fun t => Real.exp (weightExponent 0 (3 / 2 * r) t) • (0, A t - β)) ∧
      (∀ (ν : ℝ) (u : PairFields e),
        shiftedHessianEnd P.toPerturbationFamily π hα.1 (2 * r) 0 u = ν • u → u ≠ 0 →
          2 * r ≤ |ν|) ∧
      (∀ (ν : ℝ) (u : PairFields e),
        shiftedHessianEnd P.toPerturbationFamily π hβ.1 (-2 * r) 0 u = ν • u → u ≠ 0 →
          2 * r ≤ |ν|) ∧
      Function.Injective (shiftedHessianEnd P.toPerturbationFamily π hα.1 (2 * r) 0) ∧
      Function.Injective (shiftedHessianEnd P.toPerturbationFamily π hα.1 r (-r)) ∧
      Function.Injective (shiftedHessianEnd P.toPerturbationFamily π hβ.1 (-r) r) ∧
      IsBddPairPath e fun t => Real.exp (weightExponent (-(3 / 2 * r)) (3 / 2 * r) t) •
        ((0 : M → ℍ[ℝ]), vectorField P.toPerturbationFamily π (A t)) := by
  obtain ⟨μ, hμ, hgapα⟩ := exists_eigen_gap hα.1 hαn
  obtain ⟨ν, hν, hgapβ⟩ := exists_eigen_gap hβ.1 hβn
  obtain ⟨δ, hδ, hw₀, hw₁⟩ := exists_weight_sub_of_isFlowLine h hα.1 hβ.1
  obtain ⟨δ', hδ', hv⟩ := exists_weight_vectorField h hα.1 hβ.1
  obtain ⟨ρ₀, hρ₀, hinj⟩ := exists_injective_velocityEnds hα.1 hβ.1 hαn hβn
  refine ⟨min (min 1 ρ₀) (min (min (μ / 2) (ν / 2)) (min (δ / 2) (δ' / 2))), by positivity,
    fun r hr hr₀ => ?_⟩
  simp only [lt_min_iff] at hr₀
  obtain ⟨⟨hr1, hr2⟩, ⟨hr3, hr4⟩, hr5, hr6⟩ := hr₀
  refine ⟨hr1.le, isBddPairPath_exp_smul_of_le (a := -δ) (b := 0) (by linarith) le_rfl hw₀,
    isBddPairPath_exp_smul_of_le (a := 0) (b := δ) le_rfl (by linarith) hw₁,
    fun x u hu h0 => ?_, fun x u hu h0 => ?_, (hinj r hr hr2).1, (hinj r hr hr2).2.1,
    (hinj r hr hr2).2.2, hv _ (by linarith)⟩
  · simpa [abs_of_pos hr] using hgapα _ (by rw [abs_of_pos (by positivity)]; linarith) x u hu h0
  · simpa [abs_of_pos hr] using
      hgapβ _ (by rw [neg_mul, abs_neg, abs_of_pos (by positivity)]; linarith) x u hu h0

/-- **The range is dense**, for small weights. -/
theorem exists_range_dense (hred : HasOnlyTrivialReducible P.toPerturbationFamily π)
    (hα : α ∈ criticalSet P.toPerturbationFamily π)
    (hβ : β ∈ criticalSet P.toPerturbationFamily π)
    (hαn : IsNondegenerate P.toPerturbationFamily π α)
    (hβn : IsNondegenerate P.toPerturbationFamily π β) (hne : α ≠ β)
    (h : IsFlowLine P.toPerturbationFamily π α β A) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → ∀ (m : VelocityModel P.toPerturbationFamily hα.1 r) w,
      m.Reads A h.1 w →
        (((fderiv ℝ m.map (π, w)).comp (ContinuousLinearMap.inr ℝ _ _)).range ⊔
          (Submodule.span ℝ (Set.univ : Set P.toPerturbationFamily.Element)).map
            ((fderiv ℝ m.map (π, w)).comp (ContinuousLinearMap.inl ℝ _ _) :
              P.toPerturbationFamily.Element →ₗ[ℝ] _)).topologicalClosure = ⊤ :=
  (exists_weight_bound hα hβ hαn hβn h).imp fun _ hr₀ => ⟨hr₀.1, fun r hr hr' _ _ hw =>
    (hr₀.2 r hr hr').elim fun h1 h' => range_dense_of_weight hred hα hβ hαn hβn hne h hr
      (s := 3 / 2 * r) (by linarith) (by linarith) (by linarith) (by linarith) h'.1 h'.2.1
      h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.1 h'.2.2.2.2.2.1 h'.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2 hw⟩

end FarTopology.InstantonClosed

end

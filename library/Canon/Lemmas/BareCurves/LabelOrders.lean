import Canon.Lemmas.BareCurves.Labels
import Canon.Lemmas.BareCurves.MapTopology

/-!
# Constructions of labels

The labels in all orders, affine functions of labels and labels at other parameters are labels.

## Main results

* `BareCurves.Labels.exists_orders`: the labels in all orders, with one branch for each order.
* `BareCurves.Labels.exists_equiv`: the labels in another order.
* `BareCurves.Labels.exists_affine`, `BareCurves.Labels.exists_linear`: affine functions of labels.
* `BareCurves.Labels.exists_comap`: labels at other parameters.
* `BareCurves.Labels.tendsto_near_comap`: the branches near each other at other parameters.
* `BareCurves.Labels.IsContinuous.sum`: sums over all branches are continuous functions of maps.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff Nat

namespace BareCurves.Labels

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type} [TopologicalSpace T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J : T → EndoField E X} {L : Set X} {N : ℕ} {F F' : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  (D : Labels σ J L N F)

/-- **The labels in all orders**: one branch for each permutation. -/
theorem exists_orders :
    ∃ (D₁ : Labels σ J L N ! (Fin N → F)) (e : Fin N ! ≃ Equiv.Perm (Fin N)), ∀ t u k p l,
      D₁.label t u k p l = D.label t u (e k l) p := by
  let e : Fin N ! ≃ Equiv.Perm (Fin N) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_perm, Fintype.card_fin])).symm
  refine ⟨⟨fun t u k p l => D.label t u (e k l) p, fun t u k =>
    contMDiff_pi_space.2 fun l => D.contMDiff t u _, fun t u P O hO hP ε hε => ?_⟩, e,
      fun _ _ _ _ _ => rfl⟩
  filter_upwards [D.continuity t u P O hO hP ε hε] with q ⟨π, hπ⟩
  refine ⟨(e.trans (Equiv.mulLeft π)).trans e.symm, fun k p hp =>
    (pi_norm_le_iff_of_nonneg hε.le).2 fun l => ?_⟩
  simpa using hπ (e k l) p hp

/-- **The labels in another order.** -/
theorem exists_equiv {N' : ℕ} (e : Fin N' ≃ Fin N) :
    ∃ D₁ : Labels σ J L N' F, ∀ t u k p, D₁.label t u k p = D.label t u (e k) p :=
  ⟨⟨fun t u k => D.label t u (e k), fun t u k => D.contMDiff t u (e k),
    fun t u P O hO hP ε hε => (D.continuity t u P O hO hP ε hε).mono fun _ ⟨π, hπ⟩ =>
      ⟨(e.trans π).trans e.symm, fun k p hp => by simpa using hπ (e k) p hp⟩⟩, fun _ _ _ _ => rfl⟩

/-- **Affine functions of labels**, which depend continuously on the map with its branch, are
labels. -/
theorem exists_affine {h : T → BareMap L → Fin N → F →L[ℝ] F'} (hh : D.IsContinuous h)
    {c : T → BareMap L → Fin N → F'} (hc : D.IsContinuous c) :
    ∃ D₁ : Labels σ J L N F', ∀ t u k p, D₁.label t u k p =
      h t u k (D.label t u k p) + c t u k := by
  refine ⟨⟨fun t u k p => h t u k (D.label t u k p) + c t u k, fun t u k =>
    ((h t u k).contMDiff.comp (D.contMDiff t u k)).add contMDiff_const,
      fun t u P O hO hP ε hε => ?_⟩, fun _ _ _ _ => rfl⟩
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_pi fun k => (D.contMDiff t u k).continuous).continuousOn
  have hC : 0 < |M| + 2 + ‖h t u‖ := by positivity
  have hhc : D.IsContinuous fun t u k => (h t u k, c t u k) := fun t u k P =>
    (hh t u k P).prodMk_nhds (hc t u k P)
  filter_upwards [hhc.eventually_exists_perm t u P hO hP (lt_min one_pos (div_pos hε hC))] with
    q ⟨π, hπ⟩
  refine ⟨π, fun k p hp => ?_⟩
  obtain ⟨h₁, h₂⟩ := hπ k
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at h₁
  replace h₂ := h₂ p hp
  have h₃ := ((norm_le_pi_norm (fun k => D.label t u k p) k).trans (hM p (mem_univ p))).trans
    (le_abs_self M)
  have h₄ := norm_le_norm_add_norm_sub' (D.label q.1 q.2.1 (π k) (q.2.2 p)) (D.label t u k p)
  have h₅ := h₂.trans (min_le_left _ _)
  rw [add_sub_add_comm, ← sub_add_sub_cancel _ (h t u k (D.label q.1 q.2.1 (π k) (q.2.2 p))),
    ← map_sub, ← sub_apply]
  refine (norm_add₃_le).trans ((add_le_add_three (ContinuousLinearMap.le_of_opNorm_le_of_le _
    h₁.1.le (by linarith : _ ≤ |M| + 1)) (ContinuousLinearMap.le_of_opNorm_le_of_le _
      (norm_le_pi_norm (h t u) k) h₂) h₁.2.le).trans ?_)
  have h₆ := (mul_le_mul_of_nonneg_right (min_le_right 1 (ε / (|M| + 2 + ‖h t u‖))) hC.le).trans
    (div_mul_cancel₀ ε hC.ne').le
  linarith

/-- **Linear functions of labels**, which depend continuously on the map with its branch, are
labels. -/
theorem exists_linear {h : T → BareMap L → Fin N → F →L[ℝ] F'} (hh : D.IsContinuous h) :
    ∃ D₁ : Labels σ J L N F', ∀ t u k p, D₁.label t u k p = h t u k (D.label t u k p) := by
  simpa using D.exists_affine hh (c := 0) fun _ _ _ _ => tendsto_const_nhds

/-- **Labels at other parameters.** -/
theorem exists_comap {T' : Type} [TopologicalSpace T'] {τ : T' → T} (hτ : Continuous τ) :
    ∃ D₁ : Labels (fun t => σ (τ t)) (fun t => J (τ t)) L N F, ∀ t, D₁.label t = D.label (τ t) :=
  ⟨⟨fun t => D.label (τ t), fun t => D.contMDiff (τ t), fun t u P _ hO hP _ hε =>
    ((hτ.tendsto t).prodMap tendsto_id).eventually (D.continuity (τ t) u P _ hO hP _ hε)⟩,
    fun _ => rfl⟩

variable {D}

/-- **Sums over all branches** of a continuous function are continuous. -/
theorem IsContinuous.sum {Y : Type*} [SeminormedAddCommGroup Y] {f : T → BareMap L → Fin N → Y}
    (hf : D.IsContinuous f) : IsMapContinuous σ J L fun t u => ∑ k, f t u k := by
  refine fun t u P => Metric.tendsto_nhds.2 fun ε hε => ?_
  have hN : 0 < ε / (N + 1) := by positivity
  filter_upwards [hf.eventually_exists_perm t u P isOpen_univ (subset_univ _) hN] with q ⟨π, hπ⟩
  rw [← Equiv.sum_comp π, dist_eq_norm, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun k _ => ((dist_eq_norm _ _).symm.trans_lt (hπ k).1).le).trans_lt ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc',
    div_lt_iff₀ (by positivity)]
  linarith

variable {T' : Type} [TopologicalSpace T'] {τ : T' → T}
  {D' : Labels (fun t => σ (τ t)) (fun t => J (τ t)) L N F}

/-- Branches near each other are so at other parameters. -/
theorem tendsto_near_comap (hτ : Continuous τ) (h : ∀ t, D'.label t = D.label (τ t)) (t : T')
    (u : BareMap L) (k : Fin N) (P : Finset u.carrier) :
    Tendsto (fun y : (T' × Σ v : BareMap L, u.carrier → v.carrier) × Fin N =>
      ((τ y.1.1, y.1.2), y.2)) (D'.near t u k P) (D.near (τ t) u k P) := by
  refine tendsto_def.2 fun S hS => ?_
  obtain ⟨O, hO, hP, ε, hε, hS⟩ := mem_near.1 hS
  refine mem_near.2 ⟨O, hO, hP, ε, hε, ?_⟩
  filter_upwards [((hτ.tendsto t).prodMap tendsto_id).eventually hS] with q hq l hl
  exact hq l (by simpa [h] using hl)

/-- Continuous functions are so at other parameters. -/
theorem IsContinuous.comap {Y : Type*} [TopologicalSpace Y] {f : T → BareMap L → Fin N → Y}
    (hf : D.IsContinuous f) (hτ : Continuous τ) (h : ∀ t, D'.label t = D.label (τ t)) :
    D'.IsContinuous fun t => f (τ t) :=
  fun t u k P => (hf (τ t) u k P).comp (tendsto_near_comap hτ h t u k P)

end BareCurves.Labels

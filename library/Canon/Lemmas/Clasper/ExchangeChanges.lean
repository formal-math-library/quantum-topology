/-
Thinner solid tori in a surgery realised inside a manifold, and a diffeomorphism after the surgery.
-/
import Canon.Lemmas.Clasper.AtlasCompare
import Canon.Lemmas.Clasper.ExchangeCompose
import Canon.Lemmas.Clasper.RootedSlab.BallChart
import Canon.Lemmas.Clasper.SurgeryUnique

/-!
# Changes of a surgery realised inside a manifold

## Main results

* `Clasper.IsSupportedExchange.congr_tube`: only the open solid tori matter.
* `Clasper.IsSupportedExchange.scale`: the solid tori may be thinner.
* `Clasper.IsSupportedExchange.postcomp`: a diffeomorphism after the surgery.
-/

open Set Function
open scoped Manifold ContDiff

namespace Clasper.IsSupportedExchange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {ι : Type*} {κ κ' ν : ι → ℝ × ℂ → M}
  {f : M → M} {S C : Set M}

/-- Only the open solid tori matter in a surgery realised within a set. -/
theorem congr_tube (h : IsSupportedExchange o κ ν f S)
    (hκ : ∀ x t (w : ℂ), ‖w‖ < 1 → κ' x (t, w) = κ x (t, w)) :
    IsSupportedExchange o κ' ν f S := by
  have hc : GraphClasper.tubeCores κ' = GraphClasper.tubeCores κ :=
    iUnion_congr fun x => congrArg range (funext fun t => hκ x t 0 (by simp))
  refine ⟨h.exchange.congr_tube hκ, h.isCompact, hc ▸ h.isClosed_cores, h.apply_of_notMem,
    fun x t w hw => ?_, fun x t w hw h0 => ?_⟩
  · rw [hκ x t w hw]
    exact h.tube_mem x t w hw
  · rw [hκ x t w hw, hc]
    exact h.tube_notMem_cores x t w hw h0

/-- A surgery realised within a set is one along thinner solid tori. -/
theorem scale (h : IsSupportedExchange o κ ν f S) {c : ι → ℝ} (hc : ∀ x, c x ∈ Ioc (0 : ℝ) 1) :
    IsSupportedExchange o (fun x q => κ x (q.1, c x * q.2)) (fun x q => ν x (q.1, c x * q.2))
      f S := by
  have hcores : GraphClasper.tubeCores (fun x q => κ x (q.1, c x * q.2)) =
      GraphClasper.tubeCores κ :=
    iUnion_congr fun x => congrArg range (funext fun t => by simp)
  have hn : ∀ x (w : ℂ), ‖(c x : ℂ) * w‖ = c x * ‖w‖ := fun x w => by
    rw [norm_mul, Complex.norm_of_nonneg (hc x).1.le]
  have hlt : ∀ x (w : ℂ), ‖w‖ < 1 → ‖(c x : ℂ) * w‖ < 1 := fun x w hw =>
    ((hn x w).trans_le (mul_le_of_le_one_left (norm_nonneg w) (hc x).2)).trans_lt hw
  have hne : ∀ x, (c x : ℂ) ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (hc x).1.ne'
  have hball : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1,
      (q.1, (c x : ℂ) * q.2) ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1 := fun x q hq =>
    ⟨mem_univ _, mem_ball_zero_iff.2 (hlt x q.2 (mem_ball_zero_iff.1 hq.2))⟩
  have hs : ∀ x q, SmoothPosAt (fun q : ℝ × ℂ => (q.1, (c x : ℂ) * q.2)) q := fun x q =>
    smoothPosAt_productMap (θ := ((c x : ℂ) * ·)) contDiff_id (by simp)
      (contDiff_const.mul contDiff_id) (by
        have h1 : HasFDerivAt ((c x : ℂ) * ·) (c x • ContinuousLinearMap.id ℝ ℂ) q.2 :=
          (hasFDerivAt_id q.2).const_smul (c x)
        have h2 : ((c x • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
            c x • LinearMap.id := rfl
        rw [h1.fderiv, ContinuousLinearMap.det, h2, LinearMap.det_smul, LinearMap.det_id, mul_one,
          Complex.finrank_real_complex]
        exact pow_pos (hc x).1 2)
  obtain ⟨hsm, hinj, hor, hνs, hνo, hνinj, hcore, hcov, hglue⟩ := h.exchange
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_univ.prod Metric.isOpen_ball
  refine ⟨⟨hcores ▸ hsm, hcores ▸ hinj, hcores ▸ hor, fun x => ?_, fun x q hq => ?_,
    fun x x' q hq q' hq' => ?_, fun x t => ?_, ?_, fun x t φ r hr => ?_⟩, h.isCompact,
    hcores ▸ h.isClosed_cores, h.apply_of_notMem, fun x t w hw => h.tube_mem x t _ (hlt x w hw),
    fun x t w hw h0 => ?_⟩
  · exact (hνs x).comp (fun q _ => (hs x q).contMDiffAt.contMDiffWithinAt) fun q hq => hball x q hq
  · exact Manifold.Orientation.PreservesAt.comp (g := ν x)
      (f := fun q : ℝ × ℂ => (q.1, (c x : ℂ) * q.2)) (hνo x _ (hball x q hq)) (hs x q).preservesAt
      (((hνs x).contMDiffAt (hopen.mem_nhds (hball x q hq))).mdifferentiableAt (by simp))
      ((hs x q).contMDiffAt.mdifferentiableAt (by simp))
  · refine (hνinj x x' _ (hball x q hq) _ (hball x' q' hq')).trans ?_
    refine and_congr_right fun e => and_congr ?_ Iff.rfl
    subst e
    exact mul_right_inj' (hne x)
  · simp only [mul_zero, hcores]
    exact hcore x t
  · rw [hcores, eq_univ_iff_forall]
    intro p
    rcases hcov.ge (mem_univ p) with hp | hp
    · exact .inl hp
    · obtain ⟨x, ⟨t, w⟩, hw, rfl⟩ := mem_iUnion.1 hp
      have hw' := mem_ball_zero_iff.1 hw.2
      rcases eq_or_ne w 0 with rfl | h0
      · exact .inr (mem_iUnion.2 ⟨x, (t, 0), hw, by simp⟩)
      · have e := hglue x w.arg (-t) ‖w‖ ⟨norm_pos_iff.2 h0, hw'⟩
        rw [neg_neg, Complex.norm_mul_exp_arg_mul_I] at e
        refine .inl ⟨_, ?_, e⟩
        have e : ‖(‖w‖ : ℂ) * Complex.exp (((-t : ℝ) : ℂ) * Complex.I)‖ = ‖w‖ := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
        exact h.tube_notMem_cores x _ _ (e.trans_lt hw')
          (norm_pos_iff.1 ((norm_pos_iff.2 h0).trans_eq e.symm))
  · have h1 := hglue x t φ (c x * r) ⟨mul_pos (hc x).1 hr.1,
      (mul_le_of_le_one_left hr.1.le (hc x).2).trans_lt hr.2⟩
    rw [Complex.ofReal_mul, mul_assoc, mul_assoc] at h1
    exact h1
  · rw [hcores]
    exact h.tube_notMem_cores x t _ (hlt x w hw) (mul_ne_zero (hne x) h0)

/-- A diffeomorphism after a surgery realised within a set. -/
theorem postcomp (h : IsSupportedExchange o κ ν f S) {Θ : M ≃ₘ^∞⟮I, I⟯ M} (ho : o.Preserves o Θ)
    (hC : IsCompact C) (hΘ : ∀ p ∉ C, Θ p = p) :
    IsSupportedExchange o κ (fun x => Θ ∘ ν x) (Θ ∘ f) (S ∪ C) := by
  have hcores : GraphClasper.tubeCores (fun (x : PEmpty.{1}) (_ : ℝ × ℂ) => (x.elim : M)) = ∅ :=
    iUnion_of_empty _
  have h₂ : IsSupportedExchange o (fun (x : PEmpty.{1}) (_ : ℝ × ℂ) => (x.elim : M))
      (fun x _ => x.elim) Θ C := by
    refine ⟨⟨Θ.contMDiff.contMDiffOn, Θ.injective.injOn, fun p _ => ho p, isEmptyElim,
      isEmptyElim, isEmptyElim, isEmptyElim, ?_, isEmptyElim⟩, hC, hcores ▸ isClosed_empty, hΘ,
      isEmptyElim, isEmptyElim⟩
    rw [hcores, compl_empty, image_univ, show range Θ = univ from Θ.surjective.range_eq,
      univ_union]
  exact (h.comp h₂ isEmptyElim).reindex (Equiv.sumEmpty ι PEmpty.{1}).symm

end Clasper.IsSupportedExchange

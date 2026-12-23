/-
Functions that give primitives near the shifted conormal of a knot.
-/
import Canon.Lemmas.BareCurves.Phase
import Canon.Lemmas.Tangle.MorsePieces.Real

/-!
# Primitives near the conormal of a knot

Near each point of three-space there is a function `G (x, y) = ⟪y, π x⟫ - B x` such that the
primitive `dG - x dy` of the symplectic form vanishes on the shifted conormal of a knot: `π` is a
retraction to the knot, and `B` comes from a primitive of the shift.

## Main result

* `BareCurves.exists_forall_knotPrimitive`
-/

open Function KnotContact Metric Set Topology
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- Near each point there are a retraction to a knot and a function whose derivative on the knot is
given. -/
theorem exists_knotRetraction (K : SpaceKnot) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hb' : b.Periodic (2 * Real.pi)) (x₀ : Space) : ∃ δ > 0, ∃ (π : Space → Space) (B : Space → ℝ),
      ContDiff ℝ ∞ π ∧ ContDiff ℝ ∞ B ∧ ∀ t, K 0 t ∈ ball x₀ δ → π (K 0 t) = K 0 t ∧
        ∀ v, ∃ s, fderiv ℝ π (K 0 t) v = s • deriv (K 0) t ∧ fderiv ℝ B (K 0 t) v = s * b t := by
  have hK : ContDiff ℝ ∞ (K 0) := (K.contMDiff 0).contDiff
  have hp : (K 0).Periodic (2 * Real.pi) := K.periodic 0
  have hπ : 0 < 2 * Real.pi := by positivity
  by_cases hx : x₀ ∈ range (K 0)
  · obtain ⟨t₀, rfl⟩ := hx
    set v₀ := deriv (K 0) t₀
    have hd (t) : HasDerivAt (K 0) (deriv (K 0) t) t :=
      (hK.differentiable (by simp) t).hasDerivAt
    have hv₀ : v₀ ≠ 0 := fun h => K.mfderiv_ne_zero 0 t₀ (by
      rw [mfderiv_eq_fderiv, (hd t₀).hasFDerivAt.fderiv]
      refine ContinuousLinearMap.ext fun s => ?_
      show s • v₀ = 0
      rw [h, smul_zero])
    have hpd : (deriv (K 0)).Periodic (2 * Real.pi) := fun t => by
      rw [← deriv_comp_add_const]
      exact congrArg (deriv · t) (funext hp)
    -- the position along the knot
    let h : ℝ → ℝ := fun t => ⟪K 0 t - K 0 t₀, v₀⟫
    have hh0 : HasDerivAt h (⟪K 0 t₀ - K 0 t₀, 0⟫ + ⟪v₀, v₀⟫) t₀ :=
      ((hd t₀).sub_const (K 0 t₀)).inner ℝ (hasDerivAt_const t₀ v₀)
    rw [inner_zero_right, zero_add] at hh0
    obtain ⟨σ, p, q, hσ, -, hp0, hq0, -, hσh, -⟩ := MorsePieces.exists_localInverse (h := h)
      ((hK.sub contDiff_const).inner ℝ contDiff_const)
      (hh0.deriv.trans_ne (inner_self_ne_zero.2 hv₀)) one_pos
    let τ : Space → ℝ := fun x => σ ⟪x - K 0 t₀, v₀⟫
    have hτ : ContDiff ℝ ∞ τ :=
      hσ.comp ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const)
    obtain ⟨β, hβb⟩ : ∃ β : ℝ → ℝ, ∀ t, HasDerivAt β (b t) t :=
      ⟨fun t => ∫ s in (0 : ℝ)..t, b s, fun t =>
        (hb.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt⟩
    have hβ : ContDiff ℝ ∞ β := contDiff_infty_iff_deriv.2 ⟨fun t => (hβb t).differentiableAt,
      (funext fun t => (hβb t).deriv : deriv β = b) ▸ hb⟩
    have hS : K 0 t₀ ∉ K 0 '' (Icc (t₀ - Real.pi) (t₀ + Real.pi) \ Ioo p q) := by
      rintro ⟨t, ⟨ht, ht'⟩, htt⟩
      obtain ⟨-, k, hk⟩ := K.injective htt
      have h1 : |(k : ℝ)| * (2 * Real.pi) ≤ Real.pi := by
        rw [← abs_of_pos hπ, ← abs_mul, ← hk, abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h2 : |k| < 1 := by
        have h3 : |(k : ℝ)| < 1 := by
          by_contra! h4
          linarith [mul_le_mul_of_nonneg_right h4 hπ.le, Real.pi_pos]
        exact_mod_cast h3
      rw [Int.abs_lt_one_iff.1 h2, Int.cast_zero, zero_mul, sub_eq_zero] at hk
      exact ht' (hk ▸ ⟨hp0, hq0⟩)
    obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1
      ((isCompact_Icc.diff isOpen_Ioo).image hK.continuous).isClosed.isOpen_compl _ hS
    refine ⟨δ, hδ, K 0 ∘ τ, β ∘ τ, hK.comp hτ, hβ.comp hτ, fun t ht => ?_⟩
    obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico hπ t (t₀ - Real.pi)
    have h1 : τ (K 0 t) = t - k • (2 * Real.pi) := by
      have h2 : t - k • (2 * Real.pi) ∈ Ioo p q := by
        by_contra h3
        exact h ht ⟨_, ⟨⟨hk.1, by linarith [hk.2]⟩, h3⟩, hp.sub_zsmul_eq k⟩
      rw [← hσh _ (Ioo_subset_Icc_self h2)]
      exact congrArg (fun x => σ ⟪x - K 0 t₀, v₀⟫) (hp.sub_zsmul_eq k).symm
    have h2 : HasFDerivAt τ (fderiv ℝ τ (K 0 t)) (K 0 t) :=
      (hτ.differentiable (by simp) _).hasFDerivAt
    refine ⟨?_, fun v => ⟨fderiv ℝ τ (K 0 t) v, ?_, ?_⟩⟩
    · rw [comp_apply, h1, hp.sub_zsmul_eq]
    · rw [((hd (τ (K 0 t))).hasFDerivAt.comp _ h2).fderiv, h1, hpd.sub_zsmul_eq]
      rfl
    · rw [((hβb (τ (K 0 t))).hasFDerivAt.comp _ h2).fderiv, h1, hb'.sub_zsmul_eq]
      rfl
  · obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1
      (hp.compact_of_continuous hπ.ne' hK.continuous).isClosed.isOpen_compl x₀ hx
    exact ⟨δ, hδ, id, 0, contDiff_id, contDiff_const, fun t ht => absurd ⟨t, rfl⟩ (h ht)⟩

/-- The derivatives of the function `⟪y, π x⟫ - B x`. -/
theorem fderiv_inner_sub {π : Space → Space} {B : Space → ℝ} (hπ : ContDiff ℝ ∞ π)
    (hB : ContDiff ℝ ∞ B) (q v : Phase) :
    fderiv ℝ (fun q : Phase => ⟪q.2, π q.1⟫ - B q.1) q v =
        ⟪v.2, π q.1⟫ + ⟪q.2, fderiv ℝ π q.1 v.1⟫ - fderiv ℝ B q.1 v.1 ∧
      ∀ w, fderiv ℝ (fderiv ℝ fun q : Phase => ⟪q.2, π q.1⟫ - B q.1) q v w =
        ⟪w.2, fderiv ℝ π q.1 v.1⟫ + ⟪v.2, fderiv ℝ π q.1 w.1⟫ +
          ⟪q.2, fderiv ℝ (fderiv ℝ π) q.1 v.1 w.1⟫ - fderiv ℝ (fderiv ℝ B) q.1 v.1 w.1 := by
  have hπ' : ContDiff ℝ ∞ (fderiv ℝ π) := hπ.fderiv_right (by simp)
  have hB' : ContDiff ℝ ∞ (fderiv ℝ B) := hB.fderiv_right (by simp)
  have h1 (q v : Phase) : fderiv ℝ (fun q : Phase => ⟪q.2, π q.1⟫ - B q.1) q v =
      ⟪v.2, π q.1⟫ + ⟪q.2, fderiv ℝ π q.1 v.1⟫ - fderiv ℝ B q.1 v.1 := by
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).inner ℝ
      ((hπ.differentiable (by simp) q.1).hasFDerivAt.comp q hasFDerivAt_fst)
    have h3 := (hB.differentiable (by simp) q.1).hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ))
    refine (congrArg (fun l : Phase →L[ℝ] ℝ => l v) (h2.sub h3).fderiv).trans ?_
    simp [add_comm]
  refine ⟨h1 q v, fun w => ?_⟩
  have hG : ContDiff ℝ ∞ fun q : Phase => ⟪q.2, π q.1⟫ - B q.1 :=
    (contDiff_snd.inner ℝ (hπ.comp contDiff_fst)).sub (hB.comp contDiff_fst)
  have h2 := ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp q
    ((hG.fderiv_right (m := ∞) (by simp)).differentiable (by simp) q).hasFDerivAt).fderiv
  have h3 := ((hasFDerivAt_const w.2 q).inner ℝ
    ((hπ.differentiable (by simp) q.1).hasFDerivAt.comp q hasFDerivAt_fst)).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).inner ℝ
        (((ContinuousLinearMap.apply ℝ Space w.1).hasFDerivAt.comp q.1
          (hπ'.differentiable (by simp) q.1).hasFDerivAt).comp q hasFDerivAt_fst))
  have h4 := ((ContinuousLinearMap.apply ℝ ℝ w.1).hasFDerivAt.comp q.1
    (hB'.differentiable (by simp) q.1).hasFDerivAt).comp q (hasFDerivAt_fst (𝕜 := ℝ))
  have h5 := (h3.sub h4).fderiv
  have h6 := h2.symm.trans ((congrArg (fun f => fderiv ℝ f q) (funext fun q => h1 q w)).trans h5)
  refine (congrArg (fun l : Phase →L[ℝ] ℝ => l v) h6).trans ?_
  simp [add_comm, add_left_comm, add_assoc]

/-- The primitive of the symplectic form that vanishes on the zero section. -/
theorem exists_zeroPrimitive : ∃ G : Phase → ℝ, ContDiff ℝ ∞ G ∧
    (∀ q v w, |fderiv ℝ (fderiv ℝ G) q v w| ≤ ‖v.1‖ * ‖w.2‖ + ‖v.2‖ * ‖w.1‖) ∧
      ∀ q : Phase, q.2 = 0 → ∀ v, fderiv ℝ G q v = ⟪q.1, v.2⟫ := by
  have h := fderiv_inner_sub (π := id) (B := 0) contDiff_id contDiff_const
  have h1 : fderiv ℝ (id : Space → Space) = fun _ => .id ℝ Space := funext fun _ => fderiv_id
  have h2 : fderiv ℝ (0 : Space → ℝ) = 0 := funext fun _ => fderiv_const_apply 0
  refine ⟨_, (contDiff_snd.inner ℝ contDiff_fst).sub contDiff_const, fun q v w => ?_,
    fun q hq v => ((h q v).1).trans ?_⟩
  · refine (congrArg abs ((h q v).2 w)).trans_le ?_
    rw [h1, h2, fderiv_const_apply, fderiv_zero]
    have h3 : ⟪w.2, v.1⟫ + ⟪v.2, w.1⟫ + ⟪q.2, (0 : Space)⟫ - 0 = ⟪v.1, w.2⟫ + ⟪v.2, w.1⟫ := by
      rw [inner_zero_right, real_inner_comm]
      ring
    exact (congrArg abs h3).trans_le ((abs_add_le _ _).trans
      (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)))
  · rw [hq, h2, inner_zero_left, real_inner_comm]
    exact (sub_zero _).trans (add_zero _)

/-- **Primitives near the shifted conormal of a knot**: with one constant near the points of a
compact set, also for smaller shifts. -/
theorem exists_forall_knotPrimitive (K : SpaceKnot) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hb' : b.Periodic (2 * Real.pi)) {S : Set Space} (hS : IsCompact S) : ∃ δ > 0, ∃ C > 0,
      ∀ x₀ ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, ∃ G : Phase → ℝ, ContDiff ℝ ∞ G ∧
        (∀ q, q.1 ∈ ball x₀ δ → ∀ v w, |fderiv ℝ (fderiv ℝ G) q v w| ≤
          C * (‖v.1‖ * ‖w.2‖ + ‖v.2‖ * ‖w.1‖ + (1 + ‖q.2‖) * (‖v.1‖ * ‖w.1‖))) ∧
        ∀ q ∈ knotConormal K (s • b), q.1 ∈ ball x₀ δ → ∀ v, fderiv ℝ G q v = ⟪q.1, v.2⟫ := by
  refine hS.induction_on (p := fun S => ∃ δ > 0, ∃ C > 0,
      ∀ x₀ ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, ∃ G : Phase → ℝ, ContDiff ℝ ∞ G ∧
        (∀ q, q.1 ∈ ball x₀ δ → ∀ v w, |fderiv ℝ (fderiv ℝ G) q v w| ≤
          C * (‖v.1‖ * ‖w.2‖ + ‖v.2‖ * ‖w.1‖ + (1 + ‖q.2‖) * (‖v.1‖ * ‖w.1‖))) ∧
        ∀ q ∈ knotConormal K (s • b), q.1 ∈ ball x₀ δ → ∀ v, fderiv ℝ G q v = ⟪q.1, v.2⟫)
    ⟨1, one_pos, 1, one_pos, by simp⟩ (fun S S' h ⟨δ, hδ, C, hC, h'⟩ =>
      ⟨δ, hδ, C, hC, fun x hx => h' x (h hx)⟩) ?_ fun x₁ _ => ?_
  · rintro S S' ⟨δ, hδ, C, hC, h⟩ ⟨δ', hδ', C', hC', h'⟩
    refine ⟨min δ δ', lt_min hδ hδ', max C C', lt_max_of_lt_left hC, fun x₀ hx₀ s hs => ?_⟩
    obtain hx₀ | hx₀ := hx₀
    · obtain ⟨G, h1, h2, h3⟩ := h x₀ hx₀ s hs
      have hsub : ball x₀ (min δ δ') ⊆ ball x₀ δ := ball_subset_ball (min_le_left _ _)
      exact ⟨G, h1, fun q hq v w => (h2 q (hsub hq) v w).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
        fun q hq hq' => h3 q hq (hsub hq')⟩
    · obtain ⟨G, h1, h2, h3⟩ := h' x₀ hx₀ s hs
      have hsub : ball x₀ (min δ δ') ⊆ ball x₀ δ' := ball_subset_ball (min_le_right _ _)
      exact ⟨G, h1, fun q hq v w => (h2 q (hsub hq) v w).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
        fun q hq hq' => h3 q hq (hsub hq')⟩
  · obtain ⟨δ, hδ, π, B, hπ, hB, h⟩ := exists_knotRetraction K hb hb' x₁
    have hπ' : ContDiff ℝ ∞ (fderiv ℝ π) := hπ.fderiv_right (by simp)
    have hB' : ContDiff ℝ ∞ (fderiv ℝ B) := hB.fderiv_right (by simp)
    obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall x₁ δ).exists_bound_of_continuousOn
      hπ'.continuous.continuousOn
    obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall x₁ δ).exists_bound_of_continuousOn
      (hπ'.continuous_fderiv (by simp)).continuousOn
    obtain ⟨C₃, hC₃⟩ := (isCompact_closedBall x₁ δ).exists_bound_of_continuousOn
      (hB'.continuous_fderiv (by simp)).continuousOn
    have h1 := (norm_nonneg _).trans (hC₁ x₁ (mem_closedBall_self hδ.le))
    have h2 := (norm_nonneg _).trans (hC₂ x₁ (mem_closedBall_self hδ.le))
    have h3 := (norm_nonneg _).trans (hC₃ x₁ (mem_closedBall_self hδ.le))
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x₁ (half_pos hδ)), δ / 2, half_pos hδ,
      C₁ + C₂ + C₃ + 1, by positivity, fun x₀ hx₀ s hs => ?_⟩
    have hsub : ball x₀ (δ / 2) ⊆ ball x₁ δ := fun x hx => by
      have := dist_triangle x x₀ x₁
      rw [mem_ball] at hx hx₀ ⊢
      linarith
    have hsB : ContDiff ℝ ∞ (s • B) := hB.const_smul s
    have hd : fderiv ℝ (s • B) = s • fderiv ℝ B :=
      funext fun x => fderiv_const_smul (hB.differentiable (by simp) x) s
    have hd' (x) : fderiv ℝ (s • fderiv ℝ B) x = s • fderiv ℝ (fderiv ℝ B) x :=
      fderiv_const_smul (hB'.differentiable (by simp) x) s
    refine ⟨fun q => ⟪q.2, π q.1⟫ - (s • B) q.1, (contDiff_snd.inner ℝ (hπ.comp
      contDiff_fst)).sub (hsB.comp contDiff_fst), fun q hq v w => ?_,
        fun q ⟨t, ht, ht'⟩ hq v => ?_⟩
    · have hq' := ball_subset_closedBall (hsub hq)
      rw [(fderiv_inner_sub hπ hsB q v).2, hd, hd']
      have h4 (v w : Phase) : |⟪w.2, fderiv ℝ π q.1 v.1⟫| ≤ C₁ * (‖v.1‖ * ‖w.2‖) :=
        (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
          ((fderiv ℝ π q.1).le_of_opNorm_le (hC₁ _ hq') v.1) (norm_nonneg _)).trans_eq (by ring))
      have h5 : |⟪q.2, fderiv ℝ (fderiv ℝ π) q.1 v.1 w.1⟫| ≤ C₂ * (‖q.2‖ * (‖v.1‖ * ‖w.1‖)) :=
        (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
          ((fderiv ℝ (fderiv ℝ π) q.1).le_of_opNorm₂_le_of_le (hC₂ _ hq') le_rfl le_rfl)
            (norm_nonneg _)).trans_eq (by ring))
      have h6 : |(s • fderiv ℝ (fderiv ℝ B) q.1) v.1 w.1| ≤ C₃ * (‖v.1‖ * ‖w.1‖) := by
        show |s * fderiv ℝ (fderiv ℝ B) q.1 v.1 w.1| ≤ _
        rw [abs_mul, abs_of_nonneg hs.1]
        refine (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans ?_
        exact ((fderiv ℝ (fderiv ℝ B) q.1).le_of_opNorm₂_le_of_le (hC₃ _ hq') le_rfl
          le_rfl).trans_eq (mul_assoc _ _ _)
      have h7 : 0 ≤ (C₂ + C₃ + 1) * (‖v.1‖ * ‖w.2‖ + ‖v.2‖ * ‖w.1‖) +
          (C₁ + 1) * ((1 + ‖q.2‖) * (‖v.1‖ * ‖w.1‖)) + C₂ * (‖v.1‖ * ‖w.1‖) +
            C₃ * (‖q.2‖ * (‖v.1‖ * ‖w.1‖)) := by positivity
      refine (abs_sub _ _).trans ((add_le_add ((abs_add_three _ _ _).trans
        (add_le_add_three (h4 v w) (h4 w v) h5)) h6).trans ?_)
      linarith
    · have h4 := h t (ht ▸ hsub hq)
      rw [ht] at h4
      obtain ⟨s', h5, h6⟩ := h4.2 v.1
      rw [(fderiv_inner_sub hπ hsB q v).1, hd, h4.1, h5, inner_smul_right, ht']
      show _ + s' * (s * b t) - s * fderiv ℝ B q.1 v.1 = _
      rw [h6, real_inner_comm]
      ring

end BareCurves

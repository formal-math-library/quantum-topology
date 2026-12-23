/-
Maps of space onto a thin slab round the standard square.
-/
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.Skein.CompressInterval
import Canon.Lemmas.Skein.Wall.HeightInterpolation

/-!
# Moving a middle line in a thin slab

Space is squashed into a thin slab round the standard square; then the middle line is moved, so
that given points of it come over given points of the top base of the square, and shifted near
these points onto given graphs over the height.  The result is injective, keeps the orientation
and fixes the standard square.

## Main results

* `SkeinStructure.GraphBasis.exists_shiftMap`: the shift onto the graphs.
* `SkeinStructure.GraphBasis.exists_middleMotion`, `SkeinStructure.GraphBasis.exists_bumps`: the
  motion of the middle line and the weights of the shift.
-/

open RibbonGraphB Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace SkeinStructure.GraphBasis

section Triangular

variable {A C : ℝ → ℝ} {M : ℝ × ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ}

/-- A triangular map of space with increasing diagonal is injective. -/
theorem injective_triangular (hA : StrictMono A) (hC : Injective C)
    (hM : Differentiable ℝ M) (hMy : ∀ p, 0 < fderiv ℝ M p (0, 1, 0)) :
    Injective fun p => (A p.1 + φ (M p, C p.2.2), M p, C p.2.2) := by
  intro p q h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hz : p.2.2 = q.2.2 := hC h3
  have hx : p.1 = q.1 := hA.injective (by rw [h2, h3] at h1; linarith)
  have hm : StrictMono fun y => M (p.1, y, p.2.2) := strictMono_of_deriv_pos fun y => by
    have hd := (hM (p.1, y, p.2.2)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y p.1).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y p.2.2)))
    exact (congrArg (0 < ·) hd.deriv).mpr (hMy _)
  refine Prod.ext hx (Prod.ext (hm.injective ?_) hz)
  show M (p.1, p.2.1, p.2.2) = M (p.1, q.2.1, p.2.2)
  conv_rhs => rw [hx, hz]
  exact h2

/-- A triangular map of space with increasing diagonal keeps the orientation. -/
theorem det3_triangular_pos (hA : ContDiff ℝ ∞ A) (hC : ContDiff ℝ ∞ C) (hM : ContDiff ℝ ∞ M)
    (hφ : ContDiff ℝ ∞ φ) (hA' : ∀ t, 0 < deriv A t) (hC' : ∀ t, 0 < deriv C t)
    (hMy : ∀ p, 0 < fderiv ℝ M p (0, 1, 0)) (p : ℝ × ℝ × ℝ) :
    let F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (A p.1 + φ (M p, C p.2.2), M p, C p.2.2)
    0 < det3 (fderiv ℝ F p (1, 0, 0)) (fderiv ℝ F p (0, 1, 0)) (fderiv ℝ F p (0, 0, 1)) := by
  intro F
  have hA1 := ((hA.differentiable (by simp) p.1).hasDerivAt).comp_hasFDerivAt p
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
  have hC1 := ((hC.differentiable (by simp) p.2.2).hasDerivAt).comp_hasFDerivAt p
    (hasFDerivAt_snd.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)))
  have hM1 := (hM.differentiable (by simp) p).hasFDerivAt
  have hφ1 := (hφ.differentiable (by simp) (M p, C p.2.2)).hasFDerivAt.comp p (hM1.prodMk hC1)
  have hF : HasFDerivAt F _ p := (hA1.add hφ1).prodMk (hM1.prodMk hC1)
  obtain ⟨l₁, hl₁⟩ : ∃ l, fderiv ℝ φ (M p, C p.2.2) (1, 0) = l := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ l, fderiv ℝ φ (M p, C p.2.2) (0, 1) = l := ⟨_, rfl⟩
  have hlin : ∀ a c : ℝ, fderiv ℝ φ (M p, C p.2.2) (a, c) = a * l₁ + c * l₂ := fun a c => by
    rw [← hl₁, ← hl₂, ← smul_eq_mul a, ← smul_eq_mul c, ← map_smul, ← map_smul, ← map_add]
    simp
  rw [hF.fderiv]
  simp only [det3, ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, hlin,
    mul_zero, mul_one, zero_mul, add_zero, zero_add]
  have := mul_pos (mul_pos (hA' p.1) (hMy p)) (hC' p.2.2)
  nlinarith

end Triangular

/-- The points near the standard square. -/
theorem mem_thickening_square {R : ℝ} {v : ℝ × ℝ × ℝ} (h1 : |v.1 - 1 / 2| < R)
    (h2 : v.2.1 ∈ Ioo (1 / 4 - R) (3 / 4 + R)) (h3 : v.2.2 ∈ Ioo (1 / 3 - R) (2 / 3 + R)) :
    v ∈ Metric.thickening R (RibbonDiagramB.square '' unitSquare) := by
  have key : ∀ {w lo hi : ℝ}, lo ≤ hi → 0 < R → w ∈ Ioo (lo - R) (hi + R) →
      ∃ w' ∈ Icc lo hi, |w - w'| < R := fun {w lo hi} hl hR hw => by
    rcases le_or_gt w lo with h | h
    · exact ⟨lo, ⟨le_rfl, hl⟩, abs_lt.2 ⟨by linarith [hw.1], by linarith⟩⟩
    · rcases le_or_gt hi w with h' | h'
      · exact ⟨hi, ⟨hl, le_rfl⟩, abs_lt.2 ⟨by linarith, by linarith [hw.2]⟩⟩
      · exact ⟨w, ⟨h.le, h'.le⟩, by simpa using hR⟩
  have hR : 0 < R := (abs_nonneg _).trans_lt h1
  obtain ⟨y, hy, hy'⟩ := key (by norm_num) hR h2
  obtain ⟨z, hz, hz'⟩ := key (by norm_num) hR h3
  refine Metric.mem_thickening_iff.2 ⟨_, ⟨(2 * (y - 1 / 4), 3 * (z - 1 / 3)),
    ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, by linarith [hz.1], by linarith [hz.2]⟩, rfl⟩, ?_⟩
  simp only [RibbonDiagramB.square, Prod.dist_eq, Real.dist_eq, max_lt_iff]
  exact ⟨h1, by rwa [show (1 / 4 : ℝ) + 2 * (y - 1 / 4) / 2 = y by ring],
    by rwa [show (1 / 3 : ℝ) + 3 * (z - 1 / 3) / 3 = z by ring]⟩

/-- **Weights.**  Bumps round finitely many points of the line: near each of them its weight is
`1` and the others vanish. -/
theorem exists_bumps {n : ℕ} {p d : Fin n → ℝ} (hp : Injective p) (hd : ∀ i, 0 < d i) :
    ∃ (κ : ℝ) (β : Fin n → ℝ → ℝ) (B : ℝ), 0 < κ ∧ 0 ≤ B ∧ (∀ i, 4 * κ < d i) ∧
      (∀ i j, i ≠ j → 4 * κ < |p i - p j|) ∧
      (∀ i, ContDiff ℝ ∞ (β i) ∧ ∀ t, |β i t| ≤ 1 ∧ |deriv (β i) t| ≤ B) ∧
      ∀ i (f : Fin n → ℝ) t, |t - p i| ≤ κ → ∑ j, β j t * f j = f i := by
  have ht : Tendsto (fun κ : ℝ => 4 * κ) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const_mul (4 : ℝ)).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
  have h2 : ∀ i j, ∀ᶠ κ in 𝓝[>] (0 : ℝ), i ≠ j → 4 * κ < |p i - p j| := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · exact Eventually.of_forall fun _ h => absurd rfl h
    · exact (ht.eventually_lt_const (abs_pos.2 (sub_ne_zero.2 (hp.ne hij)))).mono fun _ h _ => h
  have hpos : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 0 < κ := self_mem_nhdsWithin
  obtain ⟨κ, hκ, h1, h2⟩ := (hpos.and ((eventually_all.2 fun i => ht.eventually_lt_const (hd i)).and
    (eventually_all.2 fun i => eventually_all.2 (h2 i)))).exists
  let bump : ∀ i, ContDiffBump (p i) := fun i => ⟨κ, 2 * κ, hκ, by linarith⟩
  have h3 : ∀ i, ∃ B, ∀ t, |deriv (bump i) t| ≤ B := fun i =>
    ((bump i).contDiff (n := 1)).continuous_deriv le_rfl |>.bounded_above_of_compact_support
      (bump i).hasCompactSupport.deriv
  choose B hB using h3
  refine ⟨κ, fun i => bump i, ∑ i, |B i|, hκ, Finset.sum_nonneg fun _ _ => abs_nonneg _, h1, h2,
    fun i => ⟨(bump i).contDiff, fun t =>
      ⟨abs_le.2 ⟨by linarith [(bump i).nonneg' t], (bump i).le_one⟩, (hB i t).trans
        ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (B j))
          (Finset.mem_univ i)))⟩⟩, fun i f t ht => ?_⟩
  simp only
  rw [Finset.sum_eq_single i]
  · rw [(bump i).one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq]), one_mul]
  · intro j _ hj
    have h3 := h2 j i hj
    have h4 := abs_sub_le (p j) t (p i)
    rw [abs_sub_comm (p j) t] at h4
    rw [(bump j).zero_of_le_dist (by rw [Real.dist_eq]; show 2 * κ ≤ _; linarith), zero_mul]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- **The motion of the middle line.**  Moving points of an open interval are taken back to their
first places by increasing diffeomorphisms of the line that keep the interval. -/
theorem exists_middleMotion {n : ℕ} {q : Fin n → ℝ → ℝ} (hq : ∀ i, ContDiff ℝ ∞ (q i))
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Injective fun i => q i t) {l r : ℝ} (hlr : l < r)
    (hmem : ∀ i t, q i t ∈ Ioo l r) :
    ∃ (Γ : ℝ → ℝ → ℝ) (D : ℝ × ℝ → ℝ), ContDiff ℝ ∞ (fun p : ℝ × ℝ => Γ p.1 p.2) ∧
      ContDiff ℝ ∞ D ∧ (∀ t w, HasDerivAt (Γ t) (D (t, w)) w) ∧ (∀ t w, 0 < D (t, w)) ∧
      (∀ w, Γ 0 w = w) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ i, Γ t (q i t) = q i 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Ioo l r, Γ t w ∈ Ioo l r := by
  obtain ⟨Γ, hΓ, hΓd, -, hΓ0, hΓp⟩ := Skein.KRel.exists_interpolation
    (q := Sum.elim q fun c _ => cond c r l)
    (by rintro (i | c); exacts [hq i, contDiff_const])
    (by
      intro t ht
      rintro (i | c) (j | d) h
      · exact congrArg Sum.inl (hinj t ht h)
      · have := hmem i t
        cases d <;> simp only [Sum.elim_inl, Sum.elim_inr, cond] at h <;> linarith [this.1, this.2]
      · have := hmem j t
        cases c <;> simp only [Sum.elim_inl, Sum.elim_inr, cond] at h <;> linarith [this.1, this.2]
      · cases c <;> cases d <;> simp only [Sum.elim_inr, cond] at h ⊢ <;> linarith)
  have hD : ∀ t w, HasDerivAt (Γ t) (fderiv ℝ (fun p : ℝ × ℝ => Γ p.1 p.2) (t, w) (0, 1)) w :=
    fun t w => ((hΓ.differentiable (by simp) (t, w)).hasFDerivAt).comp_hasDerivAt w
      ((hasDerivAt_const w t).prodMk (hasDerivAt_id w))
  refine ⟨Γ, fun p => fderiv ℝ (fun p : ℝ × ℝ => Γ p.1 p.2) p (0, 1), hΓ,
    (hΓ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, hD,
    fun t w => (hΓd t w).trans_eq (hD t w).deriv, hΓ0, fun t ht i => hΓp t ht (Sum.inl i),
    fun t ht w hw => ?_⟩
  have hm : StrictMono (Γ t) := strictMono_of_deriv_pos (hΓd t)
  exact ⟨(hΓp t ht (Sum.inr false)).symm.trans_lt (hm hw.1),
    (hm hw.2).trans_eq (hΓp t ht (Sum.inr true))⟩

/-- **The shift onto graphs.**  A squash of space into the slab followed by small shifts, weighted
by bumps in the middle coordinate, is a positive embedding of space into a given neighbourhood of
the standard square. -/
theorem exists_shiftMap {n : ℕ} {A C : ℝ → ℝ} {W : ℝ × ℝ × ℝ → ℝ} {β : Fin n → ℝ → ℝ}
    {c : Fin n → ℝ × ℝ → ℝ} {d : Fin n → ℝ → ℝ} {R B e₁ e₂ ε : ℝ} (hA : ContDiff ℝ ∞ A)
    (hC : ContDiff ℝ ∞ C) (hW : ContDiff ℝ ∞ W) (hA' : ∀ t, 0 < deriv A t)
    (hC' : ∀ t, 0 < deriv C t) (hAm : ∀ t, |A t - 1 / 2| ≤ ε)
    (hCm : ∀ t, C t ∈ Ioo (1 / 3 - R) (2 / 3 + R))
    (hWy : ∀ p, 0 < fderiv ℝ W p (0, 1, 0))
    (hWm : ∀ p, W p ∈ Ioo (1 / 4 - R / 2) (3 / 4 + R / 2))
    (hβ : ∀ i, ContDiff ℝ ∞ (β i) ∧ ∀ t, |β i t| ≤ 1 ∧ |deriv (β i) t| ≤ B)
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hd : ∀ i, ContDiff ℝ ∞ (d i))
    (hcm : ∀ i r, |c i r| ≤ e₁) (hdm : ∀ i t, |d i (C t)| ≤ e₂)
    (h₁ : n * B * e₁ < 1) (h₂ : n * e₁ ≤ R / 2) (h₃ : ε + n * e₂ < R) :
    ∃ F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ F ∧ Injective F ∧
      (∀ p, 0 < det3 (fderiv ℝ F p (1, 0, 0)) (fderiv ℝ F p (0, 1, 0))
        (fderiv ℝ F p (0, 0, 1))) ∧
      (∀ p, F p ∈ Metric.thickening R (RibbonDiagramB.square '' unitSquare)) ∧
      ∀ p, F p = (A p.1 + ∑ i, β i (W p + ∑ j, β j (W p) * c j (p.1, p.2.2)) * d i (C p.2.2),
        W p + ∑ j, β j (W p) * c j (p.1, p.2.2), C p.2.2) := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ × ℝ × ℝ → ℝ,
      ∀ p, N p = W p + ∑ j, β j (W p) * c j (p.1, p.2.2) := ⟨_, fun _ => rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ × ℝ → ℝ, ∀ r, φ r = ∑ i, β i r.1 * d i r.2 := ⟨_, fun _ => rfl⟩
  have hNc : ContDiff ℝ ∞ N := by
    rw [funext hN]
    exact hW.add (ContDiff.sum fun i _ => ((hβ i).1.comp hW).mul
      ((hc i).comp (contDiff_fst.prodMk contDiff_snd.snd)))
  have hφc : ContDiff ℝ ∞ φ := by
    rw [funext hφ]
    exact ContDiff.sum fun i _ => ((hβ i).1.comp contDiff_fst).mul ((hd i).comp contDiff_snd)
  have hNy : ∀ p, 0 < fderiv ℝ N p (0, 1, 0) := fun p => by
    have hl := (hasDerivAt_const p.2.1 p.1).prodMk
      ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))
    have hw := (hW.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2.1 hl
    have hn : HasDerivAt (fun t => N (p.1, t, p.2.2))
        ((1 + ∑ i, deriv (β i) (W p) * c i (p.1, p.2.2)) * fderiv ℝ W p (0, 1, 0)) p.2.1 := by
      rw [show (fun t => N (p.1, t, p.2.2)) = fun t => W (p.1, t, p.2.2) +
        ∑ j, β j (W (p.1, t, p.2.2)) * c j (p.1, p.2.2) from funext fun t => hN _]
      refine (hw.add (HasDerivAt.fun_sum fun i _ => (((hβ i).1.differentiable (by simp)
        (W p)).hasDerivAt.comp p.2.1 hw).mul_const (c i (p.1, p.2.2)))).congr_deriv ?_
      rw [add_mul, one_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [((hNc.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2.1 hl).unique hn]
    refine mul_pos ?_ (hWy p)
    have h : |∑ i, deriv (β i) (W p) * c i (p.1, p.2.2)| ≤ n * B * e₁ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |deriv (β i) (W p) * c i (p.1, p.2.2)| ≤ ∑ _i : Fin n, B * e₁ :=
            Finset.sum_le_sum fun i _ => by
              rw [abs_mul]
              exact mul_le_mul ((hβ i).2 _).2 (hcm i _) (abs_nonneg _)
                ((abs_nonneg _).trans ((hβ i).2 0).2)
        _ = _ := by simp; ring
    linarith [(abs_le.1 h).1]
  refine ⟨fun p => (A p.1 + φ (N p, C p.2.2), N p, C p.2.2),
    ((hA.comp contDiff_fst).add (hφc.comp (hNc.prodMk (hC.comp contDiff_snd.snd)))).prodMk
      (hNc.prodMk (hC.comp contDiff_snd.snd)),
    injective_triangular (strictMono_of_deriv_pos hA') (strictMono_of_deriv_pos hC').injective
      (hNc.differentiable (by simp)) hNy,
    det3_triangular_pos hA hC hNc hφc hA' hC' hNy, fun p => ?_, fun p => by simp only [hφ, hN]⟩
  refine mem_thickening_square ?_ ?_ (hCm _)
  · have h : |φ (N p, C p.2.2)| ≤ n * e₂ := by
      rw [hφ]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |β i (N p) * d i (C p.2.2)| ≤ ∑ _i : Fin n, e₂ :=
            Finset.sum_le_sum fun i _ => by
              rw [abs_mul]
              exact (mul_le_of_le_one_left (abs_nonneg _) ((hβ i).2 _).1).trans (hdm i _)
        _ = _ := by simp
    have h' := abs_le.1 h
    have h'' := abs_le.1 (hAm p.1)
    exact abs_lt.2 ⟨by linarith [h'.1, h''.1], by linarith [h'.2, h''.2]⟩
  · have h : |∑ i, β i (W p) * c i (p.1, p.2.2)| ≤ n * e₁ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |β i (W p) * c i (p.1, p.2.2)| ≤ ∑ _i : Fin n, e₁ :=
            Finset.sum_le_sum fun i _ => by
              rw [abs_mul]
              exact (mul_le_of_le_one_left (abs_nonneg _) ((hβ i).2 _).1).trans (hcm i _)
        _ = _ := by simp
    have h' := abs_le.1 h
    show N p ∈ _
    rw [hN]
    constructor <;> linarith [(hWm p).1, (hWm p).2, h'.1, h'.2]

end SkeinStructure.GraphBasis

end

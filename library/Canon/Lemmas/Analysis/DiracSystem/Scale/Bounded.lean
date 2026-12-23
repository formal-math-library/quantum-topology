/-
The norms of the scale of an operator of Dirac type are the local Sobolev norms of the readings.
-/
import Canon.Lemmas.Analysis.DiracBootstrap.Algebra
import Canon.Lemmas.Analysis.DiracBootstrap.Interior
import Canon.Lemmas.Analysis.DiracSystem.Scale.Solvable
import Canon.Lemmas.SpectralFlow.RegularScale.Completion

/-!
# The scale in charts

A family of smooth sections is bounded in order `m` of the scale exactly when its readings are
bounded in the local Sobolev norms of order `m`.  So a linear map that is read in charts with
smooth coefficients is bounded in every order, one with first derivatives loses one order, and in
dimension four a bilinear map of order zero is bounded in every order from four on.

## Main results

* `DiracSystem.Readings.IsDirac.isBddSobolev_read`: bounded in the scale, so in the charts.
* `DiracSystem.Readings.IsDirac.exists_norm_pow_le_of_read`: bounded in the charts, so in the
  scale.
* `DiracSystem.Readings.IsDirac.isScaleBounded_of_zeroOrder`, `isScaleBounded_of_firstOrder`,
  `isScaleBounded₂_of_zeroOrder`: bounded maps.
-/

open MeasureTheory Module Set
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace DiracSystem.Readings.IsDirac

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {κ : Type*} [Fintype κ]
  {ι : Type*} [Fintype ι] {X : Readings F S κ μ} {T : End ℝ S}
  {a : κ → ι → E → F →L[ℝ] F} {b : κ → E → F →L[ℝ] F} {bas : Basis ι ℝ E}
  (h : X.IsDirac bas T a b) {α : Type*}

include h

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F] in
/-- The system of the operator in a chart. -/
theorem exists_isDiracSystemOn (c : κ) :
    ∃ g, IsDiracSystemOn bas (a c) g (X.domain c) := by
  obtain ⟨g, hg, hsym, hpos⟩ := h.exists_gram c
  exact ⟨g, ⟨X.isOpen_domain c, h.contDiffOn_symbol c, hg, hsym, hpos⟩⟩

/-- The reading of the shifted operator. -/
theorem read_shiftEquiv (c : κ) (p : S) {x : E} (hx : x ∈ X.domain c) :
    X.read c (h.solvableOperator.shiftEquiv p) x = applySystem bas (a c) (X.read c p) x +
      (b c x - h.solvableOperator.shiftConst • ContinuousLinearMap.id ℝ F) (X.read c p x) := by
  rw [SpectralFlow.SolvableOperator.shiftEquiv_apply, map_sub, map_smul, Pi.sub_apply,
    Pi.smul_apply, h.read_apply c p x hx]
  simp only [applySystem, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
  abel

/-- A family bounded in order `m` of the scale is bounded to the order `m` in every chart. -/
theorem isBddSobolev_read {m : ℕ} {p : α → S}
    (hp : ∃ C, ∀ n, ‖(h.solvableOperator.shiftEquiv ^ m) (p n)‖ ≤ C) (c : κ) :
    IsBddSobolev μ bas (X.domain c) m fun n => X.read c (p n) := by
  induction m generalizing p with
  | zero =>
    obtain ⟨C, hC⟩ := hp
    refine ⟨fun n => X.contDiffOn_read c _, fun n => (X.contDiffOn_read c _).continuousOn,
      fun K hK hKU => ?_⟩
    obtain ⟨D, hD⟩ := X.setIntegral_le c K hK hKU
    refine ⟨|D| * C ^ 2, fun n => (hD (p n)).trans ?_⟩
    refine (mul_le_mul_of_nonneg_right (le_abs_self D) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (abs_nonneg D))
    simpa using hC n
  | succ m ih =>
    obtain ⟨C, hC⟩ := hp
    obtain ⟨D, hD, hd⟩ := h.solvableOperator.exists_norm_pow_le m.le_succ
    obtain ⟨g, hg⟩ := h.exists_isDiracSystemOn c
    have h1 := ih (p := p) ⟨D * C, fun n => (hd _).trans (mul_le_mul_of_nonneg_left (hC n) hD)⟩
    have h2 := ih (p := fun n => h.solvableOperator.shiftEquiv (p n)) ⟨C, fun n => by
      simpa only [pow_succ, LinearEquiv.mul_apply] using hC n⟩
    refine hg.isBddSobolev_succ h1 ((h2.add (X.isOpen_domain c) (h1.clm_apply (X.isOpen_domain c)
      (a := fun x => -(b c x - h.solvableOperator.shiftConst • ContinuousLinearMap.id ℝ F))
      (((h.contDiffOn_zeroOrder c).sub contDiffOn_const).neg))).congr (X.isOpen_domain c)
      fun n x hx => ?_)
    simp only [neg_apply, h.read_shiftEquiv c (p n) hx]
    abel

/-- A family bounded to the order `m` in every chart is bounded in order `m` of the scale. -/
theorem exists_norm_pow_le_of_read {m : ℕ} {p : α → S}
    (hp : ∀ c, IsBddSobolev μ bas (X.domain c) m fun n => X.read c (p n)) :
    ∃ C, ∀ n, ‖(h.solvableOperator.shiftEquiv ^ m) (p n)‖ ≤ C := by
  induction m generalizing p with
  | zero =>
    obtain ⟨C, hC⟩ := X.norm_sq_le
    choose D hD using fun c => (hp c).isLocBdd.2 (X.core c) (X.isCompact_core c) (X.core_subset c)
    refine ⟨√(|C| * ∑ c, D c), fun n => Real.le_sqrt_of_sq_le ?_⟩
    rw [pow_zero, show (1 : S ≃ₗ[ℝ] S) (p n) = p n from rfl]
    refine (hC (p n)).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_abs_self C)
      (Finset.sum_nonneg fun c _ => integral_nonneg fun x => sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hD c n) (abs_nonneg C))
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih (p := fun n => h.solvableOperator.shiftEquiv (p n)) fun c => by
      have hU := X.isOpen_domain c
      refine (((IsBddSobolev.sum hU Finset.univ fun i _ =>
        ((hp c).deriv i).clm_apply hU (h.contDiffOn_symbol c i)).add hU
          ((hp c).of_succ.clm_apply hU
            (a := fun x => b c x - h.solvableOperator.shiftConst • ContinuousLinearMap.id ℝ F)
            ((h.contDiffOn_zeroOrder c).sub contDiffOn_const)))).congr hU fun n x hx => ?_
      rw [h.read_shiftEquiv c (p n) hx]
      rfl
    exact ⟨C, fun n => by simpa only [pow_succ, LinearEquiv.mul_apply] using hC n⟩

/-- A map that sends families bounded in order `k` to families bounded to the order `l` in the
charts is bounded from order `k` to order `l`. -/
theorem isScaleBounded_of_read {k l : ℕ} (P : S →ₗ[ℝ] S)
    (hP : ∀ p : {u : S // ‖(h.solvableOperator.shiftEquiv ^ k) u‖ ≤ 1} → S,
      (∀ n, p n = P n.1) → ∀ c, IsBddSobolev μ bas (X.domain c) l fun n => X.read c (p n)) :
    h.solvableOperator.IsScaleBounded k l P := by
  set A := h.solvableOperator.shiftEquiv with hA
  obtain ⟨C, hC⟩ := h.exists_norm_pow_le_of_read
    (hP (fun n => P n.1) fun n => rfl)
  refine ⟨max C 0, fun u => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hn : 0 < ‖(A ^ k) u‖ :=
    norm_pos_iff.mpr ((LinearEquiv.map_eq_zero_iff _).not.mpr hu)
  have h1 := hC ⟨‖(A ^ k) u‖⁻¹ • u, by
    rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩
  rw [map_smul, map_smul, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul,
    div_le_iff₀ hn] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- The readings of the unit ball of order `k` are bounded to that order. -/
theorem isBddSobolev_unitBall (k : ℕ) (c : κ) :
    IsBddSobolev μ bas (X.domain c) k
      fun n : {u : S // ‖(h.solvableOperator.shiftEquiv ^ k) u‖ ≤ 1} => X.read c n.1 :=
  h.isBddSobolev_read ⟨1, fun n => n.2⟩ c

/-- A map read with smooth coefficients and no derivative is bounded in every order. -/
theorem isScaleBounded_of_zeroOrder (P : S →ₗ[ℝ] S) {β : κ → E → F →L[ℝ] F}
    (hβ : ∀ c, ContDiffOn ℝ ∞ (β c) (X.domain c))
    (hP : ∀ c p, ∀ x ∈ X.domain c, X.read c (P p) x = β c x (X.read c p x)) (m : ℕ) :
    h.solvableOperator.IsScaleBounded m m P :=
  h.isScaleBounded_of_read P fun p hp c =>
    ((h.isBddSobolev_unitBall m c).clm_apply (X.isOpen_domain c) (hβ c)).congr
      (X.isOpen_domain c) fun n x hx => by rw [hp, hP c n.1 x hx]

/-- A map read as a first order operator with smooth coefficients loses one order. -/
theorem isScaleBounded_of_firstOrder (P : S →ₗ[ℝ] S) {α' : κ → ι → E → F →L[ℝ] F}
    {β : κ → E → F →L[ℝ] F} (hα : ∀ c i, ContDiffOn ℝ ∞ (α' c i) (X.domain c))
    (hβ : ∀ c, ContDiffOn ℝ ∞ (β c) (X.domain c))
    (hP : ∀ c p, ∀ x ∈ X.domain c, X.read c (P p) x =
      (∑ i, α' c i x (fderiv ℝ (X.read c p) x (bas i))) + β c x (X.read c p x)) (m : ℕ) :
    h.solvableOperator.IsScaleBounded (m + 1) m P :=
  h.isScaleBounded_of_read P fun p hp c => by
    have hU := X.isOpen_domain c
    have hb := h.isBddSobolev_unitBall (m + 1) c
    exact ((IsBddSobolev.sum hU Finset.univ fun i _ => (hb.deriv i).clm_apply hU (hα c i)).add hU
      (hb.of_succ.clm_apply hU (hβ c))).congr hU fun n x hx => by rw [hp, hP c n.1 x hx]

/-- In dimension four a bilinear map read with smooth coefficients and no derivative is bounded
from orders `k`, `l` to every order `r ≤ k, l` with `r + 4 ≤ k + l`. -/
theorem isScaleBounded₂_of_zeroOrder (hE : finrank ℝ E = 4) (B : S →ₗ[ℝ] S →ₗ[ℝ] S)
    {β : κ → E → F →L[ℝ] F →L[ℝ] F} (hβ : ∀ c, ContDiffOn ℝ ∞ (β c) (X.domain c))
    (hB : ∀ c p q, ∀ x ∈ X.domain c,
      X.read c (B p q) x = β c x (X.read c p x) (X.read c q x))
    {r k l : ℕ} (hrk : r ≤ k) (hrl : r ≤ l) (hr : r + 4 ≤ k + l) :
    h.solvableOperator.IsScaleBounded₂ k l r B := by
  set A := h.solvableOperator.shiftEquiv with hA
  obtain ⟨C, hC⟩ := h.exists_norm_pow_le_of_read (m := r)
    (p := fun n : {u : S // ‖(A ^ k) u‖ ≤ 1} × {u : S // ‖(A ^ l) u‖ ≤ 1} => B n.1.1 n.2.1)
    fun c => (IsBddSobolev.bilinear_of_le (X.isOpen_domain c) hE hrk hrl hr
      (h.isBddSobolev_read
        (p := fun n : {u : S // ‖(A ^ k) u‖ ≤ 1} × {u : S // ‖(A ^ l) u‖ ≤ 1} => n.1.1)
        ⟨1, fun n => n.1.2⟩ c)
      (h.isBddSobolev_read
        (p := fun n : {u : S // ‖(A ^ k) u‖ ≤ 1} × {u : S // ‖(A ^ l) u‖ ≤ 1} => n.2.1)
        ⟨1, fun n => n.2.2⟩ c) (hβ c)).congr (X.isOpen_domain c)
      fun n x hx => (hB c _ _ x hx).symm
  refine ⟨max C 0, fun u v => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hu' : 0 < ‖(A ^ k) u‖ := norm_pos_iff.mpr ((LinearEquiv.map_eq_zero_iff _).not.mpr hu)
  have hv' : 0 < ‖(A ^ l) v‖ := norm_pos_iff.mpr ((LinearEquiv.map_eq_zero_iff _).not.mpr hv)
  have h1 := hC ⟨⟨‖(A ^ k) u‖⁻¹ • u, by
      rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu'.ne']⟩,
    ⟨‖(A ^ l) v‖⁻¹ • v, by
      rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'.ne']⟩⟩
  simp only [map_smul, LinearMap.smul_apply, ← hA, norm_smul, norm_inv, norm_norm] at h1
  have h2 := mul_le_mul_of_nonneg_left (h1.trans (le_max_left C 0)) (mul_pos hu' hv').le
  calc ‖(A ^ r) (B u v)‖
      = ‖(A ^ k) u‖ * ‖(A ^ l) v‖ *
          (‖(A ^ k) u‖⁻¹ * (‖(A ^ l) v‖⁻¹ * ‖(A ^ r) (B u v)‖)) := by field_simp
    _ ≤ ‖(A ^ k) u‖ * ‖(A ^ l) v‖ * max C 0 := by
      linarith [h2]
    _ = max C 0 * ‖(A ^ k) u‖ * ‖(A ^ l) v‖ := by ring

end DiracSystem.Readings.IsDirac

/-
Moves of a manifold along flows with compact support which keep a set.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Bend
import Canon.Bridge.Proofs.Sutured.Moves.Basic
import Canon.Lemmas.FurtherProofs.SmallFacts.Proofs.FieldFlow
import Canon.Other.Proofs.Lemmas.Manifold.CompactSupportFlow
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ChartCurve
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.GradientField
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Moves that keep a set

A move of a set `U` is a diffeomorphism which keeps `U` and which carries every set to one to
which that set is moved by flows with compact support; the manifold need not be compact. The flow
of a compactly supported field in a chart gives moves: if in the chart `U` is where a function is
negative and the field changes that function by a multiple of it, every time of the flow keeps `U`.

## Main definitions

* `Bridge.Stable.IsMove U h`.

## Main results

* `Bridge.Stable.exists_isMove_of_field`: a move by a field in a chart;
* `Bridge.Stable.exists_isMove_shrink`: a model ball moved into a neighbourhood of its centre;
* `Bridge.Stable.exists_isMove_slide`: a point moved to a nearby one of the frontier.
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace Bridge.Stable

open Canon Canon.BirthModel Sutured.Moves

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The diffeomorphism keeps `U` and carries every set to one to which it is moved by flows with
compact support. -/
def IsMove (U : Set M) (h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) : Prop :=
  h '' U = U ∧ ∀ A : Set M, IsCompactlyMovable A (h '' A)

/-- The identity is a move. -/
theorem IsMove.refl (U : Set M) : IsMove U (Diffeomorph.refl (𝓡 3) M ∞) :=
  ⟨by simp, fun A => by rw [Diffeomorph.coe_refl, image_id]; exact Relation.ReflTransGen.refl⟩

/-- A composition of moves is a move. -/
theorem IsMove.trans {U : Set M} {h k : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hh : IsMove U h) (hk : IsMove U k) :
    IsMove U (h.trans k) := by
  have e : ∀ A : Set M, (h.trans k) '' A = k '' (h '' A) := fun A => (image_image k h A).symm
  exact ⟨by rw [e, hh.1, hk.1], fun A => e A ▸ (hh.2 A).trans (hk.2 _)⟩

/-- The inverse of a move is a move. -/
theorem IsMove.symm {U : Set M} {h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hh : IsMove U h) : IsMove U h.symm := by
  have e : ∀ A : Set M, h '' (h.symm '' A) = A := fun A => by simp [image_image]
  refine ⟨?_, fun A => IsCompactlyMovable.symm ?_⟩
  · conv_lhs => rw [← hh.1]
    simp [image_image]
  · simpa [e] using hh.2 (h.symm '' A)

variable [T2Space M] {U : Set M} {e : OpenPartialHomeomorph M Space}

/-- A compactly supported field in a chart, changing a function which is negative exactly on `U`
by a multiple of itself, gives a move which acts in the chart as the time one of its flow and
fixes the points off the chart. -/
theorem exists_isMove_of_field (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {w : Space → Space}
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hwe : tsupport w ⊆ e.target)
    {g : ℝ → (Space ≃ₘ[ℝ] Space)}
    (hg0 : ∀ y, g 0 y = y) (hgd : ∀ y t, HasDerivAt (fun r => g r y) (w (g t y)) t)
    (hgfix : ∀ t, ∀ y ∉ tsupport w, g t y = y) {L a : Space → ℝ} (hL : Differentiable ℝ L)
    (ha : Continuous a) (hLw : ∀ y, fderiv ℝ L y (w y) = a y * L y)
    (hUe : ∀ x ∈ e.source, x ∈ U ↔ L (e x) < 0) :
    ∃ h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsMove U h ∧ (∀ y ∈ e.target, h (e.symm y) = e.symm (g 1 y)) ∧
      ∀ x ∉ e.source, h x = x := by
  set X := MorseDynamics.chartPush e w
  have hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M) :=
    MorseDynamics.contMDiff_chartPush he hw hwe hwc fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hwK : IsCompact (e.symm '' tsupport w) :=
    hwc.image_of_continuousOn (e.continuousOn_symm.mono hwe)
  have hX0 : ∀ x ∉ e.symm '' tsupport w, X x = 0 := fun x hx => by
    by_cases hxs : x ∈ e.source
    · have hw0 : w (e x) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hx ⟨e x, h, e.left_inv hxs⟩
      simp [X, MorseDynamics.chartPush, hxs, hw0]
    · simp [X, MorseDynamics.chartPush, hxs]
  obtain ⟨φ, h0, hadd, hint, -⟩ := exists_flow_of_eq_zero hX hwK hX0
  have hφ : IsFlowOf φ X :=
    ⟨contMDiff_flow_of_eq_zero hX h0 hint hwK hX0, h0, hadd, hint⟩
  have hmem : ∀ t y, y ∈ e.target → g t y ∈ e.target := fun t y hy => by
    by_cases hys : y ∈ tsupport w
    · refine hwe ?_
      by_contra h
      exact h (((g t).injective (hgfix t _ h)).symm ▸ hys)
    · rwa [hgfix t y hys]
  have hcurve : ∀ y ∈ e.target, ∀ t, φ t (e.symm y) = e.symm (g t y) := fun y hy t => by
    have hc := MorseDynamics.isMIntegralCurveOn_symm_comp he (X := X) (W := w)
      (c := fun r => g r y) (s := univ) (fun r _ => hmem r y hy)
      (fun r _ => by
        rw [MorseDynamics.differential_chartPush he w (e.map_target (hmem r y hy)),
          e.right_inv (hmem r y hy)])
      fun r _ => (hgd y r).hasDerivWithinAt
    refine congrFun
      (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) (hX.of_le (by simp))
      (hφ.isIntegralCurve (e.symm y)) (isMIntegralCurve_iff_isMIntegralCurveOn.2 hc) ?_) t
    simp [hφ.map_zero, hg0]
  have hout : ∀ x ∉ e.source, ∀ t, φ t x = x := fun x hx t => by
    have hX0 : X x = 0 := by simp [X, MorseDynamics.chartPush, hx]
    refine congrFun
      (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) (hX.of_le (by simp))
      (hφ.isIntegralCurve x) (isMIntegralCurve_const (v := fun z => X z) hX0) ?_) t
    exact hφ.map_zero x
  have hkeep : ∀ t x, φ t x ∈ U ↔ x ∈ U := fun t x => by
    by_cases hx : x ∈ e.source
    · have hy := e.map_source hx
      have hs := FurtherProofs.SmallFacts.sign_eq_of_hasDerivAt_mul (u := fun r => L (g r (e x)))
        (a := fun r => a (g r (e x)))
        (ha.comp (continuous_iff_continuousAt.2 fun r => (hgd _ r).continuousAt))
        (fun r => ((hL _).hasFDerivAt.comp_hasDerivAt r (hgd _ r)).congr_deriv (hLw _)) t
      simp only [hg0] at hs
      have hxt : φ t x = e.symm (g t (e x)) := by
        conv_lhs => rw [← e.left_inv hx]
        exact hcurve _ hy t
      rw [hxt, hUe _ (e.map_target (hmem t _ hy)), hUe x hx, e.right_inv (hmem t _ hy)]
      constructor <;> intro h <;> rcases lt_trichotomy (L (e x)) 0 with h' | h' | h' <;>
        rcases lt_trichotomy (L (g t (e x))) 0 with h'' | h'' | h'' <;>
        first
          | assumption
          | exact absurd (hs.2.1 h'') (by linarith)
          | exact absurd (hs.2.2 h') (by linarith)
          | exact absurd (hs.1.1 h'') (by linarith)
          | exact absurd (hs.1.2 h') (by linarith)
    · rw [hout x hx t]
  refine ⟨hφ.timeDiffeo 1, ⟨?_, fun A => ?_⟩, fun y hy => hcurve y hy 1, fun x hx => hout x hx 1⟩
  · ext x
    refine ⟨fun ⟨z, hz, hzx⟩ => hzx ▸ (hkeep 1 z).2 hz, fun hx => ⟨φ (-1) x, (hkeep _ x).2 hx, ?_⟩⟩
    show φ 1 (φ (-1) x) = x
    rw [← hφ.map_add, add_neg_cancel, hφ.map_zero]
  · exact .single ⟨φ, X, _, hX, hφ, hwK, hX0, rfl⟩

/-- A cut-off equal to one on a closed ball, with support in a given neighbourhood of it. -/
theorem exists_cutoff_ball {O : Set Space} (hO : IsOpen O) {r : ℝ} (hr : closedBall 0 r ⊆ O) :
    ∃ χ : Space → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ y, 0 ≤ χ y) ∧
      (∀ y ∈ closedBall 0 r, χ y = 1) ∧ tsupport χ ⊆ O := by
  rcases lt_or_ge r 0 with h | h
  · exact ⟨0, contDiff_const, .zero, fun _ => le_rfl, by simp [closedBall_eq_empty.2 h], by simp⟩
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_closedBall (0 : Space) r).exists_cthickening_subset_open hO hr
  let χ : ContDiffBump (0 : Space) := ⟨r + δ / 2, δ + r, by positivity, by linarith⟩
  exact ⟨χ, χ.contDiff, χ.hasCompactSupport, fun _ => χ.nonneg, fun y hy =>
    χ.one_of_mem_closedBall (closedBall_subset_closedBall (le_add_of_nonneg_right (half_pos hδ).le)
      hy), χ.tsupport_eq.trans_subset ((cthickening_closedBall hδ.le h (0 : Space)).ge.trans hδO)⟩

/-- The field that contracts space and multiplies the model without critical points. -/
def contraction (p : Space) : Space :=
  -!₂[2 * p 0 * (p 0 ^ 2 / 3 + 1) / (p 0 ^ 2 + 1), p 1, p 2]

/-- The contraction is smooth. -/
theorem contDiff_contraction : ContDiff ℝ ∞ contraction := by
  refine (contDiff_piLp' 2 fun i => ?_).neg
  have h : ∀ p : Space, p 0 ^ 2 + 1 ≠ 0 := fun p => by positivity
  fin_cases i <;> simp <;> fun_prop (disch := exact h _)

/-- The contraction multiplies the model without critical points by `-2`. -/
theorem fderiv_flat_contraction (p : Space) :
    fderiv ℝ (flat 1 (-1)) p (contraction p) = -2 * flat 1 (-1) p := by
  have h := fun i => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt (x := p)
  have hd := ((((h 0).pow 3).mul_const (3 : ℝ)⁻¹).add (h 0)).add
    ((((h 1).pow 2).const_mul 1).add (((h 2).pow 2).const_mul (-1 : ℝ)))
  have e : flat 1 (-1) = fun p : Space =>
      p 0 ^ 3 * (3 : ℝ)⁻¹ + p 0 + (1 * p 1 ^ 2 + (-1) * p 2 ^ 2) := by
    funext q; simp [flat, div_eq_mul_inv]
  have hd' : HasFDerivAt (flat 1 (-1)) _ p := hd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => by simp [e])
  rw [hd'.fderiv, e]
  have hu : (p 0 ^ 2 + 1) ≠ 0 := by positivity
  simp [contraction]
  field_simp
  ring

/-- Along the contraction the squared norm decreases at a rate at least `4 / 3`. -/
theorem inner_contraction_le (p : Space) : inner ℝ p (contraction p) ≤ -(2 / 3) * ‖p‖ ^ 2 := by
  have hu : 0 < p 0 ^ 2 + 1 := by positivity
  have e : inner ℝ p (contraction p) =
      -(2 * (p 0 ^ 2) * (p 0 ^ 2 / 3 + 1) / (p 0 ^ 2 + 1) + p 1 ^ 2 + p 2 ^ 2) := by
    simp [contraction, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have hn : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h1 : (2 / 3) * p 0 ^ 2 ≤ 2 * (p 0 ^ 2) * (p 0 ^ 2 / 3 + 1) / (p 0 ^ 2 + 1) := by
    rw [le_div_iff₀ hu]; nlinarith [sq_nonneg (p 0)]
  rw [e, hn]
  nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]

/-- The closed ball of a chart in which `U` is the negative side of the model without critical
points is moved into any neighbourhood of its centre, multiplying the model by a constant, while
the points off the chart stay. -/
theorem exists_isMove_shrink (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {r : ℝ} (hr : 0 ≤ r)
    (hball : closedBall 0 r ⊆ e.target) (hUe : ∀ x ∈ e.source, x ∈ U ↔ flat 1 (-1) (e x) < 0)
    {N : Set M} (hN : N ∈ 𝓝 (e.symm 0)) :
    ∃ h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsMove U h ∧ h '' (e.symm '' closedBall 0 r) ⊆ N ∧
      (∀ x ∉ e.source, h x = x) ∧ ∃ k, 0 < k ∧ ∀ y ∈ closedBall 0 r, h (e.symm y) ∈ e.source ∧
        flat 1 (-1) (e (h (e.symm y))) = k * flat 1 (-1) y := by
  have h0 : (0 : Space) ∈ e.target := hball (mem_closedBall_self hr)
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 ((e.symm.continuousAt h0) hN)
  obtain ⟨χ, hχ, hχc, hχ0, hχ1, hχs⟩ := exists_cutoff_ball e.open_target hball
  obtain ⟨T, hT, hTε⟩ : ∃ T : ℝ, 0 ≤ T ∧ r ^ 2 < Real.exp (4 / 3 * T) * ε ^ 2 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (r ^ 2 / ε ^ 2)
    refine ⟨n, n.cast_nonneg, ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hn
    refine hn.trans_le (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (by linarith [n.cast_nonneg (α := ℝ)] : (n : ℝ) ≤ 4 / 3 * n + 1).trans
      (Real.add_one_le_exp _)
  set w : Space → Space := fun p => (T * χ p) • contraction p
  have hw : ContDiff ℝ ∞ w := (contDiff_const.mul hχ).smul contDiff_contraction
  have hws : tsupport w ⊆ tsupport χ := closure_mono fun p hp h => hp (by simp [w, h])
  have hwc : HasCompactSupport w := hχc.of_isClosed_subset (isClosed_tsupport w) hws
  obtain ⟨g, -, hg0, -, hgd, hgfix, -⟩ := FurtherProofs.SmallFacts.exists_fieldFlow hw hwc
  obtain ⟨h, hh, hhe, hfix⟩ := exists_isMove_of_field he hw hwc (hws.trans hχs) hg0 hgd hgfix
    (L := flat 1 (-1)) (a := fun p => -2 * (T * χ p))
    ((contDiff_flat 1 (-1)).differentiable (by simp))
    (continuous_const.mul (continuous_const.mul hχ.continuous))
    (fun p => by simp only [w, map_smul, fderiv_flat_contraction, smul_eq_mul]; ring) hUe
  have hder : ∀ y s, HasDerivAt (fun s => ‖g s y‖ ^ 2)
      (2 * inner ℝ (g s y) (w (g s y))) s := fun y s => (hgd y s).norm_sq
  have hval : ∀ y s, inner ℝ (g s y) (w (g s y)) =
      T * χ (g s y) * inner ℝ (g s y) (contraction (g s y)) := fun y s =>
    real_inner_smul_right _ _ _
  have hanti : ∀ y, Antitone fun s => ‖g s y‖ ^ 2 := fun y =>
    antitone_of_hasDerivAt_nonpos (hder y) fun s => by
    have h1 := inner_contraction_le (g s y)
    have h2 : inner ℝ (g s y) (contraction (g s y)) ≤ 0 := by nlinarith [norm_nonneg (g s y)]
    rw [hval]
    have h3 : 0 ≤ T * χ (g s y) := mul_nonneg hT (hχ0 _)
    show 2 * (T * χ (g s y) * inner ℝ (g s y) (contraction (g s y))) ≤ 0
    nlinarith
  have hball' : ∀ y ∈ closedBall (0 : Space) r, ∀ s, 0 ≤ s → g s y ∈ closedBall 0 r :=
    fun y hy s hs => mem_closedBall_zero_iff.2 (by
      have h1 : ‖g s y‖ ^ 2 ≤ ‖g 0 y‖ ^ 2 := hanti y hs
      rw [hg0] at h1
      rw [mem_closedBall_zero_iff] at hy
      nlinarith [norm_nonneg (g s y), norm_nonneg y])
  refine ⟨h, hh, ?_, hfix, Real.exp (-2 * T), Real.exp_pos _, fun y hy => ?_⟩
  swap
  · rw [hhe y (hball hy)]
    have hy1 := hball (hball' y hy 1 zero_le_one)
    refine ⟨e.map_target hy1, ?_⟩
    rw [e.right_inv hy1]
    have hd : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s => Real.exp (2 * T * s) * flat 1 (-1) (g s y)) 0 s := fun s hs => by
      have h1 := (((contDiff_flat 1 (-1)).differentiable (by simp) (g s y)).hasFDerivAt
        ).comp_hasDerivAt s (hgd y s)
      refine ((((hasDerivAt_id s).const_mul (2 * T)).exp).mul h1).congr_deriv ?_
      simp only [w, map_smul, fderiv_flat_contraction, smul_eq_mul, hχ1 _ (hball' y hy s hs.1)]
      simp
      ring
    have h2 := constant_of_has_deriv_right_zero
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) 1
      (right_mem_Icc.2 zero_le_one)
    simp only [mul_one, mul_zero, Real.exp_zero, one_mul, hg0] at h2
    rw [← h2, ← mul_assoc, ← Real.exp_add]
    simp
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  rw [hhe y (hball hy)]
  refine hεN ?_
  have hin : ∀ s, 0 ≤ s → χ (g s y) = 1 := fun s hs => hχ1 _ (hball' y hy s hs)
  rw [mem_closedBall_zero_iff] at hy
  have hexp : AntitoneOn (fun s => Real.exp (4 / 3 * T * s) * ‖g s y‖ ^ 2) (Ici 0) := by
    have hd : ∀ s, HasDerivAt (fun s => Real.exp (4 / 3 * T * s) * ‖g s y‖ ^ 2)
        (Real.exp (4 / 3 * T * s) * (4 / 3 * T) * ‖g s y‖ ^ 2 +
          Real.exp (4 / 3 * T * s) * (2 * inner ℝ (g s y) (w (g s y)))) s := fun s => by
      refine ((((hasDerivAt_id s).const_mul (4 / 3 * T)).exp).mul (hder y s)).congr_deriv ?_
      simp
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).hasDerivWithinAt)
      fun s hs => ?_
    rw [interior_Ici] at hs
    rw [hval y, hin s hs.le, mul_one]
    have h1 := inner_contraction_le (g s y)
    have h2 : 4 / 3 * T * ‖g s y‖ ^ 2 + 2 * (T * inner ℝ (g s y) (contraction (g s y))) ≤ 0 := by
      nlinarith
    nlinarith [Real.exp_pos (4 / 3 * T * s)]
  have h1 := hexp (self_mem_Ici) (mem_Ici.2 zero_le_one) zero_le_one
  simp only [mul_one, mul_zero, Real.exp_zero, one_mul, hg0] at h1
  rw [mem_ball_zero_iff]
  by_contra! hge
  have h2 : ε ^ 2 ≤ ‖g 1 y‖ ^ 2 := pow_le_pow_left₀ hε.le hge 2
  have h3 : ‖y‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
  nlinarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos (4 / 3 * T)).le]

/-- In a chart in which `U` is a half-space the centre is moved to any point of the plane in a
ball of the chart. -/
theorem exists_isMove_slide (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {r : ℝ}
    (hball : closedBall 0 r ⊆ e.target) (hUe : ∀ x ∈ e.source, x ∈ U ↔ e x 0 < 0)
    {q : Space} (hq : q ∈ closedBall (0 : Space) r) (hq0 : q 0 = 0) :
    ∃ h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsMove U h ∧ h (e.symm 0) = e.symm q := by
  have hr : 0 ≤ r := (norm_nonneg q).trans (mem_closedBall_zero_iff.1 hq)
  obtain ⟨χ, hχ, hχc, -, hχ1, hχs⟩ := exists_cutoff_ball e.open_target hball
  set w : Space → Space := fun p => χ p • q
  have hw : ContDiff ℝ ∞ w := hχ.smul contDiff_const
  have hws : tsupport w ⊆ tsupport χ := closure_mono fun p hp h => hp (by simp [w, h])
  have hwc : HasCompactSupport w := hχc.of_isClosed_subset (isClosed_tsupport w) hws
  obtain ⟨g, -, hg0, -, hgd, hgfix, hguniq⟩ := FurtherProofs.SmallFacts.exists_fieldFlow hw hwc
  obtain ⟨h, hh, hhe, -⟩ := exists_isMove_of_field he hw hwc (hws.trans hχs) hg0 hgd hgfix
    (L := fun p => p 0) (a := fun _ => 0)
    ((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).differentiable)
    continuous_const (fun p => by
      rw [show (fun p : Space => p 0) = (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ) from rfl,
        ContinuousLinearMap.fderiv]
      simp [w, hq0]) hUe
  refine ⟨h, hh, ?_⟩
  rw [hhe 0 (hball (mem_closedBall_self hr))]
  have := hguniq (fun s => s • q) 1 zero_le_one fun s hs => by
    have h1 : χ (s • q) = 1 := hχ1 _ (mem_closedBall_zero_iff.2 (by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg q) hs.2).trans (mem_closedBall_zero_iff.1 hq)))
    simpa [w, h1] using (hasDerivAt_id s).smul_const q
  simpa using congrArg e.symm this

end Bridge.Stable

end

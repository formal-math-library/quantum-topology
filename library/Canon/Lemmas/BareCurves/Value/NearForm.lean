/-
Lemmas only: symplectic forms near a given one.
-/
import Canon.Lemmas.BareCurves.CompactSolutions

/-!
# Near forms

The norm of an almost complex structure that a symplectic form tames measures other forms.  The
forms between two near forms are symplectic, and curves that are confined for one form are confined
for near ones.

## Main definitions

* `BareCurves.IsNearForm σ₀ J σ₁`: the form `σ₁` is near `σ₀`.

## Main results

* `BareCurves.IsNearForm.exists_path`: the path of forms between near forms.
* `BareCurves.IsNearForm.isConfined`: confined curves.
-/

open AlgebraicTopology Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ₀ σ₁ : SymplecticForm 𝓘(ℝ, E) X}
  {J : EndoField E X}

/-- The forms between two symplectic forms that tame one structure are symplectic. -/
theorem exists_symplecticForm_between (h₀ : σ₀.IsTamed J) (h₁ : σ₁.IsTamed J) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) :
    ∃ σ : SymplecticForm 𝓘(ℝ, E) X, ∀ x, σ.toFun x = (1 - c) • σ₀.toFun x + c • σ₁.toFun x := by
  have h (x : X) : localTwoForm 𝓘(ℝ, E) X (fun x => (1 - c) • σ₀.toFun x + c • σ₁.toFun x) x =
      (1 - c) • localTwoForm 𝓘(ℝ, E) X σ₀.toFun x + c • localTwoForm 𝓘(ℝ, E) X σ₁.toFun x := rfl
  refine ⟨⟨_, fun x => ?_, fun x => ?_, fun x v hv => ?_⟩, fun x => rfl⟩
  · rw [h]
    exact ((σ₀.contDiffWithinAt x).const_smul (1 - c)).add ((σ₁.contDiffWithinAt x).const_smul c)
  · have hu : UniqueDiffWithinAt ℝ (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) x x) := by
      simp [uniqueDiffWithinAt_univ]
    have hd (σ : SymplecticForm 𝓘(ℝ, E) X) :=
      (σ.contDiffWithinAt x).differentiableWithinAt (by simp)
    rw [h, extDerivWithin_add hu ((hd σ₀).const_smul (1 - c)) ((hd σ₁).const_smul c),
      extDerivWithin_smul _ _ hu, extDerivWithin_smul _ _ hu, σ₀.closed, σ₁.closed, smul_zero,
      smul_zero, add_zero]
  · by_contra h0
    have h1 : (1 - c) * σ₀.toFun x ![v, J x v] + c * σ₁.toFun x ![v, J x v] = 0 := hv (J x v)
    have h2 := h₀ x v h0
    have h3 := h₁ x v h0
    rcases hc.1.eq_or_lt with rfl | h4
    · simp [h2.ne'] at h1
    · linarith [mul_pos h4 h3, mul_nonneg (sub_nonneg.2 hc.2) h2.le]

/-- The form `σ₁` is **near** the form `σ₀`, in the norm of `J`. -/
def IsNearForm (σ₀ : SymplecticForm 𝓘(ℝ, E) X) (J : EndoField E X)
    (σ₁ : SymplecticForm 𝓘(ℝ, E) X) : Prop :=
  ∀ x, ∀ v w : TangentSpace 𝓘(ℝ, E) x, |σ₁.toFun x ![v, w] - σ₀.toFun x ![v, w]| ≤
    1 / 10 * √(σ₀.toFun x ![v, J x v]) * √(σ₀.toFun x ![w, J x w])

namespace IsNearForm

variable (h : IsNearForm σ₀ J σ₁) (h₀ : σ₀.IsTamed J)
include h h₀

/-- Near forms as members of a continuous family. -/
theorem abs_sub_le_add (x : X) (v w : TangentSpace 𝓘(ℝ, E) x) :
    |σ₁.toFun x ![v, w] - σ₀.toFun x ![v, w]| ≤
      1 / 20 * (σ₀.toFun x ![v, J x v] + σ₀.toFun x ![w, J x w]) := by
  have h1 := two_mul_le_add_sq √(σ₀.toFun x ![v, J x v]) √(σ₀.toFun x ![w, J x w])
  rw [Real.sq_sqrt (apply_nonneg_of_isTamed σ₀ h₀ x v),
    Real.sq_sqrt (apply_nonneg_of_isTamed σ₀ h₀ x w)] at h1
  exact (h x v w).trans (by linarith)

variable (hJ : IsAlmostComplexStructure J)
include hJ

/-- The norms of near forms are nearly equal. -/
theorem abs_sub_le (x : X) (v : TangentSpace 𝓘(ℝ, E) x) :
    |σ₁.toFun x ![v, J x v] - σ₀.toFun x ![v, J x v]| ≤ 1 / 10 * σ₀.toFun x ![v, J x v] := by
  have h1 : J x (J x v) = -v := DFunLike.congr_fun (hJ.comp_self x) v
  have h2 : σ₀.toFun x ![J x v, J x (J x v)] = σ₀.toFun x ![v, J x v] := by
    rw [h1]
    exact (apply_two_neg (E := E) (σ₀.toFun x) (J x v) v).trans
      (apply_two_swap (E := E) (σ₀.toFun x) v (J x v)).symm
  refine (h x v (J x v)).trans_eq ?_
  rw [h2, mul_assoc, Real.mul_self_sqrt (apply_nonneg_of_isTamed σ₀ h₀ x v)]

/-- Near forms tame the same structures. -/
theorem isTamed : σ₁.IsTamed J :=
  ⟨hJ, fun x v hv => by linarith [h₀ x v hv, (abs_le.1 (h.abs_sub_le h₀ hJ x v)).1]⟩

/-- **The path of forms** between near forms. -/
theorem exists_path : ∃ σ : ℝ → SymplecticForm 𝓘(ℝ, E) X, σ 0 = σ₀ ∧ σ 1 = σ₁ ∧
      IsContinuousFamily σ (fun _ => J) ∧ ∀ t, IsNearForm σ₀ J (σ t) ∧
        ∀ x, ∀ v w : TangentSpace 𝓘(ℝ, E) x, σ₀.toFun x ![v, w] = 0 → σ₁.toFun x ![v, w] = 0 →
          (σ t).toFun x ![v, w] = 0 := by
  let c (t : ℝ) : ℝ := projIcc (0 : ℝ) 1 zero_le_one t
  have hc (t) : c t ∈ Icc (0 : ℝ) 1 := (projIcc (0 : ℝ) 1 zero_le_one t).2
  choose σ hσ using fun t => exists_symplecticForm_between h₀ (h.isTamed h₀ hJ) (hc t)
  have hσ' (t x) (v w : TangentSpace 𝓘(ℝ, E) x) : (σ t).toFun x ![v, w] =
      σ₀.toFun x ![v, w] + c t * (σ₁.toFun x ![v, w] - σ₀.toFun x ![v, w]) := by
    rw [hσ]
    change (1 - c t) * σ₀.toFun x ![v, w] + c t * σ₁.toFun x ![v, w] = _
    ring
  have hext {σ σ' : SymplecticForm 𝓘(ℝ, E) X} (h : σ.toFun = σ'.toFun) : σ = σ' := by
    cases σ
    cases σ'
    cases h
    rfl
  have hn (t) : IsNearForm σ₀ J (σ t) := fun x v w => by
    rw [hσ', add_sub_cancel_left, abs_mul, abs_of_nonneg (hc t).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc t).2).trans (h x v w)
  refine ⟨σ, hext (funext fun x => ?_), hext (funext fun x => ?_), fun t K _ ε hε => ?_,
    fun t => ⟨hn t, fun x v w h1 h2 => by rw [hσ', h1, h2, sub_zero, mul_zero, add_zero]⟩⟩
  · rw [hσ, show c 0 = 0 by simp [c], sub_zero, one_smul, zero_smul, add_zero]
  · rw [hσ, show c 1 = 1 by simp [c], sub_self, one_smul, zero_smul, zero_add]
  · have hcc : Continuous c := continuous_subtype_val.comp continuous_projIcc
    filter_upwards [hcc.continuousAt.eventually (Metric.closedBall_mem_nhds (c t) hε)]
      with s hs x _ v w
    have h1 : |c s - c t| ≤ ε := hs
    rw [hσ', hσ', add_sub_add_left_eq_sub, ← sub_mul, abs_mul]
    refine mul_le_mul h1 ((h.abs_sub_le_add h₀ x v w).trans ?_) (abs_nonneg _) hε.le
    linarith [(abs_le.1 ((hn t).abs_sub_le h₀ hJ x v)).1, apply_nonneg_of_isTamed σ₀ h₀ x v,
      (abs_le.1 ((hn t).abs_sub_le h₀ hJ x w)).1, apply_nonneg_of_isTamed σ₀ h₀ x w]

/-- **Confined curves** are confined for near forms, if the form is invariant under `J`. -/
theorem isConfined (hinv : ∀ x, ∀ v w : TangentSpace 𝓘(ℝ, E) x,
      σ₀.toFun x ![J x v, J x w] = σ₀.toFun x ![v, w]) {L : Set X}
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)} {n : ℤ} {K : Set X} {a ε : ℝ}
    (hε : 0 < ε) (hK : IsConfined σ₀ J 𝒜 n K a ε) :
    IsConfined σ₁ J 𝒜 n K (4 * a) (min (ε / 2) (1 / 40)) := by
  intro u J' h1 hu hn hA
  set δ : ℝ := min (ε / 2) (1 / 40)
  have hδ : 0 < δ := by positivity
  -- the structures are near `J` for both forms
  have h2 (p) : IsWithin σ₀ J (2 * δ) (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p)) := fun v => by
    have h3 := h1 p v
    have h4 := (abs_le.1 (h.abs_sub_le h₀ hJ _ ((J' p (u.toFun p) - J (u.toFun p)) v))).1
    have h5 := mul_le_mul_of_nonneg_left (abs_le.1 (h.abs_sub_le h₀ hJ (u.toFun p) v)).2
      (sq_nonneg δ)
    have h6 := mul_nonneg (sq_nonneg δ) (apply_nonneg_of_isTamed σ₀ h₀ (u.toFun p) v)
    have h7 := apply_nonneg_of_isTamed σ₀ h₀ _ ((J' p (u.toFun p) - J (u.toFun p)) v)
    rw [mul_pow]
    linarith
  obtain ⟨h3, h4⟩ := hK u J' (fun p => isWithin_mono h₀ (by positivity)
    (by linarith [min_le_left (ε / 2) (1 / 40)]) (h2 p)) hu hn hA
  refine ⟨h3, (area_le_mul_area hu fun p v => ?_).trans (mul_le_mul_of_nonneg_left h4 zero_le_four)⟩
  have hJ2 (v) : J (u.toFun p) (J (u.toFun p) v) = -v := DFunLike.congr_fun (hJ.comp_self _) v
  have h5 (f' : TangentSpace 𝓘(ℝ, E) (u.toFun p) [⋀^Fin 2]→L[ℝ] ℝ)
      (hf' : ∀ v w, |f' ![v, w] - σ₀.toFun (u.toFun p) ![v, w]| ≤
        1 / 20 * (σ₀.toFun (u.toFun p) ![v, J (u.toFun p) v] +
          σ₀.toFun (u.toFun p) ![w, J (u.toFun p) w])) :=
    apply_le_two_mul (E := E) (f := σ₀.toFun (u.toFun p)) (f' := f') (A := J (u.toFun p))
      (A' := J' p (u.toFun p)) hJ2 (apply_nonneg_of_isTamed σ₀ h₀ _) zero_le_one (δ := 1 / 20)
      (fun v w => by
        rw [one_mul]
        exact abs_apply_two_le_of_invariant (E := E) hJ2 (hinv _) (apply_nonneg_of_isTamed σ₀ h₀ _)
          v w) (by norm_num) le_rfl (by norm_num)
      (isWithin_mono h₀ (by positivity) (by linarith [min_le_right (ε / 2) (1 / 40)]) (h2 p) v) hf'
  have h6 := (h5 (σ₀.toFun (u.toFun p)) fun v w => by
    rw [sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (add_nonneg (apply_nonneg_of_isTamed σ₀ h₀ _ v)
      (apply_nonneg_of_isTamed σ₀ h₀ _ w))).1
  refine (h5 (σ₁.toFun (u.toFun p)) (h.abs_sub_le_add h₀ _)).2.trans ?_
  exact (mul_le_mul_of_nonneg_left h6 zero_le_two).trans_eq
    ((mul_assoc _ _ _).symm.trans (congrArg (· * _) (by norm_num)))

end IsNearForm

end BareCurves

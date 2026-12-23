/-
All normal insertions have one sign.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.NoZero
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.NormalZero

/-!
# The sign of the normal insertions

The coordinates on a cokernel, the potentials that a given field intertwines and the places of a
zero each form connected sets, so one sign serves all normal insertions with given ends.

## Main results

* `FloerAnalysis.Orientation.IsInsertion.combination`: insertions by one field form a convex set.
* `FloerAnalysis.Orientation.exists_sign_normal`: one sign for all normal insertions.
-/

open Set HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {a b : Fin d → ℝ}

/-- Insertions by one field with the same zeros and coordinates form a convex set. -/
theorem IsInsertion.combination {n : ℕ}
    {S S' T T' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin n → ℝ × ℝ}
    {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ} (h : IsInsertion a b S S' M p v)
    (k : IsInsertion a b T T' M p v) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    IsInsertion a b (fun q => s • S q + t • T q) (fun q => s • S' q + t • T' q) M p v where
  potential := convex_isPotential a b h.potential k.potential hs ht hst
  potential' := convex_isPotential a _ h.potential' k.potential' hs ht hst
  contDiffOn := h.contDiffOn
  map_smul_I := h.map_smul_I
  edges := h.edges
  left := h.left
  right := h.right
  injective := h.injective
  interior := h.interior
  bijective := h.bijective
  surjective := h.surjective
  eq_zero_iff := h.eq_zero_iff
  simpleZero := h.simpleZero
  apply_smul_I := h.apply_smul_I
  operator_comp ξ hξ := by
    refine (Intertwines.mk h.contDiffOn (fun q hq => h.commute hq) fun q hq => ?_).operator_comp
      (hξ.1.2.1.differentiableOn (by simp))
    refine ContinuousLinearMap.ext fun w => ?_
    have e := DFunLike.congr_fun (h.intertwines.eq q hq) w
    have e' := DFunLike.congr_fun (k.intertwines.eq q hq) w
    change dbarField M q w + S' q (M q w) = M q (S q w) at e
    change dbarField M q w + T' q (M q w) = M q (T q w) at e'
    change dbarField M q w + (s • S' q (M q w) + t • T' q (M q w)) =
      M q (s • S q w + t • T q w)
    rw [map_add, map_smul, map_smul, ← e, ← e']
    conv_lhs => rw [← one_smul ℝ (dbarField M q w), ← hst]
    module

variable [NeZero d]

/-- A coordinate on the cokernel of a normal insertion is a multiple of the first component. -/
theorem apply_eq_mul_of_normal {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : ℝ × ℝ}
    {v : Fin 1 → (Fin d → ℂ) →L[ℝ] ℂ}
    (h : IsInsertion a b S S' (normalField d p) (fun _ => p) v) (w : Fin d → ℂ) :
    v 0 w = v 0 (Pi.single 0 1) * w 0 ∧ v 0 (Pi.single 0 1) ≠ 0 := by
  have hp : p.1 ∈ Ioo (0 : ℝ) 1 := (h.interior 0).1
  have key : ∀ w, v 0 w = v 0 (Pi.single 0 1) * w 0 := fun w => by
    have h0 : v 0 (w - Pi.single 0 (w 0)) = 0 :=
      (h.eq_zero_iff 0 _).2 ⟨w - Pi.single 0 (w 0), funext fun k => by
        rw [normalField_apply, (zeroFunction_eq_zero_iff hp ⟨hp.1.le, hp.2.le⟩).2 rfl]
        split
        · next hk => subst hk; simp
        · rfl⟩
    rw [map_sub, sub_eq_zero] at h0
    rw [h0]
    have e : Pi.single 0 (w 0) = (w 0).re • (Pi.single 0 1 : Fin d → ℂ) +
        (w 0).im • (Complex.I • Pi.single 0 1) := funext fun k => by
      by_cases hk : k = 0
      · subst hk
        simp [Complex.re_add_im]
      · simp [hk]
    rw [e, map_add, map_smul, map_smul, h.apply_smul_I, Complex.real_smul, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im (w 0)]
    ring
  refine ⟨key w, fun hz => ?_⟩
  obtain ⟨u, hu⟩ := h.surjective 0 1
  rw [key u, hz, zero_mul] at hu
  exact zero_ne_one hu

/-- **One sign for all normal insertions with given ends.** -/
theorem exists_sign_normal (ha : IsGeneric a) (hb : IsGeneric b)
    {sgn sgn' : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hs : IsModelSign a b sgn) (hs' : IsModelSign a (shiftEnd ((1 : ℕ) : ℤ) b) sgn') :
    ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ ∀ (p : ℝ × ℝ) (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (v : Fin 1 → (Fin d → ℂ) →L[ℝ] ℂ),
      IsInsertion a b S S' (normalField d p) (fun _ => p) v →
        IsInsertionSign sgn sgn' S S' (normalField d p) (fun _ => p) v η := by
  have h0 : ((1 / 2, 0) : ℝ × ℝ).1 ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨η, hη1, hη⟩ := (isInsertion_normal a b h0).exists_isInsertionSign ha hb hs hs'
  refine ⟨η, hη1, fun p S S' v h => ?_⟩
  have hp : p.1 ∈ Ioo (0 : ℝ) 1 := (h.interior 0).1
  -- move the zero
  set P : ℝ → ℝ × ℝ := fun σ => (1 - σ) • ((1 / 2, 0) : ℝ × ℝ) + σ • p with hP
  have hPc : ContinuousOn P (Icc 0 1) :=
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn
  have hPm : ∀ σ ∈ Icc (0 : ℝ) 1, (P σ).1 ∈ Ioo (0 : ℝ) 1 := fun σ hσ => by
    have := (convex_Ioo (0 : ℝ) 1) h0 hp (sub_nonneg.2 hσ.2) hσ.1 (sub_add_cancel 1 σ)
    simpa [P] using this
  obtain ⟨hMc, hSc⟩ := isSupContinuous_normalField a b hPc hPm
  have h1 : IsInsertionSign sgn sgn' (stdPotential a b) (normalPotential a b p) (normalField d p)
      (fun _ : Fin 1 => p) (fun _ => ContinuousLinearMap.proj 0) η := by
    have e0 : P 0 = (1 / 2, 0) := by simp [P]
    have e1 : P 1 = p := by simp [P]
    have key := IsInsertionSign.of_path (S := fun _ => stdPotential a b)
      (S' := fun σ => normalPotential a b (P σ)) (M := fun σ => normalField d (P σ))
      (p := fun σ (_ : Fin 1) => P σ) (v := fun _ _ => ContinuousLinearMap.proj 0) ha hb
      (fun σ hσ => isInsertion_normal a b (hPm σ hσ)) (isSupContinuous_const _) hSc hMc
      (continuousOn_pi.2 fun _ => hPc) continuousOn_const hs hs' (η := η)
      (by simpa [e0] using hη)
    simpa [e1] using key
  -- change the coordinate
  obtain ⟨hv, hc⟩ := apply_eq_mul_of_normal h (Pi.single 0 1)
  set c : ℂ := v 0 (Pi.single 0 1)
  let u : ℝ → Fin 1 → (Fin d → ℂ) →L[ℝ] ℂ := fun σ _ =>
    (ContinuousLinearMap.mul ℝ ℂ (Complex.exp ((σ : ℂ) * Complex.log c))).comp
      (ContinuousLinearMap.proj 0)
  have hu1 : u 1 = v := funext fun k => ContinuousLinearMap.ext fun w => by
    rw [Subsingleton.elim k 0, (apply_eq_mul_of_normal h w).1]
    show Complex.exp (((1 : ℝ) : ℂ) * Complex.log c) * w 0 = c * w 0
    rw [Complex.ofReal_one, one_mul, Complex.exp_log hc]
  have hu0 : u 0 = fun _ => ContinuousLinearMap.proj 0 := funext fun k =>
    ContinuousLinearMap.ext fun w => by
      show Complex.exp (((0 : ℝ) : ℂ) * Complex.log c) * w 0 = w 0
      simp
  have hins : ∀ σ : ℝ, IsInsertion a b (stdPotential a b) (normalPotential a b p) (normalField d p)
      (fun _ => p) (u σ) := fun σ =>
    { isInsertion_normal a b hp with
      surjective := fun _ z => ⟨Pi.single 0 (z / Complex.exp ((σ : ℂ) * Complex.log c)), by
        show Complex.exp ((σ : ℂ) * Complex.log c) *
          (Pi.single 0 (z / Complex.exp ((σ : ℂ) * Complex.log c)) : Fin d → ℂ) 0 = z
        rw [Pi.single_eq_same, mul_div_cancel₀ _ (Complex.exp_ne_zero _)]⟩
      eq_zero_iff := fun k w => by
        rw [← (isInsertion_normal a b hp).eq_zero_iff k w]
        show Complex.exp ((σ : ℂ) * Complex.log c) * w 0 = 0 ↔ w 0 = 0
        simp
      simpleZero := fun k => by
        obtain ⟨w, h1, h2, h3⟩ := (isInsertion_normal a b hp).simpleZero k
        refine ⟨w, h1, mul_ne_zero (Complex.exp_ne_zero _) h2, ?_⟩
        show Complex.exp ((σ : ℂ) * Complex.log c) * _ =
          Complex.I * (Complex.exp ((σ : ℂ) * Complex.log c) * _)
        linear_combination (Complex.exp ((σ : ℂ) * Complex.log c)) * h3
      apply_smul_I := fun _ w => by
        show Complex.exp ((σ : ℂ) * Complex.log c) * (Complex.I * w 0) =
          Complex.I * (Complex.exp ((σ : ℂ) * Complex.log c) * w 0)
        ring }
  have huc : Continuous u := by
    refine continuous_pi fun _ => ?_
    exact (((ContinuousLinearMap.compL ℝ (Fin d → ℂ) ℂ ℂ).flip
      (ContinuousLinearMap.proj 0)).continuous).comp
      ((ContinuousLinearMap.mul ℝ ℂ).continuous.comp
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
  have h2 : IsInsertionSign sgn sgn' (stdPotential a b) (normalPotential a b p) (normalField d p)
      (fun _ : Fin 1 => p) v η := by
    rw [← hu1]
    exact IsInsertionSign.of_path (S := fun _ => stdPotential a b)
      (S' := fun _ => normalPotential a b p) (M := fun _ => normalField d p)
      (p := fun _ _ => p) (v := u) ha hb (fun σ _ => hins σ) (isSupContinuous_const _)
      (isSupContinuous_const _) (isSupContinuous_const _) continuousOn_const huc.continuousOn
      hs hs' (hu0 ▸ h1)
  -- move the potentials
  have hstd : IsInsertion a b (stdPotential a b) (normalPotential a b p) (normalField d p)
      (fun _ => p) v := hu1 ▸ hins 1
  have seg0 : ∀ A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      (fun q => (1 - (0 : ℝ)) • A q + (0 : ℝ) • B q) = A := fun A B => funext fun q => by module
  have seg1 : ∀ A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      (fun q => (1 - (1 : ℝ)) • A q + (1 : ℝ) • B q) = B := fun A B => funext fun q => by module
  obtain ⟨C, hC⟩ := hstd.potential.exists_bound
  obtain ⟨D, hD⟩ := h.potential.exists_bound
  obtain ⟨C', hC'⟩ := hstd.potential'.exists_bound
  obtain ⟨D', hD'⟩ := h.potential'.exists_bound
  have key := IsInsertionSign.of_path
    (S := fun σ q => (1 - σ) • stdPotential a b q + σ • S q)
    (S' := fun σ q => (1 - σ) • normalPotential a b p q + σ • S' q)
    (M := fun _ => normalField d p) (p := fun _ _ => p) (v := fun _ => v) ha hb
    (fun σ hσ => hstd.combination h (sub_nonneg.2 hσ.2) hσ.1 (sub_add_cancel 1 σ))
    (isSupContinuous_segment continuousOn_id (C := D + C) fun q hq =>
      (norm_sub_le _ _).trans (add_le_add (hD q hq) (hC q hq)))
    (isSupContinuous_segment continuousOn_id (C := D' + C') fun q hq =>
      (norm_sub_le _ _).trans (add_le_add (hD' q hq) (hC' q hq)))
    (isSupContinuous_const _) continuousOn_const continuousOn_const hs hs' (η := η)
    (by rw [seg0, seg0]; exact h2)
  rw [seg1, seg1] at key
  exact key

end FloerAnalysis.Orientation

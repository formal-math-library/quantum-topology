/-
Coordinates near a surface as a positive chart of the symplectisation.
-/
import Canon.Lemmas.EmbeddedContact.Index.PositiveFrame
import Canon.Lemmas.EmbeddedContact.WeightedCurve.PiecesInBoxes
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Positivity
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Coordinates as charts

Coordinates of `ℝ × M` by an open set of `ℂ × ℂ` in which a tamed almost complex structure is near
the standard one are a positive chart of `ℝ × M`.

## Main results

* `EmbeddedContact.IsBox.volume_pairBasis_pos`: the coordinates are positive.
* `EmbeddedContact.IsBox.exists_openPartialHomeomorph`: they are a chart.
-/

open Complex Function Module Set FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {Φ : ℂ × ℂ → ℝ × M} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
  {W : Set (ℂ × ℂ)} {q : ℂ × ℂ}

/-- An alternating form on two real planes. -/
theorem alternating_planes (f : (ℂ × ℂ) [⋀^Fin 4]→ₗ[ℝ] ℝ) (v w : ℂ × ℂ) :
    f ![(1, 0), v, (0, 1), w] = (v.1.im * w.2.im - v.2.im * w.1.im) * f pairBasis := by
  have h2 : pairBasis.det ![(1, 0), v, (0, 1), w] = v.1.im * w.2.im - v.2.im * w.1.im := by
    have e0 : finSumFinEquiv.symm (0 : Fin (2 + 2)) = Sum.inl 0 := rfl
    have e1 : finSumFinEquiv.symm (1 : Fin (2 + 2)) = Sum.inl 1 := rfl
    have e2 : finSumFinEquiv.symm (2 : Fin (2 + 2)) = Sum.inr 0 := rfl
    have e3 : finSumFinEquiv.symm (3 : Fin (2 + 2)) = Sum.inr 1 := rfl
    have h3 : pairBasis.toMatrix ![(1, 0), v, (0, 1), w] =
        !![1, v.1.re, 0, w.1.re; 0, v.1.im, 0, w.1.im; 0, v.2.re, 1, w.2.re;
          0, v.2.im, 0, w.2.im] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Basis.toMatrix_apply, pairBasis, e0, e1, e2, e3]
    rw [Basis.det_apply, h3]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    ring
  refine (congrArg (fun g : (ℂ × ℂ) [⋀^Fin 4]→ₗ[ℝ] ℝ => g ![(1, 0), v, (0, 1), w])
    (f.eq_smul_basis_det pairBasis)).trans ?_
  rw [AlternatingMap.smul_apply, h2, smul_eq_mul, mul_comm]

/-- **Coordinates are positive** where the structure is near the standard one. -/
theorem IsBox.volume_pairBasis_pos (hX : IsTamedStructure α X) (hΦ : IsBox X W Φ J) (hq : q ∈ W)
    (hJ : ∀ v, ‖J q v - I • v‖ ≤ ‖v‖ / 9) :
    0 < volume α (Φ q).2 (boxDeriv Φ q ∘ pairBasis) := by
  let B := boxDeriv Φ q
  let f : (ℂ × ℂ) [⋀^Fin 4]→ₗ[ℝ] ℝ :=
    (volumeForm α (Φ q).2).toAlternatingMap.compLinearMap (B : ℂ × ℂ →ₗ[ℝ] ℝ × Space)
  have hf (v : Fin 4 → ℂ × ℂ) : f v = volume α (Φ q).2 (B ∘ v) := by
    rw [← volumeForm_apply]
    rfl
  have hB : Injective B := hΦ.injective_boxDeriv q hq
  have h1 (v : ℂ × ℂ) : |(J q v).1.im - (I * v.1).im| ≤ ‖v‖ / 9 ∧
      |(J q v).2.im - (I * v.2).im| ≤ ‖v‖ / 9 := by
    rw [← sub_im, ← sub_im]
    exact ⟨(abs_im_le_norm _).trans ((norm_fst_le (J q v - I • v)).trans (hJ v)),
      (abs_im_le_norm _).trans ((norm_snd_le (J q v - I • v)).trans (hJ v))⟩
  have h2 := h1 (1, 0)
  have h3 := h1 (0, 1)
  simp only [Prod.norm_mk, norm_one, norm_zero, mul_one, mul_zero, I_im, zero_im, sub_zero,
    zero_le_one, sup_of_le_left, sup_of_le_right, abs_le] at h2 h3
  have h4 : 0 < (J q (1, 0)).1.im * (J q (0, 1)).2.im - (J q (1, 0)).2.im * (J q (0, 1)).1.im := by
    nlinarith [h2.1.1, h2.1.2, h2.2.1, h2.2.2, h3.1.1, h3.1.2, h3.2.1, h3.2.2]
  have h5 := hX.volume_pos (Φ q).2 (u := B (1, 0)) (v := B (0, 1))
    (fun h => by simpa using congrArg Prod.fst (hB (h.trans (map_zero _).symm))) fun a b h => ?_
  · rw [← hΦ.boxDeriv_apply q hq, ← hΦ.boxDeriv_apply q hq] at h5
    have h6 := hf ![(1, 0), J q (1, 0), (0, 1), J q (0, 1)]
    have h7 : B ∘ ![(1, 0), J q (1, 0), (0, 1), J q (0, 1)] =
        ![B (1, 0), B (J q (1, 0)), B (0, 1), B (J q (0, 1))] := by
      funext i
      fin_cases i <;> rfl
    rw [alternating_planes, hf, h7] at h6
    rw [← h6] at h5
    exact (mul_pos_iff_of_pos_left h4).1 h5
  · rw [← hΦ.boxDeriv_apply q hq, ← map_smul, ← map_smul, ← map_add] at h
    have h6 := hB h
    have h7 : 0 = b * (J q (1, 0)).1.im := by simpa using congrArg (fun p => p.1.im) h6
    have h8 : b = 0 := (mul_eq_zero.1 h7.symm).resolve_right (by linarith [h2.1.1])
    simpa [h8] using congrArg Prod.snd h6

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of coordinates. -/
theorem IsBox.mfderiv_eq (h : IsBox X W Φ J) (hW : IsOpen W) (hq : q ∈ W) :
    (show ℂ × ℂ →L[ℝ] ℝ × Space from mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ q) =
      boxDeriv Φ q := by
  have h1 := (h.contMDiffOn.contMDiffAt (hW.mem_nhds hq)).mdifferentiableAt (by simp)
  rw [boxDeriv, ← mfderiv_eq_fderiv]
  exact mfderiv_prodMk h1.fst h1.snd

/-- **Coordinates are a chart** of the symplectisation. -/
theorem IsBox.exists_openPartialHomeomorph (h : IsBox X W Φ J) (hW : IsOpen W) :
    ∃ Θ : OpenPartialHomeomorph (ℝ × M) (ℂ × ℂ), Θ.source = Φ '' W ∧ Θ.target = W ∧
      ⇑Θ = invFunOn Φ W ∧ ⇑Θ.symm = Φ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ) ∞ Θ Θ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Θ.symm Θ.target := by
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ) ∞ (invFunOn Φ W) (Φ '' W) :=
    fun x hx => (h.contMDiffAt_invFunOn hW hx).contMDiffWithinAt
  let Θ : OpenPartialHomeomorph (ℝ × M) (ℂ × ℂ) :=
    { toFun := invFunOn Φ W
      invFun := Φ
      source := Φ '' W
      target := W
      map_source' := fun x hx => invFunOn_mem hx
      map_target' := fun p hp => mem_image_of_mem Φ hp
      left_inv' := fun x hx => invFunOn_eq hx
      right_inv' := h.injOn.leftInvOn_invFunOn
      open_source := h.isOpen_image hW hW subset_rfl
      open_target := hW
      continuousOn_toFun := h1.continuousOn
      continuousOn_invFun := h.contMDiffOn.continuousOn }
  exact ⟨Θ, rfl, rfl, rfl, rfl, h1, h.contMDiffOn⟩

end EmbeddedContact

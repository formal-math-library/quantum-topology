/-
The path of adjusted frames between two orthonormal frames of contact forms.
-/
import Canon.Lemmas.SeibergWitten.Generic.OwnFrame
import Canon.Lemmas.SeibergWitten.VortexSurface.FrameState
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Paths of adjusted frames

If the frames on the segment between two orthonormal frames of contact forms can be adjusted, they
are a path of orthonormal frames of contact forms.

## Main results

* `EmbeddedContact.Flat.exists_adjustedPath`: the path.
-/

open Set
open SeibergWitten SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {e e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ} {v v' : M → Fin 3 → ℝ}

/-- An orthonormal frame is near itself. -/
theorem isNearFrame_frameState (h : IsReebFrame o he α v) (x : M) :
    IsNearFrame (frameState he e α x) := by
  have h1 : adjust (frameState he e α x) = (v x, fun i j => if i = j then 1 else 0) := by
    rw [h.adjust_frameState he, frameMatrix_self]
    rfl
  have h2 : areaField (curlField e α x) (Manifold.frameMatrix he e x) = v x := by
    rw [h.curlField_eq, frameMatrix_self]
    ext k
    fin_cases k <;> simp [areaField, cross_apply, Matrix.one_apply] <;> rfl
  refine ⟨fun h0 => ?_, ?_, ?_, ?_⟩
  · have h3 := h.dotProduct_self x
    rw [← h2, show areaField (curlField e α x) (Manifold.frameMatrix he e x) = 0 from h0] at h3
    simp at h3
  · change formField e α x ⬝ᵥ curlField e α x ≠ 0
    rw [h.curlField_eq, h.formField_dotProduct]
    exact one_ne_zero
  · rw [h1]
    exact one_half_lt_one.le.trans_eq (Matrix.det_one (n := Fin 3)).symm
  · rw [h1]
    refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg zero_le_two).2 fun i => ?_,
      (pi_norm_le_iff_of_nonneg zero_le_two).2 fun i =>
        (pi_norm_le_iff_of_nonneg zero_le_two).2 fun j => ?_⟩
    · have h3 := Finset.single_le_sum (f := fun i => v x i * v x i)
        (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
      exact (abs_le_one_iff_mul_self_le_one.2 (h3.trans_eq (h.dotProduct_self x))).trans
        one_le_two
    · change ‖if i = j then (1 : ℝ) else 0‖ ≤ 2
      split_ifs <;> norm_num

/-- The path of adjusted frames between two orthonormal frames. -/
theorem exists_adjustedPath (h : IsReebFrame o he α v) (h' : IsReebFrame o he' α' v')
    (hN : ∀ x, ∀ χ ∈ Icc (0 : ℝ) 1, IsNearFrame
      (frameState he e α x + χ • (frameState he e' α' x - frameState he e α x))) :
    ∃ (E : ℝ → Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
      (hE : ∀ s, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (E s) univ)
      (V : ℝ → M → Fin 3 → ℝ), (E 0 = e ∧ V 0 = v) ∧ (E 1 = e' ∧ V 1 = v') ∧
      (∀ s, IsReebFrame o (hE s) (fun x => α x + Real.smoothTransition s • (α' x - α x)) (V s)) ∧
      (∀ s x, (V s x, Manifold.frameMatrix he (E s) x) = adjust (frameState he e α x +
        Real.smoothTransition s • (frameState he e' α' x - frameState he e α x))) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) ∞
        fun p : ℝ × M => adjust (frameState he e α p.2 + Real.smoothTransition p.1 •
          (frameState he e' α' p.2 - frameState he e α p.2)) := by
  let y (s : ℝ) (x : M) := frameState he e α x +
    Real.smoothTransition s • (frameState he e' α' x - frameState he e α x)
  have hy (s : ℝ) (x : M) : IsNearFrame (y s x) :=
    hN x _ ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  let A (s : ℝ) : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
    α + Real.smoothTransition s • (α' - α)
  have hA (s : ℝ) : Manifold.IsSmoothForm (𝓡 3) (A s) :=
    h.isSmoothForm.add ((h'.isSmoothForm.sub h.isSmoothForm).const_smul _)
  have hd (s : ℝ) : Manifold.extDeriv (𝓡 3) (A s) = Manifold.extDeriv (𝓡 3) α +
      Real.smoothTransition s • (Manifold.extDeriv (𝓡 3) α' - Manifold.extDeriv (𝓡 3) α) := by
    have h1 := Manifold.extDeriv_add (h'.isSmoothForm.sub h.isSmoothForm) h.isSmoothForm
    rw [sub_add_cancel] at h1
    rw [Manifold.extDeriv_add h.isSmoothForm ((h'.isSmoothForm.sub h.isSmoothForm).const_smul _),
      Manifold.extDeriv_smul, h1, add_sub_cancel_right]
  have hAy (s : ℝ) (x : M) : (curlField e (A s) x, formField e (A s) x, (y s x).2.2) = y s x := by
    refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun k => ?_) rfl)
    · exact congrArg (fun η => η x ![e (k + 1) x, e (k + 2) x]) (hd s)
    · rfl
  have hys : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) ∞
      fun p : ℝ × M => y p.1 p.2 := by
    have h1 := (contMDiff_frameState he he h.isSmoothForm).comp
      (contMDiff_snd (M := ℝ) (I := 𝓘(ℝ)))
    have h2 := (contMDiff_frameState he he' h'.isSmoothForm).comp
      (contMDiff_snd (M := ℝ) (I := 𝓘(ℝ)))
    exact h1.add ((Real.smoothTransition.contDiff.comp_contMDiff contMDiff_fst).smul (h2.sub h1))
  have hE (s : ℝ) : ∃ hE : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun k x => ∑ j, (adjust (y s x)).2 k j • e j x) univ,
      IsReebFrame o hE (A s) fun x => (adjust (y s x)).1 := by
    have h1 (x : M) : curlField e (A s) x = (y s x).1 := congrArg Prod.fst (hAy s x)
    have h2 (x : M) : formField e (A s) x = (y s x).2.1 := congrArg (fun w => w.2.1) (hAy s x)
    have hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ∞ fun x => (y s x).2.2 := by
      have h3 : ContMDiff (𝓡 3) (𝓘(ℝ).prod (𝓡 3)) ∞ fun x : M => (s, x) :=
        contMDiff_const.prodMk contMDiff_id
      have h4 := hys.comp h3
      have h5 : ContDiff ℝ ∞ fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) => w.2.2 :=
        contDiff_snd.comp contDiff_snd
      exact h5.comp_contMDiff h4
    have h3 := exists_isReebFrame_adjust he h.orientation (hA s) hu
      (fun x => by
        rw [h1]
        exact (hy s x).areaField_ne_zero)
      (fun x => by
        rw [h1, h2]
        exact (hy s x).dotProduct_ne_zero)
      fun x => by
        rw [hAy]
        exact one_half_pos.trans_le (hy s x).half_le_det
    simp only [hAy] at h3
    exact h3
  choose hE hR using hE
  have hy0 (x : M) : adjust (y 0 x) = (v x, Manifold.frameMatrix he e x) := by
    rw [← h.adjust_frameState he]
    simp [y]
  have hy1 (x : M) : adjust (y 1 x) = (v' x, Manifold.frameMatrix he e' x) := by
    rw [← h'.adjust_frameState he]
    simp [y]
  refine ⟨_, hE, fun s x => (adjust (y s x)).1, ⟨funext fun k => funext fun x => ?_, funext fun x =>
    congrArg Prod.fst (hy0 x)⟩, ⟨funext fun k => funext fun x => ?_, funext fun x =>
    congrArg Prod.fst (hy1 x)⟩, hR, fun s x => ?_, fun p => ?_⟩
  · rw [hy0]
    exact Manifold.sum_frameMatrix_smul he e k x
  · rw [hy1]
    exact Manifold.sum_frameMatrix_smul he e' k x
  · have h1 := frameMatrix_eq_of_forall_eq_sum_smul he (x := x)
      (e' := fun k x => ∑ j, (adjust (y s x)).2 k j • e j x) (A := .of (adjust (y s x)).2)
      fun i => rfl
    exact Prod.ext rfl (funext fun i => funext fun j => congrFun (congrFun h1 i) j)
  · exact (contDiffAt_adjust (hy p.1 p.2).areaField_ne_zero
      (hy p.1 p.2).dotProduct_ne_zero).contMDiffAt.comp p (hys p)

end EmbeddedContact.Flat

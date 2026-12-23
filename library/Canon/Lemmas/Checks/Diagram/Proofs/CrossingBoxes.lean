/-
Every plane diagram has boxes about its crossings, so every state has its circles in the plane.
-/
import Canon.Knot.StateSurface.Proofs.Model.Boxes
import Canon.Lemmas.Checks.Diagram.StateCircles

/-!
# Every plane diagram has boxes about its crossings

The boxes that `Checks.PlaneStates.nonempty_homeomorph_numCircles` asks for exist about the
crossings of every plane diagram: `Checks.PlaneStates.exists_isBoxSystem`.  So every state of its
code has its circles in the plane: `Checks.PlaneStates.exists_boxes_circles`.
-/

open Set Diagram SkeinStructure.StateSurface

namespace Checks.PlaneStates

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- **Boxes about the crossings.**  The crossings of a plane diagram lie in disjoint boxes, in which
the diagram consists of the two axes. -/
theorem exists_isBoxSystem (h : P.IsMarking o D comp par) :
    ∃ φ : P.Crossing → ℝ × ℝ → EuclideanSpace ℝ (Fin 2),
      IsBoxSystem D (fun c => D (comp (c, 0)) (par (c, 0))) φ := by
  obtain ⟨W⟩ := nonempty_boxSystem D
  let x : P.Crossing → D.crossings := fun c => ⟨_, h.mem_crossings (c, 0)⟩
  let ψ : P.Crossing → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun c p =>
    crossChart D (x c) (W.overComp (x c)) (W.underComp (x c)) (W.overParam (x c))
      (W.underParam (x c)) (W.sgn (x c)) (W.unit • p)
  have hx : Function.Injective x := fun c c' he =>
    h.bijOn.injOn (mem_univ _) (mem_univ _) (congrArg Subtype.val he)
  have hw : Icc (-1 : ℝ × ℝ) 1 ⊆ wide := by
    rw [show Icc (-1 : ℝ × ℝ) 1 = Icc (-1) 1 ×ˢ Icc (-1) 1 from Icc_prod_eq _ _]
    exact prod_mono (Icc_subset_Icc (by norm_num) (by norm_num))
      (Icc_subset_Icc (by norm_num) (by norm_num))
  have hd : ∀ c p v, fderiv ℝ (ψ c) p v =
      W.unit • (v.1 • deriv (D (W.overComp (x c))) (W.overParam (x c) + W.unit * p.1) +
        (W.sgn (x c) * v.2) • deriv (D (W.underComp (x c)))
          (W.underParam (x c) + W.sgn (x c) * (W.unit * p.2))) := by
    intro c p v
    have h1 : HasFDerivAt (ψ c) _ p := (hasFDerivAt_crossChart D (x c) (W.overComp (x c))
      (W.underComp (x c)) (W.overParam (x c)) (W.underParam (x c)) (W.sgn (x c))
        (W.unit • p)).comp p ((hasFDerivAt_id p).const_smul W.unit)
    rw [h1.fderiv]
    simp [smul_smul, mul_comm, mul_left_comm]
  refine ⟨ψ, ⟨fun c => ?_, fun c => ?_, fun c p hp => ?_, fun c c' hc => ?_, fun c => ?_,
    fun c p hp hm => ?_, fun c i t hi ho => ?_⟩⟩
  · exact ((contDiff_crossChart D _ _ _ _ _ _).of_le (by simp)).comp (contDiff_const_smul W.unit)
  · obtain ⟨κ, hκ, hκ'⟩ := W.antilipschitz
    intro p hp q hq he
    have h1 := hκ' (x c) p (hw hp) q (hw hq)
    change κ * ‖p - q‖ ≤ ‖ψ c p - ψ c q‖ at h1
    rw [he, sub_self, norm_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 hκ))
  · have h1 := W.det_pos (x c) p (hw hp)
    have h2 : planeDet (fderiv ℝ (ψ c) p (1, 0)) (fderiv ℝ (ψ c) p (0, 1)) =
        W.unit * W.unit * planeDet (deriv (D (W.overComp (x c))) (W.overParam (x c) + W.unit * p.1))
          (W.sgn (x c) • deriv (D (W.underComp (x c)))
            (W.underParam (x c) + W.sgn (x c) * (W.unit * p.2))) := by
      simp only [hd, planeDet, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring
    rw [h2]
    exact mul_pos (mul_pos W.unit_pos W.unit_pos) h1
  · exact (W.disjoint (hx.ne hc)).mono (image_mono hw) (image_mono hw)
  · change crossChart D (x c) _ _ _ _ _ (W.unit • 0) = _
    rw [smul_zero, crossChart, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, add_zero,
      W.apply_over, W.apply_under, add_sub_cancel_right]
  · obtain ⟨i, r, hr⟩ := mem_iUnion.1 hm
    exact (W.params (x c) p (hw hp) i r hr).elim (fun h => Or.inr h.1) fun h => Or.inl h.1
  · have h1 : SameParam i (W.overComp (x c)) t (W.overParam (x c)) := by
      by_contra hne
      exact (D.isOver_xor (hi.trans (W.apply_over (x c)).symm) hne).1 ho (W.isOver (x c))
    rw [hd, D.deriv_eq_of_sameParam h1]
    simp only [planeDet, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Prod.fst_zero, mul_zero,
      add_zero, zero_mul]
    ring

/-- **The circles of a state in the plane.**  Let `P` be the code of the plane diagram `D`.  The
crossings of `D` lie in disjoint boxes, in which `D` consists of the two axes, the overcrossing
being horizontal.  For every state `s` the picture in which every crossing is smoothed in its box as
`s` says consists of disjoint simple closed curves, one for every element of `P.Circle s`, and it is
homeomorphic to `P.numCircles s` circles.  The edge of a crossing in the state graph joins the
circles that contain the two arcs there. -/
theorem exists_boxes_circles (h : P.Presents o D) :
    ∃ (x : P.Crossing → EuclideanSpace ℝ (Fin 2))
      (φ : P.Crossing → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)),
      BijOn x univ D.crossings ∧ IsBoxSystem D x φ ∧ ∀ s : P.State,
        (∃ γ : P.Circle s → Circle → EuclideanSpace ℝ (Fin 2), (∀ C, Continuous (γ C)) ∧
          (Function.Injective fun p : P.Circle s × Circle => γ p.1 p.2) ∧
          ⋃ C, range (γ C) = ((⋃ i, range (D i)) \ ⋃ c, φ c '' Icc (-1) 1) ∪
            ⋃ c, φ c '' (segment ℝ (1, 0) (0, if s c then 1 else -1) ∪
              segment ℝ (-1, 0) (0, if s c then -1 else 1)) ∧
          ∀ c, ∃ C₁ C₂, (P.stateGraph s).IsLink c C₁ C₂ ∧
            φ c '' segment ℝ (1, 0) (0, if s c then 1 else -1) ⊆ range (γ C₁) ∧
            φ c '' segment ℝ (-1, 0) (0, if s c then -1 else 1) ⊆ range (γ C₂)) ∧
        Nonempty (Fin (P.numCircles s) × Circle ≃ₜ
          ↥(((⋃ i, range (D i)) \ ⋃ c, φ c '' Icc (-1) 1) ∪
            ⋃ c, φ c '' (segment ℝ (1, 0) (0, if s c then 1 else -1) ∪
              segment ℝ (-1, 0) (0, if s c then -1 else 1)))) := by
  obtain ⟨comp, par, hm⟩ := h
  obtain ⟨φ, hφ⟩ := exists_isBoxSystem hm
  refine ⟨_, φ, hm.bijOn, hφ, fun s => ⟨?_, nonempty_homeomorph_numCircles hm hφ s⟩⟩
  obtain ⟨γ, hγ, hi, hu, hl, -⟩ := exists_stateCircles hm hφ s
  exact ⟨γ, hγ, hi, hu, hl⟩

end Checks.PlaneStates

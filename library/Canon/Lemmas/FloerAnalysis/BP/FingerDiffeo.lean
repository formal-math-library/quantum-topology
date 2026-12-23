/-
Diffeomorphisms between the diagrams of two finger discs.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerDisc

/-!
# Finger discs carried to finger discs

An orientation preserving diffeomorphism that fixes the circles, the basepoints and the further
points of a diagram and takes one finger disc to another is a diffeomorphism of their diagrams.

## Main results

* `FloerAnalysis.BP.IsFingerDisc.areDiffeomorphic_of_fixes`: the statement above.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP.IsFingerDisc

variable {D : PointedDiagram} {R : Set D.Surface} {φ φ' : ℂ → D.Surface} {O O' : Set ℂ}

/-- The images of the lower circles of the diagram of a finger disc. -/
theorem range_lower (h : IsFingerDisc D R φ O) :
    range (range ∘ h.stabilised.lower) =
      insert (range (discCircle φ (-(1 / 2)))) (range (range ∘ D.lower)) := by
  ext A
  simp [Fin.exists_fin_succ, pairData, eq_comm]

/-- The images of the upper circles of the diagram of a finger disc. -/
theorem range_upper (h : IsFingerDisc D R φ O) :
    range (range ∘ h.stabilised.upper) =
      insert (range (discCircle φ (1 / 2))) (range (range ∘ D.upper)) := by
  ext A
  simp [Fin.exists_fin_succ, pairData, eq_comm]

/-- The basepoints of the diagram of a finger disc. -/
theorem range_w (h : IsFingerDisc D R φ O) :
    range h.stabilised.w = insert (φ 0) (range D.w) := by
  simp [pairData, Fin.range_cons]

/-- A diffeomorphism that fixes the diagram and its further points and carries one finger disc to
another is a pointed diffeomorphism of their diagrams. -/
theorem isPointedDiffeomorphism_of_fixes (h : IsFingerDisc D R φ O) (h' : IsFingerDisc D R φ' O')
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface)
    (he : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det)
    (hfix : ∀ x ∈ (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪ R, e x = x)
    (hφ : ∀ z ∈ closedBall (0 : ℂ) 2, e (φ z) = φ' z) :
    h.stabilised.IsPointedDiffeomorphism h'.stabilised e := by
  have himg : ∀ A ⊆ (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪ R,
      e '' A = A := fun A hA => (EqOn.image_eq fun x hx => hfix x (hA hx)).trans (image_id A)
  have hcirc : ∀ c : ℂ, ‖c‖ = 1 / 2 →
      e '' range (discCircle φ c) = range (discCircle φ' c) := fun c hc => by
    rw [range_discCircle, range_discCircle, image_image]
    exact EqOn.image_eq fun z hz => hφ z ((ball_half_subset hc).2.1 hz)
  refine ⟨fun x _ => he x, ?_, ?_, ?_⟩
  · rw [h'.range_lower]
    calc range (fun i => range (e ∘ h.stabilised.lower i))
        = (e '' ·) '' range (range ∘ h.stabilised.lower) := by
          rw [← range_comp]; exact congrArg range (funext fun i => range_comp _ _)
      _ = _ := by
          rw [h.range_lower, image_insert_eq, hcirc _ (by simp), ← range_comp]
          exact congrArg (insert _) (congrArg range (funext fun i =>
            himg _ fun x hx => Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hx⟩)))))
  · rw [h'.range_upper]
    calc range (fun i => range (e ∘ h.stabilised.upper i))
        = (e '' ·) '' range (range ∘ h.stabilised.upper) := by
          rw [← range_comp]; exact congrArg range (funext fun i => range_comp _ _)
      _ = _ := by
          rw [h.range_upper, image_insert_eq, hcirc _ (by simp), ← range_comp]
          exact congrArg (insert _) (congrArg range (funext fun i =>
            himg _ fun x hx => Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨i, hx⟩)))))
  · rw [h.range_w, h'.range_w, image_insert_eq, hφ 0 (mem_closedBall_self zero_le_two),
      himg _ fun x hx => Or.inl (Or.inr hx)]

/-- A diffeomorphism that fixes the diagram and its further points and carries one finger disc to
another is a diffeomorphism of their diagrams. -/
theorem areDiffeomorphic_of_fixes (h : IsFingerDisc D R φ O) (h' : IsFingerDisc D R φ' O')
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface)
    (he : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det)
    (hfix : ∀ x ∈ (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪ R, e x = x)
    (hφ : ∀ z ∈ closedBall (0 : ℂ) 2, e (φ z) = φ' z) :
    PointedDiagram.AreDiffeomorphic h.stabilised h.points h'.stabilised h'.points := by
  refine ⟨e, h.isPointedDiffeomorphism_of_fixes h' e he hfix hφ, ?_⟩
  have himg : e '' R = R := (EqOn.image_eq fun x hx => hfix x (Or.inr hx)).trans (image_id R)
  rw [points, points, image_union, himg, image_insert_eq,
    image_singleton, hφ 1 (by simp), hφ (-1) (by simp)]

/-- The two circles miss the marked points of the diagram of a finger disc. -/
theorem disjoint_range_marked (h : IsFingerDisc D R φ O) {c : ℂ}
    (hc : c = 1 / 2 ∨ c = -(1 / 2)) :
    Disjoint (range (discCircle φ c)) (range h.stabilised.w ∪ h.points) := by
  have hc' : ‖c‖ = 1 / 2 := by rcases hc with rfl | rfl <;> simp
  have hne : ∀ z ∈ closedBall (0 : ℂ) 2, z ∉ sphere c 1 → φ z ∉ range (discCircle φ c) := by
    intro z hz hzc
    rw [range_discCircle]
    rintro ⟨z', hz', he⟩
    obtain rfl := h.isDisc.injOn (h.subset ((ball_half_subset hc').2.1 hz')) (h.subset hz) he
    exact hzc hz'
  rw [disjoint_right]
  rintro x (hx | (rfl | rfl) | hx)
  · rw [h.range_w] at hx
    rcases hx with rfl | hx
    · exact h.centre_notMem_range hc'
    · exact disjoint_right.1 (h.disjoint_range hc') (Or.inl (Or.inr hx))
  · exact hne 1 (by simp)
      (by rcases hc with rfl | rfl <;> norm_num [Metric.mem_sphere, dist_eq_norm])
  · exact hne (-1) (by simp)
      (by rcases hc with rfl | rfl <;> norm_num [Metric.mem_sphere, dist_eq_norm])
  · exact disjoint_right.1 (h.disjoint_range hc') (Or.inr hx)

end FloerAnalysis.BP.IsFingerDisc

end

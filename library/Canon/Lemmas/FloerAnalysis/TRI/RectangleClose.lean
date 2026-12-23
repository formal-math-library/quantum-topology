/-
Close rectangles have one class.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CloseHomotopy
import Canon.Lemmas.FloerAnalysis.TRI.PolygonClass
import Canon.Lemmas.FloerAnalysis.TRI.RectangleClass

/-!
# Close rectangles

Two rectangles with the same left heights that are close at every point are homotopic through
such rectangles, so they have one class.

## Main results

* `FloerAnalysis.rectangleClassAt_eq_of_close`: close rectangles have one class.
-/

noncomputable section

open Complex Metric Set HeegaardFloer FloerAnalysis.CloseMaps
open scoped Topology

namespace FloerAnalysis

variable {X : Type*} [TopologicalSpace X] {Ta Tb Tc Td : Set X} {x y z v : X} {l m : ℝ}
  {u u' : C(closedBall (0 : ℂ) 1, X)}

/-- The four closed edges of the rectangle with left heights `l` and `m`, in the order of `Ta`,
`Tb`, `Tc`, `Td`. -/
def rectangleEdge (l m : ℝ) : Fin 4 → Set (closedBall (0 : ℂ) 1) :=
  ![{ζ | ‖(ζ : ℂ)‖ = 1 ∧ 0 ≤ (ζ : ℂ).re},
    {ζ | ‖(ζ : ℂ)‖ = 1 ∧ (ζ : ℂ).re ≤ 0 ∧ (ζ : ℂ).im ≤ l},
    {ζ | ‖(ζ : ℂ)‖ = 1 ∧ (ζ : ℂ).re ≤ 0 ∧ l ≤ (ζ : ℂ).im ∧ (ζ : ℂ).im ≤ m},
    {ζ | ‖(ζ : ℂ)‖ = 1 ∧ (ζ : ℂ).re ≤ 0 ∧ m ≤ (ζ : ℂ).im}]

omit [TopologicalSpace X] in
/-- At the four vertices the boundary condition is one point. -/
theorem subsingleton_rectangleBoundary {ζ : closedBall (0 : ℂ) 1} (hn : ‖(ζ : ℂ)‖ = 1)
    (h : (ζ : ℂ).re = 0 ∨ ((ζ : ℂ).re ≤ 0 ∧ ((ζ : ℂ).im = l ∨ (ζ : ℂ).im = m))) :
    (rectangleBoundary l m Ta Tb Tc Td x y z v ζ).Subsingleton := by
  intro P hP P' hP'
  obtain hr | ⟨hr, hi | hi⟩ := h
  · obtain ⟨e, -⟩ | ⟨e, -⟩ := eq_neg_I_or_eq_I hn hr
    · rw [hP.1 e, hP'.1 e]
    · rw [hP.2.2.2.1 e, hP'.2.2.2.1 e]
  · rw [hP.2.1 hr hi, hP'.2.1 hr hi]
  · rw [hP.2.2.1 hr hi, hP'.2.2.1 hr hi]

/-- Close rectangles with the same heights have one class. -/
theorem rectangleClassAt_eq_of_close {N : Set (X × X)}
    (hN : JoinsCloseMaps ![Ta, Tb, Tc, Td] N) (hlm : -1 < l ∧ l < m ∧ m < 1)
    (hu : BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v) u)
    (hu' : BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v) u')
    (h : ∀ ζ, (u ζ, u' ζ) ∈ N) :
    rectangleClassAt hlm u hu = rectangleClassAt hlm u' hu' := by
  obtain ⟨hl, hlm', hm⟩ := id hlm
  refine rectangleClassAt_eq_of_homotopicWith hlm hu hu' ?_
  refine hN.homotopicWith (rectangleEdge l m) (fun i => ?_) (fun i ζ hζ => ?_) (fun ζ hn => ?_)
    (fun i ζ hζ p hp => ?_) (fun ζ hn => ?_) (fun i j hij ζ hζ => ?_) hu hu' h
  · have hn : Continuous fun ζ : closedBall (0 : ℂ) 1 => ‖(ζ : ℂ)‖ := by fun_prop
    have hr : Continuous fun ζ : closedBall (0 : ℂ) 1 => (ζ : ℂ).re := by fun_prop
    have him : Continuous fun ζ : closedBall (0 : ℂ) 1 => (ζ : ℂ).im := by fun_prop
    have hA := isClosed_eq hn (continuous_const (y := (1 : ℝ)))
    have hR := isClosed_le hr (continuous_const (y := (0 : ℝ)))
    fin_cases i
    · exact hA.inter (isClosed_le continuous_const hr)
    · exact hA.inter (hR.inter (isClosed_le him continuous_const))
    · exact hA.inter (hR.inter
        ((isClosed_le continuous_const him).inter (isClosed_le him continuous_const)))
    · exact hA.inter (hR.inter (isClosed_le continuous_const him))
  · fin_cases i <;> exact hζ.1
  · rcases le_total 0 (ζ : ℂ).re with hr | hr
    · exact ⟨0, hn, hr⟩
    · rcases le_total (ζ : ℂ).im l with hi | hi
      · exact ⟨1, hn, hr, hi⟩
      · rcases le_total (ζ : ℂ).im m with hi' | hi'
        · exact ⟨2, hn, hr, hi, hi'⟩
        · exact ⟨3, hn, hr, hi'⟩
  · obtain ⟨-, -, -, -, h5, h6, h7, h8⟩ := hp
    fin_cases i
    · exact h5 hζ.2
    · exact h6 hζ.2.1 hζ.2.2
    · exact h7 hζ.2.1 hζ.2.2.1 hζ.2.2.2
    · exact h8 hζ.2.1 hζ.2.2
  · by_cases hd : (ζ : ℂ).re = 0 ∨ ((ζ : ℂ).re ≤ 0 ∧ ((ζ : ℂ).im = l ∨ (ζ : ℂ).im = m))
    · exact Or.inl (subsingleton_rectangleBoundary hn hd)
    refine Or.inr ?_
    simp only [not_or, not_and] at hd
    obtain ⟨hr, hi⟩ := hd
    have hne : (ζ : ℂ) ≠ -I ∧ (ζ : ℂ) ≠ I :=
      ⟨fun e => hr (by simp [e]), fun e => hr (by simp [e])⟩
    rcases lt_or_gt_of_ne hr with hr' | hr'
    · obtain ⟨h1, h2⟩ := hi hr'.le
      have hh : ¬ 0 ≤ (ζ : ℂ).re := not_le.2 hr'
      rcases lt_or_gt_of_ne h1 with g1 | g1
      · exact ⟨1, ⟨hn, hr'.le, g1.le⟩, fun p hp => ⟨fun e => absurd e hne.1,
          fun _ e => absurd e h1, fun _ e => absurd e h2, fun e => absurd e hne.2,
          fun e => absurd e hh, fun _ _ => hp, fun _ e => absurd e (not_le.2 g1),
          fun _ e => absurd e (by linarith)⟩⟩
      · rcases lt_or_gt_of_ne h2 with g2 | g2
        · exact ⟨2, ⟨hn, hr'.le, g1.le, g2.le⟩, fun p hp => ⟨fun e => absurd e hne.1,
            fun _ e => absurd e h1, fun _ e => absurd e h2, fun e => absurd e hne.2,
            fun e => absurd e hh, fun _ e => absurd e (not_le.2 g1), fun _ _ _ => hp,
            fun _ e => absurd e (not_le.2 g2)⟩⟩
        · exact ⟨3, ⟨hn, hr'.le, g2.le⟩, fun p hp => ⟨fun e => absurd e hne.1,
            fun _ e => absurd e h1, fun _ e => absurd e h2, fun e => absurd e hne.2,
            fun e => absurd e hh, fun _ e => absurd e (not_le.2 g1),
            fun _ _ e => absurd e (not_le.2 g2), fun _ _ => hp⟩⟩
    · have hh : ¬ (ζ : ℂ).re ≤ 0 := not_le.2 hr'
      exact ⟨0, ⟨hn, hr'.le⟩, fun p hp => ⟨fun e => absurd e hne.1, fun e => absurd e hh,
        fun e => absurd e hh, fun e => absurd e hne.2, fun _ => hp, fun e => absurd e hh,
        fun e => absurd e hh, fun e => absurd e hh⟩⟩
  · obtain ⟨hi, hj⟩ := hζ
    refine subsingleton_rectangleBoundary ?_ ?_
    · fin_cases i <;> exact hi.1
    · fin_cases i <;> fin_cases j <;> simp [rectangleEdge] at hi hj hij ⊢ <;>
        first
          | exact Or.inl (le_antisymm hi.2.1 hj.2)
          | exact Or.inl (le_antisymm hj.2.1 hi.2)
          | exact Or.inr ⟨hi.2.1, Or.inl (le_antisymm hi.2.2 hj.2.2.1)⟩
          | exact Or.inr ⟨hi.2.1, Or.inl (le_antisymm hj.2.2 hi.2.2.1)⟩
          | exact Or.inr ⟨hi.2.1, Or.inr (le_antisymm hi.2.2.2 hj.2.2)⟩
          | exact Or.inr ⟨hi.2.1, Or.inr (le_antisymm hj.2.2.2 hi.2.2)⟩
          | linarith [hi.2.2, hj.2.2]

end FloerAnalysis

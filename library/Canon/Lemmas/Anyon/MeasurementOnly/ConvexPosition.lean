/-
Four points of the plane in convex position and their places.
-/
import Canon.Lemmas.FurtherTheory.ConvexArrangement

/-!
# Four points in convex position

Four labelled points of the plane are in convex position exactly when they carry an arrangement, and
then they carry only one: the points determine their places in the row.

## Main result

* `Anyon.existsUnique_convexArrangement_iff`
-/

namespace Anyon

/-- Four points in convex position are numbered counterclockwise in one way only, once the number
of the third point is given. -/
theorem place_eq_of_counterclockwise (e : ConvexArrangement) {σ : Equiv.Perm (Fin 4)}
    (h2 : σ 2 = 1) (hσ : ∀ i j k, σ i < σ j → σ j < σ k →
      0 < turn (e.point i) (e.point j) (e.point k)) : e.place = σ := by
  have key : ∀ ρ : Equiv.Perm (Fin 4), ρ 1 = 1 → (∀ i j k, i < j → j < k →
      ρ i < ρ j ∧ ρ j < ρ k ∨ ρ j < ρ k ∧ ρ k < ρ i ∨ ρ k < ρ i ∧ ρ i < ρ j) → ρ = 1 := by decide
  have h1 := key (σ.symm.trans e.place)
    (by rw [Equiv.trans_apply, σ.symm_apply_eq.2 h2.symm, e.place_two]) fun i j k hij hjk => ?_
  · exact Equiv.ext fun i => by simpa using DFunLike.congr_fun h1 (σ i)
  · have h3 := hσ (σ.symm i) (σ.symm j) (σ.symm k) (by simpa using hij) (by simpa using hjk)
    have hn {a b : Fin 4} (h : a < b) : (σ.symm.trans e.place) a ≠ (σ.symm.trans e.place) b :=
      fun h' => h.ne ((σ.symm.trans e.place).injective h')
    have h4 {a b c : Fin 4} (hab : (σ.symm.trans e.place) a < (σ.symm.trans e.place) b)
        (hbc : (σ.symm.trans e.place) b < (σ.symm.trans e.place) c) :=
      e.counterclockwise _ _ _ hab hbc
    rcases (hn hij).lt_or_gt with h5 | h5 <;> rcases (hn hjk).lt_or_gt with h6 | h6 <;>
      rcases (hn (hij.trans hjk)).lt_or_gt with h7 | h7
    · exact .inl ⟨h5, h6⟩
    · exact .inl ⟨h5, h6⟩
    · have := h4 h7 h6
      simp only [turn] at h3 this
      linarith
    · exact .inr (.inr ⟨h7, h5⟩)
    · have := h4 h5 h7
      simp only [turn] at h3 this
      linarith
    · exact .inr (.inl ⟨h6, h7⟩)
    · exact absurd (h6.trans h5) h7.asymm
    · have := h4 h6 h5
      simp only [turn] at h3 this
      linarith

/-- **Convex position.**  Four labelled points of the plane carry exactly one arrangement if they
are in convex position, and none otherwise. -/
theorem existsUnique_convexArrangement_iff (q : Fin 4 → ℂ) :
    (∃! e : ConvexArrangement, e.point = q) ↔ ConvexIndependent ℝ q := by
  refine ⟨fun ⟨e, he, _⟩ => he ▸ e.convexIndependent, fun h => ?_⟩
  obtain ⟨σ, h2, hσ⟩ := FurtherTheory.exists_counterclockwise_order h
  refine ⟨FurtherTheory.arrangementOfOrder σ h2 q hσ, rfl, ?_⟩
  rintro e rfl
  have h1 := place_eq_of_counterclockwise e h2 hσ
  obtain ⟨ρ, _, p, _, _⟩ := e
  subst h1
  rfl

end Anyon

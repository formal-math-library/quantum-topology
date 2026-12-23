/-
The arcs into which a surface cuts a knot are told apart by their ends and by their points.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlaced

/-!
# Arcs of a knot between crossings

An interval of angles is an arc of a knot in a set when the knot is in the set on the open
interval and not at its ends.  Two arcs in one set with a common interior point differ by whole
turns, hence so do two with the same first or with the same last point.

## Main definitions and results

* `FloerAnalysis.BP.IsArcIn K W θ θ'`: arcs.
* `FloerAnalysis.BP.IsArcIn.eq_turn_of_meet`, `.eq_turn_of_left`, `.eq_turn_of_right`.
* `FloerAnalysis.BP.IsArcPlaced.isArcIn`: the lower and the upper arcs are arcs.
-/

noncomputable section

open Set Function
open scoped Real

namespace FloerAnalysis.BP

open Canon MOV

/-- The angles `θ < θ'` bound an arc of `K` in `W`. -/
def IsArcIn {X : Type*} (K : Circle → X) (W : Set X) (θ θ' : ℝ) : Prop :=
  θ < θ' ∧ (∀ s ∈ Ioo θ θ', K (Circle.exp s) ∈ W) ∧ K (Circle.exp θ) ∉ W ∧ K (Circle.exp θ') ∉ W

namespace IsArcIn

variable {X : Type*} {K : Circle → X} {W : Set X} {θ θ' φ φ' : ℝ}

/-- Whole turns do not move a point. -/
theorem apply_add_turn (K : Circle → X) (s : ℝ) (m : ℤ) :
    K (Circle.exp (s + m * (2 * π))) = K (Circle.exp s) :=
  congrArg K (Circle.exp_eq_exp.2 ⟨m, rfl⟩)

/-- Two arcs with a common interior point differ by whole turns. -/
theorem eq_turn_of_meet (hK : Injective K) (h : IsArcIn K W θ θ') (h' : IsArcIn K W φ φ') {s u : ℝ}
    (hs : s ∈ Ioo θ θ') (hu : u ∈ Ioo φ φ') (he : K (Circle.exp u) = K (Circle.exp s)) :
    ∃ m : ℤ, φ = θ + m * (2 * π) ∧ φ' = θ' + m * (2 * π) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hK he)
  have hout : ∀ x, K (Circle.exp x) ∉ W →
      (x ∉ Ioo φ φ' ∧ x - m * (2 * π) ∉ Ioo θ θ') := fun x hx => by
    refine ⟨fun hm' => hx (h'.2.1 x hm'), fun hm' => hx ?_⟩
    have := h.2.1 _ hm'
    rwa [← apply_add_turn K _ m, sub_add_cancel] at this
  have hshift : ∀ x, K (Circle.exp x) ∉ W → K (Circle.exp (x + m * (2 * π))) ∉ W := fun x hx => by
    rwa [apply_add_turn K]
  obtain ⟨a1, -⟩ := hout _ (hshift θ h.2.2.1)
  obtain ⟨a2, -⟩ := hout _ (hshift θ' h.2.2.2)
  obtain ⟨-, a3⟩ := hout φ h'.2.2.1
  obtain ⟨-, a4⟩ := hout φ' h'.2.2.2
  simp only [mem_Ioo, not_and, not_lt] at a1 a2 a3 a4
  refine ⟨m, ?_, ?_⟩
  · rcases lt_trichotomy φ (θ + m * (2 * π)) with hlt | heq | hgt
    · linarith [a1 hlt, hu.1, hu.2, hs.1, hs.2]
    · exact heq
    · linarith [a3 (by linarith), hu.1, hu.2, hs.1, hs.2]
  · rcases lt_trichotomy φ' (θ' + m * (2 * π)) with hlt | heq | hgt
    · linarith [a4 (by linarith [hu.1, hu.2, hs.1, hs.2]), hu.1, hu.2, hs.1, hs.2]
    · exact heq
    · linarith [a2 (by linarith [hu.1, hu.2, hs.1, hs.2]), hu.1, hu.2, hs.1, hs.2]

/-- Two arcs with the same first point differ by whole turns. -/
theorem eq_turn_of_left (hK : Injective K) (h : IsArcIn K W θ θ') (h' : IsArcIn K W φ φ')
    (he : K (Circle.exp φ) = K (Circle.exp θ)) :
    ∃ m : ℤ, φ = θ + m * (2 * π) ∧ φ' = θ' + m * (2 * π) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hK he)
  set δ := min (θ' - θ) (φ' - φ) / 2 with hδ
  have hpos : 0 < δ := half_pos (lt_min (sub_pos.2 h.1) (sub_pos.2 h'.1))
  have h1 := min_le_left (θ' - θ) (φ' - φ)
  have h2 := min_le_right (θ' - θ) (φ' - φ)
  refine eq_turn_of_meet hK h h' (s := θ + δ) (u := φ + δ) ⟨by linarith, by linarith [h.1]⟩
    ⟨by linarith, by linarith [h'.1]⟩ ?_
  rw [hm, add_right_comm, apply_add_turn K]

/-- Two arcs with the same last point differ by whole turns. -/
theorem eq_turn_of_right (hK : Injective K) (h : IsArcIn K W θ θ') (h' : IsArcIn K W φ φ')
    (he : K (Circle.exp φ') = K (Circle.exp θ')) :
    ∃ m : ℤ, φ = θ + m * (2 * π) ∧ φ' = θ' + m * (2 * π) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hK he)
  set δ := min (θ' - θ) (φ' - φ) / 2 with hδ
  have hpos : 0 < δ := half_pos (lt_min (sub_pos.2 h.1) (sub_pos.2 h'.1))
  have h1 := min_le_left (θ' - θ) (φ' - φ)
  have h2 := min_le_right (θ' - θ) (φ' - φ)
  refine eq_turn_of_meet hK h h' (s := θ' - δ) (u := φ' - δ) ⟨by linarith [h.1], by linarith⟩
    ⟨by linarith [h'.1], by linarith⟩ ?_
  rw [hm, add_sub_right_comm, apply_add_turn K]

end IsArcIn

namespace IsArcPlaced

variable {M : ClosedOrientedManifold 3} {D : PointedDiagram} {z : Set D.Surface}
  {K : Circle → M.carrier} {U : Set M.carrier} {e : D.Surface → M.carrier}

/-- The points of the surface are in the closed side, not in the side. -/
theorem mem_closure_diff (h : IsArcPlaced D z K U e) (x : D.Surface) : e x ∈ closure U \ U := by
  have hx : e x ∈ frontier U := h.range_eq ▸ mem_range_self x
  rwa [frontier, (isOpen_of_isSide h.isSide).interior_eq] at hx

/-- An interval in the side between marked points is an arc in the side. -/
theorem isArcIn (h : IsArcPlaced D z K U e) {θ θ' : ℝ} (hlt : θ < θ') {p q : D.Surface}
    (hp : K (Circle.exp θ) = e p) (hq : K (Circle.exp θ') = e q)
    (hopen : ∀ s ∈ Ioo θ θ', K (Circle.exp s) ∈ U) : IsArcIn K U θ θ' :=
  ⟨hlt, hopen, hp ▸ (h.mem_closure_diff p).2, hq ▸ (h.mem_closure_diff q).2⟩

/-- An interval outside the closed side between marked points is an arc there. -/
theorem isArcIn_compl (h : IsArcPlaced D z K U e) {θ θ' : ℝ} (hlt : θ < θ') {p q : D.Surface}
    (hp : K (Circle.exp θ) = e p) (hq : K (Circle.exp θ') = e q)
    (hopen : ∀ s ∈ Ioo θ θ', K (Circle.exp s) ∉ closure U) : IsArcIn K (closure U)ᶜ θ θ' :=
  ⟨hlt, hopen, fun hm => hm (hp ▸ (h.mem_closure_diff p).1),
    fun hm => hm (hq ▸ (h.mem_closure_diff q).1)⟩

end IsArcPlaced

end FloerAnalysis.BP

end

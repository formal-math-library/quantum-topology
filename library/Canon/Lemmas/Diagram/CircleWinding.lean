/-
The signed number of times that a state circle of a planar code is crossed by a walk of faces.
-/
import Canon.Diagram.Circle
import Canon.Lemmas.Diagram.MergeSplit
import Canon.Lemmas.Diagram.PlanarityCriterion

/-!
# Windings of the circles of a state

Let `χ` be a checkerboard colouring of a planar code `D : Diagram.PD`, given on darts as the
colour of the face on the right of the arc that leaves at the dart.  Every arc has exactly one
end `d` with `χ d = true`, and directing it away from that end directs every circle of every
state coherently.  For an integer function `u` on darts with `u (edge d) = -u d`, recording the
signed crossings of a walk of faces with the arcs, the *signed crossing number* of the walk with
a circle `C` of a state is the sum of `u d` over the darts `d` of `C` with `χ d = true`.

* `Diagram.PD.IsPlanar.exists_circle_side`: the circle bounds: there is a function on faces with
  values in `[0, 1]` which jumps by one across the arcs of the circle, in the coherent direction,
  and does not jump across the other arcs.
* `Diagram.PD.sum_arcWeight`: the same numbers as sums of weights on the arcs.
-/

namespace Diagram

namespace PD

variable {D : PD}

/-- The signed crossing number of the walk recorded by `u` with the circle `C` of the state `s`,
the circle being directed by the colouring `χ`. -/
def crossingNumber (D : PD) (χ : D.Dart → Bool) (u : D.Dart → ℤ) (s : D.State) (C : D.Circle s) :
    ℤ :=
  ∑ d, if D.dartCircle s d = C ∧ χ d = true then u d else 0

/-- **A circle of a state of a planar code has two sides.**  There is a function on the faces
with values in `[0, 1]` whose jump across an arc of the circle is one, in the direction given by
the checkerboard colouring, and which does not jump across the other arcs. -/
theorem IsPlanar.exists_circle_side (hD : D.IsPlanar) {χ : D.Dart → Bool}
    (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d) (s : D.State)
    (C : D.Circle s) :
    ∃ g : D.Dart → ℚ, (∀ d, g (D.rot (D.edge d)) = g d) ∧ (∀ d, 0 ≤ g d ∧ g d ≤ 1) ∧
      ∀ d, g d - g (D.edge d) =
        if D.dartCircle s d = C then (if χ d = true then 1 else -1) else 0 := by
  set z : D.Dart → ℤ := fun d =>
    if D.dartCircle s d = C then (if χ d = true then 1 else -1) else 0 with hz
  have hze : ∀ d, z (D.edge d) = -z d := by
    intro d
    simp only [hz, D.dartCircle_edge s d, h2 d]
    split_ifs <;> simp_all
  have hzs : ∀ d, z (D.smooth s d) = -z d := by
    intro d
    simp only [hz, D.dartCircle_smooth s d, D.checkerboard_smooth h1 h2 s d]
    split_ifs <;> simp_all
  have hzc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0 := by
    intro c
    have hinv : Function.Involutive fun i : ZMod 4 => (D.smooth s (c, i)).2 := by
      intro i
      have h := D.smooth_involutive s (c, i)
      have hc : D.smooth s (c, i) = (c, (D.smooth s (c, i)).2) :=
        Prod.ext (D.smooth_fst s (c, i)) rfl
      rw [hc] at h
      exact congrArg Prod.snd h
    have hneg : ∀ i : ZMod 4, z (c, (D.smooth s (c, i)).2) = -z (c, i) := by
      intro i
      rw [← hzs (c, i)]
      exact congrArg z (Prod.ext (D.smooth_fst s (c, i)).symm rfl)
    have h := Equiv.sum_comp hinv.toPerm fun i : ZMod 4 => z (c, i)
    simp only [Function.Involutive.coe_toPerm, hneg, Finset.sum_neg_distrib] at h
    linarith
  obtain ⟨g₀, hg₀, hjump⟩ := hD.exists_flow_potential z hze hzc
  by_cases hC : ∃ d, D.dartCircle s d = C
  swap
  · refine ⟨fun _ => 0, fun _ => rfl, fun _ => ⟨le_refl _, zero_le_one⟩, fun d => ?_⟩
    rw [if_neg fun h => hC ⟨d, h⟩, sub_self]
  obtain ⟨d₀, hd₀⟩ := hC
  -- the larger of the values on the two sides is the same along the circle
  set hi : D.Dart → ℚ := fun d => max (g₀ d) (g₀ (D.edge d)) with hhi
  have hhi_edge : ∀ d, hi (D.edge d) = hi d := by
    intro d
    simp only [hhi, D.edge_edge, max_comm]
  have hface : ∀ d, g₀ (D.rot d) = g₀ (D.edge d) := by
    intro d
    have h := hg₀ (D.edge d)
    rwa [D.edge_edge] at h
  have hval : ∀ d, D.dartCircle s d = C →
      hi d = if χ d = true then g₀ d else g₀ (D.edge d) := by
    intro d hd
    have h := hjump d
    simp only [hz, if_pos hd] at h
    simp only [hhi]
    by_cases hχ : χ d = true
    · rw [if_pos hχ] at h ⊢
      push_cast at h
      exact max_eq_left (by linarith)
    · rw [if_neg hχ] at h ⊢
      push_cast at h
      exact max_eq_right (by linarith)
  have hhi_rot : ∀ a, D.dartCircle s a = C → D.smooth s a = D.rot a → hi (D.rot a) = hi a := by
    intro a ha hsm
    have hra : D.dartCircle s (D.rot a) = C := by rw [← hsm, D.dartCircle_smooth]; exact ha
    have hχ : χ (D.rot a) = !χ a := by rw [← hsm]; exact D.checkerboard_smooth h1 h2 s a
    have ja := hjump a
    have jb := hjump (D.rot a)
    simp only [hz, if_pos ha] at ja
    simp only [hz, if_pos hra, hχ] at jb
    rw [hface a] at jb
    rw [hval a ha, hval _ hra, hχ, hface a]
    cases hb : χ a
    · simp
    · simp only [hb, Bool.not_true, Bool.false_eq_true, if_false, if_true] at ja jb ⊢
      push_cast at ja jb
      linarith
  have hhi_smooth : ∀ d, D.dartCircle s d = C → hi (D.smooth s d) = hi d := by
    intro d hd
    rcases D.smooth_eq_rot_or s d with h | h
    · rw [h]
      exact hhi_rot d hd h
    · have hb : D.dartCircle s (D.smooth s d) = C := (D.dartCircle_smooth s d).trans hd
      have h' := hhi_rot _ hb (by rw [D.smooth_involutive s d, h])
      rw [h] at h'
      exact h'.symm
  have hconst : ∀ d, D.dartCircle s d = C → hi d = hi d₀ := by
    intro d hd
    have hrel : StateCircles.circleSetoid D.edge (D.smooth s) d₀ d :=
      (D.dartCircle_eq_iff_circleSetoid s d₀ d).1 (hd₀.trans hd.symm)
    let inv : D.Dart → Option ℚ := fun x => if D.dartCircle s x = C then some (hi x) else none
    have key : ∀ x y, StateCircles.circleSetoid D.edge (D.smooth s) x y → inv x = inv y := by
      intro x y hxy
      induction hxy with
      | rel a b hab =>
        rcases hab with rfl | rfl
        · simp only [inv, D.dartCircle_edge, hhi_edge]
        · simp only [inv, D.dartCircle_smooth]
          by_cases ha : D.dartCircle s a = C
          · simp only [if_pos ha, hhi_smooth a ha]
          · simp only [if_neg ha]
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih'
    have h := key d₀ d hrel
    simp only [inv, if_pos hd, if_pos hd₀, Option.some.injEq] at h
    exact h.symm
  refine ⟨fun d => min (max (g₀ d - (hi d₀ - 1)) 0) 1, fun d => ?_, fun d => ⟨?_, ?_⟩, fun d => ?_⟩
  · simp only [hg₀ d]
  · exact le_min (le_max_right _ _) zero_le_one
  · exact min_le_right _ _
  · have h := hjump d
    by_cases hd : D.dartCircle s d = C
    · have hv := hval d hd
      rw [hconst d hd] at hv
      simp only [hz, if_pos hd] at h ⊢
      by_cases hχ : χ d = true
      · rw [if_pos hχ] at h hv ⊢
        push_cast at h
        rw [hv, show g₀ d - (g₀ d - 1) = 1 by ring,
          show g₀ (D.edge d) - (g₀ d - 1) = 0 by linarith]
        norm_num
      · rw [if_neg hχ] at h hv ⊢
        push_cast at h
        rw [hv, show g₀ (D.edge d) - (g₀ (D.edge d) - 1) = 1 by ring,
          show g₀ d - (g₀ (D.edge d) - 1) = 0 by linarith]
        norm_num
    · simp only [hz, if_neg hd] at h ⊢
      push_cast at h
      rw [show g₀ d = g₀ (D.edge d) by linarith, sub_self]

/-- The weights of the arcs: an arc between crossings gets the value of `u` at its end of colour
`true`, and the component without crossings `l` gets the weight `w l`. -/
def arcWeight (D : PD) (χ : D.Dart → Bool) (u : D.Dart → ℤ) (w : Fin D.loops → ℤ) : D.Edge → ℤ
  | Sum.inl q => ∑ d, if Quotient.mk D.edgeSetoid d = q ∧ χ d = true then u d else 0
  | Sum.inr l => w l

/-- The weight of the arc at a dart of colour `true` is the value there. -/
theorem arcWeight_edgeOf {χ : D.Dart → Bool} (h2 : ∀ d, χ (D.edge d) = !χ d) (u : D.Dart → ℤ)
    (w : Fin D.loops → ℤ) (d : D.Dart) :
    D.arcWeight χ u w (D.edgeOf d) = if χ d = true then u d else u (D.edge d) := by
  have hq : ∀ x, Quotient.mk D.edgeSetoid x = Quotient.mk D.edgeSetoid d ↔
      x = d ∨ x = D.edge d := by
    intro x
    rw [Quotient.eq, D.edgeSetoid_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, D.edge_edge])
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, D.edge_edge])
  simp only [arcWeight, edgeOf]
  rw [← Finset.sum_filter]
  by_cases hd : χ d = true
  · rw [if_pos hd]
    refine (Finset.sum_congr ?_ fun _ _ => rfl).trans (Finset.sum_singleton u d)
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hq]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact h
      · rw [h, h2, hd] at hx; exact absurd hx (by decide)
    · rintro rfl
      exact ⟨Or.inl rfl, hd⟩
  · rw [if_neg hd]
    refine (Finset.sum_congr ?_ fun _ _ => rfl).trans (Finset.sum_singleton u (D.edge d))
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hq]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact absurd (h ▸ hx) hd
      · exact h
    · rintro rfl
      exact ⟨Or.inr rfl, by rw [h2]; simpa using hd⟩

/-- The weights of the arcs of a circle add up to the signed crossing number when the circle
passes through a crossing, and to the weight of the component otherwise. -/
theorem sum_arcWeight (χ : D.Dart → Bool) (u : D.Dart → ℤ) (w : Fin D.loops → ℤ) (s : D.State)
    (C : D.Circle s) :
    (∑ a, if D.circleOf s a = C then D.arcWeight χ u w a else 0) =
      D.crossingNumber χ u s C +
        ∑ l, if D.loopCircle s l = C then w l else 0 := by
  classical
  refine (Fintype.sum_sum_type (α₁ := Quotient D.edgeSetoid) (α₂ := Fin D.loops)
    fun a => if D.circleOf s a = C then D.arcWeight χ u w a else 0).trans ?_
  refine congrArg₂ (· + ·) ?_ rfl
  have h : ∀ q : Quotient D.edgeSetoid,
      (if D.circleOf s (Sum.inl q) = C then D.arcWeight χ u w (Sum.inl q) else 0) =
        ∑ d, if Quotient.mk D.edgeSetoid d = q then
          (if D.dartCircle s d = C ∧ χ d = true then u d else 0) else 0 := by
    intro q
    by_cases hC : D.circleOf s (Sum.inl q) = C
    · rw [if_pos hC]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hdq : Quotient.mk D.edgeSetoid d = q
      · have hd : D.dartCircle s d = C := by rw [← hC, ← hdq]; rfl
        simp [hdq, hd]
      · simp [hdq]
    · rw [if_neg hC]
      refine (Finset.sum_eq_zero fun d _ => ?_).symm
      by_cases hdq : Quotient.mk D.edgeSetoid d = q
      · rw [if_pos hdq, if_neg]
        rintro ⟨h, -⟩
        exact hC (by rw [← hdq]; exact h)
      · rw [if_neg hdq]
  rw [Finset.sum_congr rfl fun q _ => h q, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp

end PD

end Diagram

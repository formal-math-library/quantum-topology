/-
The arcs of the strips over chords of the link.
-/
import Canon.KnotContact.LinkWord
import Canon.Lemmas.KnotContact.LinkStripDisc
import Canon.Lemmas.KnotContact.UnknotTorus

/-!
# Arcs of the strips over chords

The strip over a chord has the two rays from the origin as arcs, at the two ends of the chord.

* `ContactCurves.EnhancedKCH.hasArcClass_trivialStrip`: at an end on the torus the class of
  the arc is trivial.
-/

noncomputable section

namespace ContactCurves.EnhancedKCH

open KnotContact KnotContact.LinkDiscSanity
open scoped Topology
open Filter

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {N : ℝ → Space}
  {coord : LinkChord K p → Bool → ℝ × ℝ}

/-- To the left of the puncture the boundary of the strip is at the end of the chord, to the right
at its beginning. -/
theorem trivialStrip_ray (hJ : IsCylindrical J) (c : LinkChord K p) {a : ℝ} (ha : 0 < a)
    {s : ℝ} : (s < 0 → (((trivialStrip hJ c ha).toFun s).1,
        direction ((trivialStrip hJ c ha).toFun s)) = c.endAt true) ∧
      (0 < s → (((trivialStrip hJ c ha).toFun s).1,
        direction ((trivialStrip hJ c ha).toFun s)) = c.endAt false) := by
  have hd : direction ((trivialStrip hJ c ha).toFun s) = c.start.2 :=
    direction_smul (mul_pos ha (Real.exp_pos _)) _ _ (norm_start c)
  rw [hd]
  constructor <;> intro hs
  · change (((flowStrip c.start c.length a 0 s).1, c.start.2) : Phase) = c.finish
    rw [flowStrip_fst_left hs]
    rfl
  · change (((flowStrip c.start c.length a 0 s).1, c.start.2) : Phase) = c.start
    rw [flowStrip_fst_right hs]

/-- The two arcs of the strip are the two rays from the origin. -/
theorem arc_trivialStrip (hJ : IsCylindrical J) (c : LinkChord K p) {a : ℝ} (ha : 0 < a)
    (j : Fin 2) (s : ℝ) : s ∈ (trivialStrip hJ c ha).arc j ↔
      if (j : ℕ) = 0 then s < 0 else 0 < s := by
  constructor
  · intro h
    split_ifs with hj
    · exact (h ⟨0, Nat.one_pos⟩).2 hj.le
    · exact (h ⟨0, Nat.one_pos⟩).1 (Nat.pos_of_ne_zero hj)
  · intro h i
    obtain rfl : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.2)
    constructor
    · intro (hj : 0 < (j : ℕ))
      rwa [if_neg hj.ne'] at h
    · intro (hj : (j : ℕ) ≤ 0)
      rwa [if_pos (Nat.le_zero.1 hj)] at h

/-- An arc of the strip at an end on the torus has the trivial class. -/
theorem hasArcClass_trivialStrip (hJ : IsCylindrical J) (c : LinkChord K p) {a : ℝ} (ha : 0 < a)
    (hN : IsSeifertNormal K N) (hc : IsEndCoordinates K N p coord) (j : Fin 2)
    (hj : c.endAt (decide ((j : ℕ) = 0)) ∈ unitConormal K) :
    (trivialStrip hJ c ha).HasArcClass N coord j 1 := by
  refine ⟨hN, hc, fun _ => coord c (decide ((j : ℕ) = 0)), continuousOn_const, fun s hs => ?_,
    ?_, ?_⟩
  · rw [hc.torusPoint_eq c _ hj]
    have h := (arc_trivialStrip hJ c ha j s).1 hs
    match j with
    | ⟨0, _⟩ => exact ((trivialStrip_ray hJ c ha).1 h).symm
    | ⟨1, _⟩ => exact ((trivialStrip_ray hJ c ha).2 h).symm
  · match j with
    | ⟨0, _⟩ => exact tendsto_const_nhds
    | ⟨1, _⟩ => exact tendsto_const_nhds
  · have hz : (2 * Real.pi) • (((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)) = (0 : ℝ × ℝ) := by simp
    match j with
    | ⟨0, _⟩ =>
      change Tendsto _ _ (𝓝 (coord c true + (2 * Real.pi) • (((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ))))
      rw [hz, add_zero]
      exact tendsto_const_nhds
    | ⟨1, _⟩ =>
      change Tendsto _ _ (𝓝 (coord c false + (2 * Real.pi) • (((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ))))
      rw [hz, add_zero]
      exact tendsto_const_nhds

end ContactCurves.EnhancedKCH

end

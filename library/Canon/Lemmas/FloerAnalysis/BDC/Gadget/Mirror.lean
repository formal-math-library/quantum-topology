/-
A strip of a code read from the other side of the surface.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Triangular
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The mirror of a strip

Seen from the other side of the surface the two strands of a strip change places: counted from the
dart of the crossing `k`, the mirror code has a strip of as many squares with the strands at
`0, …, N` and `L - k, …, L - k + N`.  Its first arc is the second arc of the strip, domains of
index one run backwards, and the change of basis is transposed.

## Main results

* `FloerAnalysis.Gadget.isDartCode_mirror`: the mirror of a code is a code.
* `FloerAnalysis.Gadget.IsStrip.mirror`: the strip of the mirror.
* `FloerAnalysis.Gadget.countMatrix_mirror`, `FloerAnalysis.Gadget.changeBasis_mirror`: the
  matrices of the mirror are the transposes.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode codeMap endColour cornerSum)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ} {o : Fin m × ZMod 4} {L k N : ℕ}

/-- An end keeps its family in the mirror. -/
theorem endColour_mirrorEnd (d : Fin m × ZMod 4) : endColour (mirrorEnd d) = endColour d := by
  have : ∀ j : ZMod 4, decide (-j = 1 ∨ -j = 3) = decide (j = 1 ∨ j = 3) := by decide
  exact this _

/-- Going straight on along a circle of the mirror. -/
theorem step_mirrorEdge (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (d : Fin m × ZMod 4) :
    ((mirrorEdge edge (mirrorEnd d)).1, (mirrorEdge edge (mirrorEnd d)).2 + 2) =
      mirrorEnd ((edge d).1, (edge d).2 + 2) := by
  rw [mirrorEdge, mirrorEnd_mirrorEnd]
  refine Prod.ext rfl ?_
  have : ∀ j : ZMod 4, -j + 2 = -(j + 2) := by decide
  exact this _

/-- **The mirror of a code is a code** with the same circles. -/
theorem isDartCode_mirror (hc : IsDartCode edge circ) : IsDartCode (mirrorEdge edge) circ where
  edge_edge := mirrorEdge_involutive hc.edge_edge
  edge_ne d e := hc.edge_ne (mirrorEnd d) <| by
    simpa [mirrorEdge] using congrArg mirrorEnd e
  colour_edge d := by
    rw [mirrorEdge, endColour_mirrorEnd, hc.colour_edge, endColour_mirrorEnd]
  circ_edge d := by
    have e := hc.circ_edge (mirrorEnd d)
    rwa [endColour_mirrorEnd] at e
  exists_iterate d q hq := by
    obtain ⟨n, hn⟩ := hc.exists_iterate (mirrorEnd d) q (by rwa [endColour_mirrorEnd])
    refine ⟨n, ?_⟩
    have hs : Semiconj mirrorEnd (fun e => ((edge e).1, (edge e).2 + 2))
        fun e => ((mirrorEdge edge e).1, (mirrorEdge edge e).2 + 2) :=
      fun e => (step_mirrorEdge edge e).symm
    have e := (hs.iterate_right n).eq (mirrorEnd d)
    rw [mirrorEnd_mirrorEnd] at e
    rw [← e]
    exact hn

/-- The dart from which the mirror counts the crossings: that of the crossing `k`. -/
def mirrorDart (hc : IsDartCode edge circ) (o : Fin m × ZMod 4) (k : ℕ) : Fin m × ZMod 4 :=
  mirrorEnd (pos hc o k)

theorem pos_mirror (hc : IsDartCode edge circ) (o : Fin m × ZMod 4) (k : ℕ) : ∀ i,
    pos (isDartCode_mirror hc) (mirrorDart hc o k) i = mirrorEnd (pos hc o (k + i))
  | 0 => rfl
  | i + 1 => by
    rw [pos_succ, pos_mirror hc o k i, ← Nat.add_assoc, pos_succ, step_mirrorEdge]

theorem pt_mirror (hc : IsDartCode edge circ) (o : Fin m × ZMod 4) (k i : ℕ) :
    pt (isDartCode_mirror hc) (mirrorDart hc o k) i = pt hc o (k + i) := by
  rw [pt, pos_mirror]
  rfl

theorem corner_mirror (hc : IsDartCode edge circ) (o : Fin m × ZMod 4) (k i : ℕ) (j : ZMod 4) :
    corner (isDartCode_mirror hc) (mirrorDart hc o k) i j =
      mirrorEnd (corner hc o (k + i) (-j)) := by
  rw [corner, pt_mirror, pos_mirror]
  refine Prod.ext rfl ?_
  show -(pos hc o (k + i)).2 + j = -((pos hc o (k + i)).2 + -j)
  ring

theorem mirrorCorner_corner_mirror (hc : IsDartCode edge circ) (o : Fin m × ZMod 4) (k i : ℕ)
    (j : ZMod 4) :
    mirrorCorner (corner (isDartCode_mirror hc) (mirrorDart hc o k) i j) =
      corner hc o (k + i) (-j - 1) := by
  rw [corner_mirror]
  refine Prod.ext rfl ?_
  show - -((pos hc o (k + i)).2 + -j) - 1 = (pos hc o (k + i)).2 + (-j - 1)
  ring

/-- Corners after a whole period. -/
theorem IsStrip.corner_add_period (h : IsStrip hc o P L k N) (i : ℕ) (j : ZMod 4) :
    corner hc o (i + L) j = corner hc o i j := by
  simp only [corner, pt, h.pos_add_period]

variable (h : IsStrip hc o P L k N)

include h

theorem pt_mirror_sub (i : ℕ) :
    pt (isDartCode_mirror hc) (mirrorDart hc o k) (L - k + i) = pt hc o i := by
  have := h.lt_right
  rw [pt_mirror, show k + (L - k + i) = i + L by omega, pt, h.pos_add_period]
  rfl

/-- **The strip of the mirror code.** -/
theorem IsStrip.mirror (hP : ∀ d, faceNext edge d ∈ P ↔ d ∈ P) :
    IsStrip (isDartCode_mirror hc) (mirrorDart hc o k) (mirrorBase P) L (L - k) N where
  colour := by rw [mirrorDart, endColour_mirrorEnd, colour_pos, h.colour]
  period := by rw [pos_mirror, h.pos_add_period, mirrorDart]
  pt_inj i j hi hj e := by
    have := h.lt_left
    have := h.lt_right
    have key : ∀ n < L, pt (isDartCode_mirror hc) (mirrorDart hc o k) n =
        pt hc o (if k + n < L then k + n else k + n - L) := by
      intro n _
      rw [pt_mirror]
      split_ifs with h1
      · rfl
      · rw [show k + n = k + n - L + L by omega, pt, h.pos_add_period, Nat.add_sub_cancel]
        rfl
    rw [key i hi, key j hj] at e
    have := h.pt_inj _ _ (by split_ifs <;> omega) (by split_ifs <;> omega) e
    split_ifs at this <;> omega
  one_le := h.one_le
  lt_left := by have := h.lt_right; omega
  lt_right := by have := h.lt_left; have := h.lt_right; omega
  rung i hi := by
    have := h.lt_right
    rw [corner_mirror, corner_mirror, show k + (L - k + i) = i + L by omega,
      h.corner_add_period, mirrorEdge, mirrorEnd_mirrorEnd,
      show (-1 : ZMod 4) = 3 by decide, show (-3 : ZMod 4) = 1 by decide, ← h.rung i hi,
      hc.edge_edge]
  top := by
    rw [mem_mirrorBase, mirrorCorner_corner_mirror, show (-2 - 1 : ZMod 4) = 1 by decide,
      Nat.add_zero, ← hP]
    have e : faceNext edge (corner hc o k 1) = corner hc o 0 2 := by
      have e := h.rung 0 (Nat.zero_le N)
      rw [Nat.add_zero] at e
      rw [faceNext, e]
      refine Prod.ext rfl ?_
      have : ∀ l : ZMod 4, l + 3 - 1 = l + 2 := by decide
      exact this _
    exact e ▸ h.top
  bottom := by
    rw [mem_mirrorBase, mirrorCorner_corner_mirror, show (-3 - 1 : ZMod 4) = 0 by decide]
    have e : faceNext edge (corner hc o N 3) = corner hc o (k + N) 0 := by
      rw [faceNext, ← h.rung N le_rfl, hc.edge_edge]
      refine Prod.ext rfl ?_
      have : ∀ l : ZMod 4, l + 1 - 1 = l + 0 := by decide
      exact this _
    exact e ▸ (hP _).2 h.bottom
  off i h1 hi d hd hdP := by
    have := h.lt_right
    refine h.off i h1 hi (mirrorCorner d) ?_ (mem_mirrorBase.1 hdP)
    rw [mem_square_iff] at hd ⊢
    rcases hd with rfl | rfl | rfl | rfl <;> rw [mirrorCorner_corner_mirror]
    · exact Or.inr (Or.inr (Or.inr (by rw [show (-2 - 1 : ZMod 4) = 1 by decide])))
    · exact Or.inr (Or.inr (Or.inl (by rw [show (-3 - 1 : ZMod 4) = 0 by decide])))
    · refine Or.inr (Or.inl ?_)
      rw [show k + (L - k + (i - 1)) = i - 1 + L by omega, h.corner_add_period,
        show (-0 - 1 : ZMod 4) = 3 by decide]
    · refine Or.inl ?_
      rw [show k + (L - k + i) = i + L by omega, h.corner_add_period,
        show (-1 - 1 : ZMod 4) = 2 by decide]

omit h

/-- The sum at a crossing is that of the mirror. -/
theorem cornerSum_mirror (D : Fin m × ZMod 4 → ℤ) (p : Fin m) :
    cornerSum (D ∘ mirrorCorner) p = cornerSum D p := by
  simp only [cornerSum, comp_apply, mirrorCorner, show -(0 : ZMod 4) - 1 = 3 from rfl,
    show -(1 : ZMod 4) - 1 = 2 from rfl, show -(2 : ZMod 4) - 1 = 1 from rfl,
    show -(3 : ZMod 4) - 1 = 0 from rfl]
  ring

/-- Domains of index one run backwards in the mirror. -/
theorem mem_indexOne_mirror {D : Fin m × ZMod 4 → ℤ} {x y : Finset (Fin m)} :
    D ∘ mirrorCorner ∈ indexOne (isDartCode_mirror hc) (mirrorBase P) y x ↔
      D ∈ indexOne hc P x y := by
  have hbig : ∀ d, faceNext (mirrorEdge edge) (faceNext (mirrorEdge edge) (mirrorCorner d)) =
      mirrorCorner d ↔ faceNext edge (faceNext edge d) = d := by
    intro d
    have hinj := faceNext_injective (mirrorEdge_involutive hc.edge_edge)
    have key := iterate_faceNext_mirrorEdge hc.edge_edge 2 d
    simp only [iterate_succ_apply', iterate_zero_apply] at key
    constructor
    · intro e
      exact mirrorCorner_injective (hinj (hinj (key.trans e.symm)))
    · intro e
      rwa [e] at key
  refine and_congr (isDomain_mirror hc.edge_edge) (and_congr ?_ ?_)
  · exact ⟨fun hD d => by simpa using hD (mirrorCorner d), fun hD d => hD _⟩
  · rw [indexSum_eq, indexSum_eq]
    simp only [cornerSum_mirror]
    rw [show ∑ d with faceNext (mirrorEdge edge) (faceNext (mirrorEdge edge) d) = d,
        (D ∘ mirrorCorner) d = ∑ d with faceNext edge (faceNext edge d) = d, D d from
      sum_bij' (fun d _ => mirrorCorner d) (fun d _ => mirrorCorner d)
        (fun d hd => by simpa [← hbig (mirrorCorner d)] using hd)
        (fun d hd => by simpa [hbig] using hd)
        (fun d _ => mirrorCorner_mirrorCorner d) (fun d _ => mirrorCorner_mirrorCorner d)
        fun d _ => rfl]
    omega

theorem indexOne_mirror (x y : Finset (Fin m)) :
    indexOne (isDartCode_mirror hc) (mirrorBase P) y x =
      (fun D => D ∘ mirrorCorner) '' indexOne hc P x y := by
  ext D
  have e : (D ∘ mirrorCorner) ∘ mirrorCorner = D := by
    funext d
    simp
  constructor
  · intro hD
    exact ⟨_, mem_indexOne_mirror.1 (e.symm ▸ hD), e⟩
  · rintro ⟨D, hD, rfl⟩
    exact mem_indexOne_mirror.2 hD

/-- A code whose domains of index one are binary has a mirror of that kind. -/
theorem IsBinary.mirror (hB : IsBinary hc P) :
    IsBinary (isDartCode_mirror hc) (mirrorBase P) := by
  intro x y hx hy D hD d
  rw [indexOne_mirror (hc := hc) y x] at hD
  obtain ⟨D, hD, rfl⟩ := hD
  exact hB y x hy hx D hD _

/-- **The matrix of counts of the mirror is the transpose.** -/
theorem countMatrix_mirror :
    countMatrix (isDartCode_mirror hc) (mirrorBase P) = (countMatrix hc P).transpose := by
  ext x y
  simp only [countMatrix, Matrix.transpose_apply]
  rw [indexOne_mirror (hc := hc) y.1 x.1, Set.ncard_image_of_injective _
    (mirrorCorner_injective.bijective_of_finite.surjective.injective_comp_right)]

include h

/-- The place of a crossing in the count of the mirror. -/
theorem point_mirror (hP : ∀ d, faceNext edge d ∈ P ↔ d ∈ P) (x : Gen circ) :
    point (h.mirror hP) x = if k ≤ point h x then point h x - k else point h x + (L - k) := by
  have := h.lt_right
  have hx := isAt_point h x
  have hlt := hx.1
  refine (isAt_point (h.mirror hP) x).unique ⟨by split_ifs <;> omega, fun i hi => ?_⟩
  rcases lt_or_ge (k + i) L with h1 | h1
  · rw [pt_mirror, hx.2 _ h1]
    split_ifs <;> omega
  · rw [show i = L - k + (k + i - L) by omega, pt_mirror_sub h, hx.2 _ (by omega)]
    split_ifs <;> omega

/-- **The arcs change places in the mirror.** -/
theorem inFirstArc_mirror_iff (hP : ∀ d, faceNext edge d ∈ P ↔ d ∈ P) (x : Gen circ) :
    InFirstArc (h.mirror hP) x ↔ ¬ InFirstArc h x := by
  have := (isAt_point h x).1
  have := h.lt_left
  have := h.lt_right
  simp only [InFirstArc, point_mirror h hP]
  split_ifs <;> omega

theorem crossMatrix_mirror (hP : ∀ d, faceNext edge d ∈ P ↔ d ∈ P) :
    crossMatrix (h.mirror hP) = (crossMatrix h).transpose := by
  classical
  have hlt := h.lt_left
  have hr := h.lt_right
  ext x y
  have hs : IsSource (L - k) N (point (h.mirror hP) x) ↔ IsTarget k N (point h x) := by
    have := (isAt_point h x).1
    simp only [IsSource, IsTarget, point_mirror h hP]
    split_ifs <;> omega
  have key : ∀ p, IsTarget k N p → p < L →
      move (isDartCode_mirror hc) (mirrorDart hc o k) x.1 (if k ≤ p then p - k else p + (L - k))
        (across (L - k) (if k ≤ p then p - k else p + (L - k))) =
      move hc o x.1 p (back k p) := by
    intro p hp hpL
    rcases hp with rfl | ⟨h1, h2⟩
    · simp only [if_neg (show ¬ k ≤ 0 by omega), Nat.zero_add, across, back, if_true, move]
      rw [pt_mirror, Nat.add_zero, ← Nat.add_zero (L - k), pt_mirror_sub h]
    · simp only [if_pos h1.le, across, back, if_neg (show ¬ p - k = L - k by omega),
        if_neg (show ¬ p = 0 by omega), move]
      rw [pt_mirror_sub h, pt_mirror, show k + (p - k) = p by omega]
  simp only [crossMatrix, Matrix.transpose_apply]
  refine if_congr ⟨fun ⟨h1, h2⟩ => ?_, fun h2 => ?_⟩ rfl rfl
  · have hx := hs.1 h1
    rw [point_mirror h hP, key _ hx (isAt_point h x).1] at h2
    exact (crossMatrix_eq_one_iff h y x hx).2 (Subtype.ext h2)
  · have hp : IsTarget k N (point h x) := by
      rw [show x = crossed h y h2.1 from Subtype.ext h2.2, point_crossed]
      exact isTarget_across h2.1
    refine ⟨hs.2 hp, ?_⟩
    rw [point_mirror h hP, key _ hp (isAt_point h x).1]
    exact congrArg Subtype.val ((crossMatrix_eq_one_iff h y x hp).1 h2)

/-- **The change of basis of the mirror is the transpose.** -/
theorem changeBasis_mirror (hP : ∀ d, faceNext edge d ∈ P ↔ d ∈ P) :
    changeBasis (h.mirror hP) = (changeBasis h).transpose := by
  rw [changeBasis, crossMatrix_mirror h hP, changeBasis, Matrix.transpose_add,
    Matrix.transpose_one]

end FloerAnalysis.Gadget

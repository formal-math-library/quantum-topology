/-
The marked region of a layout in strips.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripSpread

/-!
# The marked region

The pole on the first sheet is joined over the equator, off both families of circles, to named
points next to every crossing.  A sheet is continued along clear segments and changes where a
segment crosses a short upper arc which carries a loop.

## Main definitions

* `FloerAnalysis.BDC.StripLayout.markedPoints`: the named points with their sheets.

## Main results

* `FloerAnalysis.BDC.StripLayout.exists_marked`: the marked region.
-/

open Set Metric Topology Manifold Manifold3 BranchedCover BranchedCover.BridgeModel

noncomputable section

namespace FloerAnalysis.BDC.StripLayout

open StripModel

variable {g : ℕ} {X : Type} (L : StripLayout g X) {Y : Type*} [TopologicalSpace Y]
  {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {root : X} {s : Fin 2 → C(L.data.upperOff, Y)}
  {α β : Fin g → Circle → Y}

/-- The named points next to a crossing with `n` levels and their sheets. -/
def markedPoints (n : ℕ) : Set (ℂ × Fin 2) :=
  {(⟨-(1 / 20), -(17 / 40)⟩, parity n), (⟨-(1 / 20), 3 / 8⟩, parity n),
    (⟨-(1 / 20), -(1 / 2)⟩, parity (n + 1)), (⟨-(1 / 100), 43 / 100⟩, parity (n + 1)),
    (⟨1 / 20, -(1 / 5)⟩, parity n), (⟨1 / 100, 41 / 100⟩, parity (n + 1)),
    (⟨-(1 / 20), -(9 / 10)⟩, parity n)}

variable {L} {M : Set Y} [T2Space Y]

/-! ### The crossings of the short arcs -/

/-- The four short upper arcs about the crossing. -/
def stubs : Set ℂ :=
  {z | z.im = 0 ∧ (z.re ∈ Icc (-2) (-1) ∨ z.re ∈ Icc (-(1 / 2)) 2) ∨
    z.re = 0 ∧ (z.im ∈ Icc (-2) (-1) ∨ z.im ∈ Icc (1 / 2) 2)}

variable {e : ℤˣ} {n : ℕ} {z : ℂ}

theorem mem_upperSet_iff_stubs (hr : |z.re| < 5) (hi : |z.im| < 5) :
    z ∈ upperSet e n ↔ z ∈ stubs := by
  obtain ⟨a1, a2⟩ := abs_lt.1 hr
  obtain ⟨b1, b2⟩ := abs_lt.1 hi
  have hlev : ∀ j : ℕ, along e z ≠ level j := fun j h => by
    have := le_level j
    rcases across_along_cases e z with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] at h <;> linarith
  refine ⟨fun h => ?_, fun h => mem_upperSet.2 (Or.inl ?_)⟩
  · rcases mem_upperSet.1 h with ⟨r, h⟩ | ⟨r, h⟩
    · cases r with
      | mid j => exact absurd (mem_upperArc_mid.1 h).1 (hlev j)
      | west => exact Or.inl ((mem_upperArc_west.1 h).imp_right Or.inl)
      | east => exact Or.inl ((mem_upperArc_east.1 h).imp_right Or.inr)
      | south => exact Or.inr ((mem_upperArc_south.1 h).imp_right Or.inl)
      | north => exact Or.inr ((mem_upperArc_north.1 h).imp_right Or.inr)
    · cases r with
      | hit j side => exact absurd (mem_stem_hit.1 h).1 (hlev j)
      | leg k =>
        have h := mem_stem_leg.1 h
        fin_cases k <;> simp at h <;> linarith [h.1, h.2.1, h.2.2]
  · rcases h with ⟨h0, h | h⟩ | ⟨h0, h | h⟩
    exacts [⟨.west, mem_upperArc_west.2 ⟨h0, h⟩⟩, ⟨.east, mem_upperArc_east.2 ⟨h0, h⟩⟩,
      ⟨.south, mem_upperArc_south.2 ⟨h0, h⟩⟩, ⟨.north, mem_upperArc_north.2 ⟨h0, h⟩⟩]

/-- The ends about the crossing. -/
theorem lowerEnd_near (hr : |z.re| < 5) (hi : |z.im| < 5) {q : LowerRole n} {b : Bool}
    (h : z = lowerEnd e q b) :
    z.im = 0 ∧ (z.re = -2 ∨ z.re = -1 ∨ z.re = -(1 / 2) ∨ z.re = 2) ∨
      z.re = 0 ∧ (z.im = -2 ∨ z.im = -1 ∨ z.im = 1 / 2 ∨ z.im = 2) := by
  subst h
  obtain ⟨a1, a2⟩ := abs_lt.1 hr
  obtain ⟨b1, b2⟩ := abs_lt.1 hi
  cases q with
  | cross => cases b <;> simp [lowerEnd]
  | gap => cases b <;> simp [lowerEnd]
  | leg k =>
    fin_cases k <;> cases b <;> simp [lowerEnd, pow_succ] at a1 a2 b1 b2 ⊢ <;> linarith
  | hit j side =>
    exfalso
    have hal : along e (lowerEnd e (.hit j side) b) = level j := by simp [lowerEnd]
    have := le_level (j : ℕ)
    rcases across_along_cases e (lowerEnd e (.hit j side) b) with ⟨-, e2⟩ | ⟨-, e2⟩ <;>
      rw [e2] at hal <;> linarith

/-- The lower arcs about the crossing other than the short one. -/
theorem notMem_lowerArc_near (hr : |z.re| < 2) (hi : |z.im| < 2)
    (h : z.re = 0 → 1 / 2 < z.im) (r : LowerRole n) (hne : r ≠ .gap) : z ∉ lowerArc e r := by
  intro hz
  obtain ⟨a1, a2⟩ := abs_lt.1 hr
  obtain ⟨b1, b2⟩ := abs_lt.1 hi
  cases r with
  | gap => exact hne rfl
  | cross =>
    obtain ⟨h0, -, h2⟩ := mem_lowerArc_cross.1 hz
    linarith [h h0]
  | hit j side => exact along_ne_level hr.le hi.le j (mem_lowerArc_hit.1 hz).1
  | leg k =>
    have h := mem_lowerArc_leg.1 hz
    fin_cases k <;> simp at h <;> linarith [h.1, h.2.1, h.2.2]

theorem abs_lt_of_mem_ball {w : ℂ} {t δ : ℝ} (hw : w ∈ ball (t : ℂ) δ) :
    |w.re - t| < δ ∧ |w.im| < δ := by
  rw [mem_ball, dist_eq_norm] at hw
  have h1 := (Complex.abs_re_le_norm (w - t)).trans_lt hw
  have h2 := (Complex.abs_im_le_norm (w - t)).trans_lt hw
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    at h1 h2
  exact ⟨h1, h2⟩

variable (hπ : IsDoubleBranchedCover π L.data.carrier) (hc : L.IsStripCircles π root s α β)
  (hs : ∀ i y, π (s i y) = (y : sphere _ _)) (hne : ∀ y, s 0 y ≠ s 1 y)
  (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ i, s i ⟨π y, hy⟩ = y)
  (hM : ∀ C : Set Y, IsPreconnected C → C ⊆ allowed π α β → (C ∩ M).Nonempty → C ⊆ M)
include hπ hc hs hne hall hM

/-- Crossing a stub next to one of its ends. -/
theorem isMarked_cross_stub {x : X} {r : UpperRole (L.num x)} (hr : r ≠ .south) {p d : ℂ}
    (hd : d ≠ 0) (hp : ∃ q : LowerRole (L.num x), ∃ b, p = lowerEnd (L.turn x) q b) {ε t δ η : ℝ}
    (hη : 0 < η) (hηδ : η < δ) (hδt : δ ≤ t) (htε : t + δ ≤ ε)
    (hball : ∀ w : ℂ, |w.re| < ε → |w.im| < ε → |(p + d * w).re| < 5 ∧ |(p + d * w).im| < 5 ∧
      (p + d * w ∈ stubs ↔ w.im = 0 ∧ 0 ≤ w.re) ∧
      ((p + d * w).im = 0 ∧ ((p + d * w).re = -2 ∨ (p + d * w).re = -1 ∨
          (p + d * w).re = -(1 / 2) ∨ (p + d * w).re = 2) ∨
        (p + d * w).re = 0 ∧ ((p + d * w).im = -2 ∨ (p + d * w).im = -1 ∨
          (p + d * w).im = 1 / 2 ∨ (p + d * w).im = 2) → w = 0))
    (hdisc : ∀ w : ℂ, |w.re - t| < δ → |w.im| < δ →
      |(p + d * w).re| < 2 ∧ |(p + d * w).im| < 2 ∧
      ((p + d * w).re = 0 → 1 / 2 < (p + d * w).im) ∧
      p + d * w ∉ gapRim ∧ p + d * w ∉ upperRim (L.turn x) (.east : UpperRole (L.num x)) ∧
      p + d * w ∉ upperRim (L.turn x) (.north : UpperRole (L.num x)) ∧
      (w.im = 0 → p + d * w ∈ upperArc (L.turn x) r))
    (i : Fin 2) :
    L.IsMarked s M x i (p + d * ⟨t, η⟩) ↔ L.IsMarked s M x (1 - i) (p + d * ⟨t, -η⟩) := by
  refine isMarked_cross hπ hc hs hne hall hM hr hd hp hη hηδ hδt htε (fun w hw => ?_)
    (fun w hw => ?_) i
  · obtain ⟨h1, h2⟩ := abs_lt_of_mem_ball (t := 0) (by simpa using hw)
    rw [sub_zero] at h1
    obtain ⟨hr', hi', hstub, hend⟩ := hball w h1 h2
    exact ⟨mem_strip_of_small (by linarith), (mem_upperSet_iff_stubs hr' hi').trans hstub,
      fun h0 q b e => h0 (hend (lowerEnd_near hr' hi' e))⟩
  · obtain ⟨h1, h2⟩ := abs_lt_of_mem_ball hw
    obtain ⟨hr', hi', h0, hg, hE, hN, harc⟩ := hdisc w h1 h2
    refine ⟨notMem_lowerArc_near hr' hi' h0, hg, fun r' hr'' h => ?_, harc⟩
    cases r' with
    | south => exact hr'' rfl
    | east => exact hE h
    | north => exact hN h
    | west =>
      obtain ⟨a1, a2⟩ := abs_lt.1 hr'
      obtain ⟨b1, b2⟩ := abs_lt.1 hi'
      exact h.2 (mem_upperInside_west.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
    | mid j => exact false_of_mem_midRim h (by linarith)

/-- The change across the stub before the gap. -/
theorem isMarked_west {x : X} (i : Fin 2) :
    L.IsMarked s M x i ⟨-(11 / 10), -(1 / 20)⟩ ↔
      L.IsMarked s M x (1 - i) ⟨-(11 / 10), 1 / 20⟩ := by
  have hco : ∀ w : ℂ, (⟨-1, 0⟩ : ℂ) + -1 * w = ⟨-1 - w.re, -w.im⟩ := fun w =>
    Complex.ext (by simp; ring) (by simp)
  have h := isMarked_cross_stub hπ hc hs hne hall hM (x := x) (r := .west) (by simp)
    (p := (⟨-1, 0⟩ : ℂ)) (d := -1) (by simp) ⟨.gap, false, by simp [lowerEnd]⟩
    (ε := 2 / 5) (t := 1 / 10) (δ := 1 / 10) (η := 1 / 20) (by norm_num) (by norm_num) le_rfl
    (by norm_num) (fun w h1 h2 => ?_) (fun w h1 h2 => ?_) i
  · simp only [hco] at h
    norm_num at h ⊢
    exact h
  · rw [hco]
    rw [abs_lt] at h1 h2
    dsimp only
    refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, ?_⟩
    · rintro (⟨h, h' | h'⟩ | ⟨h, -⟩) <;> first
        | exact ⟨by simpa using h, by linarith [h'.2]⟩
        | linarith [h'.1]
        | linarith [(h : (-1 : ℝ) - w.re = 0)]
    · exact fun h => Or.inl ⟨by simp [h.1], Or.inl ⟨by simp; linarith, by simp; linarith [h.2]⟩⟩
    · rintro (⟨h, h' | h' | h' | h'⟩ | ⟨h, -⟩) <;> first
        | linarith
        | exact Complex.ext (by simp; linarith) (by simpa using h)
  · rw [hco]
    rw [abs_lt] at h1 h2
    dsimp only
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩,
      fun h => by linarith, notMem_gapRim ⟨by simp; linarith, by simp; linarith⟩
        ⟨by simp; linarith, by simp; linarith⟩,
      notMem_eastRim_of_lt (Or.inl (by simp; linarith)),
      notMem_northRim_of_lt (Or.inl (by simp; linarith [(bend_le (y := -w.im)).1])),
      fun h => mem_upperArc_west.2 ⟨by simp [h], ⟨by simp; linarith, by simp; linarith⟩⟩⟩

/-- The change across the stub after the gap. -/
theorem isMarked_east {x : X} (i : Fin 2) :
    L.IsMarked s M x i ⟨1 / 2, -(1 / 5)⟩ ↔ L.IsMarked s M x (1 - i) ⟨1 / 2, 1 / 5⟩ := by
  have hco : ∀ w : ℂ, (⟨2, 0⟩ : ℂ) + -1 * w = ⟨2 - w.re, -w.im⟩ := fun w =>
    Complex.ext (by simp; ring) (by simp)
  have h := isMarked_cross_stub hπ hc hs hne hall hM (x := x) (r := .east) (by simp)
    (p := (⟨2, 0⟩ : ℂ)) (d := -1) (by simp)
    ⟨.leg 0, false, by simp [lowerEnd, Complex.ext_iff]⟩
    (ε := 7 / 4) (t := 3 / 2) (δ := 1 / 4) (η := 1 / 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun w h1 h2 => ?_) (fun w h1 h2 => ?_) i
  · simp only [hco] at h
    norm_num at h ⊢
    exact h
  · rw [hco]
    rw [abs_lt] at h1 h2
    dsimp only
    refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, ?_⟩
    · rintro (⟨h, h' | h'⟩ | ⟨h, -⟩) <;> first
        | exact ⟨by simpa using h, by linarith [h'.2]⟩
        | linarith [h'.2]
        | linarith [(h : (2 : ℝ) - w.re = 0)]
    · exact fun h => Or.inl ⟨by simp [h.1], Or.inr ⟨by simp; linarith, by simp; linarith [h.2]⟩⟩
    · rintro (⟨h, h' | h' | h' | h'⟩ | ⟨h, -⟩) <;> first
        | linarith
        | exact Complex.ext (by simp; linarith) (by simpa using h)
  · rw [hco]
    rw [abs_lt] at h1 h2
    dsimp only
    have hb := bend_of_le (y := -w.im) (by linarith)
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩,
      fun h => by linarith, notMem_gapRim ⟨by simp; linarith, by simp; linarith⟩
        ⟨by simp; linarith, by simp; linarith⟩,
      notMem_eastRim_of_mem ⟨by simp; linarith, by simp; linarith⟩
        ⟨by simp; linarith, by simp; linarith⟩,
      notMem_northRim_of_mem ⟨by simp [hb.1]; linarith, by simp [hb.2]; linarith⟩
        ⟨by simp; linarith, by simp; linarith⟩,
      fun h => mem_upperArc_east.2 ⟨by simp [h], ⟨by simp; linarith, by simp; linarith⟩⟩⟩

/-- The change across the stub after the crossing. -/
theorem isMarked_north {x : X} (i : Fin 2) :
    L.IsMarked s M x i ⟨-(1 / 20), 3 / 5⟩ ↔ L.IsMarked s M x (1 - i) ⟨1 / 20, 3 / 5⟩ := by
  have hco : ∀ w : ℂ, (⟨0, 1 / 2⟩ : ℂ) + Complex.I * w = ⟨-w.im, 1 / 2 + w.re⟩ := fun w =>
    Complex.ext (by simp) (by simp)
  have h := isMarked_cross_stub hπ hc hs hne hall hM (x := x) (r := .north) (by simp)
    (p := (⟨0, 1 / 2⟩ : ℂ)) (d := Complex.I) (by simp) ⟨.cross, true, by simp [lowerEnd]⟩
    (ε := 1 / 5) (t := 1 / 10) (δ := 1 / 10) (η := 1 / 20) (by norm_num) (by norm_num) le_rfl
    (by norm_num) (fun w h1 h2 => ?_) (fun w h1 h2 => ?_) i
  · simp only [hco] at h
    norm_num at h ⊢
    exact h
  · rw [hco]
    rw [abs_lt] at h1 h2
    dsimp only
    refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, ?_⟩
    · rintro (⟨h, -⟩ | ⟨h, h' | h'⟩) <;> first
        | exact ⟨by simpa using h, by linarith [h'.1]⟩
        | linarith [h'.2]
        | linarith [(h : (1 / 2 : ℝ) + w.re = 0)]
    · exact fun h => Or.inr ⟨by simp [h.1], Or.inr ⟨by simp; linarith, by simp; linarith⟩⟩
    · rintro (⟨h, -⟩ | ⟨h, h' | h' | h' | h'⟩) <;> first
        | linarith
        | exact Complex.ext (by simp; linarith) (by simpa using h)
  · rw [hco]
    rw [abs_lt] at h1 h2
    dsimp only
    have hb := bend_of_ge (y := 1 / 2 + w.re) (by linarith)
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩,
      fun _ => by linarith, notMem_gapRim ⟨by simp; linarith, by simp; linarith⟩
        ⟨by simp; linarith, by simp; linarith⟩,
      notMem_eastRim_of_lt (Or.inr (Or.inr (by simp; linarith))),
      notMem_northRim_of_mem ⟨by simp at hb ⊢; linarith, by simp at hb ⊢; linarith⟩
        ⟨by simp; linarith, by simp; linarith⟩,
      fun h => mem_upperArc_north.2 ⟨by simp [h], ⟨by simp; linarith, by simp; linarith⟩⟩⟩

/-- The change across the middle of a level. -/
theorem isMarked_level {x : X} (k : Fin (L.num x)) (i : Fin 2) :
    L.IsMarked s M x i (point (L.turn x) (-1) (level k - 1 / 2)) ↔
      L.IsMarked s M x (1 - i) (point (L.turn x) (-1) (level k + 1 / 2)) := by
  set e := L.turn x
  set E : ℝ := ((e : ℤ) : ℝ)
  have hE : E * E = 1 := unit_mul_self e
  have hco : ∀ w : ℂ, point e (-4) (level k) + point e 1 0 * w =
      point e (-4 + w.re) (level k + E * w.im) := fun w => by
    refine Complex.ext ?_ ?_
    · simp [point, E]
      ring
    · simp only [point, Complex.add_im, Complex.mul_im]
      linear_combination (-(w.im / 2)) * hE
  have hd : point e 1 0 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    norm_num [point] at this
  have key := isMarked_cross hπ hc hs hne hall hM (x := x) (r := .mid k) (by simp)
    (p := point e (-4) (level k)) (d := point e 1 0) hd
    ⟨.hit k false, false, by simp [lowerEnd, sideSign, e]⟩
    (ε := 4) (t := 3) (δ := 1) (η := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun w hw => ?_) (fun w hw => ?_)
  · simp only [hco] at key
    rcases Int.units_eq_one_or e with he | he
    · rw [show level k - 1 / 2 = level k + E * -(1 / 2) by simp [E, he]; ring,
        show level k + 1 / 2 = level k + E * (1 / 2) by simp [E, he]]
      have := (key (1 - i)).symm
      rw [sub_sub_cancel] at this
      norm_num at this ⊢
      exact this
    · rw [show level k - 1 / 2 = level k + E * (1 / 2) by simp [E, he]; ring,
        show level k + 1 / 2 = level k + E * -(1 / 2) by simp [E, he]]
      have := key i
      norm_num at this ⊢
      exact this
  · obtain ⟨h1, h2⟩ := abs_lt_of_mem_ball (t := 0) (by simpa using hw)
    rw [sub_zero, abs_lt] at h1
    rw [hco]
    set z := point e (-4 + w.re) (level k + E * w.im)
    have hac : across e z = -4 + w.re := across_point e _ _
    have hal : along e z = level k + E * w.im := along_point e _ _
    have hb : |E * w.im| < 4 := by
      rcases Int.units_eq_one_or e with he | he <;> simp [E, he, h2]
    rw [abs_lt] at hb
    have hother : ∀ j : Fin (L.num x), along e z = level j → j = k ∧ w.im = 0 := by
      intro j h
      rcases lt_trichotomy (j : ℕ) k with h' | h' | h'
      · linarith [level_add_le h', h.symm.trans hal]
      · refine ⟨Fin.ext h', ?_⟩
        rw [hal, h'] at h
        have h0 : E * w.im = 0 := by linarith
        exact (mul_eq_zero.1 h0).resolve_left fun h'' => by simp [h''] at hE
      · linarith [level_add_le h', h.symm.trans hal]
    have hk := le_level (k : ℕ)
    have hfar : ¬(|z.re| ≤ 10 ∧ z.im = 0) ∧ ¬(z.re = 0 ∧ |z.im| ≤ 10) := by
      constructor <;> rintro ⟨h, h'⟩ <;>
      rcases across_along_cases e z with ⟨-, e2⟩ | ⟨-, e2⟩ <;>
        (rw [e2] at hal; simp only [abs_le] at h h'; linarith)
    refine ⟨⟨abs_le.2 ⟨by linarith, by linarith⟩, by
      linarith [(L.num x).cast_nonneg (α := ℝ)]⟩, ⟨fun h => ?_, fun h => ?_⟩, fun h0 q b e' => ?_⟩
    · rcases mem_upperSet.1 h with ⟨r, h⟩ | ⟨r, h⟩
      · cases r with
        | mid j =>
          obtain ⟨h3, h4⟩ := mem_upperArc_mid.1 h
          exact ⟨(hother j h3).2, by linarith [h4.1]⟩
        | west =>
          obtain ⟨h3, h4, h5⟩ := mem_upperArc_west.1 h
          exact absurd ⟨abs_le.2 ⟨by linarith, by linarith⟩, h3⟩ hfar.1
        | east =>
          obtain ⟨h3, h4, h5⟩ := mem_upperArc_east.1 h
          exact absurd ⟨abs_le.2 ⟨by linarith, by linarith⟩, h3⟩ hfar.1
        | south =>
          obtain ⟨h3, h4, h5⟩ := mem_upperArc_south.1 h
          exact absurd ⟨h3, abs_le.2 ⟨by linarith, by linarith⟩⟩ hfar.2
        | north =>
          obtain ⟨h3, h4, h5⟩ := mem_upperArc_north.1 h
          exact absurd ⟨h3, abs_le.2 ⟨by linarith, by linarith⟩⟩ hfar.2
      · cases r with
        | hit j side =>
          obtain ⟨-, h4⟩ := mem_stem_hit.1 h
          rw [hac] at h4
          cases side <;> simp [sideSign] at h4 <;> linarith
        | leg q =>
          have h := mem_stem_leg.1 h
          fin_cases q <;> simp at h
          · exact absurd ⟨abs_le.2 ⟨by linarith, by linarith⟩, h.1⟩ hfar.1
          · exact absurd ⟨h.1, abs_le.2 ⟨by linarith, by linarith⟩⟩ hfar.2
          · exact absurd ⟨abs_le.2 ⟨by linarith, by linarith⟩, h.1⟩ hfar.1
          · exact absurd ⟨h.1, abs_le.2 ⟨by linarith, by linarith⟩⟩ hfar.2
    · exact mem_upperSet.2 (Or.inl ⟨.mid k, mem_upperArc_mid.2
        ⟨by rw [hal, h.1]; simp, by rw [hac]; constructor <;> linarith [h.2]⟩⟩)
    · cases q with
      | hit j side =>
        obtain ⟨-, hw0⟩ := hother j (by rw [e']; simp [lowerEnd, e])
        have := congrArg (across e) e'
        rw [hac] at this
        refine h0 (Complex.ext ?_ hw0)
        cases side <;> cases b <;> simp [lowerEnd, sideSign, e] at this ⊢ <;> linarith
      | cross =>
        refine hfar.2 ?_
        rw [e']
        cases b <;> norm_num [lowerEnd]
      | gap =>
        refine hfar.1 ?_
        rw [e']
        cases b <;> norm_num [lowerEnd]
      | leg q =>
        fin_cases q
        · refine hfar.1 ?_; rw [e']; cases b <;> simp [lowerEnd] <;> norm_num
        · refine hfar.2 ?_; rw [e']; cases b <;> simp [lowerEnd] <;> norm_num
        · refine hfar.1 ?_; rw [e']; cases b <;> simp [lowerEnd, pow_succ] <;> norm_num
        · refine hfar.2 ?_; rw [e']; cases b <;> simp [lowerEnd, pow_succ] <;> norm_num
  · obtain ⟨h1, h2⟩ := abs_lt_of_mem_ball hw
    rw [abs_lt] at h1
    rw [hco]
    set z := point e (-4 + w.re) (level k + E * w.im)
    have hac : across e z = -4 + w.re := across_point e _ _
    have hal : along e z = level k + E * w.im := along_point e _ _
    have hb : |E * w.im| < 1 := by
      rcases Int.units_eq_one_or e with he | he <;> simp [E, he, h2]
    rw [abs_lt] at hb
    have hk := le_level (k : ℕ)
    have hfar : z.re < -(33 / 2) := by
      rcases across_along_cases e z with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at hac <;>
        rw [e2] at hal <;> linarith
    refine ⟨fun r' hr' h => ?_, fun h => ?_, fun r' hr' h => ?_, fun h => ?_⟩
    · cases r' with
      | gap => exact hr' rfl
      | cross => linarith [(mem_lowerArc_cross.1 h).1]
      | hit j side =>
        obtain ⟨-, h4⟩ := mem_lowerArc_hit.1 h
        rw [hac] at h4
        cases side <;> simp [sideSign] at h4 <;> linarith
      | leg q =>
        have h := mem_lowerArc_leg.1 h
        fin_cases q <;> simp at h <;> linarith [h.1, h.2.1, h.2.2]
    · linarith [(mem_gapRim.1 h).1.1.1]
    · cases r' with
      | south => exact hr' rfl
      | west => linarith [(mem_upperDisc_west.1 h.1).1.1]
      | east => linarith [(mem_upperDisc_east.1 h.1).1.1]
      | north => linarith [(mem_upperDisc_north.1 h.1).1.1, (bend_le (y := z.im)).1]
      | mid j =>
        obtain ⟨-, h'⟩ := mem_upperRim.1 h
        simp only [discMap, discSides, stripMap_re, stripMap_im] at h'
        change across e z = _ ∨ across e z = _ ∨ along e z = _ ∨ along e z = _ at h'
        rw [hac, hal] at h'
        have := (boxWidth_mem_Ico j.2).1
        have := (j : ℕ).cast_nonneg (α := ℝ)
        rcases h' with h' | h' | h' | h'
        · linarith
        · linarith
        · linarith
        · rcases lt_trichotomy (j : ℕ) k with hjk | hjk | hjk
          · linarith [level_add_le hjk]
          · rw [hjk] at h'; linarith
          · linarith [level_add_le hjk]
    · exact mem_upperArc_mid.2 ⟨by rw [hal, h]; simp, by rw [hac]; constructor <;> linarith⟩

/-- **The descent.**  Below each level of a strip the sheet of the count of the levels above it is
marked. -/
theorem isMarked_descent (hpole : s 0 ⟨pole, L.pole_mem_upperOff⟩ ∈ M) {x : X} :
    L.IsMarked s M x (parity (L.num x)) (point (L.turn x) (-1) (11 / 5)) := by
  set e := L.turn x
  set n := L.num x
  let start : ℕ → ℝ := fun k => if k = 0 then 11 / 5 else level (k - 1) + 1 / 2
  have hstart : ∀ k, 11 / 5 ≤ start k := fun k => by
    simp only [start]
    split_ifs
    exacts [le_rfl, by linarith [le_level (k - 1)]]
  have hclear : ∀ k ≤ n, ∀ r, start k ≤ r → (k < n → r ≤ level k - 1 / 2) →
      IsClear e n (parity (n - k)) (point e (-1) r) := by
    intro k hk r h1 h2
    have h11 := (hstart k).trans h1
    have hlow : ∀ j : ℕ, j < k → level j + 1 / 2 ≤ r := fun j hj => by
      have h1' : level (k - 1) + 1 / 2 ≤ r := by
        have : k ≠ 0 := by omega
        simpa only [start, if_neg this] using h1
      rcases (Nat.le_sub_one_of_lt hj).eq_or_lt with h | h
      · rwa [h]
      · linarith [level_add_le h]
    have hhigh : ∀ j : ℕ, k ≤ j → j < n → r ≤ level j - 1 / 2 := fun j hj hjn => by
      have := h2 (hj.trans_lt hjn)
      rcases hj.eq_or_lt with rfl | h
      · exact this
      · linarith [level_add_le h]
    refine isClear_diagonal hk h11 (fun j h => ?_) (fun j h => ?_) fun h => ?_
    · rcases lt_or_ge (j : ℕ) k with hjk | hjk
      · linarith [hlow j hjk]
      · linarith [hhigh j hjk j.2]
    · rcases lt_or_ge (j : ℕ) k with hjk | hjk
      · by_contra hne
        have hlt : (j : ℕ) < k - 1 := by omega
        linarith [level_add_le hlt, hlow (k - 1) (by omega)]
      · linarith [hhigh j hjk j.2]
    · by_contra hne
      linarith [hlow 0 (Nat.pos_of_ne_zero hne), le_level 0]
  suffices ∀ m ≤ n, L.IsMarked s M x (parity m) (point e (-1) (start (n - m))) by
    simpa [start] using this n le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    refine isMarked_far hc hs hne hM hpole fun r hr => ?_
    simpa [parity] using hclear n le_rfl r (by simpa using hr) fun h => absurd h (lt_irrefl _)
  | succ m ih =>
    intro hm
    have hk : n - (m + 1) < n := by omega
    have hnext : n - m = n - (m + 1) + 1 := by omega
    have hup : L.IsMarked s M x (parity (m + 1))
        (point e (-1) (level (n - (m + 1)) - 1 / 2)) := by
      refine (isMarked_level hπ hc hs hne hall hM ⟨_, hk⟩ _).2 ?_
      rw [← parity_flip, show parity (m + 1 + 1) = parity m from
        Fin.ext (by simp only [parity]; omega)]
      simpa [start, hnext] using ih (by omega)
    have hle : start (n - (m + 1)) ≤ level (n - (m + 1)) - 1 / 2 := by
      simp only [start]
      split_ifs with h0
      · linarith [le_level (n - (m + 1))]
      · linarith [level_add_le (show n - (m + 1) - 1 < n - (m + 1) by omega)]
    refine isMarked_of_isClear hc hs hne hM
      (isPreconnected_Icc.image (point e (-1)) ?_) ?_ (mem_image_of_mem _ (right_mem_Icc.2 hle))
      (mem_image_of_mem _ (left_mem_Icc.2 hle)) hup
    · exact ((stripMap e).symm.continuous.comp (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk continuous_id'))).continuousOn
    · rintro _ ⟨r, hr, rfl⟩
      have := hclear _ hk.le r hr.1 fun _ => hr.2
      rwa [show n - (n - (m + 1)) = m + 1 by omega] at this

omit [T2Space Y] hπ hall in
/-- Marks spread along rectangles of clear points. -/
theorem isMarked_rectangle {x : X} {i : Fin 2} (q : ℝ × ℝ × ℝ × ℝ)
    (h : ∀ z ∈ rectangle q, IsClear (L.turn x) (L.num x) i z) {z z' : ℂ} (hz : z ∈ rectangle q)
    (hz' : z' ∈ rectangle q) (hm : L.IsMarked s M x i z) : L.IsMarked s M x i z' :=
  isMarked_of_isClear hc hs hne hM
    (((convex_Icc q.1 q.2.1).linear_preimage Complex.reLm).inter
      ((convex_Icc q.2.2.1 q.2.2.2).linear_preimage Complex.imLm)).isPreconnected h hz hz' hm

/-- About the crossing of every strip the named points are marked. -/
theorem isMarked_markedPoints (hpole : s 0 ⟨pole, L.pole_mem_upperOff⟩ ∈ M) {x : X} {p : ℂ × Fin 2}
    (hp : p ∈ markedPoints (L.num x)) : L.IsMarked s M x p.2 p.1 := by
  set n := L.num x
  have mem : ∀ {a b c d u v : ℝ}, a ≤ u → u ≤ b → c ≤ v → v ≤ d →
      (⟨u, v⟩ : ℂ) ∈ rectangle (a, b, c, d) := fun h1 h2 h3 h4 => ⟨⟨h1, h2⟩, h3, h4⟩
  have move := fun {i : Fin 2} {z z' : ℂ} (q : ℝ × ℝ × ℝ × ℝ)
      (h : ∀ z ∈ rectangle q, IsClear (L.turn x) (L.num x) i z) (hz : z ∈ rectangle q)
      (hz' : z' ∈ rectangle q) => isMarked_rectangle hc hs hne hM q h hz hz'
  -- the exit, and the segment through the short arc
  have h₀ : L.IsMarked s M x (parity n) ⟨-(97 / 100), (L.turn x : ℤ) * (3 / 5)⟩ := by
    refine move _ (fun z hz => isClear_exit hz)
      (mem le_rfl (by norm_num) le_rfl le_rfl) (mem (by norm_num) le_rfl le_rfl le_rfl) ?_
    convert isMarked_descent hπ hc hs hne hall hM hpole (x := x) using 1
    refine Complex.ext ?_ ?_ <;> simp [point] <;> norm_num
  have hub : ∀ {i : Fin 2} {u v : ℝ}, u ∈ Icc (-1) (13 / 20) → v ∈ Icc (-1) (13 / 20) →
      L.IsMarked s M x i ⟨-(97 / 100), u⟩ → L.IsMarked s M x i ⟨-(97 / 100), v⟩ :=
    fun hu hv => move (-(97 / 100), -(97 / 100), -1, 13 / 20) (fun z hz => isClear_hub hz)
      (mem le_rfl le_rfl hu.1 hu.2) (mem le_rfl le_rfl hv.1 hv.2)
  have hhigh : L.IsMarked s M x (parity n) ⟨-(97 / 100), 1 / 20⟩ :=
    hub (by rcases Int.units_eq_one_or (L.turn x) with h | h <;> rw [h] <;> norm_num)
      ⟨by norm_num, by norm_num⟩ h₀
  -- both sheets by the turn about the end of the short arc
  have hhub : ∀ (i : Fin 2) {u : ℝ}, u ∈ Icc (-1) (13 / 20) →
      L.IsMarked s M x i ⟨-(97 / 100), u⟩ := by
    intro i u hu
    by_cases hi : i = parity n
    · exact hub ⟨by norm_num, by norm_num⟩ hu (hi ▸ hhigh)
    · obtain rfl : i = 1 - parity n := by
        rcases Nat.mod_two_eq_zero_or_one n with h | h <;> fin_cases i <;>
          simp [parity, h] at hi ⊢
      have h1 : L.IsMarked s M x (parity n) ⟨-(11 / 10), 1 / 20⟩ :=
        move (-(11 / 10), -(97 / 100), 1 / 20, 1 / 20)
          (fun z hz => isClear_westSide (by norm_num) (by norm_num) hz)
          (mem (by norm_num) le_rfl le_rfl le_rfl) (mem le_rfl (by norm_num) le_rfl le_rfl) hhigh
      have h2 := (isMarked_west hπ hc hs hne hall hM (1 - parity n)).2 (by
        rwa [sub_sub_cancel])
      exact hub ⟨by norm_num, by norm_num⟩ hu
        (move (-(11 / 10), -(97 / 100), -(1 / 20), -(1 / 20))
          (fun z hz => isClear_westSide (by norm_num) (by norm_num) hz)
          (mem le_rfl (by norm_num) le_rfl le_rfl) (mem (by norm_num) le_rfl le_rfl le_rfl) h2)
  -- the column right of the crossing
  have hleft : L.IsMarked s M x (parity n) ⟨-(1 / 20), 3 / 5⟩ :=
    move (-(97 / 100), -(1 / 20), 3 / 5, 3 / 5)
      (fun z hz => isClear_left (Or.inr (Or.inr rfl)) hz)
      (mem le_rfl (by norm_num) le_rfl le_rfl) (mem (by norm_num) le_rfl le_rfl le_rfl)
      (hhub _ ⟨by norm_num, by norm_num⟩)
  have hnorth : L.IsMarked s M x (parity (n + 1)) ⟨1 / 20, 3 / 5⟩ :=
    (parity_flip n).symm ▸ (isMarked_north hπ hc hs hne hall hM _).1 hleft
  have hcol : ∀ {v : ℝ}, v ∈ Icc (1 / 5) (3 / 5) →
      L.IsMarked s M x (parity (n + 1)) ⟨1 / 10, v⟩ := fun hv =>
    move (1 / 10, 1 / 10, 1 / 5, 3 / 5) (fun z hz => isClear_column hz)
      (mem le_rfl le_rfl (by norm_num) le_rfl) (mem le_rfl le_rfl hv.1 hv.2)
      (move (1 / 20, 1 / 10, 3 / 5, 3 / 5) (fun z hz => isClear_northSide hz)
        (mem le_rfl (by norm_num) le_rfl le_rfl) (mem (by norm_num) le_rfl le_rfl le_rfl) hnorth)
  have heast : L.IsMarked s M x (parity n) ⟨1 / 2, -(1 / 5)⟩ :=
    (isMarked_east hπ hc hs hne hall hM _).2 (by
      rw [← parity_flip]
      exact move (1 / 10, 1 / 2, 1 / 5, 1 / 5) (fun z hz => isClear_eastHigh hz)
        (mem le_rfl (by norm_num) le_rfl le_rfl) (mem (by norm_num) le_rfl le_rfl le_rfl)
        (hcol ⟨le_rfl, by norm_num⟩))
  simp only [markedPoints, mem_insert_iff, mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact move (-(97 / 100), -(1 / 20), -(17 / 40), -(17 / 40))
      (fun z hz => isClear_left (Or.inl rfl) hz) (mem le_rfl (by norm_num) le_rfl le_rfl)
      (mem (by norm_num) le_rfl le_rfl le_rfl) (hhub _ ⟨by norm_num, by norm_num⟩)
  · exact move (-(97 / 100), -(1 / 20), 3 / 8, 3 / 8)
      (fun z hz => isClear_left (Or.inr (Or.inl rfl)) hz) (mem le_rfl (by norm_num) le_rfl le_rfl)
      (mem (by norm_num) le_rfl le_rfl le_rfl) (hhub _ ⟨by norm_num, by norm_num⟩)
  · exact move (-(97 / 100), -(1 / 20), -(1 / 2), -(1 / 2))
      (fun z hz => isClear_low (by norm_num) le_rfl hz) (mem le_rfl (by norm_num) le_rfl le_rfl)
      (mem (by norm_num) le_rfl le_rfl le_rfl) (hhub _ ⟨by norm_num, by norm_num⟩)
  · exact move (-(97 / 100), -(1 / 100), 43 / 100, 43 / 100) (fun z hz => isClear_notch hz)
      (mem le_rfl (by norm_num) le_rfl le_rfl) (mem (by norm_num) le_rfl le_rfl le_rfl)
      (hhub _ ⟨by norm_num, by norm_num⟩)
  · exact move (1 / 20, 1 / 2, -(1 / 5), -(1 / 5)) (fun z hz => isClear_eastLow hz)
      (mem (by norm_num) le_rfl le_rfl le_rfl) (mem le_rfl (by norm_num) le_rfl le_rfl) heast
  · exact move (1 / 100, 1 / 10, 41 / 100, 41 / 100) (fun z hz => isClear_bend hz)
      (mem (by norm_num) le_rfl le_rfl le_rfl) (mem le_rfl (by norm_num) le_rfl le_rfl)
      (hcol ⟨by norm_num, by norm_num⟩)
  · exact move (-(97 / 100), -(1 / 20), -(9 / 10), -(9 / 10))
      (fun z hz => isClear_low (by norm_num) (by norm_num) hz)
      (mem le_rfl (by norm_num) le_rfl le_rfl) (mem (by norm_num) le_rfl le_rfl le_rfl)
      (hhub _ ⟨by norm_num, by norm_num⟩)

omit hM

/-- **The marked region.**  A preconnected set over the equator off both families of circles holds
the pole on the first sheet and the named points of every strip. -/
theorem exists_marked : ∃ M : Set Y, IsPreconnected M ∧ M ⊆ π ⁻¹' equator ∧
    Disjoint M (⋃ a, range (α a)) ∧ Disjoint M (⋃ a, range (β a)) ∧
    s 0 ⟨pole, L.pole_mem_upperOff⟩ ∈ M ∧
    ∀ (x : X), ∀ p ∈ markedPoints (L.num x),
      ∃ hz : L.stripPoint x p.1 ∈ L.data.upperOff, s p.2 ⟨_, hz⟩ ∈ M := by
  have hpole : s 0 ⟨pole, L.pole_mem_upperOff⟩ ∈ allowed π α β := by
    refine ⟨show π (s 0 _) ∈ equator from (hs 0 _).symm ▸ L.pole_mem_upperOff.1, ?_⟩
    rintro (h | h)
    · obtain ⟨x, z, e, -⟩ := hc.alpha_over _ h
      exact equatorPoint_ne_pole _ (e.symm.trans (hs 0 _))
    · rcases hc.beta_over _ h with ⟨_, -, -, w, -, e⟩ | ⟨x, _, z, -, -, e⟩
      · exact equatorPoint_ne_pole w (e.trans (hs 0 _))
      · exact equatorPoint_ne_pole _ (e.symm.trans (hs 0 _))
  set M := connectedComponentIn (allowed π α β) (s 0 ⟨pole, L.pole_mem_upperOff⟩)
  have hM : ∀ C : Set Y, IsPreconnected C → C ⊆ allowed π α β → (C ∩ M).Nonempty → C ⊆ M := by
    rintro C hC hsub ⟨y, hy, hyM⟩
    rw [show M = connectedComponentIn (allowed π α β) y from connectedComponentIn_eq hyM]
    exact hC.subset_connectedComponentIn hy hsub
  have hsub : M ⊆ allowed π α β := connectedComponentIn_subset _ _
  exact ⟨M, isPreconnected_connectedComponentIn, hsub.trans sdiff_subset,
    disjoint_left.2 fun y hy h => (hsub hy).2 (Or.inl h),
    disjoint_left.2 fun y hy h => (hsub hy).2 (Or.inr h), mem_connectedComponentIn hpole,
    fun x p hp => isMarked_markedPoints hπ hc hs hne hall hM
      (mem_connectedComponentIn hpole) hp⟩

end FloerAnalysis.BDC.StripLayout

/-
The circles of the smoothings of the designed grid and of the closure diagram.
-/
import Canon.Lemmas.Dowlin.ClosureArc
import Canon.Lemmas.Dowlin.DesignedGrid.Word

/-!
# The circles of the smoothings of the designed grid

Let `v` be a word whose letters stand at the positions of those of `w`, with any signs.  Every
column of the designed grid of `w` lies on an arc of the closure diagram of `v`, every arc is met,
and in the smoothing of the blocks that corresponds to a state of the diagram two columns are
joined exactly when their arcs lie on one circle.  The position of a column is kept by the
segments following one another and by the oriented smoothing of a block, and changes by one at
the other smoothing.

## Main results

* `Grid.BraidGrid.colArc_surjective`: every arc carries a column.
* `Grid.BraidGrid.smoothingJoin_position`: the positions of two joined columns are equal or, at
  an unoriented smoothing, neighbours.
* `Grid.BraidGrid.eqvGen_smoothingJoin_iff`: the classes of joined columns are the circles.
-/

open Relation

namespace Grid

namespace BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The position of the strand that runs along a column. -/
def position : Col w → Fin m
  | .left k => k
  | .step _ k => k
  | .exit t e => side w t (!(sgn w t ^^ e))
  | .right k => k

/-- The height at which a column is drawn. -/
def height : Col w → ℕ
  | .left _ => 0
  | .step t _ => t.val
  | .exit t _ => t.val + 1
  | .right _ => w.length

/-- A column is drawn at a height of the word. -/
theorem height_le (c : Col w) : height w c ≤ w.length := by
  rcases c with k | ⟨t, k⟩ | ⟨t, e⟩ | k <;> simp [height]

/-- Two columns one after the other outside the blocks are at one position. -/
theorem position_colO (x : Row w) (hx : ∀ t u, x ≠ .block t u) :
    position w (colO w x) = position w (colX w (crossings w) x) := by
  rcases x with j | ⟨j, t⟩ | ⟨t, u⟩
  · rfl
  · have hX : position w (colX w (crossings w) (.strand j t)) = j := by
      simp only [colX]
      split_ifs <;> rfl
    rw [hX]
    induction t using Fin.cases with
    | zero => simp [colO, position]
    | succ t =>
      simp only [colO, Fin.succ_ne_zero, dite_false, Fin.pred_succ]
      split_ifs with h₁ h₂
      · subst h₁
        cases hb : sgn w t <;> simp [position, side, hb]
      · subst h₂
        cases hb : sgn w t <;> simp [position, side, hb]
      · rfl
  · exact absurd rfl (hx t u)

/-- In the diagram with all crossings, the column whose `O` lies in the row of the `X` of a
column. -/
theorem eq_colO_rowX {a c : Fin (size w)}
    (h : (diagram w (crossings w)).O a = (diagram w (crossings w)).X c) :
    a = colIdx w (colO w (rowX w (crossings w) ((colIdx w).symm c))) := by
  obtain ⟨a, rfl⟩ := (colIdx w).surjective a
  obtain ⟨c, rfl⟩ := (colIdx w).surjective c
  rw [diagram_O, diagram_X] at h
  rw [(colIdx w).symm_apply_apply, ← (rowIdx w).injective h, colO_rowO]

/-- The column of a block at which a strand comes in, by the side of the strand. -/
theorem colO_rowX_exit (t : Fin w.length) (e : Bool) :
    colO w (rowX w (crossings w) (.exit t e)) = .step t (side w t (sgn w t ^^ e)) := by
  simp [rowX, colO, crossings]

/-- The two columns of a block that follow it at the positions of its sides. -/
theorem position_exit (t : Fin w.length) (e : Bool) :
    position w (.exit t e) = side w t (!(sgn w t ^^ e)) := rfl

/-- **The positions of joined columns**: equal, or neighbours at an unoriented smoothing. -/
theorem smoothingJoin_position {r : Fin w.length → Bool} {a c : Fin (size w)}
    (h : (diagram w (crossings w)).SmoothingJoin (colW w) (colE w) r a c) :
    position w ((colIdx w).symm a) = position w ((colIdx w).symm c) ∨
      ∃ t, r t = false ∧
        ((position w ((colIdx w).symm a)).val + 1 = (position w ((colIdx w).symm c)).val ∨
          (position w ((colIdx w).symm c)).val + 1 = (position w ((colIdx w).symm a)).val) := by
  cases h with
  | outside hc h =>
    obtain rfl := eq_colO_rowX w h
    refine Or.inl ?_
    obtain ⟨c, rfl⟩ := (colIdx w).surjective c
    simp only [OrderIso.symm_apply_apply]
    rw [position_colO w _ ?_, colX_rowX]
    rintro t u hx
    have : c = colX w (crossings w) (.block t u) := by rw [← hx, colX_rowX]
    subst this
    simp only [colX, colW, colE, ne_eq, EmbeddingLike.apply_eq_iff_eq] at hc
    have := hc t
    revert this
    cases sgn w t <;> cases u <;> simp [crossings]
  | @orientedW t a hr h =>
    obtain rfl := eq_colO_rowX w h
    refine Or.inl ?_
    simp only [colW, colE, OrderIso.symm_apply_apply, colO_rowX_exit, position_exit]
    cases sgn w t <;> rfl
  | @orientedE t a hr h =>
    obtain rfl := eq_colO_rowX w h
    refine Or.inl ?_
    simp only [colW, colE, OrderIso.symm_apply_apply, colO_rowX_exit, position_exit]
    cases sgn w t <;> rfl
  | @incoming t a b hr ha hb =>
    obtain rfl := eq_colO_rowX w ha
    obtain rfl := eq_colO_rowX w hb
    refine Or.inr ⟨t, hr, ?_⟩
    simp only [colW, colE, OrderIso.symm_apply_apply, colO_rowX_exit]
    cases sgn w t <;> simp [position, side, lo, hi]
  | @outgoing t hr =>
    refine Or.inr ⟨t, hr, ?_⟩
    simp only [colW, colE, OrderIso.symm_apply_apply, position_exit]
    cases sgn w t <;> simp [side, lo, hi]

variable (v : List (Fin (m - 1) × Bool)) (hv : v.length = w.length)

/-- The arc of the closure diagram of `v` on which a column lies. -/
noncomputable def colArc (c : Fin (size w)) : (Braid.closureDiagram v).Edge :=
  Braid.arcAt v (position w ((colIdx w).symm c)) (height w ((colIdx w).symm c))

/-- The column of the position `k` at the height `t`. -/
def columnAt (k : Fin m) (t : ℕ) : Fin (size w) :=
  if h : t < w.length then colIdx w (.step ⟨t, h⟩ k) else colIdx w (.right k)

/-- The arc of the column of a position and a height. -/
theorem colArc_columnAt (hv : v.length = w.length) (k : Fin m) {t : ℕ} (ht : t ≤ v.length) :
    colArc w v (columnAt w k t) = Braid.arcAt v k t := by
  unfold columnAt
  split_ifs with h
  · simp [colArc, position, height]
  · obtain rfl : t = w.length := by omega
    simp [colArc, position, height]

/-- Every arc carries a column. -/
theorem colArc_surjective (hv : v.length = w.length) : Function.Surjective (colArc w v) :=
  fun e => by
    obtain ⟨p, t, ht, rfl⟩ := Braid.exists_eq_arcAt v e
    exact ⟨_, colArc_columnAt w v hv p ht⟩

variable (hpos : ∀ t : Fin w.length, ((v.get (t.cast hv.symm)).1 : ℕ) = pos w t)

include hv hpos

/-- The letters of `v` at a position are those of `w`. -/
theorem mem_lettersAt_cast (t : Fin w.length) (p : Fin m) :
    t.cast hv.symm ∈ Braid.lettersAt v p ↔ p = lo w t ∨ p = hi w t := by
  rw [Braid.mem_lettersAt, hpos, Fin.ext_iff, Fin.ext_iff]
  rfl

/-- The arcs at a crossing, by its darts. -/
theorem arcAt_side (t : Fin w.length) (u : Bool) :
    Braid.arcAt v (side w t u) t.val =
        (Braid.closureDiagram v).edgeOf (t.cast hv.symm, if u then 1 else 2) ∧
      Braid.arcAt v (side w t u) (t.val + 1) =
        (Braid.closureDiagram v).edgeOf (t.cast hv.symm, if u then 0 else 3) := by
  have hmem : t.cast hv.symm ∈ Braid.lettersAt v (side w t u) :=
    (mem_lettersAt_cast w v hv hpos t _).2 (by cases u <;> simp [side])
  refine ⟨(Braid.arcAt_eq_edgeOf_above v hmem).trans ?_,
    (Braid.arcAt_eq_edgeOf_below v hmem).trans ?_⟩ <;>
    congr 1 <;> cases u <;>
    simp [Braid.dartAt, side, lo, hi, ← hpos] <;> rfl

/-- A position that a letter does not cross keeps its arc past the letter. -/
theorem arcAt_succ {j : Fin m} {t : Fin w.length} (h₁ : j ≠ lo w t) (h₂ : j ≠ hi w t) :
    Braid.arcAt v j t.val = Braid.arcAt v j (t.val + 1) :=
  Braid.arcAt_succ_of_not_touches v (t := t.cast hv.symm) fun h =>
    ((mem_lettersAt_cast w v hv hpos t j).1 h).elim h₁ h₂

/-- Outside the blocks a row joins two columns on one arc. -/
theorem colArc_colO (x : Row w) (hx : ∀ t u, x ≠ .block t u) :
    colArc w v (colIdx w (colO w x)) = colArc w v (colIdx w (colX w (crossings w) x)) := by
  simp only [colArc, OrderIso.symm_apply_apply]
  rcases x with j | ⟨j, t⟩ | ⟨t, u⟩
  · simp [colO, colX, position, height, ← Braid.arcAt_length v j, hv]
  · have hX : Braid.arcAt v (position w (colX w (crossings w) (.strand j t)))
        (height w (colX w (crossings w) (.strand j t))) = Braid.arcAt v j t.val := by
      by_cases h : t = Fin.last w.length
      · subst h
        simp [colX, position, height]
      · simp [colX, position, height, h]
    rw [hX]
    induction t using Fin.cases with
    | zero => simp [colO, position, height]
    | succ t =>
      simp only [colO, Fin.succ_ne_zero, dite_false, Fin.pred_succ, Fin.val_succ]
      split_ifs with h₁ h₂
      · subst h₁
        cases hb : sgn w t <;> simp [position, height, side, hb]
      · subst h₂
        cases hb : sgn w t <;> simp [position, height, side, hb]
      · exact arcAt_succ w v hv hpos h₁ h₂
  · exact absurd rfl (hx t u)

omit hv hpos in
/-- The choice of smoothings of the blocks that corresponds to a state of the diagram: the
oriented smoothing where the sign of the letter differs from the value of the state. -/
def smoothingChoice (hv : v.length = w.length) (s : (Braid.closureDiagram v).State)
    (t : Fin w.length) : Bool :=
  (v.get (t.cast hv.symm)).2 != s (t.cast hv.symm)

omit hv hpos in
/-- The smoothing arcs at a crossing of the closure diagram. -/
theorem smooth_dart (s : (Braid.closureDiagram v).State) (c : Fin v.length) :
    ((v.get c).2 != s c) = true →
      (Braid.closureDiagram v).smooth s (c, 1) = (c, 0) ∧
        (Braid.closureDiagram v).smooth s (c, 2) = (c, 3) := by
  intro h
  cases hb : (v.get c).2 <;> cases hs : s c <;> rw [hb, hs] at h <;> simp at h <;>
    refine ⟨?_, ?_⟩ <;>
    simp only [Diagram.PD.smooth, Braid.closureDiagram, hb, hs] <;>
    rfl

omit hv hpos in
/-- The smoothing arcs at a crossing of the closure diagram, when they do not follow the
orientation. -/
theorem smooth_dart' (s : (Braid.closureDiagram v).State) (c : Fin v.length) :
    ((v.get c).2 != s c) = false →
      (Braid.closureDiagram v).smooth s (c, 1) = (c, 2) ∧
        (Braid.closureDiagram v).smooth s (c, 3) = (c, 0) := by
  intro h
  cases hb : (v.get c).2 <;> cases hs : s c <;> rw [hb, hs] at h <;> simp at h <;>
    refine ⟨?_, ?_⟩ <;>
    simp only [Diagram.PD.smooth, Braid.closureDiagram, hb, hs] <;>
    rfl

/-- The arcs of the columns that come into a block. -/
theorem colArc_incoming (t : Fin w.length) (e : Bool) :
    colArc w v (colIdx w (colO w (rowX w (crossings w) (.exit t e)))) =
      (Braid.closureDiagram v).edgeOf
        (t.cast hv.symm, if (sgn w t ^^ e) then 1 else 2) := by
  rw [colO_rowX_exit]
  simpa [colArc, position, height] using (arcAt_side w v hv hpos t (sgn w t ^^ e)).1

/-- The arcs of the two columns of a block. -/
theorem colArc_exit (t : Fin w.length) (e : Bool) :
    colArc w v (colIdx w (.exit t e)) =
      (Braid.closureDiagram v).edgeOf
        (t.cast hv.symm, if (sgn w t ^^ e) then 3 else 0) := by
  have := (arcAt_side w v hv hpos t (!(sgn w t ^^ e))).2
  cases he : (sgn w t ^^ e) <;> simpa [colArc, position, height, he] using this

/-- Joined columns lie on one circle. -/
theorem circleOf_colArc_of_smoothingJoin {s : (Braid.closureDiagram v).State}
    {a c : Fin (size w)} (h : (diagram w (crossings w)).SmoothingJoin (colW w) (colE w)
      (smoothingChoice w v hv s) a c) :
    (Braid.closureDiagram v).circleOf s (colArc w v a) =
      (Braid.closureDiagram v).circleOf s (colArc w v c) := by
  have hs : ∀ (t : Fin w.length) (i j : ZMod 4),
      (Braid.closureDiagram v).smooth s (t.cast hv.symm, i) = (t.cast hv.symm, j) →
      (Braid.closureDiagram v).circleOf s ((Braid.closureDiagram v).edgeOf (t.cast hv.symm, i)) =
        (Braid.closureDiagram v).circleOf s ((Braid.closureDiagram v).edgeOf (t.cast hv.symm, j)) :=
    fun t i j h => by
      rw [(Braid.closureDiagram v).circleOf_edgeOf, (Braid.closureDiagram v).circleOf_edgeOf,
        ← (Braid.closureDiagram v).dartCircle_smooth s (t.cast hv.symm, i), h]
      rfl
  cases h with
  | outside hc h =>
    obtain rfl := eq_colO_rowX w h
    obtain ⟨c, rfl⟩ := (colIdx w).surjective c
    rw [(colIdx w).symm_apply_apply, colArc_colO w v hv hpos _ ?_, colX_rowX]
    rintro t u hx
    have : c = colX w (crossings w) (.block t u) := by rw [← hx, colX_rowX]
    subst this
    simp only [colX, colW, colE, ne_eq, EmbeddingLike.apply_eq_iff_eq] at hc
    have := hc t
    revert this
    cases sgn w t <;> cases u <;> simp [crossings]
  | @orientedW t a hr h =>
    obtain rfl := eq_colO_rowX w h
    rw [colE, colW, (colIdx w).symm_apply_apply, colArc_incoming w v hv hpos,
      colArc_exit w v hv hpos]
    obtain ⟨h₁, h₂⟩ := smooth_dart v s (t.cast hv.symm) hr
    cases sgn w t
    · exact hs t 1 0 h₁
    · exact hs t 2 3 h₂
  | @orientedE t a hr h =>
    obtain rfl := eq_colO_rowX w h
    rw [colE, colW, (colIdx w).symm_apply_apply, colArc_incoming w v hv hpos,
      colArc_exit w v hv hpos]
    obtain ⟨h₁, h₂⟩ := smooth_dart v s (t.cast hv.symm) hr
    cases sgn w t
    · exact hs t 2 3 h₂
    · exact hs t 1 0 h₁
  | @incoming t a b hr ha hb =>
    obtain rfl := eq_colO_rowX w ha
    obtain rfl := eq_colO_rowX w hb
    rw [colE, colW, (colIdx w).symm_apply_apply, (colIdx w).symm_apply_apply,
      colArc_incoming w v hv hpos,
      colArc_incoming w v hv hpos]
    obtain ⟨h₁, -⟩ := smooth_dart' v s (t.cast hv.symm) hr
    cases sgn w t
    · exact (hs t 1 2 h₁).symm
    · exact hs t 1 2 h₁
  | @outgoing t hr =>
    rw [colE, colW, colArc_exit w v hv hpos, colArc_exit w v hv hpos]
    obtain ⟨-, h₂⟩ := smooth_dart' v s (t.cast hv.symm) hr
    cases sgn w t
    · exact (hs t 3 0 h₂).symm
    · exact hs t 3 0 h₂

/-- **The circles of the smoothings of the designed grid are those of the closure diagram.**  Two
columns are joined in the smoothing of the blocks that corresponds to a state exactly when their
arcs lie on one circle of the state. -/
theorem eqvGen_smoothingJoin_iff (s : (Braid.closureDiagram v).State) (a c : Fin (size w)) :
    EqvGen ((diagram w (crossings w)).SmoothingJoin (colW w) (colE w)
        (smoothingChoice w v hv s)) a c ↔
      (Braid.closureDiagram v).circleOf s (colArc w v a) =
        (Braid.closureDiagram v).circleOf s (colArc w v c) := by
  set R := (diagram w (crossings w)).SmoothingJoin (colW w) (colE w) (smoothingChoice w v hv s)
  constructor
  · intro h
    induction h with
    | rel x y h => exact circleOf_colArc_of_smoothingJoin w v hv hpos h
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hout : ∀ x : Row w, (∀ t u, x ≠ .block t u) →
      Quot.mk R (colIdx w (colO w x)) = Quot.mk R (colIdx w (colX w (crossings w) x)) := by
    intro x hx
    refine Quot.sound (.outside (fun t => ?_) ?_)
    · simp only [colW, colE, ne_eq, EmbeddingLike.apply_eq_iff_eq]
      constructor <;> intro h <;>
        exact absurd ((rowX_colX w (crossings w) x).symm.trans (congrArg (rowX w _) h))
          (hx t _)
    · rw [diagram_O, diagram_X, rowO_colO, rowX_colX]
  let Φ : Fin m → ℕ → Quot R := fun k t => Quot.mk R (columnAt w k t)
  have hΦX : ∀ (j : Fin m) (t : Fin (w.length + 1)),
      Quot.mk R (colIdx w (colX w (crossings w) (.strand j t))) = Φ j t.val := by
    intro j t
    by_cases h : t = Fin.last w.length
    · subst h
      simp [Φ, colX, columnAt]
    · have : t.val < w.length := Fin.val_lt_last h
      simp [Φ, colX, columnAt, h, this]
      rfl
  have hcol : ∀ x, Quot.mk R (colIdx w x) = Φ (position w x) (height w x) := by
    intro x
    rcases x with k | ⟨t, k⟩ | ⟨t, e⟩ | k
    · change _ = Φ k ((0 : Fin (w.length + 1)) : ℕ)
      rw [← hΦX k 0, ← hout _ (by simp), show colO w (.strand k 0) = .left k by simp [colO]]
    · simp [Φ, position, height, columnAt]
    · have hne := lo_ne_hi w t
      change _ = Φ _ (t.succ : ℕ)
      rw [← hΦX, ← hout _ (by simp)]
      congr 2
      cases hb : sgn w t <;> cases e <;> simp [position, colO, side, hb, hne.symm]
    · simp [Φ, position, height, columnAt]
  have hsucc : ∀ (p : Fin m) (t : Fin v.length), t ∉ Braid.lettersAt v p.val →
      Φ p t.val = Φ p (t.val + 1) := by
    intro p t ht
    have hlo : ¬ (p = lo w (t.cast hv) ∨ p = hi w (t.cast hv)) := fun h =>
      ht (by simpa using (mem_lettersAt_cast w v hv hpos (t.cast hv) p).2 h)
    rw [not_or] at hlo
    rw [show t.val + 1 = (t.cast hv).succ.val from rfl, ← hΦX, ← hout _ (by simp)]
    rw [show colO w (.strand p (t.cast hv).succ) = .step (t.cast hv) p by
      simp [colO, hlo.1, hlo.2], hcol]
    rfl
  have hwrap : ∀ p : Fin m, Φ p v.length = Φ p 0 := by
    intro p
    have h₁ := hout (.top p) (by simp)
    simp only [colO, colX] at h₁
    rw [hcol, hcol] at h₁
    rw [hv]
    simpa [position, height] using h₁
  have hle : ∀ x : Col w, height w x ≤ v.length := fun x => by
    rw [hv]
    exact height_le w x
  choose pE tE htE heE using Braid.exists_eq_arcAt v
  let g : (Braid.closureDiagram v).Edge → Quot R := fun e => Φ (pE e) (tE e)
  have hg : ∀ x, g (colArc w v x) = Quot.mk R x := by
    intro x
    obtain ⟨x, rfl⟩ := (colIdx w).surjective x
    rw [hcol]
    refine Braid.eq_of_arcAt_invariant v Φ hsucc hwrap (htE _) (hle x) ?_
    rw [← heE]
    simp [colArc]
  have hgS : ∀ d : (Braid.closureDiagram v).Dart,
      g ((Braid.closureDiagram v).edgeOf ((Braid.closureDiagram v).smooth s d)) =
        g ((Braid.closureDiagram v).edgeOf d) := by
    rintro ⟨c, i⟩
    obtain ⟨t, rfl⟩ : ∃ t : Fin w.length, t.cast hv.symm = c := ⟨Fin.cast hv c, Fin.ext rfl⟩
    have hA : ∀ e : Bool,
        g ((Braid.closureDiagram v).edgeOf (t.cast hv.symm, if (sgn w t ^^ e) then 1 else 2)) =
        Quot.mk R (colIdx w (colO w (rowX w (crossings w) (.exit t e)))) := fun e => by
      rw [← colArc_incoming w v hv hpos, hg]
    have hB : ∀ e : Bool,
        g ((Braid.closureDiagram v).edgeOf (t.cast hv.symm, if (sgn w t ^^ e) then 3 else 0)) =
        Quot.mk R (colIdx w (.exit t e)) := fun e => by
      rw [← colArc_exit w v hv hpos, hg]
    have hO : ∀ e : Bool, (diagram w (crossings w)).O
        (colIdx w (colO w (rowX w (crossings w) (.exit t e)))) =
        (diagram w (crossings w)).X (colIdx w (.exit t e)) := fun e => by
      rw [diagram_O, diagram_X, rowO_colO]
    have hA0 := hA false
    have hA1 := hA true
    have hB0 := hB false
    have hB1 := hB true
    have hgo : ∀ i j : ZMod 4,
        (Braid.closureDiagram v).smooth s (t.cast hv.symm, i) = (t.cast hv.symm, j) →
        g ((Braid.closureDiagram v).edgeOf (t.cast hv.symm, i)) =
          g ((Braid.closureDiagram v).edgeOf (t.cast hv.symm, j)) →
        ∀ k, k = i ∨ k = j →
          g ((Braid.closureDiagram v).edgeOf
              ((Braid.closureDiagram v).smooth s (t.cast hv.symm, k))) =
            g ((Braid.closureDiagram v).edgeOf (t.cast hv.symm, k)) := by
      rintro i j hij he k (rfl | rfl)
      · exact (congrArg (fun d => g ((Braid.closureDiagram v).edgeOf d)) hij).trans he.symm
      · refine Eq.trans (congrArg (fun d => g ((Braid.closureDiagram v).edgeOf d)) ?_) he
        have h' := congrArg ((Braid.closureDiagram v).smooth s) hij
        rw [(Braid.closureDiagram v).smooth_involutive s] at h'
        exact h'.symm
    have hi : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    cases hr : smoothingChoice w v hv s t
    · obtain ⟨h₁, h₂⟩ := smooth_dart' v s _ hr
      have hin := Quot.sound (r := R) (.incoming hr (hO false) (hO true))
      have hex : Quot.mk R (colW w t) = Quot.mk R (colE w t) := Quot.sound (.outgoing hr)
      have e : g ((Braid.closureDiagram v).edgeOf (t.cast hv.symm, 1)) =
            g ((Braid.closureDiagram v).edgeOf (t.cast hv.symm, 2)) ∧
          g ((Braid.closureDiagram v).edgeOf (t.cast hv.symm, 3)) =
            g ((Braid.closureDiagram v).edgeOf (t.cast hv.symm, 0)) := by
        cases hb : sgn w t <;> rw [hb] at hA0 hA1 hB0 hB1 <;>
          simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, if_false, if_true] at hA0 hA1 hB0 hB1 <;>
          rw [hA0, hA1, hB0, hB1]
        exacts [⟨hin.symm, hex.symm⟩, ⟨hin, hex⟩]
      rcases hi i with h | h | h | h
      exacts [hgo 3 0 h₂ e.2 i (.inr h), hgo 1 2 h₁ e.1 i (.inl h), hgo 1 2 h₁ e.1 i (.inr h),
        hgo 3 0 h₂ e.2 i (.inl h)]
    · obtain ⟨h₁, h₂⟩ := smooth_dart v s _ hr
      have hW := Quot.sound (r := R) (.orientedW hr (hO true))
      have hE := Quot.sound (r := R) (.orientedE hr (hO false))
      have e : g ((Braid.closureDiagram v).edgeOf (t.cast hv.symm, 1)) =
            g ((Braid.closureDiagram v).edgeOf (t.cast hv.symm, 0)) ∧
          g ((Braid.closureDiagram v).edgeOf (t.cast hv.symm, 2)) =
            g ((Braid.closureDiagram v).edgeOf (t.cast hv.symm, 3)) := by
        cases hb : sgn w t <;> rw [hb] at hA0 hA1 hB0 hB1 <;>
          simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, if_false, if_true] at hA0 hA1 hB0 hB1 <;>
          rw [hA0, hA1, hB0, hB1]
        exacts [⟨hW, hE⟩, ⟨hE, hW⟩]
      rcases hi i with h | h | h | h
      exacts [hgo 1 0 h₁ e.1 i (.inr h), hgo 1 0 h₁ e.1 i (.inl h), hgo 2 3 h₂ e.2 i (.inl h),
        hgo 2 3 h₂ e.2 i (.inr h)]
  intro h
  have key : ∀ e e',
      (Braid.closureDiagram v).circleOf s e = (Braid.closureDiagram v).circleOf s e' →
        g e = g e' := by
    rintro (q | l) (q' | l') he
    · induction q using Quotient.inductionOn with
      | h d =>
      induction q' using Quotient.inductionOn with
      | h d' =>
      have hd := ((Braid.closureDiagram v).dartCircle_eq_iff_circleSetoid s d d').1 he
      change g ((Braid.closureDiagram v).edgeOf d) = g ((Braid.closureDiagram v).edgeOf d')
      clear he
      induction hd with
      | rel x y h =>
        rcases h with rfl | rfl
        · exact congrArg g (congrArg Sum.inl (Quotient.sound'
            (((Braid.closureDiagram v).edgeSetoid_iff _ _).2
            (Or.inr rfl))))
        · exact (hgS x).symm
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    · induction q using Quotient.inductionOn with
      | h d => exact absurd he ((Braid.closureDiagram v).dartCircle_ne_loopCircle s d l')
    · induction q' using Quotient.inductionOn with
      | h d => exact absurd he.symm ((Braid.closureDiagram v).dartCircle_ne_loopCircle s d l)
    · exact congrArg g (congrArg Sum.inr ((Braid.closureDiagram v).loopCircle_injective s he))
  exact Quot.eqvGen_exact (by rw [← hg a, ← hg c]; exact key _ _ h)

end BraidGrid

end Grid

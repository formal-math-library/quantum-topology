/-
Curves with straight ends in plane sites, continued by straight data in the sites.
-/
import Canon.DefectTQFT.RTDefect.Proofs.DualDrawing.FlatGraph
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.StraightSketch

/-!
# Fillings of the sites of curves

Curves on a surface run straight, near their ends, into the columns of embedded planes, the sites,
and meet no column otherwise.  A filling puts straight data into every site, continuing the curves
to their rectangles; its curves are, away from the sites, the given ones and, in every site, the
straight ribbons of the data.

## Main definitions

* `FieldTheoryResults.RTDefect.LegSystem`: curves with straight ends in sites.
* `FieldTheoryResults.RTDefect.LegSystem.Filling`: straight data in every site, continuing the curves.
* `FieldTheoryResults.RTDefect.LegSystem.Filling.curveOf`: the curves of a filling.

## Main results

* `FieldTheoryResults.RTDefect.LegSystem.Filling.point_cases`: the points of the curves.
-/

open Set Filter Topology CategoryTheory MonoidalCategory DefectTQFT.RTDefect
open RibbonGraphB (level unitSquare)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

/-- Curves whose ends run straight up into embedded planes. -/
structure LegSystem (F : BordismB.ClosedOrientedManifold 2) (E S : Type) where
  /-- The curves. -/
  core : E → ℝ → F.carrier
  /-- The planes. -/
  site : S → ℝ × ℝ → F.carrier
  /-- The plane at an end. -/
  siteOf : E → Bool → S
  /-- The place of an end in its plane. -/
  place : E → Bool → ℝ
  /-- The height along a straight end. -/
  height : E → Bool → ℝ → ℝ
  /-- The time up to which an end is straight. -/
  window : E → Bool → ℝ
  core_smooth : ∀ e, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (core e)
  core_regular : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡 2) (core e) s (1 : ℝ) ≠ 0
  core_injective : ∀ e e', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    core e s = core e' s' → e = e' ∧ s = s'
  site_smooth : ∀ t, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (site t)
  site_injective : ∀ t t' q q', site t q = site t' q' → t = t' ∧ q = q'
  site_positive : ∀ t q, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt
    F.orientation (site t) q
  height_smooth : ∀ e b, ContDiff ℝ ∞ (height e b)
  height_deriv : ∀ e b s, 0 < deriv (height e b) s
  place_mem : ∀ e b, place e b ∈ Ioo (0 : ℝ) 1
  window_mem : ∀ e b, window e b ∈ Ioo (0 : ℝ) 1
  window_lt : ∀ e, window e false < window e true
  height_window : ∀ e b, height e b (window e b) = if b then -(3 / 2) else 5 / 2
  height_level : ∀ e b, height e b (level b) = if b then 1 / 3 else 2 / 3
  straight : ∀ e b, ∀ s ∈ uIcc (window e b) (level b),
    core e s = site (siteOf e b) (place e b, height e b s)
  clear : ∀ e t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (-(3 / 2) : ℝ) (5 / 2),
    core e s = site t q → ∃ b, siteOf e b = t ∧ s ∈ uIcc (window e b) (level b)

namespace LegSystem

variable {F : BordismB.ClosedOrientedManifold 2} {E S : Type} (L : LegSystem F E S)

/-- A height increases. -/
theorem strictMono_height (e : E) (b : Bool) : StrictMono (L.height e b) :=
  strictMono_of_deriv_pos (L.height_deriv e b)

/-- The time at which a straight end is half way from the border to its plane. -/
theorem exists_cut (e : E) (b : Bool) :
    ∃ m, (if b then L.window e b < m ∧ m < 1 else 0 < m ∧ m < L.window e b) ∧
      L.height e b m = if b then -(1 / 2) else 3 / 2 := by
  have hc := (L.height_smooth e b).continuous
  have hw := L.height_window e b
  have hl := L.height_level e b
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, level] at hw hl ⊢
  · obtain ⟨m, hm, e'⟩ := intermediate_value_Ioo (L.window_mem e false).1.le hc.continuousOn
      (show (3 / 2 : ℝ) ∈ Ioo (L.height e false 0) (L.height e false (L.window e false)) by
        rw [hl, hw]; constructor <;> norm_num)
    exact ⟨m, hm, e'⟩
  · obtain ⟨m, hm, e'⟩ := intermediate_value_Ioo (L.window_mem e true).2.le hc.continuousOn
      (show (-(1 / 2) : ℝ) ∈ Ioo (L.height e true (L.window e true)) (L.height e true 1) by
        rw [hl, hw]; constructor <;> norm_num)
    exact ⟨m, hm, e'⟩

/-- That time. -/
def cut (e : E) (b : Bool) : ℝ :=
  (L.exists_cut e b).choose

/-- The cuts lie beyond the windows. -/
theorem cut_bounds (e : E) :
    (0 < L.cut e false ∧ L.cut e false < L.window e false) ∧
      L.window e true < L.cut e true ∧ L.cut e true < 1 :=
  ⟨(L.exists_cut e false).choose_spec.1, (L.exists_cut e true).choose_spec.1⟩

/-- The height at a cut. -/
theorem height_cut (e : E) (b : Bool) :
    L.height e b (L.cut e b) = if b then -(1 / 2) else 3 / 2 :=
  (L.exists_cut e b).choose_spec.2

/-- Straight data in every site, continuing the curves. -/
structure Filling {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) where
  /-- The data in a site. -/
  data : S → StraightData A
  /-- The ribbon continuing an end. -/
  line : ∀ e b, (data (L.siteOf e b)).Ribbon
  /-- The height along a continued end. -/
  clock : E → Bool → ℝ → ℝ
  line_injective :
    Function.Injective fun p : E × Bool =>
      (⟨L.siteOf p.1 p.2, line p.1 p.2⟩ : Σ t, (data t).Ribbon)
  place_line : ∀ e b, (data _).place (line e b) = L.place e b
  levels_line : ∀ e (b : Bool),
    if b then ((data _).levels (line e b)).1 ≤ -(3 / 2) ∧
      ((data _).levels (line e b)).2 ∈ Ioo (0 : ℝ) 1
    else ((data _).levels (line e b)).1 ∈ Ioo (0 : ℝ) 1 ∧
      5 / 2 ≤ ((data _).levels (line e b)).2
  levels_inner : ∀ p : Σ t, (data t).Ribbon,
    (∀ e b, (⟨L.siteOf e b, line e b⟩ : Σ t, (data t).Ribbon) ≠ p) →
      ((data p.1).levels p.2).1 ∈ Ioo (0 : ℝ) 1 ∧ ((data p.1).levels p.2).2 ∈ Ioo (0 : ℝ) 1
  attached_start : ∀ t r, ((data t).levels r).1 ∈ Ioo (0 : ℝ) 1 → ∃ c, r ∈ (data t).above c
  attached_finish : ∀ t r, ((data t).levels r).2 ∈ Ioo (0 : ℝ) 1 → ∃ c, r ∈ (data t).below c
  rect_mem : ∀ t c, 0 < ((data t).rect c).2.1 ∧ ((data t).rect c).2.2 < 1
  clock_smooth : ∀ e b, ContDiff ℝ ∞ (clock e b)
  clock_deriv : ∀ e b s, 0 < deriv (clock e b) s
  clock_agree : ∀ e b, ∀ s ∈ uIcc (L.window e b) (level b),
    (if b then L.height e b s ≤ -(1 / 4) else 5 / 4 ≤ L.height e b s) →
      clock e b s = L.height e b s
  clock_level : ∀ e b, clock e b (level b) =
    if b then ((data _).levels (line e b)).2 else ((data _).levels (line e b)).1

namespace Filling

variable {L} {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} (R : L.Filling A)

/-- The ribbons of all sites. -/
abbrev Piece : Type :=
  Σ t, (R.data t).Ribbon

/-- The piece at an end. -/
abbrev endPiece (e : E) (b : Bool) : R.Piece :=
  ⟨L.siteOf e b, R.line e b⟩

/-- A piece which continues no curve. -/
def IsInner (p : R.Piece) : Prop :=
  ∀ e b, R.endPiece e b ≠ p

/-- The ribbons of the filled graph. -/
abbrev Strand : Type :=
  E ⊕ {p : R.Piece // R.IsInner p}

/-- The place of a piece. -/
abbrev pieceX (p : R.Piece) : ℝ :=
  (R.data p.1).place p.2

/-- The heights of a piece. -/
abbrev pieceY (p : R.Piece) : ℝ × ℝ :=
  (R.data p.1).levels p.2

/-- A point of a site. -/
abbrev piecePoint (p : R.Piece) (u : ℝ) : F.carrier :=
  L.site p.1 (R.pieceX p, u)

open Classical in
/-- The ribbon of a piece. -/
def strandOf (p : R.Piece) : R.Strand :=
  if h : ∃ eb : E × Bool, R.endPiece eb.1 eb.2 = p then .inl h.choose.1
  else .inr ⟨p, fun e b he => h ⟨(e, b), he⟩⟩

open Classical in
/-- The height along a piece. -/
def time (p : R.Piece) : ℝ → ℝ :=
  if h : ∃ eb : E × Bool, R.endPiece eb.1 eb.2 = p then R.clock h.choose.1 h.choose.2
  else fun s => (R.pieceY p).1 + ((R.pieceY p).2 - (R.pieceY p).1) * s

open Classical in
/-- The times along a piece. -/
def span (p : R.Piece) : Set ℝ :=
  if h : ∃ eb : E × Bool, R.endPiece eb.1 eb.2 = p then
    uIcc (L.window h.choose.1 h.choose.2) (level h.choose.2)
  else Icc 0 1

/-- The ribbon, height and times of an end piece. -/
theorem endPiece_spec (e : E) (b : Bool) :
    R.strandOf (R.endPiece e b) = .inl e ∧ R.time (R.endPiece e b) = R.clock e b ∧
      R.span (R.endPiece e b) = uIcc (L.window e b) (level b) := by
  have h : ∃ eb : E × Bool, R.endPiece eb.1 eb.2 = R.endPiece e b := ⟨(e, b), rfl⟩
  have hc : h.choose = (e, b) := R.line_injective h.choose_spec
  refine ⟨?_, ?_, ?_⟩ <;> simp only [strandOf, time, span, dif_pos h] <;> rw [hc]

/-- The ribbon, height and times of an inner piece. -/
theorem inner_spec (p : {p : R.Piece // R.IsInner p}) :
    R.strandOf p.1 = .inr p ∧
      R.time p.1 = (fun s => (R.pieceY p.1).1 + ((R.pieceY p.1).2 - (R.pieceY p.1).1) * s) ∧
      R.span p.1 = Icc 0 1 := by
  have h : ¬ ∃ eb : E × Bool, R.endPiece eb.1 eb.2 = p.1 := fun ⟨eb, h⟩ => p.2 eb.1 eb.2 h
  refine ⟨?_, ?_, ?_⟩ <;> simp only [strandOf, time, span, dif_neg h]

/-- A piece continues a curve or is inner. -/
theorem piece_cases (p : R.Piece) :
    (∃ e b, p = R.endPiece e b) ∨ ∃ q : {p : R.Piece // R.IsInner p}, p = q.1 := by
  by_cases h : R.IsInner p
  · exact Or.inr ⟨⟨p, h⟩, rfl⟩
  · simp only [IsInner, not_forall, not_not] at h
    obtain ⟨e, b, h⟩ := h
    exact Or.inl ⟨e, b, h.symm⟩

/-- The curve of an edge in the filled graph. -/
def edgeCurve (e : E) (s : ℝ) : F.carrier :=
  if L.cut e true ≤ s then L.site (L.siteOf e true) (L.place e true, R.clock e true s)
  else if s ≤ L.cut e false then L.site (L.siteOf e false) (L.place e false, R.clock e false s)
  else L.core e s

/-- The curves of the filled graph. -/
def curveOf : R.Strand → ℝ → F.carrier
  | .inl e => R.edgeCurve e
  | .inr q => fun s => R.piecePoint q.1 (R.time q.1 s)

/-- After its upper window a curve is its end piece. -/
theorem edgeCurve_high {e : E} {s : ℝ} (hs : L.window e true ≤ s) :
    R.edgeCurve e s = R.piecePoint (R.endPiece e true) (R.clock e true s) := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := L.cut_bounds e
  show _ = L.site (L.siteOf e true) ((R.data _).place (R.line e true), _)
  rw [R.place_line]
  by_cases h : L.cut e true ≤ s
  · exact if_pos h
  · have hside : s ∈ uIcc (L.window e true) (level true) :=
      Icc_subset_uIcc ⟨hs, by simpa [level] using (not_le.1 h).le.trans h3.le⟩
    have hlow : L.height e true s ≤ -(1 / 4) := by
      refine ((L.strictMono_height e true).monotone (not_le.1 h).le).trans ?_
      rw [L.height_cut]; norm_num
    rw [edgeCurve, if_neg h, if_neg (by linarith [L.window_lt e] : ¬ s ≤ L.cut e false),
      L.straight e true s hside, R.clock_agree e true s hside (by simpa using hlow)]

/-- Before its lower window a curve is its end piece. -/
theorem edgeCurve_low {e : E} {s : ℝ} (hs : s ≤ L.window e false) :
    R.edgeCurve e s = R.piecePoint (R.endPiece e false) (R.clock e false s) := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := L.cut_bounds e
  show _ = L.site (L.siteOf e false) ((R.data _).place (R.line e false), _)
  rw [R.place_line]
  have hn : ¬ L.cut e true ≤ s := by linarith [L.window_lt e]
  by_cases h : s ≤ L.cut e false
  · rw [edgeCurve, if_neg hn, if_pos h]
  · have hside : s ∈ uIcc (L.window e false) (level false) :=
      Icc_subset_uIcc' ⟨by simpa [level] using h0.le.trans (not_le.1 h).le, hs⟩
    have hhigh : 5 / 4 ≤ L.height e false s := by
      refine le_trans ?_ ((L.strictMono_height e false).monotone (not_le.1 h).le)
      rw [L.height_cut]; norm_num
    rw [edgeCurve, if_neg hn, if_neg h, L.straight e false s hside,
      R.clock_agree e false s hside (by simpa using hhigh)]

/-- Between the cuts a curve is the given one. -/
theorem edgeCurve_core {e : E} {s : ℝ} (hs : s ∈ Ioo (L.cut e false) (L.cut e true)) :
    R.edgeCurve e s = L.core e s := by
  rw [edgeCurve, if_neg (not_le.2 hs.2), if_neg (not_le.2 hs.1)]

/-- Near the middle times a curve is the given one. -/
theorem eventually_edgeCurve_core {e : E} {s : ℝ}
    (hs : s ∈ Icc (L.window e false) (L.window e true)) :
    R.edgeCurve e =ᶠ[𝓝 s] L.core e := by
  obtain ⟨⟨-, h1⟩, h2, -⟩ := L.cut_bounds e
  exact eventually_of_mem (isOpen_Ioo.mem_nhds ⟨h1.trans_le hs.1, hs.2.trans_lt h2⟩)
    fun _ hy => R.edgeCurve_core hy

/-- The values along the piece. -/
theorem time_facts (p : R.Piece) :
    ContDiff ℝ ∞ (R.time p) ∧ ∀ s, 0 < deriv (R.time p) s := by
  rcases R.piece_cases p with ⟨e, b, rfl⟩ | ⟨q, rfl⟩
  · rw [(R.endPiece_spec e b).2.1]
    exact ⟨R.clock_smooth e b, R.clock_deriv e b⟩
  · rw [(R.inner_spec q).2.1]
    refine ⟨contDiff_const.add (contDiff_const.mul contDiff_id), fun s => ?_⟩
    have h := (R.data q.1.1).levels_lt q.1.2
    have hd := ((hasDerivAt_id s).const_mul
      ((R.pieceY q.1).2 - (R.pieceY q.1).1)).const_add (R.pieceY q.1).1
    simp only [mul_one] at hd
    exact hd.deriv.symm ▸ sub_pos.2 h

/-- Heights increase along a piece. -/
theorem strictMono_time (p : R.Piece) : StrictMono (R.time p) :=
  strictMono_of_deriv_pos (R.time_facts p).2

/-- A piece lies over its heights within the widened column. -/
theorem time_mem {p : R.Piece} {s : ℝ} (hs : s ∈ R.span p) :
    s ∈ Icc (0 : ℝ) 1 ∧ R.time p s ∈ Icc (R.pieceY p).1 (R.pieceY p).2 ∩
      Icc (-(3 / 2)) (5 / 2) := by
  have hm := (R.strictMono_time p).monotone
  rcases R.piece_cases p with ⟨e, b, rfl⟩ | ⟨q, rfl⟩
  · rw [(R.endPiece_spec e b).2.2] at hs
    rw [(R.endPiece_spec e b).2.1] at hm ⊢
    have hwin : R.clock e b (L.window e b) = L.height e b (L.window e b) := by
      refine R.clock_agree e b _ left_mem_uIcc ?_
      rw [L.height_window]
      cases b <;> norm_num
    have hl := R.levels_line e b
    have hlev := R.clock_level e b
    rw [L.height_window] at hwin
    have hw := L.window_mem e b
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true, level] at hs hl hlev hwin
    · rw [uIcc_of_ge hw.1.le] at hs
      have a1 := hm hs.1; have a2 := hm hs.2
      rw [hlev] at a1; rw [hwin] at a2
      refine ⟨⟨hs.1, hs.2.trans hw.2.le⟩, ⟨a1, ?_⟩, ?_, a2⟩
      · exact a2.trans hl.2
      · linarith [hl.1.1]
    · rw [uIcc_of_le hw.2.le] at hs
      have a1 := hm hs.1; have a2 := hm hs.2
      rw [hwin] at a1; rw [hlev] at a2
      refine ⟨⟨hw.1.le.trans hs.1, hs.2⟩, ⟨?_, a2⟩, a1, ?_⟩
      · exact hl.1.trans a1
      · linarith [hl.2.2]
  · rw [(R.inner_spec q).2.2] at hs
    obtain ⟨h1, h2⟩ := R.levels_inner q.1 q.2
    have a1 := hm hs.1; have a2 := hm hs.2
    rw [(R.inner_spec q).2.1] at a1 a2 ⊢
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at a1 a2
    refine ⟨hs, ⟨a1, a2⟩, ?_, ?_⟩ <;> linarith [h1.1, h2.2]

/-- Every height of a piece is met. -/
theorem exists_time (p : R.Piece) {u : ℝ} (hu : u ∈ Icc (R.pieceY p).1 (R.pieceY p).2)
    (hu' : u ∈ Icc (-(3 / 2) : ℝ) (5 / 2)) : ∃ s ∈ R.span p, R.time p s = u := by
  have hc := (R.time_facts p).1.continuous.continuousOn (s := R.span p)
  rcases R.piece_cases p with ⟨e, b, rfl⟩ | ⟨q, rfl⟩
  · rw [(R.endPiece_spec e b).2.2, (R.endPiece_spec e b).2.1] at hc ⊢
    refine intermediate_value_uIcc hc ?_
    have hwin : R.clock e b (L.window e b) = L.height e b (L.window e b) := by
      refine R.clock_agree e b _ left_mem_uIcc ?_
      rw [L.height_window]
      cases b <;> norm_num
    rw [hwin, L.height_window, R.clock_level]
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact Icc_subset_uIcc' ⟨hu.1, hu'.2⟩
    · exact Icc_subset_uIcc ⟨hu'.1, hu.2⟩
  · rw [(R.inner_spec q).2.2, (R.inner_spec q).2.1] at hc ⊢
    exact intermediate_value_Icc zero_le_one hc (by simpa using hu)

/-- The bases of a piece which lie in the column. -/
theorem time_level (p : R.Piece) (top : Bool)
    (h : (if top then (R.pieceY p).2 else (R.pieceY p).1) ∈ Ioo (0 : ℝ) 1) :
    level top ∈ R.span p ∧
      R.time p (level top) = if top then (R.pieceY p).2 else (R.pieceY p).1 := by
  rcases R.piece_cases p with ⟨e, b, rfl⟩ | ⟨q, rfl⟩
  · obtain rfl : b = top := by
      have hl := R.levels_line e b
      cases b <;> cases top <;> simp only [Bool.false_eq_true, if_false, if_true] at h hl <;>
        first | rfl | (exfalso; linarith [h.1, h.2, hl.1, hl.2])
    rw [(R.endPiece_spec e b).2.2, (R.endPiece_spec e b).2.1]
    exact ⟨right_mem_uIcc, R.clock_level e b⟩
  · rw [(R.inner_spec q).2.2, (R.inner_spec q).2.1]
    cases top <;> simp [level]

/-- Along its times a piece is the curve of its ribbon. -/
theorem curveOf_strandOf {p : R.Piece} {s : ℝ} (hs : s ∈ R.span p) :
    R.curveOf (R.strandOf p) s = R.piecePoint p (R.time p s) ∧
      (R.time p s ∈ Ioo (-(3 / 2) : ℝ) (5 / 2) →
        R.curveOf (R.strandOf p) =ᶠ[𝓝 s] fun r => R.piecePoint p (R.time p r)) := by
  rcases R.piece_cases p with ⟨e, b, rfl⟩ | ⟨q, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := R.endPiece_spec e b
    rw [h3] at hs
    rw [h1, h2]
    have hw := L.window_mem e b
    have hwin : s = L.window e b → R.clock e b s = if b then -(3 / 2) else 5 / 2 := by
      rintro rfl
      rw [← L.height_window]
      refine R.clock_agree e b _ left_mem_uIcc ?_
      rw [L.height_window]
      cases b <;> norm_num
    cases b <;> simp only [level, Bool.false_eq_true, if_false, if_true] at hs hwin
    · rw [uIcc_of_ge hw.1.le] at hs
      refine ⟨R.edgeCurve_low hs.2, fun hu => ?_⟩
      refine eventually_of_mem (isOpen_Iio.mem_nhds (lt_of_le_of_ne hs.2 fun he => ?_))
        fun _ hr => R.edgeCurve_low (le_of_lt hr)
      rw [hwin he] at hu; exact lt_irrefl _ hu.2
    · rw [uIcc_of_le hw.2.le] at hs
      refine ⟨R.edgeCurve_high hs.1, fun hu => ?_⟩
      refine eventually_of_mem (isOpen_Ioi.mem_nhds (lt_of_le_of_ne hs.1 fun he => ?_))
        fun _ hr => R.edgeCurve_high (le_of_lt hr)
      rw [hwin he.symm] at hu; exact lt_irrefl _ hu.1
  · rw [(R.inner_spec q).1]
    exact ⟨rfl, fun _ => Eventually.of_forall fun _ => rfl⟩

/-- **The points of the curves**: middle points of the given curves, or points of pieces. -/
theorem point_cases (ρ : R.Strand) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∃ e, ρ = .inl e ∧ s ∈ Icc (L.window e false) (L.window e true)) ∨
      ∃ p, R.strandOf p = ρ ∧ s ∈ R.span p ∧ R.time p s ∈ Ioo (-(3 / 2) : ℝ) (5 / 2) := by
  rcases ρ with e | q
  · by_cases hm : s ∈ Icc (L.window e false) (L.window e true)
    · exact Or.inl ⟨e, rfl, hm⟩
    have key : ∀ b, s ∈ uIcc (L.window e b) (level b) → s ≠ L.window e b →
        ∃ p, R.strandOf p = .inl e ∧ s ∈ R.span p ∧ R.time p s ∈ Ioo (-(3 / 2) : ℝ) (5 / 2) := by
      intro b hb hne
      obtain ⟨h1, h2, h3⟩ := R.endPiece_spec e b
      refine ⟨R.endPiece e b, h1, h3 ▸ hb, ?_⟩
      rw [h2]
      have hm := strictMono_of_deriv_pos (R.clock_deriv e b)
      have hwin : R.clock e b (L.window e b) = L.height e b (L.window e b) := by
        refine R.clock_agree e b _ left_mem_uIcc ?_
        rw [L.height_window]
        cases b <;> norm_num
      rw [L.height_window] at hwin
      have hl := R.levels_line e b
      have hlev := R.clock_level e b
      have hw := L.window_mem e b
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true, level] at hb hwin hl hlev
      · rw [uIcc_of_ge hw.1.le] at hb
        have a1 := hm.monotone hb.1
        have a2 := hm (lt_of_le_of_ne hb.2 hne)
        rw [hlev] at a1; rw [hwin] at a2
        exact ⟨by linarith [hl.1.1], a2⟩
      · rw [uIcc_of_le hw.2.le] at hb
        have a1 := hm (lt_of_le_of_ne hb.1 (Ne.symm hne))
        have a2 := hm.monotone hb.2
        rw [hwin] at a1; rw [hlev] at a2
        exact ⟨a1, by linarith [hl.2.2]⟩
    refine Or.inr ?_
    rcases not_and_or.1 hm with h | h
    · exact key false (Icc_subset_uIcc' ⟨hs.1, (not_le.1 h).le⟩) (not_le.1 h).ne
    · exact key true (Icc_subset_uIcc ⟨(not_le.1 h).le, hs.2⟩) (not_le.1 h).ne'
  · obtain ⟨h1, h2, h3⟩ := R.inner_spec q
    refine Or.inr ⟨q.1, h1, h3 ▸ hs, ?_⟩
    obtain ⟨⟨l1, -⟩, -, l4⟩ := R.levels_inner q.1 q.2
    obtain ⟨-, a, -⟩ := R.time_mem (p := q.1) (h3 ▸ hs)
    exact ⟨by linarith [a.1], by linarith [a.2]⟩

/-- Middle points avoid the columns. -/
theorem core_ne_piecePoint {e : E} {s : ℝ} (hs : s ∈ Icc (L.window e false) (L.window e true))
    {t : S} {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (-(3 / 2) : ℝ) (5 / 2)) :
    L.core e s ≠ L.site t q := fun h => by
  obtain ⟨b, rfl, hb⟩ := L.clear e t s
    ⟨(L.window_mem e false).1.le.trans hs.1, hs.2.trans (L.window_mem e true).2.le⟩ q hq h
  have hst := L.straight e b s hb
  rw [h] at hst
  have hq2 : q.2 = L.height e b s := congrArg Prod.snd (L.site_injective _ _ _ _ hst).2
  have hw := L.window_mem e b
  cases b <;> simp only [level, Bool.false_eq_true, if_false, if_true] at hb
  · rw [uIcc_of_ge hw.1.le] at hb
    rw [le_antisymm hb.2 hs.1, L.height_window] at hq2
    simp only [Bool.false_eq_true, if_false] at hq2
    exact absurd hq.2.2 (by rw [hq2]; exact lt_irrefl _)
  · rw [uIcc_of_le hw.2.le] at hb
    rw [le_antisymm hs.2 hb.1, L.height_window] at hq2
    simp only [if_true] at hq2
    exact absurd hq.2.1 (by rw [hq2]; exact lt_irrefl _)

/-- The velocity of a piece. -/
theorem mfderiv_piecePoint (p : R.Piece) (s : ℝ) :
    mfderiv 𝓘(ℝ) (𝓡 2) (fun r => R.piecePoint p (R.time p r)) s (1 : ℝ) =
      deriv (R.time p) s •
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (L.site p.1) (R.pieceX p, R.time p s) ((0 : ℝ), (1 : ℝ)) := by
  have hθ := ((R.time_facts p).1.differentiable (by simp) s).hasDerivAt
  have h := ((L.site_smooth p.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
    ((hasDerivAt_const s (R.pieceX p)).prodMk hθ).hasFDerivAt.hasMFDerivAt
  refine (DFunLike.congr_fun h.mfderiv (1 : ℝ)).trans ?_
  refine Eq.trans (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (L.site p.1) (R.pieceX p, R.time p s))
    (?_ : _ = deriv (R.time p) s • (((0 : ℝ), (1 : ℝ)) : ℝ × ℝ))) (map_smul _ _ _)
  show (1 : ℝ) • ((0 : ℝ), deriv (R.time p) s) = deriv (R.time p) s • ((0 : ℝ), (1 : ℝ))
  simp

/-- The curves are smooth. -/
theorem contMDiff_curveOf (ρ : R.Strand) : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (R.curveOf ρ) := by
  have hline : ∀ p : R.Piece,
      ContMDiff 𝓘(ℝ) (𝓡 2) ∞ fun r => R.piecePoint p (R.time p r) := fun p =>
    (L.site_smooth p.1).comp (contDiff_const.prodMk (R.time_facts p).1).contMDiff
  rcases ρ with e | q
  · intro s
    obtain ⟨⟨-, h1⟩, h2, -⟩ := L.cut_bounds e
    rcases lt_or_ge s (L.window e false) with h | h
    · refine (hline (R.endPiece e false)).contMDiffAt.congr_of_eventuallyEq ?_
      refine eventually_of_mem (isOpen_Iio.mem_nhds h) fun r hr => ?_
      rw [(R.endPiece_spec e false).2.1]
      exact R.edgeCurve_low (le_of_lt hr)
    rcases lt_or_ge (L.window e true) s with h' | h'
    · refine (hline (R.endPiece e true)).contMDiffAt.congr_of_eventuallyEq ?_
      refine eventually_of_mem (isOpen_Ioi.mem_nhds h') fun r hr => ?_
      rw [(R.endPiece_spec e true).2.1]
      exact R.edgeCurve_high (le_of_lt hr)
    exact (L.core_smooth e).contMDiffAt.congr_of_eventuallyEq
      (R.eventually_edgeCurve_core ⟨h, h'⟩)
  · exact hline q.1

/-- The curves are regular. -/
theorem curveOf_regular (ρ : R.Strand) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    mfderiv 𝓘(ℝ) (𝓡 2) (R.curveOf ρ) s (1 : ℝ) ≠ 0 := by
  rcases R.point_cases ρ hs with ⟨e, rfl, hm⟩ | ⟨p, rfl, hp, hu⟩
  · rw [show R.curveOf (.inl e) = R.edgeCurve e from rfl,
      (R.eventually_edgeCurve_core hm).mfderiv_eq]
    exact L.core_regular e s hs
  · rw [((R.curveOf_strandOf hp).2 hu).mfderiv_eq]
    obtain ⟨B, hB, -⟩ := L.site_positive p.1 (R.pieceX p, R.time p s)
    intro h0
    have h1 := (smul_eq_zero.1 ((R.mfderiv_piecePoint p s).symm.trans h0)).resolve_left
      ((R.time_facts p).2 s).ne'
    have h2 : (((0 : ℝ), (1 : ℝ)) : ℝ × ℝ) = (0 : ℝ × ℝ) :=
      B.injective ((hB _).trans (h1.trans (map_zero B).symm))
    simpa using congrArg Prod.snd h2

/-- Distinct times give distinct points. -/
theorem curveOf_injective {ρ ρ' : R.Strand} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : R.curveOf ρ s = R.curveOf ρ' s') : ρ = ρ' ∧ s = s' := by
  have mixed : ∀ {e : E} {u : ℝ} {p : R.Piece} {u' : ℝ},
      u ∈ Icc (L.window e false) (L.window e true) → u' ∈ R.span p →
        R.time p u' ∈ Ioo (-(3 / 2) : ℝ) (5 / 2) →
          R.curveOf (.inl e) u ≠ R.curveOf (R.strandOf p) u' := by
    intro e u p u' hu hp hw heq
    rw [(R.curveOf_strandOf hp).1] at heq
    refine core_ne_piecePoint hu (t := p.1) (q := (R.pieceX p, R.time p u'))
      ⟨Ioo_subset_Icc_self ((R.data p.1).place_mem p.2), hw⟩ ?_
    exact ((R.eventually_edgeCurve_core hu).self_of_nhds).symm.trans heq
  rcases R.point_cases ρ hs with ⟨e, rfl, hm⟩ | ⟨p, rfl, hp, hu⟩ <;>
    rcases R.point_cases ρ' hs' with ⟨e', rfl, hm'⟩ | ⟨p', rfl, hp', hu'⟩
  · have h' : L.core e s = L.core e' s' := by
      rw [← (R.eventually_edgeCurve_core hm).self_of_nhds,
        ← (R.eventually_edgeCurve_core hm').self_of_nhds]
      exact h
    obtain ⟨rfl, rfl⟩ := L.core_injective e e' s hs s' hs' h'
    exact ⟨rfl, rfl⟩
  · exact absurd h (mixed hm hp' hu')
  · exact absurd h.symm (mixed hm' hp hu)
  · rw [(R.curveOf_strandOf hp).1, (R.curveOf_strandOf hp').1] at h
    obtain ⟨t, r⟩ := p
    obtain ⟨t', r'⟩ := p'
    obtain ⟨rfl, hq⟩ := L.site_injective _ _ _ _ h
    obtain rfl : r = r' := (R.data t).place_injective (congrArg Prod.fst hq)
    exact ⟨rfl, (R.strictMono_time _).injective (congrArg Prod.snd hq)⟩

/-- One ribbon has one piece at each end. -/
theorem eq_of_strandOf_eq {p p' : R.Piece} (top : Bool)
    (hp : (if top then (R.pieceY p).2 else (R.pieceY p).1) ∈ Ioo (0 : ℝ) 1)
    (hp' : (if top then (R.pieceY p').2 else (R.pieceY p').1) ∈ Ioo (0 : ℝ) 1)
    (h : R.strandOf p = R.strandOf p') : p = p' := by
  have hbool : ∀ e b, (if top then (R.pieceY (R.endPiece e b)).2
      else (R.pieceY (R.endPiece e b)).1) ∈ Ioo (0 : ℝ) 1 → b = top := by
    intro e b hb
    have hl := R.levels_line e b
    cases b <;> cases top <;> simp only [Bool.false_eq_true, if_false, if_true] at hb hl <;>
      first | rfl | (exfalso; linarith [hb.1, hb.2, hl.1, hl.2])
  rcases R.piece_cases p with ⟨e, b, rfl⟩ | ⟨q, rfl⟩ <;>
    rcases R.piece_cases p' with ⟨e', b', rfl⟩ | ⟨q', rfl⟩ <;>
      simp only [(R.endPiece_spec _ _).1, (R.inner_spec _).1, reduceCtorEq, Sum.inl.injEq,
        Sum.inr.injEq] at h
  · subst h
    rw [hbool _ _ hp, hbool _ _ hp']
  · rw [h]

end Filling

end LegSystem

end FieldTheoryResults.RTDefect

end

/-
Every planar code without free loops has a picture.
-/
import Canon.Lemmas.Diagram.Picture.Basic
import Canon.Lemmas.Diagram.Realization.Planar
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Existence of pictures

In a drawing the middle of a crossing lies on no segment but its two diagonals.  So for a small
`ε` the parallelogram scaled by `3 ε / 2` about the middle misses all other segments.  The
corners are moved to the points at the fraction `ε` of the way from the middle to the old corners
and every path is lengthened at both ends along the diagonals: this is a picture.

## Main results

* `Diagram.PD.IsDrawing.exists_isPicture`: the picture from a drawing.
* `Diagram.PD.IsPlanar.exists_isPicture`: a planar code without free loops has a picture.
-/

open Set Filter Topology

namespace Diagram

namespace PD

variable {D : PD} {path : D.Dart → List (ℝ × ℝ)}

/-- The points of a segment form a compact set. -/
theorem isCompact_segSet (P Q : ℝ × ℝ) : IsCompact (segSet P Q) :=
  (isCompact_Icc (a := (0 : ℝ)) (b := 1)).image (by unfold segPoint; fun_prop)

namespace IsDrawing

variable (h : D.IsDrawing path)

include h

/-- The middle of a crossing is the middle of both diagonals. -/
theorem segPoint_half (d : D.Dart) :
    segPoint (path d).headI (path (D.opp d)).headI (1 / 2) = D.centre path d.1 := by
  obtain ⟨c, i⟩ := d
  have a1 := congrArg Prod.fst (h.corner_add c)
  have a2 := congrArg Prod.snd (h.corner_add c)
  simp only [Prod.fst_add, Prod.snd_add] at a1 a2
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
    (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i
  all_goals
    unfold centre overIndex opp segPoint
    cases D.oddOver c <;>
    · simp only [Bool.false_eq_true, if_true, if_false, zero_add,
        show (1 : ZMod 4) + 2 = 3 by decide, show (2 : ZMod 4) + 2 = 0 by decide,
        show (3 : ZMod 4) + 2 = 1 by decide]
      all_goals refine Prod.ext ?_ ?_ <;> simp only <;> linarith

/-- The points between the middle and a corner, on the diagonal. -/
theorem segPoint_centre (d : D.Dart) (α : ℝ) :
    segPoint (D.centre path d.1) (path d).headI α =
      segPoint (path d).headI (path (D.opp d)).headI ((1 - α) / 2) := by
  rw [← h.segPoint_half d]
  refine Prod.ext ?_ ?_ <;> simp only [segPoint] <;> ring

/-- The four half diagonals meet only in the middle. -/
theorem eq_of_segPoint_centre {c : D.Crossing} {i j : ZMod 4} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (e : segPoint (D.centre path c) (path (c, i)).headI α =
      segPoint (D.centre path c) (path (c, j)).headI β) : i = j ∧ α = β := by
  have ht := h.corner_turn c
  -- coordinates in the two diagonals
  have key : ∀ a b : ℝ,
      a * ((path (c, 0)).headI.1 - (path (c, 2)).headI.1) +
        b * ((path (c, 1)).headI.1 - (path (c, 3)).headI.1) = 0 →
      a * ((path (c, 0)).headI.2 - (path (c, 2)).headI.2) +
        b * ((path (c, 1)).headI.2 - (path (c, 3)).headI.2) = 0 → a = 0 ∧ b = 0 := by
    intro a b p q
    refine ⟨(mul_eq_zero.1 ?_).resolve_right ht.ne', (mul_eq_zero.1 ?_).resolve_right ht.ne'⟩
    · linear_combination ((path (c, 1)).headI.2 - (path (c, 3)).headI.2) * p -
        ((path (c, 1)).headI.1 - (path (c, 3)).headI.1) * q
    · linear_combination ((path (c, 0)).headI.1 - (path (c, 2)).headI.1) * q -
        ((path (c, 0)).headI.2 - (path (c, 2)).headI.2) * p
  have coord : ∀ (i : ZMod 4) (α : ℝ), segPoint (D.centre path c) (path (c, i)).headI α =
      D.centre path c - (α / 2) • ((cornerCoord i).1 • ((path (c, 0)).headI - (path (c, 2)).headI) +
        (cornerCoord i).2 • ((path (c, 1)).headI - (path (c, 3)).headI)) := by
    intro i α
    have m0 := h.segPoint_half (c, 0)
    have m1 := h.segPoint_half (c, 1)
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
      (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i
    all_goals
      simp only [cornerCoord, opp, zero_add, if_true, if_false,
        show (1 : ZMod 4) + 2 = 3 by decide, show (1 : ZMod 4) ≠ 0 by decide,
        show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide,
        show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
        show (3 : ZMod 4) ≠ 2 by decide] at m0 m1 ⊢
      have p1 := congrArg Prod.fst m0
      have p2 := congrArg Prod.snd m0
      have q1 := congrArg Prod.fst m1
      have q2 := congrArg Prod.snd m1
      simp only [segPoint] at p1 p2 q1 q2
      refine Prod.ext ?_ ?_ <;>
      · simp only [segPoint, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        first
          | linear_combination α * p1
          | linear_combination α * p2
          | linear_combination α * q1
          | linear_combination α * q2
  rw [coord, coord, sub_right_inj] at e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub,
    Prod.snd_sub] at e1 e2
  obtain ⟨p, q⟩ := key (α * (cornerCoord i).1 - β * (cornerCoord j).1)
    (α * (cornerCoord i).2 - β * (cornerCoord j).2)
    (by linear_combination 2 * e1) (by linear_combination 2 * e2)
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
    (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i
  all_goals
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 :=
      (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) j
    all_goals
      simp only [cornerCoord, if_true, if_false, show (1 : ZMod 4) ≠ 0 by decide,
        show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide,
        show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
        show (3 : ZMod 4) ≠ 2 by decide, mul_zero, mul_one, mul_neg, sub_zero, zero_sub] at p q
      first | exact ⟨rfl, by linarith⟩ | (exfalso; linarith)

/-- The first point of a path is no first point of another one. -/
theorem headI_injective : Function.Injective fun d => (path d).headI := by
  intro d d' e
  have key : ∀ d, (path d).headI = (path d)[0]'(by have := h.two_le_length d; omega) := fun d => by
    have hl := h.two_le_length d
    have aux : ∀ (l : List (ℝ × ℝ)) (hl : 0 < l.length), l.headI = l[0] := fun l hl => by
      cases l with
      | nil => exact absurd hl (lt_irrefl _)
      | cons x l => rfl
    exact aux _ (by omega)
  simp only [key] at e
  rcases h.point_inj d d' 0 0 _ _ e with ⟨e', -⟩ | ⟨-, e'⟩
  · exact e'.symm
  · have := h.two_le_length d
    omega

/-- The middles of different crossings differ. -/
theorem centre_injective : Function.Injective (D.centre path) := by
  intro c c' e
  rw [← h.segPoint_half (c, 0), ← h.segPoint_half (c', 0)] at e
  rcases h.diag_diag (c, 0) (c', 0) _ _ (by norm_num) (by norm_num) e with e' | ⟨e', -⟩
  · exact e'.symm
  · norm_num at e'

/-- An inner point of a diagonal is no point of a path. -/
theorem not_mem_path {d : D.Dart} {e : D.Dart} {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1) :
    segPoint (D.centre path e.1) (path e).headI α ∉ path d := by
  intro hmem
  obtain ⟨r, hr, he⟩ := List.mem_iff_getElem.1 hmem
  rw [h.segPoint_centre] at he
  have hl := h.two_le_length d
  have key : ∀ t, (t = (0 : ℝ) ∨ t = 1) → t = (1 - α) / 2 → False := fun t ht e => by
    rcases ht with rfl | rfl <;> linarith [hα.1, hα.2]
  have ht' : (1 - α) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  by_cases h1 : r + 1 < (path d).length
  · exact key _ (h.seg_diag d r h1 e 0 _ ⟨le_rfl, zero_le_one⟩ ht'
      (by rw [← he]; simp [segPoint])).2 rfl
  · obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    exact key _ (h.seg_diag d m hr e 1 _ ⟨zero_le_one, le_rfl⟩ ht'
      (by rw [← he]; simp [segPoint])).2 rfl

/-- For small `ε` the scaled parallelograms are apart and miss the segments of the other
crossings. -/
theorem eventually_clear : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ c : D.Crossing, ∀ v : ℝ × ℝ,
    |v.1| + |v.2| ≤ 3 / 2 →
      (∀ (d : D.Dart) (r : ℕ) (hr : r + 1 < (path d).length),
        D.frame path c (ε • v) ∉ segSet (path d)[r] (path d)[r + 1]) ∧
      (∀ e : D.Dart, e.1 ≠ c →
        D.frame path c (ε • v) ∉ segSet (path e).headI (path (D.opp e)).headI) ∧
      ∀ c' : D.Crossing, c' ≠ c → ∀ w : ℝ × ℝ, |w.1| + |w.2| ≤ 3 / 2 →
        D.frame path c (ε • v) ≠ D.frame path c' (ε • w) := by
  have hB : IsCompact {v : ℝ × ℝ | |v.1| + |v.2| ≤ 3 / 2} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 3 / 2)).subset fun v hv => ?_
    simp only [mem_ofPred_eq] at hv
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (by linarith [abs_nonneg v.2]) (by linarith [abs_nonneg v.1])
  have hcont : ∀ c : D.Crossing, Continuous fun p : ℝ × (ℝ × ℝ) => D.frame path c (p.1 • p.2) :=
    fun c => by unfold frame; fun_prop
  have h0 : ∀ c : D.Crossing, D.frame path c (0 : ℝ × ℝ) = D.centre path c := frame_zero
  -- what the middle avoids, its neighbours avoid
  have avoid : ∀ (c : D.Crossing) (K : Set (ℝ × ℝ)), IsClosed K → D.centre path c ∉ K →
      ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v ∈ {v : ℝ × ℝ | |v.1| + |v.2| ≤ 3 / 2},
        D.frame path c (ε • v) ∉ K := fun c K hK hc => by
    refine hB.eventually_forall_of_forall_eventually fun v _ => ?_
    refine ((hcont c).tendsto (0, v)).eventually (hK.isOpen_compl.mem_nhds ?_)
    simpa [h0] using hc
  refine eventually_all.2 fun c => ?_
  let K : Set (ℝ × ℝ) := (⋃ (d : D.Dart) (r : Fin ((path d).length - 1)),
      segSet ((path d)[(r : ℕ)]'(by have := r.2; omega))
        ((path d)[(r : ℕ) + 1]'(by have := r.2; omega))) ∪
    ⋃ e : {e : D.Dart // e.1 ≠ c}, segSet (path e.1).headI (path (D.opp e.1)).headI
  have hK : IsClosed K := ((isClosed_iUnion_of_finite fun d => isClosed_iUnion_of_finite fun r =>
    (isCompact_segSet _ _).isClosed).union (isClosed_iUnion_of_finite fun e =>
      (isCompact_segSet _ _).isClosed))
  have hcK : D.centre path c ∉ K := by
    rw [← h.segPoint_half (c, 0)]
    simp only [K, mem_union, mem_iUnion, not_or, not_exists]
    refine ⟨?_, ?_⟩
    · rintro d r ⟨t, ht, he⟩
      have := (h.seg_diag d r (by have := r.2; omega) (c, 0) t (1 / 2) ht (by norm_num) he).2
      norm_num at this
    · rintro ⟨e, he'⟩ ⟨t, ht, he⟩
      rcases h.diag_diag e (c, 0) t (1 / 2) ht (by norm_num) he with e' | ⟨-, e'⟩
      · exact he' e'.symm
      · norm_num at e'
  have hpair : ∀ c' : D.Crossing, ∀ᶠ ε in 𝓝 (0 : ℝ), c' ≠ c →
      ∀ vw ∈ {v : ℝ × ℝ | |v.1| + |v.2| ≤ 3 / 2} ×ˢ {v : ℝ × ℝ | |v.1| + |v.2| ≤ 3 / 2},
        D.frame path c (ε • vw.1) ≠ D.frame path c' (ε • vw.2) := fun c' => by
    by_cases hc' : c' = c
    · exact Eventually.of_forall fun _ h => absurd hc' h
    refine ((hB.prod hB).eventually_forall_of_forall_eventually fun vw _ => ?_).mono
      fun ε hε _ => hε
    refine (((hcont c).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      ((hcont c').comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
        |>.tendsto ((0 : ℝ), vw)).eventually (isClosed_diagonal.isOpen_compl.mem_nhds ?_)
    simpa [h0] using h.centre_injective.ne (Ne.symm hc')
  filter_upwards [avoid c K hK hcK, eventually_all.2 hpair] with ε hεK hεc v hv
  refine ⟨fun d r hr hm => hεK v hv (Or.inl ?_), fun e he hm => hεK v hv (Or.inr ?_),
    fun c' hc' w hw => hεc c' hc' (v, w) ⟨hv, hw⟩⟩
  · exact mem_iUnion₂.2 ⟨d, ⟨r, by omega⟩, hm⟩
  · exact mem_iUnion.2 ⟨⟨e, he⟩, hm⟩

/-- **A picture from a drawing.** -/
theorem exists_isPicture (hl : D.loops = 0) :
    ∃ path' : D.Dart → List (ℝ × ℝ), D.IsPicture path' [] := by
  obtain ⟨ε, ⟨hε, hε1⟩, hε0⟩ :=
    (((h.eventually_clear).and (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) |>.exists
  replace hε0 : (0 : ℝ) < ε := hε0
  let Q : D.Dart → ℝ × ℝ := fun d => segPoint (D.centre path d.1) (path d).headI ε
  let path' : D.Dart → List (ℝ × ℝ) := fun d => Q d :: (path d ++ [Q (D.edge d)])
  refine ⟨path', ?_⟩
  have hne : ∀ d, path d ≠ [] := fun d e => by
    have := h.two_le_length d
    simp [e] at this
  have hhead : ∀ d, (path d).head? = some (path d).headI := fun d => by
    cases hp : path d with
    | nil => exact absurd hp (hne d)
    | cons x l => rfl
  have hQ : ∀ d, (path' d).headI = Q d := fun _ => rfl
  have hQmem : ∀ e d, Q e ∉ path d := fun e d => h.not_mem_path ⟨by linarith, by linarith⟩
  have hQinj : Function.Injective Q := by
    intro e e' he
    by_cases hc : e'.1 = e.1
    · obtain ⟨c, i⟩ := e
      obtain ⟨c', i'⟩ := e'
      obtain rfl : c' = c := hc
      rw [(h.eq_of_segPoint_centre hε0 hε0 he).1]
    · have he' := he
      simp only [Q, h.segPoint_centre] at he'
      rcases h.diag_diag e e' _ _ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ he' with
        e'' | ⟨e'' | e'', -⟩
      · exact absurd e'' hc
      · linarith
      · linarith
  have hmem : ∀ {d p}, p ∈ path' d → p ∈ path d ∨ p = Q d ∨ p = Q (D.edge d) := fun {d p} hp => by
    simp only [path', List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp | hp
    exacts [Or.inr (Or.inl hp), Or.inl hp, Or.inr (Or.inr hp)]
  have hrev : ∀ d, path' (D.edge d) = (path' d).reverse := fun d => by
    simp [path', h.path_edge, D.edge_edge]
  -- the centres and frames
  have hcentre : ∀ c, D.centre path' c = D.centre path c := fun c => by
    have e1 := congrArg Prod.fst (h.segPoint_half (c, D.overIndex c))
    have e2 := congrArg Prod.snd (h.segPoint_half (c, D.overIndex c))
    simp only [segPoint, opp] at e1 e2
    simp only [centre, hQ, Q] at e1 e2 ⊢
    refine Prod.ext ?_ ?_ <;> simp only [segPoint] <;> ring
  have hframe : ∀ c v, D.frame path' c v = D.frame path c (ε • v) := fun c v => by
    simp only [frame, hcentre, hQ, Q]
    refine Prod.ext ?_ ?_ <;>
    · simp only [segPoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]
      ring
  -- the steps: old ones, and the new ones along the diagonals
  have hadj : ∀ {p q}, (D.threads path' []).Adj p q →
      (∃ d r, ∃ hr : r + 1 < (path d).length,
        p = (path d)[r] ∧ q = (path d)[r + 1] ∨ p = (path d)[r + 1] ∧ q = (path d)[r]) ∨
      ∃ d, p = Q d ∧ q = (path d).headI ∨ p = (path d).headI ∧ q = Q d := by
    rintro p q (⟨d, -, hc⟩ | ⟨l, hl, -⟩)
    · change Consec ([Q d] ++ (path d ++ [Q (D.edge d)])) p q at hc
      rw [consec_append, consec_append] at hc
      simp only [Consec, false_or, List.getLast?_singleton, List.head?_cons, Option.mem_def,
        Option.some.injEq, exists_eq_left', List.head?_append, hhead, Option.some_or] at hc
      rcases hc with (hc | hc) | hc
      · exact Or.inl ⟨d, consec_iff_getElem.1 hc⟩
      · obtain ⟨A, hA, hc⟩ := hc
        have hA' : A = (path (D.edge d)).headI := by
          have := h.path_edge d
          have h2 := hhead (D.edge d)
          rw [this, List.head?_reverse, hA] at h2
          rw [this]
          exact Option.some.inj h2
        subst hA'
        exact Or.inr ⟨D.edge d, hc.symm⟩
      · exact Or.inr ⟨d, hc⟩
    · exact absurd hl (List.not_mem_nil)
  -- points of the new steps
  have hstub : ∀ d u, segPoint (Q d) (path d).headI u =
      segPoint (D.centre path d.1) (path d).headI (ε + u * (1 - ε)) := fun d u => by
    refine Prod.ext ?_ ?_ <;> simp only [Q, segPoint] <;> ring
  have hrange : ∀ u ∈ Icc (0 : ℝ) 1, 0 < ε + u * (1 - ε) ∧ ε + u * (1 - ε) ≤ 1 := fun u hu => by
    have : 0 ≤ u * (1 - ε) := mul_nonneg hu.1 (by linarith)
    have : u * (1 - ε) ≤ 1 * (1 - ε) := mul_le_mul_of_nonneg_right hu.2 (by linarith)
    constructor <;> linarith
  have hdiag : ∀ u ∈ Icc (0 : ℝ) 1, (1 - (ε + u * (1 - ε))) / 2 ∈ Icc (0 : ℝ) 1 ∧
      ((1 - (ε + u * (1 - ε))) / 2 = 0 ∨ (1 - (ε + u * (1 - ε))) / 2 = 1 → u = 0 ∨ u = 1) :=
    fun u hu => by
      obtain ⟨h1, h2⟩ := hrange u hu
      refine ⟨⟨by linarith, by linarith⟩, fun e => Or.inr ?_⟩
      rcases e with e | e
      · nlinarith
      · linarith
  constructor
  case length_loops => simp [hl]
  case threaded =>
    refine ⟨D.edge_edge, D.edge_ne, fun _ _ => mem_univ _, fun d _ => ?_, fun d _ => hrev d,
      fun d _ => ?_, fun x _ y _ p hpx hpy => ?_, by simp [threads], by simp [threads],
      List.Pairwise.nil⟩
    · have := h.two_le_length d
      simp only [threads, path', List.length_cons, List.length_append, List.length_nil]
      omega
    · simp only [threads, path', List.nodup_cons, List.mem_append, List.mem_singleton,
        List.nodup_append', List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true,
          true_and, not_or]
      refine ⟨⟨hQmem _ _, hQinj.ne (D.edge_ne d).symm⟩, ?_, fun p hp hp' => ?_⟩
      · rw [List.nodup_iff_injective_getElem]
        rintro ⟨r, hr⟩ ⟨r', hr'⟩ e
        rcases h.point_inj d d r r' hr hr' e with ⟨-, e'⟩ | ⟨e', -⟩
        · exact Fin.ext e'.symm
        · exact absurd e'.symm (D.edge_ne d)
      · rw [List.mem_singleton] at hp'
        exact hQmem _ _ (hp' ▸ hp)
    · show y = x ∨ y = D.edge x
      rcases hmem hpx with hx | rfl | rfl <;> rcases hmem hpy with hy | hy | hy
      · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hx
        obtain ⟨r', hr', e⟩ := List.mem_iff_getElem.1 hy
        exact (h.point_inj x y r r' hr hr' e.symm).imp And.left And.left
      · exact absurd (hy ▸ hx) (hQmem _ _)
      · exact absurd (hy ▸ hx) (hQmem _ _)
      · exact absurd hy (hQmem _ _)
      · exact Or.inl (hQinj hy).symm
      · exact Or.inr (by rw [hQinj hy, D.edge_edge])
      · exact absurd hy (hQmem _ _)
      · exact Or.inr (hQinj hy).symm
      · exact Or.inl (D.edgePerm.injective (hQinj hy).symm)
  case corner_add =>
    intro c
    have a := h.segPoint_half (c, 0)
    have b := h.segPoint_half (c, 1)
    simp only [segPoint, opp, zero_add, show (1 : ZMod 4) + 2 = 3 by decide] at a b
    have a1 := congrArg Prod.fst a
    have a2 := congrArg Prod.snd a
    have b1 := congrArg Prod.fst b
    have b2 := congrArg Prod.snd b
    simp only at a1 a2 b1 b2
    simp only [hQ, Q]
    refine Prod.ext ?_ ?_ <;> simp only [segPoint, Prod.fst_add, Prod.snd_add] <;> ring_nf <;>
      nlinarith [a1, a2, b1, b2]
  case corner_turn =>
    intro c
    have := mul_pos (mul_pos hε0 hε0) (h.corner_turn c)
    simp only [hQ, Q, segPoint]
    nlinarith [this]
  case separated =>
    have sym : ∀ {p q p' q' : ℝ × ℝ} {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
        segPoint q p (1 - t) = segPoint p q t ∧ 1 - t ∈ Icc (0 : ℝ) 1 := fun {p q _ _ t} ht =>
      ⟨segPoint_swap p q t, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
    -- oriented steps
    let S : (ℝ × ℝ) → (ℝ × ℝ) → Prop := fun A B =>
      (∃ d r, ∃ hr : r + 1 < (path d).length, A = (path d)[r] ∧ B = (path d)[r + 1]) ∨
        ∃ d, A = Q d ∧ B = (path d).headI
    have core : ∀ A B A' B', S A B → S A' B' → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
        segPoint A B t = segPoint A' B' t' →
          (A = A' ∧ B = B' ∨ A = B' ∧ B = A') ∨ (t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1) := by
      rintro A B A' B' (⟨d, r, hr, rfl, rfl⟩ | ⟨d, rfl, rfl⟩)
        (⟨d', r', hr', rfl, rfl⟩ | ⟨d', rfl, rfl⟩) t ht t' ht' he
      · rcases h.seg_seg d d' r r' hr hr' t t' ht ht' he with ⟨rfl, rfl⟩ | ⟨rfl, hl⟩ | he
        · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · refine Or.inl (Or.inr ⟨?_, ?_⟩) <;>
          · rw [List.getElem_of_eq (h.path_edge d), List.getElem_reverse]
            congr 1
            omega
        · exact Or.inr he
      · rw [hstub, h.segPoint_centre] at he
        obtain ⟨e1, e2⟩ := h.seg_diag d r hr d' t _ ht (hdiag t' ht').1 he
        exact Or.inr ⟨e1, (hdiag t' ht').2 e2⟩
      · rw [hstub, h.segPoint_centre] at he
        obtain ⟨e1, e2⟩ := h.seg_diag d' r' hr' d t' _ ht' (hdiag t ht).1 he.symm
        exact Or.inr ⟨(hdiag t ht).2 e2, e1⟩
      · rw [hstub, hstub] at he
        by_cases hc : d'.1 = d.1
        · obtain ⟨c, i⟩ := d
          obtain ⟨c', i'⟩ := d'
          obtain rfl : c' = c := hc
          obtain rfl := (h.eq_of_segPoint_centre (hrange t ht).1 (hrange t' ht').1 he).1
          exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · rw [h.segPoint_centre, h.segPoint_centre] at he
          rcases h.diag_diag d d' _ _ (hdiag t ht).1 (hdiag t' ht').1 he with e | ⟨e1, e2⟩
          · exact absurd e hc
          · exact Or.inr ⟨(hdiag t ht).2 e1, (hdiag t' ht').2 e2⟩
    have orient : ∀ {p q}, (D.threads path' []).Adj p q → S p q ∨ S q p := fun hpq => by
      rcases hadj hpq with ⟨d, r, hr, e | e⟩ | ⟨d, e | e⟩
      exacts [Or.inl (Or.inl ⟨d, r, hr, e⟩), Or.inr (Or.inl ⟨d, r, hr, e.2, e.1⟩),
        Or.inl (Or.inr ⟨d, e⟩), Or.inr (Or.inr ⟨d, e.2, e.1⟩)]
    have flip : ∀ x : ℝ, (1 - x = 0 ∨ 1 - x = 1) → x = 0 ∨ x = 1 := fun x hx =>
      hx.symm.imp (fun e => by linarith) fun e => by linarith
    intro p q p' q' hpq hpq' t ht t' ht' he
    obtain ⟨st, ht1⟩ := sym (p := p) (q := q) (p' := p') (q' := q') ht
    obtain ⟨st', ht1'⟩ := sym (p := p') (q := q') (p' := p) (q' := q) ht'
    rcases orient hpq with hS | hS <;> rcases orient hpq' with hS' | hS'
    · exact core p q p' q' hS hS' t ht t' ht' he
    · rcases core p q q' p' hS hS' t ht _ ht1' (he.trans st'.symm) with e | ⟨e, e'⟩
      exacts [Or.inl e.symm, Or.inr ⟨e, flip _ e'⟩]
    · rcases core q p p' q' hS hS' _ ht1 t' ht' (st.trans he) with (e | e) | ⟨e, e'⟩
      exacts [Or.inl (Or.inr ⟨e.2, e.1⟩), Or.inl (Or.inl ⟨e.2, e.1⟩), Or.inr ⟨flip _ e, e'⟩]
    · rcases core q p q' p' hS hS' _ ht1 _ ht1' (st.trans (he.trans st'.symm)) with
        (e | e) | ⟨e, e'⟩
      exacts [Or.inl (Or.inl ⟨e.2, e.1⟩), Or.inl (Or.inr ⟨e.2, e.1⟩),
        Or.inr ⟨flip _ e, flip _ e'⟩]
  case stub =>
    intro d
    refine ⟨1 / ε, by rw [le_div_iff₀ hε0]; linarith, ?_⟩
    have h1 : segPoint (D.centre path d.1) (Q d) (1 / ε) = (path d).headI := by
      refine Prod.ext ?_ ?_ <;> simp only [Q, segPoint] <;> field_simp <;> ring
    rw [hcentre, hQ, h1]
    show (path d ++ [Q (D.edge d)])[0]? = _
    rw [List.getElem?_append_left (List.length_pos_iff.2 (hne d)), ← List.head?_eq_getElem?, hhead]
  case clear =>
    intro c p q hpq t ht hbox
    obtain ⟨v, hv, he⟩ := hbox
    rw [hframe] at he
    obtain ⟨hold, hdia, -⟩ := hε c v hv
    rcases hadj hpq with ⟨d, r, hr, e⟩ | ⟨d, e⟩
    · refine absurd ?_ (hold d r hr)
      rw [he]
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨t, ht, rfl⟩
      · exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, segPoint_swap _ _ _⟩
    · have h2 : (path' d)[1]? = some (path d).headI := by
        show (path d ++ [Q (D.edge d)])[0]? = _
        rw [List.getElem?_append_left (List.length_pos_iff.2 (hne d)), ← List.head?_eq_getElem?,
          hhead]
      by_cases hc : d.1 = c
      · obtain ⟨c₀, i⟩ := d
        obtain rfl : c₀ = c := hc
        refine ⟨i, e.imp ?_ ?_⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨rfl, h2⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨rfl, h2⟩
      · refine absurd ?_ (hdia d hc)
        have key : ∀ u ∈ Icc (0 : ℝ) 1, segPoint (Q d) (path d).headI u ∈
            segSet (path d).headI (path (D.opp d)).headI := fun u hu =>
          ⟨_, (hdiag u hu).1, ((hstub d u).trans (h.segPoint_centre d _)).symm⟩
        rw [he]
        rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact key t ht
        · rw [← segPoint_swap]
          exact key _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  case boxes =>
    intro c c' hcc
    rw [Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, e⟩
    rw [hframe, hframe] at e
    exact (hε c v hv).2.2 c' hcc.symm w hw e.symm

end IsDrawing

/-- **Existence of pictures.**  A planar code without free loops has a picture. -/
theorem IsPlanar.exists_isPicture {D : PD} (hD : D.IsPlanar) (hl : D.loops = 0) :
    ∃ path, D.IsPicture path [] :=
  let ⟨_, h⟩ := hD.exists_isDrawing
  h.exists_isPicture hl

end PD

end Diagram

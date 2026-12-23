/-
Closed cochains on a sheet read from an acyclic pattern are exact.
-/
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Pieces
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Flags

/-!
# The sheet of an acyclic pattern is exact

A cochain on the chords of a sheet read from a pattern gives a functional on chains of arcs in the
pages and the boundary, by looking at one end of each path.  A cycle there is a sum of cycles on
the spheres round the slabs and these are constant round each polygon of the sheet, so the
functional kills it when the cochain is closed.  Its potential is a potential of the cochain.

## Main results

* `LowDimensionalTopology.SheetPieces.exists_potential`.
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern
open Equiv StateCircles LowDimensionalTopology.Matching

namespace LowDimensionalTopology

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern} {n : ℕ} {R : Rim n}

namespace SheetPieces

variable (D : SheetPieces P R)

/-- The slab of a flag. -/
def slabOf (x : R.Flag D.pts) : ZMod n := cond x.1.2.2 x.1.1 (x.1.1 - 1)

/-- The incidence at a flag in the piece of its chord. -/
noncomputable def incOf (x : R.Flag D.pts) : (D.piece x.1.1 x.1.2.1).Inc :=
  (D.isEnd_pos x.2.1).inc

/-- The value at a flag of chains given for each slab. -/
noncomputable def valueAt (B : ZMod n → Finset V → Finset V × ℤ → ZMod 2) (x : R.Flag D.pts) :
    ZMod 2 :=
  B (D.slabOf x) (D.incOf x).1.1 (D.pos x.1.2.1)

variable {D}

/-- The piece of a flag is in the sphere round its slab. -/
theorem inSphere_piece (x : R.Flag D.pts) {F : Finset V}
    (hF : F ∈ (D.piece x.1.1 x.1.2.1).tris) : D.InSphere (D.slabOf x) F := by
  obtain ⟨⟨k, p, b⟩, hp, hb⟩ := x
  dsimp only at hp hb hF
  show D.InSphere (cond b k (k - 1)) F
  by_cases h : R.IsStart p ∨ R.IsEnd p
  · rw [D.piece_of_rim h] at hF
    rcases h with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · obtain rfl := D.eq_of_startPt_mem hp
      cases b
      · exact absurd ⟨s, rfl⟩ hb
      · exact .inr (.inr (D.arc_start s F hF))
    · obtain rfl := D.eq_of_endPt_mem hp
      cases b
      · exact .inr (.inr (D.arc_stop s F hF))
      · exact absurd ⟨s, rfl⟩ hb
  · rw [not_or] at h
    rw [D.piece_of_inner h] at hF
    cases b
    · exact .inr (.inl (by simpa [pagePart] using hF))
    · exact .inl hF

section Const

variable {B : ZMod n → Finset V → Finset V × ℤ → ZMod 2} (hchain : ∀ j, B j ∈ P.cycles)
  (hsame : ∀ j, ∀ x ∈ P.pts, ∀ F ∈ K.trianglesAt x.1, ∀ G ∈ K.trianglesAt x.1,
    D.InSphere j F → D.InSphere j G → B j F x = B j G x)

include hchain hsame

/-- A sphere cycle is constant along a path in its sphere. -/
theorem value_eq_of_rel {j : ZMod n} {T : PatternPart P}
    (hT : ∀ F ∈ T.tris, D.InSphere j F) {q q' : T.Inc}
    (h : circleSetoid T.arc T.turn q q') : B j q.1.1 q.1.2 = B j q'.1.1 q'.1.2 := by
  refine circleSetoid_le (r := Setoid.ker fun r : T.Inc => B j r.1.1 r.1.2) (fun r => ?_)
    (fun r => ?_) h
  · exact ((hchain j).1.2 _ _ (mem_incidences.1 r.2.1)).symm
  · obtain ⟨-, hx, hrF⟩ := mem_incidences.1 r.2.1
    show B j r.1.1 r.1.2 = B j (T.turn r).1.1 (T.turn r).1.2
    rw [T.turn_snd r]
    refine hsame j _ hx _ (Finset.mem_filter.2 ⟨T.subset_triangles r.2.2, hrF⟩) _
      (Finset.mem_filter.2 ⟨T.subset_triangles (T.turn r).2.2, ?_⟩) (hT _ r.2.2)
      (hT _ (T.turn r).2.2)
    exact T.turn_snd r ▸ (mem_incidences.1 (T.turn r).2.1).2.2

/-- A sphere cycle has one value at the two ends of a path in its sphere. -/
theorem value_endMate {j : ZMod n} {T : PatternPart P} (hT : ∀ F ∈ T.tris, D.InSphere j F)
    {x : Finset V × ℤ} (h : T.IsEnd x) :
    B j h.endMate.inc.1.1 (T.endMate x) = B j h.inc.1.1 x := by
  have e := value_eq_of_rel hchain hsame hT h.rel_endMate
  exact (congrArg (B j _) h.endMate.inc_snd.symm).trans (e.symm.trans (congrArg (B j _) h.inc_snd))

/-- The value of sphere cycles does not change along a chord. -/
theorem valueAt_changeEnd (hnc : D.IsNoncrossing) (x : R.Flag D.pts) :
    D.valueAt B ((D.sheet hnc).changeEnd x) = D.valueAt B x := by
  obtain ⟨⟨k, p, b⟩, hp, hb⟩ := x
  obtain ⟨hm, hpos, hpiece, -⟩ := D.pos_mate hp
  refine Eq.trans ?_ (value_endMate hchain hsame
    (fun F hF => inSphere_piece ⟨(k, p, b), hp, hb⟩ hF) (D.isEnd_pos hp))
  show B (cond b k (k - 1)) (D.isEnd_pos hm).inc.1.1 (D.pos (D.mate k p)) = _
  rw [(D.isEnd_pos hp).endMate.inc_congr (D.isEnd_pos hm) hpiece hpos]
  exact congrArg _ hpos

/-- The value of sphere cycles does not change with the side. -/
theorem valueAt_changeSide (x : R.Flag D.pts) :
    D.valueAt B (R.changeSide D.pts x) = D.valueAt B x := by
  have key : ∀ (k : ZMod n) (p : Point n) (h₁ : p ∈ R.levelPts D.pts k ∧ R.Meets p true)
      (h₂ : next p ∈ R.levelPts D.pts (k + 1) ∧ R.Meets (next p) false),
      D.valueAt B ⟨(k + 1, next p, false), h₂⟩ = D.valueAt B ⟨(k, p, true), h₁⟩ := by
    intro k p h₁ h₂
    have hE₁ := D.isEnd_pos h₁.1
    have hE₂ := D.isEnd_pos h₂.1
    have hin₁ : ∀ F ∈ (D.piece k p).tris, D.InSphere k F := fun F hF =>
      inSphere_piece ⟨(k, p, true), h₁⟩ hF
    have hin₂ : ∀ F ∈ (D.piece (k + 1) (next p)).tris, D.InSphere k F := fun F hF => by
      simpa [slabOf] using inSphere_piece ⟨(k + 1, next p, false), h₂⟩ hF
    show B (k + 1 - 1) hE₂.inc.1.1 (D.pos (next p)) = B k hE₁.inc.1.1 (D.pos p)
    rw [add_sub_cancel_right]
    have tri : ∀ {T : PatternPart P} {y : Finset V × ℤ} (h : T.IsEnd y),
        h.inc.1.1 ∈ K.trianglesAt y.1 := fun {T y} h => Finset.mem_filter.2
      ⟨T.subset_triangles h.inc.2.2, by
        have e := (mem_incidences.1 h.inc.2.1).2.2
        exact (congrArg Prod.fst h.inc_snd) ▸ e⟩
    rcases p with z | ⟨s, l⟩
    · exact hsame k _ hE₁.1 _ (tri hE₂) _ (tri hE₁) (hin₂ _ hE₂.inc.2.2) (hin₁ _ hE₁.inc.2.2)
    · obtain ⟨⟨hl, hl'⟩, hk⟩ := (R.inr_mem_levelPts D.pts k).1 h₁.1
      dsimp only at hl hl' hk
      have hlt : l < R.hi s := lt_of_le_of_ne hl' fun e => h₁.2 ((R.isEnd_inr _).2 e)
      have hA : (D.side s l).IsEnd (D.pos (.inr (s, l))) :=
        (D.side_end s l hl hlt _).2 (.inl rfl)
      have hZ : (D.side s l).IsEnd (D.pos (next (.inr (s, l)))) :=
        (D.side_end s l hl hlt _).2 (.inr (by rw [next_inr]))
      have hin : ∀ F ∈ (D.side s l).tris, D.InSphere k F := fun F hF =>
        .inr (.inr (hk ▸ D.side_slab s l hl hlt F hF))
      have hmate : (D.side s l).endMate (D.pos (.inr (s, l))) = D.pos (next (.inr (s, l))) := by
        rcases (D.side_end s l hl hlt _).1 hA.endMate with e | e
        · exact absurd e hA.endMate_ne
        · rw [e, next_inr]
      rw [hsame k _ hE₁.1 _ (tri hE₁) _ (tri hA) (hin₁ _ hE₁.inc.2.2) (hin _ hA.inc.2.2),
        hsame k _ hE₂.1 _ (tri hE₂) _ (tri hZ) (hin₂ _ hE₂.inc.2.2) (hin _ hZ.inc.2.2),
        ← value_endMate hchain hsame hin hA, hA.endMate.inc_congr hZ rfl hmate.symm]
      exact congrArg _ hmate.symm
  obtain ⟨⟨k, p, b⟩, hx⟩ := x
  cases b
  · have h' := (R.prev_mem_iff D.pts k p).2 hx
    have := key (k - 1) (next.symm p) h' (by simpa using hx)
    refine Eq.trans (congrArg (D.valueAt B) (Subtype.ext ?_)) (this.symm.trans (congrArg
      (D.valueAt B) (Subtype.ext ?_))) <;> simp [Rim.changeSide_val, Rim.stepFlag]
  · exact (congrArg (D.valueAt B) (Subtype.ext (by simp [Rim.changeSide_val, Rim.stepFlag]))).trans
      (key k p hx ((R.next_mem_iff D.pts k p).2 hx))

end Const

/-- A cycle in the rims is, at a flag, the sum over the one or two slabs at it. -/
theorem sum_at_flag [NeZero n] {B : ZMod n → Finset V → Finset V × ℤ → ZMod 2}
    (hout : ∀ j F x, ¬ D.InSphere j F → B j F x = 0) (x : R.Flag D.pts) :
    ∑ j, B j (D.incOf x).1.1 (D.pos x.1.2.1) =
      D.valueAt B x + if R.Meets x.1.2.1 (!x.1.2.2) then D.valueAt B (R.changePolygon D.pts x)
        else 0 := by
  obtain ⟨⟨k, p, b⟩, hp, hb⟩ := x
  set F := (D.isEnd_pos hp).inc.1.1 with hFdef
  have hF : F ∈ (D.piece k p).tris := (D.isEnd_pos hp).inc.2.2
  show ∑ j, B j F (D.pos p) = B (cond b k (k - 1)) F (D.pos p) +
    if R.Meets p (!b) then D.valueAt B (R.changePolygon D.pts ⟨(k, p, b), hp, hb⟩) else 0
  by_cases h : R.IsStart p ∨ R.IsEnd p
  · have hm : ¬ R.Meets p (!b) := by
      rcases h with h | h
      · cases b
        · exact absurd h hb
        · exact not_not_intro h
      · cases b
        · exact not_not_intro h
        · exact absurd h hb
    rw [if_neg hm, add_zero]
    refine Finset.sum_eq_single (cond b k (k - 1)) (fun j _ hj => hout j F _ fun hjF => hj ?_)
      fun h' => absurd (Finset.mem_univ _) h'
    have hbdry : K.IsBoundaryTriangle F ∧ ∀ t ∈ K.tetsAt F, D.slab t = cond b k (k - 1) := by
      rw [D.piece_of_rim h] at hF
      rcases h with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · obtain rfl := D.eq_of_startPt_mem hp
        cases b
        · exact absurd ⟨s, rfl⟩ hb
        · exact D.arc_start s F hF
      · obtain rfl := D.eq_of_endPt_mem hp
        cases b
        · exact D.arc_stop s F hF
        · exact absurd ⟨s, rfl⟩ hb
    rcases hjF with h' | h' | h'
    · exact absurd hbdry.1 (D.page_not_boundary _ F h')
    · exact absurd hbdry.1 (D.page_not_boundary _ F h')
    · obtain ⟨t, ht⟩ := tetsAt_nonempty hbdry.1.1
      rw [← h'.2 t ht, hbdry.2 t ht]
  · rw [not_or] at h
    rw [D.piece_of_inner h] at hF
    have hm : ∀ c, R.Meets p c := fun c => by cases c <;> simp [Rim.Meets, h.1, h.2]
    rw [if_pos (hm _)]
    have e : R.changePolygon D.pts ⟨(k, p, b), hp, hb⟩ = ⟨(k, p, !b), hp, hm _⟩ :=
      Subtype.ext (by simp [Rim.changePolygon_val, hm])
    rw [e]
    show _ = B (cond b k (k - 1)) F (D.pos p) + B (cond (!b) k (k - 1)) F (D.pos p)
    have hne : k ≠ k - 1 := fun e => R.lo_ne_hi 0 0 (by
      have h10 : (1 : ZMod n) = 0 := by
        rw [← sub_sub_cancel k 1, ← e, sub_self]
      rw [← mul_one ((R.lo 0 : ℤ) : ZMod n), ← mul_one ((R.hi 0 : ℤ) : ZMod n), h10, mul_zero,
        mul_zero])
    rw [Finset.sum_eq_add k (k - 1) hne (fun j _ hj => hout j F _ fun hjF => ?_)
      (fun h' => absurd (Finset.mem_univ _) h') fun h' => absurd (Finset.mem_univ _) h']
    · cases b
      · exact add_comm _ _
      · rfl
    · rcases hjF with h' | h' | h'
      · exact hj.1 (by_contra fun hne' => D.page_disjoint j k hne' F h' hF)
      · exact hj.2 (eq_sub_of_add_eq (by_contra fun hne' => D.page_disjoint _ k hne' F h' hF))
      · exact D.page_not_boundary k F hF h'.1

/-- A point on a path of the piece of a level point is the place of one of its two ends. -/
theorem eq_or_eq_of_pathChain {k : ZMod n} {p q : Point n} (hp : p ∈ R.levelPts D.pts k)
    (hq : q ∈ R.levelPts D.pts k) (hpq : D.piece k q = D.piece k p) {F : Finset V}
    (h : (D.piece k p).pathChain (D.pos p) F (D.pos q) = 1) : q = p ∨ q = D.mate k p := by
  obtain ⟨he, hi, hrel⟩ := PatternPart.pathChain_eq_one_iff.1 h
  have hqe : (D.piece k p).IsEnd (D.pos q) := hpq ▸ D.isEnd_pos hq
  rcases he.eq_or_eq hqe rfl hrel with e | e
  · exact .inl (D.pos_injOn ⟨k, hq⟩ ⟨k, hp⟩ e)
  · exact .inr (D.pos_injOn ⟨k, hq⟩ ⟨k, (D.pos_mate hp).1⟩ (e.trans (D.pos_mate hp).2.1.symm))

/-- Pieces of points that share a triangle are one piece at one level. -/
theorem piece_eq_of_mem {k k' : ZMod n} {p q : Point n} {F : Finset V}
    (hp : p ∈ R.levelPts D.pts k) (hq : q ∈ R.levelPts D.pts k')
    (hF : F ∈ (D.piece k p).tris) (hF' : F ∈ (D.piece k' q).tris) :
    k' = k ∧ D.piece k' q = D.piece k p := by
  have bd : ∀ {k p}, p ∈ R.levelPts D.pts k → (R.IsStart p ∨ R.IsEnd p) →
      F ∈ (D.arc k).tris → K.IsBoundaryTriangle F := by
    rintro k p hp (⟨s, rfl⟩ | ⟨s, rfl⟩) hF
    · obtain rfl := D.eq_of_startPt_mem hp
      exact (D.arc_start s F hF).1
    · obtain rfl := D.eq_of_endPt_mem hp
      exact (D.arc_stop s F hF).1
  unfold piece at hF hF' ⊢
  by_cases h : R.IsStart p ∨ R.IsEnd p <;> by_cases h' : R.IsStart q ∨ R.IsEnd q <;>
    simp only [if_pos, if_neg, h, h', not_false_iff] at hF hF' ⊢
  · obtain rfl : k' = k := by_contra fun hne => D.arc_disjoint k' k hne F hF' hF
    simp
  · exact absurd (bd hp h hF) (D.page_not_boundary k' F hF')
  · exact absurd (bd hq h' hF') (D.page_not_boundary k F hF)
  · obtain rfl : k' = k := by_contra fun hne => D.page_disjoint k' k hne F hF' hF
    simp

/-- The piece of a chord has no triangle of a piece at a cap. -/
theorem not_mem_piece_of_side {s : Fin n} {l : ℤ} (hl : R.lo s ≤ l) (hlt : l < R.hi s)
    {k : ZMod n} {p : Point n} {F : Finset V} (hF : F ∈ (D.side s l).tris) :
    F ∉ (D.piece k p).tris := fun hFp => by
  unfold piece at hFp
  split at hFp
  · exact D.side_arc_disjoint s l hl hlt _ _ hF hFp
  · exact D.page_not_boundary _ _ hFp (D.side_slab s l hl hlt _ hF).1

variable (D) in
/-- The flags at which the chosen end of a chord is looked at. -/
def IsChosen (hnc : D.IsNoncrossing) (x : R.Flag D.pts) : Prop :=
  R.key x.1.2.1 < R.key ((D.sheet hnc).changeEnd x).1.2.1

/-- A function that does not change with the polygon depends on the level and the point only. -/
theorem apply_eq_of_level_eq {β : Type*} {c : R.Flag D.pts → β}
    (h₂ : ∀ x, c (R.changePolygon D.pts x) = c x) {u w : R.Flag D.pts} (hk : u.1.1 = w.1.1)
    (hp : u.1.2.1 = w.1.2.1) : c u = c w := by
  by_cases hd : u.1.2.2 = w.1.2.2
  · exact congrArg c (Subtype.ext (Prod.ext hk (Prod.ext hp hd)))
  · rw [← h₂ u]
    refine congrArg c (Subtype.ext ?_)
    have hw := w.2.2
    rw [← hp, show w.1.2.2 = !u.1.2.2 by cases hu : u.1.2.2 <;> simp_all] at hw
    rw [Rim.changePolygon_val, if_pos hw]
    exact Prod.ext hk (Prod.ext hp (by cases hu : u.1.2.2 <;> simp_all))

/-- One chosen flag looks at each path. -/
theorem exists_unique_chosen (hnc : D.IsNoncrossing) {k : ZMod n} {p : Point n}
    (hp : p ∈ R.levelPts D.pts k) :
    ∃ y : R.Flag D.pts,
      (D.IsChosen hnc y ∧ (y.1.2.2 = true ∨ ¬ R.Meets y.1.2.1 (!y.1.2.2))) ∧
      (D.piece k p).pathChain (D.pos p) (D.incOf y).1.1 (D.pos y.1.2.1) = 1 ∧
      (∀ w : R.Flag D.pts, D.IsChosen hnc w → (w.1.2.2 = true ∨ ¬ R.Meets w.1.2.1 (!w.1.2.2)) →
        w ≠ y → (D.piece k p).pathChain (D.pos p) (D.incOf w).1.1 (D.pos w.1.2.1) = 0) ∧
      y.1.1 = k ∧ (y.1.2.1 = p ∨ y.1.2.1 = D.mate k p) := by
  obtain ⟨hm, hpos, hpiece, -⟩ := D.pos_mate hp
  obtain ⟨q, hq, hqp, hqlt⟩ : ∃ q ∈ R.levelPts D.pts k, (q = p ∨ q = D.mate k p) ∧
      R.key q < R.key (D.mate k q) := by
    rcases (R.key_injective.ne (D.mate_ne hp).symm).lt_or_gt with h | h
    · exact ⟨p, hp, .inl rfl, h⟩
    · exact ⟨_, hm, .inr rfl, by rwa [D.mate_mate hp]⟩
  obtain ⟨t, htm, htrep⟩ : ∃ t : Bool, R.Meets q t ∧ (t = true ∨ ¬ R.Meets q (!t)) := by
    by_cases h : R.Meets q true
    · exact ⟨true, h, .inl rfl⟩
    · exact ⟨false, (R.meets_or q true).resolve_left h, .inr h⟩
  refine ⟨⟨(k, q, t), hq, htm⟩, ⟨hqlt, htrep⟩, ?_, fun w hw hrep hne => ?_, rfl, hqp⟩
  · show (D.piece k p).pathChain (D.pos p) (D.isEnd_pos hq).inc.1.1 (D.pos q) = 1
    rcases hqp with rfl | rfl
    · refine PatternPart.pathChain_eq_one_iff.2 ⟨D.isEnd_pos hp, ?_⟩
      have e : (D.isEnd_pos hp).inc.1 = ((D.isEnd_pos hp).inc.1.1, D.pos q) :=
        Prod.ext rfl (D.isEnd_pos hp).inc_snd
      exact ⟨e ▸ (D.isEnd_pos hp).inc.2, by simpa only [← e] using Setoid.refl' _ _⟩
    · refine PatternPart.pathChain_eq_one_iff.2 ⟨D.isEnd_pos hp, ?_⟩
      rw [(D.isEnd_pos hp).endMate.inc_congr (D.isEnd_pos hm) hpiece hpos, hpos]
      set h' := (D.isEnd_pos hp).endMate
      have e : h'.inc.1 = (h'.inc.1.1, (D.piece k p).endMate (D.pos p)) :=
        Prod.ext rfl h'.inc_snd
      exact ⟨e ▸ h'.inc.2, by simpa only [← e] using (D.isEnd_pos hp).rel_endMate⟩
  · by_contra hv
    have hv1 := (by decide : ∀ a : ZMod 2, ¬ a = 0 → a = 1) _ hv
    obtain ⟨-, hwT, -⟩ := PatternPart.pathChain_eq_one_iff.1 hv1
    obtain ⟨⟨a, r, d⟩, hr, hd⟩ := w
    obtain ⟨rfl, hrT⟩ := piece_eq_of_mem (D := D) hp hr hwT.2 (D.isEnd_pos hr).inc.2.2
    change R.key r < R.key (D.mate a r) at hw
    obtain rfl : r = q := by
      rcases eq_or_eq_of_pathChain hp hr hrT hv1 with e | e <;> rcases hqp with e' | e' <;>
        dsimp only at e
      · exact e.trans e'.symm
      · rw [e'] at hqlt; rw [D.mate_mate hp] at hqlt
        rw [e] at hw
        exact absurd hqlt hw.not_gt
      · rw [e] at hw; rw [D.mate_mate hp] at hw
        rw [e'] at hqlt
        exact absurd hqlt hw.not_gt
      · exact e.trans e'.symm
    refine hne (Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_)))
    dsimp only at hd hrep ⊢
    cases d <;> cases t <;> simp_all

/-- **Closed cochains on the sheet of an acyclic pattern are exact.** -/
theorem exists_potential [NeZero n] [Fintype (R.Flag D.pts)] (hP : P.IsAcyclic)
    (hnc : D.IsNoncrossing)
    [DecidableRel (circleSetoid (D.sheet hnc).changeEnd (R.changeSide D.pts)).r]
    [DecidablePred (D.IsChosen hnc)] (c : R.Flag D.pts → ZMod 2)
    (h₀ : ∀ x, c ((D.sheet hnc).changeEnd x) = c x) (h₂ : ∀ x, c (R.changePolygon D.pts x) = c x)
    (hclosed : ∀ x, ∑ y with circleSetoid (D.sheet hnc).changeEnd (R.changeSide D.pts) x y ∧
      D.IsChosen hnc y, c y = 0) :
    ∃ G : R.Flag D.pts → ZMod 2, (∀ x, G (R.changeSide D.pts x) = G x) ∧
      (∀ x, G (R.changePolygon D.pts x) = G x) ∧
      ∀ x, c x = G x + G ((D.sheet hnc).changeEnd x) := by
  classical
  -- one flag stands for each chosen end
  set rep : R.Flag D.pts → Prop := fun x => x.1.2.2 = true ∨ ¬ R.Meets x.1.2.1 (!x.1.2.2) with hrep
  set S := Finset.univ.filter fun x : R.Flag D.pts => D.IsChosen hnc x ∧ rep x with hS
  let φ : Module.Dual (ZMod 2) (Finset V → Finset V × ℤ → ZMod 2) :=
    ∑ x ∈ S, c x • ((LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2) (D.pos x.1.2.1)).comp
      (LinearMap.proj (R := ZMod 2) (φ := fun _ => Finset V × ℤ → ZMod 2) (D.incOf x).1.1))
  have hφ : ∀ z, φ z = ∑ x ∈ S, c x * z (D.incOf x).1.1 (D.pos x.1.2.1) := fun z => by
    simp [φ]
  have hpoly : ∀ x : R.Flag D.pts, D.IsChosen hnc (R.changePolygon D.pts x) ↔
      D.IsChosen hnc x := fun x => by
    simp only [IsChosen, Sheet.changeEnd_val, Rim.changePolygon_val]
    split <;> rfl
  have hkill : ∀ z ∈ P.cycles, (∀ F x, ¬ D.InRim F → z F x = 0) → φ z = 0 := by
    intro z hz hsupp
    obtain ⟨B, hzB, hcyc, hout, hsame⟩ := D.exists_split hP hz hsupp
    set v := D.valueAt B
    have hall : ∑ x with D.IsChosen hnc x, c x * v x = 0 := by
      let π := Quotient.mk (circleSetoid (D.sheet hnc).changeEnd (R.changeSide D.pts))
      have : Fintype (Quotient (circleSetoid (D.sheet hnc).changeEnd (R.changeSide D.pts))) :=
        Fintype.ofFinite _
      rw [← Finset.sum_fiberwise _ π]
      refine Finset.sum_eq_zero fun q _ => ?_
      induction q using Quotient.inductionOn with
      | _ x =>
        have hconst : ∀ y, circleSetoid (D.sheet hnc).changeEnd (R.changeSide D.pts) x y →
            v y = v x := fun y hy => (circleSetoid_le (r := Setoid.ker v)
          (fun u => (valueAt_changeEnd hcyc hsame hnc u).symm)
          (fun u => (valueAt_changeSide hcyc hsame u).symm) hy).symm
        rw [Finset.sum_congr rfl fun y hy => by
          rw [hconst y (Setoid.symm' _ (Quotient.exact (Finset.mem_filter.1 hy).2))],
          ← Finset.sum_mul, Finset.filter_filter]
        refine mul_eq_zero_of_left (Eq.trans (Finset.sum_congr (Finset.filter_congr fun y _ => ?_)
          fun _ _ => rfl) (hclosed x)) _
        exact ⟨fun h => ⟨Setoid.symm' _ (Quotient.exact h.2), h.1⟩,
          fun h => ⟨h.2, (Quotient.sound h.1).symm⟩⟩
    rw [hφ, ← hall]
    have hsplit : ∀ x ∈ S, c x * z (D.incOf x).1.1 (D.pos x.1.2.1) = c x * v x +
        if R.Meets x.1.2.1 (!x.1.2.2) then c (R.changePolygon D.pts x) *
          v (R.changePolygon D.pts x) else 0 := fun x _ => by
      rw [hzB, sum_at_flag hout, mul_add, h₂]
      split <;> simp [v]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (D.IsChosen hnc)) rep,
      Finset.filter_filter, Finset.filter_filter]
    refine congrArg₂ (· + ·) rfl ?_
    refine Finset.sum_nbij' (fun x => R.changePolygon D.pts x) (fun x => R.changePolygon D.pts x)
      ?_ ?_ (fun x _ => (R.changePolygon D.pts).left_inv x)
      (fun x _ => (R.changePolygon D.pts).left_inv x) fun x _ => rfl
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨⟨hc, hr⟩, hm⟩ := hx
      have hb : x.1.2.2 = true := hr.resolve_right (not_not_intro hm)
      have hx' := x.2.2
      rw [hb] at hx'
      refine ⟨(hpoly x).2 hc, ?_⟩
      simp only [hrep, Rim.changePolygon_val]
      rw [if_pos hm, hb]
      simpa using hx'
    · intro x hx
      simp only [hrep, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
        not_not, Bool.not_eq_true] at hx ⊢
      obtain ⟨hc, hb, hm⟩ := hx
      have hx' := x.2.2
      rw [hb] at hx'
      refine ⟨⟨(hpoly x).2 hc, ?_⟩, ?_⟩ <;> rw [Rim.changePolygon_val, if_pos hm, hb]
      · exact .inl rfl
      · simpa using hx'
  obtain ⟨g, hg⟩ := exists_potential_of_supported P D.InRim φ hkill
  refine ⟨fun x => g (D.pos x.1.2.1), fun x => ?_, fun x => ?_, fun x => ?_⟩
  · -- along the short paths at the caps the potential is constant
    have key : ∀ (k : ZMod n) (p : Point n), p ∈ R.levelPts D.pts k → R.Meets p true →
        g (D.pos (next p)) = g (D.pos p) := by
      rintro k (z | ⟨s, l⟩) hp hm
      · rfl
      · obtain ⟨⟨hl, hl'⟩, hk⟩ := (R.inr_mem_levelPts D.pts k).1 hp
        dsimp only at hl hl'
        have hlt : l < R.hi s := lt_of_le_of_ne hl' fun e => hm ((R.isEnd_inr _).2 e)
        set T := D.side s l with hT
        have hA : T.IsEnd (D.pos (.inr (s, l))) := (D.side_end s l hl hlt _).2 (.inl rfl)
        have hmate : T.endMate (D.pos (.inr (s, l))) = D.pos (.inr (s, l + 1)) :=
          ((D.side_end s l hl hlt _).1 hA.endMate).resolve_left hA.endMate_ne
        have hbd := fun F hF => (D.side_slab s l hl hlt F hF).1
        have h := hg _ (T.pathChain_mem_chains _) (fun F y hF => PatternPart.pathChain_eq_zero
          fun hFT => hF (.inr (hbd F hFT))) _ _ hA.boundary_pathChain
        rw [hmate, hφ, Finset.sum_eq_zero fun y _ => mul_eq_zero_of_right _
          (PatternPart.pathChain_eq_zero fun hy => ?_)] at h
        · rw [next_inr]
          exact (CharTwo.add_eq_zero.1 h.symm).symm
        · have hyT := (D.incOf y).2.2
          exact D.not_mem_piece_of_side hl hlt hy hyT
    obtain ⟨⟨k, p, b⟩, hx⟩ := x
    cases b
    · have h' := (R.prev_mem_iff D.pts k p).2 hx
      simpa [Rim.changeSide_val, Rim.stepFlag] using (key (k - 1) (next.symm p) h'.1 h'.2).symm
    · simpa [Rim.changeSide_val, Rim.stepFlag] using key k p hx.1 hx.2
  · simp only [Rim.changePolygon_val]
    split <;> rfl
  · obtain ⟨⟨k, p, b⟩, hp, hb⟩ := x
    obtain ⟨hm, hpos, hpiece, hs, he⟩ := D.pos_mate hp
    show c _ = g (D.pos p) + g (D.pos (D.mate k p))
    set T := D.piece k p with hT
    have hin : ∀ F ∈ T.tris, D.InRim F := fun F hF => by
      rcases inSphere_piece ⟨(k, p, b), hp, hb⟩ hF with h | h | h
      exacts [.inl ⟨_, h⟩, .inl ⟨_, h⟩, .inr h.1]
    rw [hpos, ← hg _ (T.pathChain_mem_chains _) (fun F y hF => PatternPart.pathChain_eq_zero
      fun hFT => hF (hin F hFT)) _ _ (D.isEnd_pos hp).boundary_pathChain, hφ]
    obtain ⟨y, hyS, hy, hzero, hy1, hy2⟩ := exists_unique_chosen hnc hp
    rw [Finset.sum_eq_single y (fun w hw hne => mul_eq_zero_of_right _ (hzero w ?_ ?_ hne))
      fun h => absurd (show y ∈ S from Finset.mem_filter.2 ⟨Finset.mem_univ _, hyS⟩) h, hy,
      mul_one]
    · rcases hy2 with e | e
      · exact apply_eq_of_level_eq h₂ hy1.symm e.symm
      · rw [← h₀]
        exact apply_eq_of_level_eq h₂ hy1.symm e.symm
    · exact (Finset.mem_filter.1 hw).2.1
    · exact (Finset.mem_filter.1 hw).2.2

end SheetPieces

end LowDimensionalTopology

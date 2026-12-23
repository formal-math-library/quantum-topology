/-
The two faces of a planar piece with one coupon, read off from its lanes.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponLanes
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponSlide

/-!
# The faces of a coupon piece

The points on a face of a piece with lanes are the lanes that reach it, in their order, each with
the colour of its ribbon and the direction in which it crosses the face.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.endOf`: the colour and vertical direction of a monotone ribbon.

## Main results

* `DefectTQFT.FrobeniusNetwork.CouponLanes.pointList_face`: the points of a face.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : Boundary C} {D : Diagram X Y}

/-- The colour of a monotone ribbon and whether it points upwards. -/
def endOf (D : Diagram X Y) (r : Fin D.graph.ribbons) : C × Bool :=
  (D.colouring.ribbon r,
    if ribbonHeight D r 0 < ribbonHeight D r 1 then D.graph.dir r else !D.graph.dir r)

namespace CouponLanes

variable (L : CouponLanes D)

/-- The ribbons at a face, in their order. -/
def face (top : Bool) : List (Fin D.graph.ribbons) :=
  L.lefts ++ (if top then L.above else L.below) ++ L.rights

/-- A ribbon is at a face when one of its ends has the height of the face. -/
theorem mem_face_iff (top : Bool) (r : Fin D.graph.ribbons) :
    r ∈ L.face top ↔ ∃ e, ribbonHeight D r (level e) = level top := by
  simp only [face, List.mem_append]
  constructor
  · rintro ((h | h) | h)
    · rcases L.through_ends r (List.mem_append_left _ h) with ⟨e0, e1⟩ | ⟨e0, e1⟩
      · exact ⟨top, by cases top <;> simp [level, e0, e1]⟩
      · exact ⟨!top, by cases top <;> simp [level, e0, e1]⟩
    · cases top
      · exact ⟨false, by simpa [level] using (L.below_ends r h).1⟩
      · exact ⟨true, by simpa [level] using (L.above_ends r h).2⟩
    · rcases L.through_ends r (List.mem_append_right _ h) with ⟨e0, e1⟩ | ⟨e0, e1⟩
      · exact ⟨top, by cases top <;> simp [level, e0, e1]⟩
      · exact ⟨!top, by cases top <;> simp [level, e0, e1]⟩
  · rintro ⟨e, he⟩
    have hall := L.mem_all r
    simp only [List.mem_append] at hall
    rcases hall with ((h | h) | h) | h
    · exact Or.inl (Or.inl h)
    · cases top
      · exact Or.inl (Or.inr h)
      · exfalso
        obtain ⟨e0, e1⟩ := L.below_ends r h
        cases e <;> simp [level, e0, e1] at he
        linarith [L.bot_lt_top, L.top_lt_one]
    · exact Or.inr h
    · cases top
      · exfalso
        obtain ⟨e0, e1⟩ := L.above_ends r h
        cases e <;> simp [level, e0, e1] at he
        linarith [L.bot_lt_top, L.bot_pos]
      · exact Or.inl (Or.inr h)

/-- The ribbons at a face are in order there. -/
theorem pairwise_face (top : Bool) :
    (L.face top).Pairwise fun r r' => L.pos r (level top) < L.pos r' (level top) := by
  cases top
  · simpa [face, level] using L.low_order 0 (left_mem_Icc.2 L.bot_pos.le)
  · simpa [face, level] using L.high_order 1 (right_mem_Icc.2 L.top_lt_one.le)

/-- **The points of a face.** -/
theorem pointList_face (hD : IsUprightDiagram D) (hX : X.IsCentred) (hY : Y.IsCentred)
    (top : Bool) :
    (if top then Y else X).pointList = (L.face top).map fun r =>
      (((1 / 2 : ℝ), L.pos r (level top)), ((1 : ℝ), (0 : ℝ)), (endOf D r).1, (endOf D r).2) := by
  have hc : ∀ a ∈ (if top then Y else X).pts, a.1.1 = 1 / 2 ∧ a.2.1 = (1, 0) := by
    cases top <;> assumption
  have hlev : ∀ e : Bool, level e ∈ Icc (0 : ℝ) 1 := fun e => by cases e <;> simp [level]
  have hinj : ∀ a b : Bool, level a = level b → a = b := fun a b => by
    cases a <;> cases b <;> simp [level]
  have key : ∀ r e, ribbonHeight D r (level e) = level top → ∀ a ∈ (if top then Y else X).pts,
      D.strand r (level e) = (a.1.1, a.1.2, level top) → D.graph.IsFree (r, e) →
      a = (((1 / 2 : ℝ), L.pos r (level top)), ((1 : ℝ), (0 : ℝ)), (endOf D r).1,
        (endOf D r).2) := by
    intro r e he a ha hpt hfree
    obtain ⟨top', a', ha', hcol, hdir, hv, -⟩ := D.free_end _ hfree
    have et : top' = top := by
      exact (hinj _ _ (he.symm.trans (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hv))).symm
    subst et
    have ea : a' = a := (if top' then Y else X).position_injective _ ha' _ ha <| by
      have e2 := hv.symm.trans hpt
      exact Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) e2)
        (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e2)
    subst ea
    have hy : L.pos r (level top') = a'.1.2 := by
      have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) ((L.strand_eq r _ (hlev e)).symm.trans hpt)
      rwa [he] at this
    have hz : ∀ z, z ∈ ribbonHeight D r '' Icc 0 1 → 0 ≤ z ∧ z ≤ 1 := by
      rintro _ ⟨s, hs, rfl⟩
      by_cases hf : ∀ e', D.graph.IsFree (r, e') → s ≠ level e'
      · have h := (D.strand_mem_openCube r s hs hf).2
        exact ⟨h.1.le, h.2.le⟩
      · push Not at hf
        obtain ⟨e', he', rfl⟩ := hf
        obtain ⟨t, a₁, -, -, -, hv₁, -⟩ := D.free_end _ he'
        have h := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hv₁
        change 0 ≤ (D.strand r (level e')).2.2 ∧ (D.strand r (level e')).2.2 ≤ 1
        rw [h]
        cases t <;> simp [level]
    have hne : ribbonHeight D r 0 ≠ ribbonHeight D r 1 := by
      have hall := L.mem_all r
      simp only [List.mem_append] at hall
      rcases hall with ((h | h) | h) | h
      · rcases L.through_ends r (List.mem_append_left _ h) with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
          simp [e0, e1]
      · simp [(L.below_ends r h).1, (L.below_ends r h).2, L.bot_pos.ne]
      · rcases L.through_ends r (List.mem_append_right _ h) with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
          simp [e0, e1]
      · simp [(L.above_ends r h).1, (L.above_ends r h).2, L.top_lt_one.ne]
    have h0 := hz _ ⟨0, by simp, rfl⟩
    have h1 := hz _ ⟨1, by simp, rfl⟩
    refine Prod.ext (Prod.ext (hc _ ha).1 hy.symm) (Prod.ext (hc _ ha).2 (Prod.ext hcol.symm ?_))
    rw [hdir]
    simp only [endOf, RibbonGraphB.upward]
    cases e <;> cases top' <;> simp only [level, Bool.false_eq_true, if_false, if_true] at he <;>
      simp only [he] at h0 h1 hne ⊢
    · rw [if_pos (lt_of_le_of_ne h1.1 hne)]
      cases D.graph.dir r <;> rfl
    · rw [if_neg (not_lt.2 h1.2)]
      cases D.graph.dir r <;> rfl
    · rw [if_neg (not_lt.2 h0.1)]
      cases D.graph.dir r <;> rfl
    · rw [if_pos (lt_of_le_of_ne h0.2 hne)]
      cases D.graph.dir r <;> rfl
  refine ((if top then Y else X).eq_pointList ?_ fun a => ?_).symm
  · rw [List.pairwise_map]
    exact (L.pairwise_face top).imp fun h => Or.inl h
  · simp only [List.mem_map]
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨e, he⟩ := (L.mem_face_iff top r).1 hr
      have hfree : D.graph.IsFree (r, e) := by
        refine ⟨hD.annular r, fun c t hm => ?_⟩
        rw [L.unique c] at hm
        cases t
        · rw [L.legs_false] at hm
          obtain ⟨r', hr', e'⟩ := List.mem_map.1 hm
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
          have h := (L.below_ends r' hr').2
          simp only [level, if_true] at he
          rw [h] at he
          cases top <;> simp at he <;> linarith [L.bot_pos, L.bot_lt_top, L.top_lt_one]
        · rw [L.legs_true] at hm
          obtain ⟨r', hr', e'⟩ := List.mem_map.1 hm
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
          have h := (L.above_ends r' hr').1
          simp only [level, Bool.false_eq_true, if_false] at he
          rw [h] at he
          cases top <;> simp at he <;> linarith [L.bot_pos, L.bot_lt_top, L.top_lt_one]
      obtain ⟨top', a, ha, -, -, hv, -⟩ := D.free_end _ hfree
      have et : top' = top := by
        exact (hinj _ _ (he.symm.trans (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hv))).symm
      subst et
      rw [← key r e he a ha hv hfree]
      exact ha
    · intro ha
      obtain ⟨⟨r, e⟩, hfree, hpt⟩ := D.boundary_covered top a ha
      have he : ribbonHeight D r (level e) = level top :=
        congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hpt
      exact ⟨r, (L.mem_face_iff top r).2 ⟨e, he⟩, (key r e he a ha hpt hfree).symm⟩

/-- The word of a face. -/
theorem colWord_face (hD : IsUprightDiagram D) (hX : X.IsCentred) (hY : Y.IsCentred)
    (top : Bool) : (if top then Y else X).colWord = (L.face top).map (endOf D) := by
  rw [Boundary.colWord, L.pointList_face hD hX hY top, List.map_map]
  rfl

/-- The places of a face. -/
theorem places_face (hD : IsUprightDiagram D) (hX : X.IsCentred) (hY : Y.IsCentred)
    (top : Bool) :
    places (if top then Y else X) = (L.face top).map fun r => L.pos r (level top) := by
  rw [places, L.pointList_face hD hX hY top, List.map_map]
  rfl

end CouponLanes

end DefectTQFT.FrobeniusNetwork

end

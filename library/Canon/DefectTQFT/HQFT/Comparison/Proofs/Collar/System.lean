/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Joined

/-!
# The collar as a glued system

The collar is a glued system whose free faces are two copies of the triangles, in the same order:
the inner one without weight on the new vertices and the outer one with all of it.  Where the
moved weight vanishes, on the slits, the two copies meet.

## Main definitions

* `FieldTheoryResults.PinchCollar.Pattern.inner`, `outer`: the two copies of the surface.
* `FieldTheoryResults.PinchCollar.Pattern.collarSystem`: the system.
* `FieldTheoryResults.PinchCollar.Pattern.innerFace`, `outerFace`: its free faces.

## Main results

* `FieldTheoryResults.PinchCollar.Pattern.isGlued_collarSystem`: it is glued.
* `FieldTheoryResults.PinchCollar.Pattern.eq_innerFace_or_outerFace`: it has no other free face.
-/

open Set Function DefectTQFT
open FieldTheoryResults.Orbifold (systemOfGluing isGlued_systemOfGluing position_spec liftPosition_spec)

noncomputable section

namespace FieldTheoryResults.PinchCollar

namespace Pattern

variable {X : Type} [TopologicalSpace X] (P : Pattern X) (after : Bool → Bool)

/-- The glued faces on numbered tetrahedra. -/
theorem collarMate_index (c : P.Corner) (l : Fin 4) :
    P.collarMate after (P.cornerIndex c, l) =
      (P.mateCorner after (c, l)).map fun b => (P.cornerIndex b.1, b.2) := by
  simp [collarMate]

/-- A glued pair on numbered tetrahedra comes from corners. -/
theorem exists_of_collarMate {a b : Fin (Fintype.card P.Corner) × Fin 4}
    (h : P.collarMate after a = some b) :
    ∃ a' b', P.mateCorner after a' = some b' ∧ a = (P.cornerIndex a'.1, a'.2) ∧
      b = (P.cornerIndex b'.1, b'.2) := by
  obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨_, b', hb', by rw [Equiv.apply_symm_apply], rfl⟩

/-- The gluing is mutual. -/
theorem collarMate_symm (a b : Fin (Fintype.card P.Corner) × Fin 4)
    (h : P.collarMate after a = some b) : P.collarMate after b = some a := by
  obtain ⟨a', b', hm, rfl, rfl⟩ := P.exists_of_collarMate after h
  rw [P.collarMate_index, P.mateCorner_symm after hm]
  rfl

/-- No face is glued to itself. -/
theorem collarMate_ne (a : Fin (Fintype.card P.Corner) × Fin 4) :
    P.collarMate after a ≠ some a := by
  intro h
  obtain ⟨b', hb', e⟩ := Option.map_eq_some_iff.1 h
  refine P.mateCorner_ne after (P.cornerIndex.symm a.1, a.2) (hb'.trans ?_)
  rw [← congrArg Prod.fst e, ← congrArg Prod.snd e, Equiv.symm_apply_apply]

/-- The signs of the tetrahedra. -/
def collarSign (t : Fin (Fintype.card P.Corner)) : Bool :=
  P.cornerSign after (P.cornerIndex.symm t)

/-- The strand leaves one of two glued faces and enters the other. -/
theorem collarMate_direction (a b : Fin (Fintype.card P.Corner) × Fin 4)
    (h : P.collarMate after a = some b) :
    (P.collarSign after a.1 == DualModel.isUpper a.2) =
      !(P.collarSign after b.1 == DualModel.isUpper b.2) := by
  obtain ⟨a', b', hm, rfl, rfl⟩ := P.exists_of_collarMate after h
  simp only [collarSign, Equiv.symm_apply_apply]
  exact P.sign_direction after hm

/-- A point with one coordinate zero at most is zero at one vertex only. -/
private theorem eq_of_apply_eq_zero {y : stdSimplex ℝ (Fin 4)}
    (h : (Finset.univ.filter fun i => y i = 0).card ≤ 1) {i j : Fin 4} (hi : y i = 0)
    (hj : y j = 0) : i = j :=
  Finset.card_le_one.1 h i (by simp [hi]) j (by simp [hj])

/-- An open point of a tetrahedron has a positive weight at the corner. -/
theorem cornerValue_pos (c : P.Corner) {y : stdSimplex ℝ (Fin 4)}
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1) :
    0 < P.cornerValue c.1.1 (c.1.2.1, stdSimplex.map c.1.2.2.predAbove y) := by
  rw [P.cornerValue_collapse (fun _ => false) c]
  have h₀ := stdSimplex.zero_le y (P.old (fun _ => false) c)
  have h₁ := stdSimplex.zero_le y (P.fresh (fun _ => false) c)
  by_contra h
  exact P.old_ne_fresh _ c (eq_of_apply_eq_zero hy (by linarith) (by linarith))

/-- An open point of a triangle's other corner is positive as well. -/
theorem twinValue_pos (c : P.Corner) (ht : P.HasTwin c) {y : stdSimplex ℝ (Fin 4)}
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1) (hl : y (P.old after c) = 0 ∨
      y (P.fresh after c) = 0) :
    0 < P.cornerValue (!c.1.1) (c.1.2.1, stdSimplex.map c.1.2.2.predAbove y) := by
  have hk := (P.twin c ht).2
  have hne : (P.twin c ht).1.2.2 ≠ c.1.2.2 := by
    intro e
    have hk' : P.corner (!c.1.1) c.1.2.1 = some c.1.2.2 := hk.trans (congrArg some e)
    cases hv : c.1.1
    · exact P.corner_ne _ _ (hv ▸ c.2) (by rw [hv] at hk'; exact hk')
    · exact P.corner_ne _ _ (by rw [hv] at hk'; exact hk') (hv ▸ c.2)
  rw [P.cornerValue_of_corner (show P.corner (!c.1.1) c.1.2.1 = some _ from hk)]
  refine lt_of_le_of_ne (stdSimplex.zero_le _ _) fun h => ?_
  obtain ⟨h₁, h₂, -⟩ := liftPosition_spec (after c.1.1) c.1.2.2 _ hne
  have h' := (P.collapse_lift_apply c hne.symm).symm.trans h.symm
  rcases hl with hl | hl
  · exact h₂ (eq_of_apply_eq_zero hy h' hl)
  · exact h₁ (eq_of_apply_eq_zero hy h' hl)

/-- The lowest corner of a triangle: at the first vertex if it has one there. -/
def lowCorner (i : Fin P.card) : P.Corner :=
  if h : (P.corner false i).isSome = true then ⟨(false, i, _), (Option.some_get h).symm⟩
  else ⟨(true, i, (P.corner true i).get ((P.exists_corner i).elim fun v hv => by
    cases v
    exacts [absurd hv h, hv])), (Option.some_get _).symm⟩

/-- The highest corner of a triangle: at the second vertex if it has one there. -/
def highCorner (i : Fin P.card) : P.Corner :=
  if h : (P.corner true i).isSome = true then ⟨(true, i, _), (Option.some_get h).symm⟩
  else ⟨(false, i, (P.corner false i).get ((P.exists_corner i).elim fun v hv => by
    cases v
    exacts [hv, absurd hv h])), (Option.some_get _).symm⟩

/-- The lowest corner is one of the triangle, without a corner below it. -/
theorem lowCorner_spec (i : Fin P.card) : (P.lowCorner i).1.2.1 = i ∧
    ¬((P.lowCorner i).1.1 = true ∧ P.HasTwin (P.lowCorner i)) := by
  unfold lowCorner
  split_ifs with h
  · exact ⟨rfl, fun h' => by simp at h'⟩
  · exact ⟨rfl, fun h' => h h'.2⟩

/-- The highest corner is one of the triangle, without a corner above it. -/
theorem highCorner_spec (i : Fin P.card) : (P.highCorner i).1.2.1 = i ∧
    ¬((P.highCorner i).1.1 = false ∧ P.HasTwin (P.highCorner i)) := by
  unfold highCorner
  split_ifs with h
  · exact ⟨rfl, fun h' => by simp at h'⟩
  · exact ⟨rfl, fun h' => h h'.2⟩

/-- The inner copy of a triangle, as a face of the collar. -/
def innerFace (i : Fin P.card) : Fin (Fintype.card P.Corner) × Fin 4 :=
  (P.cornerIndex (P.lowCorner i), P.fresh after (P.lowCorner i))

/-- The outer copy. -/
def outerFace (i : Fin P.card) : Fin (Fintype.card P.Corner) × Fin 4 :=
  (P.cornerIndex (P.highCorner i), P.old after (P.highCorner i))

variable [T2Space X]

/-- The surface without weight on the new vertices. -/
def inner : C(X, P.Space) where
  toFun x := ⟨(x, 0), le_rfl, (P.moved_mem x).1⟩
  continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _

/-- The surface with all weight on the new vertices. -/
def outer : C(X, P.Space) where
  toFun x := ⟨(x, P.moved x), (P.moved_mem x).1, le_rfl⟩
  continuous_toFun := (continuous_id.prodMk P.moved.continuous).subtype_mk _

/-- The two ends of the collar. -/
def ends : Set P.Space :=
  range P.inner ∪ range P.outer

/-- A point is at an end when its weight is none or all. -/
theorem mem_ends_iff {w : P.Space} : w ∈ P.ends ↔ w.1.2 = 0 ∨ w.1.2 = P.moved w.1.1 := by
  constructor
  · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro (h | h)
    · exact Or.inl ⟨w.1.1, Subtype.ext (Prod.ext rfl h.symm)⟩
    · exact Or.inr ⟨w.1.1, Subtype.ext (Prod.ext rfl h.symm)⟩

/-- **The ends meet exactly the free faces.** -/
theorem cellPoint_mem_ends (c : P.Corner) {y : stdSimplex ℝ (Fin 4)}
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1) :
    P.cellPoint after c y ∈ P.ends ↔ ∃ j, y j = 0 ∧ P.mateCorner after (c, j) = none := by
  classical
  have hold := stdSimplex.zero_le y (P.old after c)
  have hfresh := stdSimplex.zero_le y (P.fresh after c)
  have hsum := P.cornerValue_collapse after c y
  have hnn := fun v => P.cornerValue_nonneg v (c.1.2.1, stdSimplex.map c.1.2.2.predAbove y)
  have mate_f : P.mateCorner after (c, P.fresh after c) = none ↔
      ¬(c.1.1 = true ∧ P.HasTwin c) := by
    simp [mateCorner]
  have mate_o : P.mateCorner after (c, P.old after c) = none ↔
      ¬(c.1.1 = false ∧ P.HasTwin c) := by
    simp [mateCorner, P.old_ne_fresh]
  have none_of : ∀ v, ¬(c.1.1 = !v ∧ P.HasTwin c) → c.1.1 = !v →
      P.cornerValue v (c.1.2.1, stdSimplex.map c.1.2.2.predAbove y) = 0 := by
    intro v h hv
    refine P.cornerValue_eq_zero fun k hk => ?_
    refine absurd ⟨hv, ?_⟩ h
    show (P.corner (!c.1.1) c.1.2.1).isSome = true
    rw [hv, Bool.not_not, hk]
    rfl
  rw [P.mem_ends_iff, P.cellPoint_coe, P.moved_tri]
  constructor
  · rintro (h | h) <;> simp only [height, base] at h
    · have hf : y (P.fresh after c) = 0 := by
        cases hv : c.1.1 <;> simp only [hv, cond_true, cond_false] at h <;> linarith [hnn false]
      refine ⟨_, hf, mate_f.2 fun ⟨hv, ht⟩ => ?_⟩
      have := P.twinValue_pos after c ht hy (Or.inr hf)
      simp only [hv, cond_true, Bool.not_true] at h this
      linarith
    · have ho : y (P.old after c) = 0 := by
        cases hv : c.1.1 <;> simp only [hv, cond_true, cond_false] at h hsum <;>
          linarith [hnn true]
      refine ⟨_, ho, mate_o.2 fun ⟨hv, ht⟩ => ?_⟩
      have := P.twinValue_pos after c ht hy (Or.inl ho)
      simp only [hv, cond_false, Bool.not_false] at h this hsum
      linarith
  · rintro ⟨j, hj, hm⟩
    by_cases hjf : j = P.fresh after c
    · subst hjf
      refine Or.inl ?_
      simp only [height, base, hj, add_zero]
      cases hv : c.1.1
      · rfl
      · exact none_of false (by simpa [hv] using mate_f.1 hm) (by simpa using hv)
    by_cases hjo : j = P.old after c
    · subst hjo
      refine Or.inr ?_
      simp only [height, base]
      cases hv : c.1.1
      · have := none_of true (by simpa [hv] using mate_o.1 hm) (by simpa using hv)
        simp only [hv] at hsum
        simp only [cond_false]
        linarith
      · simp only [hv] at hsum
        simp only [cond_true]
        linarith
    · obtain ⟨hp, hl⟩ :=
        FieldTheoryResults.Orbifold.liftPosition_predAbove (after c.1.1) c.1.2.2 j hjf hjo
      rw [← hl, P.mateCorner_lift after c (Ne.symm hp)] at hm
      exact absurd hm (Option.some_ne_none _)

/-- **The collar as a system.** -/
def collarSystem : TetraSystem P.Space P.ends :=
  systemOfGluing (P.cell after) (P.collarSign after) (P.collarMate after)
    (P.collarMate_symm after) (P.collarMate_ne after)
    (fun a b h q => by
      obtain ⟨a', b', hm, rfl, rfl⟩ := P.exists_of_collarMate after h
      simp only [cell, Equiv.symm_apply_apply]
      exact P.cellPoint_face after hm q)
    (P.collarMate_direction after) (P.eqvGen_of_cell_eq after) (P.exists_cell_eq after)
    (fun t y hy => by
      obtain ⟨c, rfl⟩ := P.cornerIndex.surjective t
      simp only [cell, Equiv.symm_apply_apply, P.collarMate_index, Option.map_eq_none_iff]
      exact P.cellPoint_mem_ends after c hy)

/-- **The collar is glued.** -/
theorem isGlued_collarSystem : (P.collarSystem after).IsGlued :=
  isGlued_systemOfGluing _ _ _ _ _ _ _ _ _ _

/-- The inner copies are free. -/
theorem mate_innerFace (i : Fin P.card) :
    (P.collarSystem after).mate (P.innerFace after i) = none := by
  show P.collarMate after _ = none
  simp [innerFace, P.collarMate_index, mateCorner, (P.lowCorner_spec i).2]

/-- The outer copies are free. -/
theorem mate_outerFace (i : Fin P.card) :
    (P.collarSystem after).mate (P.outerFace after i) = none := by
  show P.collarMate after _ = none
  simp [outerFace, P.collarMate_index, mateCorner, P.old_ne_fresh, (P.highCorner_spec i).2]

/-- **The inner copy is the triangle without weight on the new vertices.** -/
theorem cell_innerFace (i : Fin P.card) (q : stdSimplex ℝ (Fin 3)) :
    (P.collarSystem after).cell (P.innerFace after i).1
      (stdSimplex.map (P.innerFace after i).2.succAbove q) = P.inner (P.tri i q) := by
  show P.cell after _ _ = _
  simp only [innerFace, cell, Equiv.symm_apply_apply]
  refine Subtype.ext ?_
  rw [P.cellPoint_coe, (P.collapse_face after _ q).1, P.height_fresh, (P.lowCorner_spec i).1]
  refine Prod.ext rfl ?_
  show P.base (P.lowCorner i) q = 0
  cases hv : (P.lowCorner i).1.1
  · simp [base, hv]
  · simp only [base, hv, cond_true]
    refine P.cornerValue_eq_zero fun k hk => absurd ⟨hv, ?_⟩ (P.lowCorner_spec i).2
    show (P.corner (!(P.lowCorner i).1.1) _).isSome = true
    rw [hv, show (!true) = false from rfl, hk]
    rfl

/-- **The outer copy is the triangle with all weight on the new vertices.** -/
theorem cell_outerFace (i : Fin P.card) (q : stdSimplex ℝ (Fin 3)) :
    (P.collarSystem after).cell (P.outerFace after i).1
      (stdSimplex.map (P.outerFace after i).2.succAbove q) = P.outer (P.tri i q) := by
  show P.cell after _ _ = _
  simp only [outerFace, cell, Equiv.symm_apply_apply]
  refine Subtype.ext ?_
  rw [P.cellPoint_coe, (P.collapse_face after _ q).2, P.height_old]
  show (P.tri (P.highCorner i).1.2.1 q, _) = (P.tri i q, P.moved (P.tri i q))
  rw [P.moved_tri, (P.highCorner_spec i).1]
  refine Prod.ext rfl ?_
  cases hv : (P.highCorner i).1.1
  · simp only [base, hv, cond_false, zero_add]
    rw [P.cornerValue_eq_zero (v := true) (z := (i, q)) fun k hk => absurd ⟨hv, ?_⟩
      (P.highCorner_spec i).2, add_zero]
    show (P.corner (!(P.highCorner i).1.1) _).isSome = true
    rw [hv, (P.highCorner_spec i).1, show (!false) = true from rfl, hk]
    rfl
  · simp [base, hv, (P.highCorner_spec i).1]

/-- The strand enters the collar by the inner copy of a positive triangle. -/
theorem outgoing_innerFace (i : Fin P.card) :
    (P.collarSystem after).outgoing (P.innerFace after i) = !P.positive i := by
  show (P.collarSign after _ == DualModel.isUpper _) = _
  simp only [innerFace, collarSign, cornerSign, fresh, Equiv.symm_apply_apply,
    (P.lowCorner_spec i).1]
  rw [show ∀ l : Fin 4, DualModel.isUpper l = decide ((l : ℕ) % 2 = 1) by decide]
  exact (by decide : ∀ A f : Bool, ((!(A == f)) == f) = !A) _ _

/-- **There are no other free faces.** -/
theorem eq_innerFace_or_outerFace {a : Fin (Fintype.card P.Corner) × Fin 4}
    (h : (P.collarSystem after).mate a = none) :
    ∃ i, a = P.innerFace after i ∨ a = P.outerFace after i := by
  obtain ⟨t, l⟩ := a
  obtain ⟨c, rfl⟩ := P.cornerIndex.surjective t
  change P.collarMate after (P.cornerIndex c, l) = none at h
  rw [P.collarMate_index, Option.map_eq_none_iff] at h
  refine ⟨c.1.2.1, ?_⟩
  by_cases hf : l = P.fresh after c
  · subst hf
    have hn : ¬(c.1.1 = true ∧ P.HasTwin c) := fun hh => by
      rw [P.mateCorner_fresh after c hh.1 hh.2] at h
      exact Option.some_ne_none _ h
    have hc : c = P.lowCorner c.1.2.1 := by
      refine P.corner_ext ?_ (P.lowCorner_spec _).1.symm
      unfold lowCorner
      split_ifs with h'
      · by_contra hv
        refine hn ⟨Bool.not_eq_false _ ▸ hv, ?_⟩
        show (P.corner (!c.1.1) c.1.2.1).isSome = true
        rw [Bool.eq_true_of_not_eq_false hv]
        exact h'
      · by_contra hv
        have hc := c.2
        rw [Bool.eq_false_of_not_eq_true hv] at hc
        exact h' (by rw [hc]; rfl)
    exact Or.inl (by rw [innerFace, ← hc])
  by_cases ho : l = P.old after c
  · subst ho
    have hn : ¬(c.1.1 = false ∧ P.HasTwin c) := fun hh => by
      rw [P.mateCorner_old after c hh.1 hh.2] at h
      exact Option.some_ne_none _ h
    have hc : c = P.highCorner c.1.2.1 := by
      refine P.corner_ext ?_ (P.highCorner_spec _).1.symm
      unfold highCorner
      split_ifs with h'
      · by_contra hv
        refine hn ⟨Bool.eq_false_of_not_eq_true hv, ?_⟩
        show (P.corner (!c.1.1) c.1.2.1).isSome = true
        rw [Bool.eq_false_of_not_eq_true hv]
        exact h'
      · by_contra hv
        have hc := c.2
        rw [Bool.eq_true_of_not_eq_false hv] at hc
        exact h' (by rw [hc]; rfl)
    exact Or.inr (by rw [outerFace, ← hc])
  · obtain ⟨hp, hl⟩ :=
      FieldTheoryResults.Orbifold.liftPosition_predAbove (after c.1.1) c.1.2.2 l hf ho
    rw [← hl, P.mateCorner_lift after c (Ne.symm hp)] at h
    exact absurd h (Option.some_ne_none _)

end Pattern

end FieldTheoryResults.PinchCollar

end

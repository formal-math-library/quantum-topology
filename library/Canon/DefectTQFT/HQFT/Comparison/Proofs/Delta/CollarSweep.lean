/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Delta.CollarRim
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.SweepShapes

/-!
# The state sum of a collar is onto the old colourings

The stars sweep the old triangles, then of the two tetrahedra at an old edge the first stars the
triangle at its side and the second flips the old edge away.  So every function of the labels and
states on the old triangles is the state sum of the collar with these frozen, against a functional
of those on the pieces at the top.

## Main definitions

* `FieldTheoryResults.DeltaSurface.collarLower`, `collarRank`: the lower faces and the order of the sweep.

## Main results

* `FieldTheoryResults.DeltaSurface.isSweep_subdivisionCollar`: the collar is swept.
* `FieldTheoryResults.DeltaSurface.mem_rimEdges_lowerRim`, `mem_rimFaces_upperRim`, …: its two rims.
* `FieldTheoryResults.DeltaSurface.exists_systemSumWith_subdivisionCollar`: its sum is onto.
-/

open Set Function DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT
open FieldTheoryResults.RimSystem StateSum
open FieldTheoryResults.Orbifold (spanMap spanMap_apply edgeTransfer edgeTransfer_self)
open scoped Classical

universe w'

noncomputable section

namespace FieldTheoryResults.DeltaSurface

variable {X : Type} [TopologicalSpace X] {n : ℕ} {tri : Fin n → C(stdSimplex ℝ (Fin 3), X)}
  {positive : Fin n → Bool} {mate : Fin n × Fin 3 → Fin n × Fin 3}

/-- The side that comes first at its edge. -/
def isFirstSide (mate : Fin n × Fin 3 → Fin n × Fin 3) (a : Fin n × Fin 3) : Bool :=
  decide (finProdFinEquiv a < finProdFinEquiv (mate a))

/-- The lower faces of a tetrahedron of the collar. -/
def collarLower (mate : Fin n × Fin 3 → Fin n × Fin 3) :
    Fin n × Option (Fin 3) → Finset (Fin 4)
  | (_, none) => {3}
  | (i, some m) => bif isFirstSide mate (i, m) then {3} else {2, 3}

/-- The place of a tetrahedron of the collar in the sweep. -/
def collarRank (mate : Fin n × Fin 3 → Fin n × Fin 3) : Fin n × Option (Fin 3) → ℕ
  | (_, none) => 0
  | (i, some m) => bif isFirstSide mate (i, m) then 1 else 2

/-! ### The middles of the edges -/

theorem collarBase_edgeMiddle (p : Option (Fin 3)) {a b : Fin 4} (hab : a ≠ b) (r : Fin 3) :
    collarBase p (edgeMiddle a b) r = (collarCorner p a r + collarCorner p b r) / 2 := by
  rw [collarBase, spanMap_apply]
  simp only [edgeMiddle_apply hab, ite_mul, zero_mul]
  rw [← Finset.sum_filter, show Finset.univ.filter (fun i => i = a ∨ i = b) = {a, b} by
    ext i; simp, Finset.sum_pair hab]
  ring

theorem collarHeight_edgeMiddle (p : Option (Fin 3)) {a b : Fin 4} (hab : a < b) :
    collarHeight p (edgeMiddle a b) = match p with
      | none => if b = 3 then 2⁻¹ else 0
      | some _ => if b = 3 then (if a = 2 then 1 else 2⁻¹) else if b = 2 then 2⁻¹ else 0 := by
  cases p <;> simp only [collarHeight, edgeMiddle_apply hab.ne] <;>
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  all_goals norm_num

/-- An edge off the bottom has its middle inside a triangle or, from a corner to the middle of a
side, on that side only. -/
theorem card_collarBase_edgeMiddle (p : Option (Fin 3)) {a b : Fin 4} (hab : a < b)
    (hh : collarHeight p (edgeMiddle a b) ≠ 0) :
    (∀ r, collarBase p (edgeMiddle a b) r ≠ 0) ∨
      ∃ m, p = some m ∧ b = 3 ∧ a ≠ 2 ∧ collarBase p (edgeMiddle a b) m = 0 ∧
        ∀ r, r ≠ m → collarBase p (edgeMiddle a b) r ≠ 0 := by
  rw [collarHeight_edgeMiddle p hab] at hh
  simp only [collarBase_edgeMiddle p hab.ne]
  cases p with
  | none =>
    refine .inl fun r => ?_
    fin_cases a <;> fin_cases b <;> simp at hab hh <;>
      fin_cases r <;> simp [collarCorner, stdSimplex.vertex_coe] <;> norm_num
  | some m =>
    by_cases hb : b = 3 ∧ a ≠ 2
    · refine .inr ⟨m, rfl, hb.1, hb.2, ?_, fun r hr => ?_⟩
      all_goals obtain ⟨rfl, ha⟩ := hb
      · fin_cases a <;> simp at hab ha ⊢ <;> fin_cases m <;>
          simp [collarCorner, stdSimplex.vertex_coe, Fin.succAbove]
      · fin_cases a <;> simp at hab ha ⊢ <;> fin_cases m <;> fin_cases r <;> simp at hr <;>
          simp [collarCorner, stdSimplex.vertex_coe, Fin.succAbove] <;> norm_num
    · refine .inl fun r => ?_
      fin_cases a <;> fin_cases b <;> simp at hab hh hb <;> fin_cases m <;> fin_cases r <;>
        simp [collarCorner, stdSimplex.vertex_coe, Fin.succAbove] <;> norm_num

/-- The middle between the centre and the middle of a side knows the side. -/
theorem eq_of_collarBase_radius {m m' : Fin 3}
    (h : collarBase (some m) (edgeMiddle 2 3) = collarBase (some m') (edgeMiddle 2 3)) :
    m = m' := by
  by_contra hne
  have e := congrArg (fun x : stdSimplex ℝ (Fin 3) => x m) h
  simp only [collarBase_edgeMiddle _ (show (2 : Fin 4) ≠ 3 by decide)] at e
  simp [collarCorner, hne] at e

/-- Different edges of one tetrahedron at the height `2⁻¹` have middles over different places. -/
theorem collarBase_edgeMiddle_ne (p : Option (Fin 3)) {a b a' b' : Fin 4} (hab : a < b)
    (hab' : a' < b') (hh : collarHeight p (edgeMiddle a b) ≠ 0) (hne : (a, b) ≠ (a', b'))
    (he : collarHeight p (edgeMiddle a' b') = collarHeight p (edgeMiddle a b)) :
    collarBase p (edgeMiddle a b) ≠ collarBase p (edgeMiddle a' b') := fun e =>
  hne (by
    have h₁ := collar_injective e he.symm
    have key : ∀ i, (i = a ∨ i = b) ↔ (i = a' ∨ i = b') := fun i => by
      have := congrArg (fun y : stdSimplex ℝ (Fin 4) => y i) h₁
      simp only [edgeMiddle_apply hab.ne, edgeMiddle_apply hab'.ne] at this
      split_ifs at this with u v v
      exacts [iff_of_true u v, absurd this (by norm_num), absurd this (by norm_num),
        iff_of_false u v]
    rcases (key a).1 (.inl rfl) with rfl | rfl <;> rcases (key b).1 (.inr rfl) with rfl | rfl
    exacts [absurd hab (lt_irrefl _), rfl, absurd (hab.trans hab') (lt_irrefl _),
      absurd hab (lt_irrefl _)])

variable (h : IsClosedPattern tri positive mate)

include h

theorem IsClosedPattern.isFirstSide_mate (a : Fin n × Fin 3) :
    isFirstSide mate (mate a) = !isFirstSide mate a := by
  simp only [isFirstSide, h.mate_mate]
  have hne : finProdFinEquiv (mate a) ≠ finProdFinEquiv a :=
    fun e => h.mate_ne a (finProdFinEquiv.injective e)
  rcases lt_or_gt_of_ne hne with hlt | hlt <;> simp [hlt, hlt.asymm]

/-- Where one tetrahedron meets an open triangle or side of another. -/
theorem eq_of_collarCell_eq {i i' : Fin n} {p p' : Option (Fin 3)} {y y' : stdSimplex ℝ (Fin 4)}
    (hy : (Finset.univ.filter fun r => collarBase p y r = 0).card ≤ 1)
    (e : collarCell tri (i, p) y = collarCell tri (i', p') y') :
    collarHeight p y = collarHeight p' y' ∧ ((i = i' ∧ collarBase p y = collarBase p' y') ∨
      ∃ k, collarBase p y k = 0 ∧ i' = (mate (i, k)).1 ∧
        collarBase p' y' (mate (i, k)).2 = 0) := by
  refine ⟨congrArg (fun z : collarSpace tri => z.1.2) e, ?_⟩
  rcases eq_or_eq_mate h.mate_mate hy
    (h.glued (i, _) (i', _) (congrArg (fun z : collarSpace tri => z.1.1) e)) with
    e' | ⟨k, hk, e₁, e₂⟩
  · exact .inl e'
  refine .inr ⟨k, hk, e₁, ?_⟩
  rw [e₂, map_perm_apply, (Equiv.symm_apply_eq _).2 (edgeTransfer_self _ _).symm]
  exact hk

/-- **An edge off the bottom is known by its middle** up to the edges it is glued to: across the
side from its tetrahedron at a half side, and within a triangle otherwise. -/
theorem eq_of_edgeMiddle_eq {i i' : Fin n} {p p' : Option (Fin 3)} {a b a' b' : Fin 4}
    (hab : a < b) (hab' : a' < b') (hh : collarHeight p (edgeMiddle a b) ≠ 0)
    (e : collarCell tri (i, p) (edgeMiddle a b) = collarCell tri (i', p') (edgeMiddle a' b')) :
    (i = i' ∧ collarBase p (edgeMiddle a b) = collarBase p' (edgeMiddle a' b') ∧
        ∀ m, p = some m → b = 3 → a ≠ 2 → p' = some m) ∨
      ∃ m, p = some m ∧ b = 3 ∧ a ≠ 2 ∧ p' = some (mate (i, m)).2 ∧ i' = (mate (i, m)).1 := by
  have hh' : collarHeight p' (edgeMiddle a' b') ≠ 0 :=
    (congrArg (fun z : collarSpace tri => z.1.2) e).symm.trans_ne hh
  have k₁ := card_collarBase_edgeMiddle p hab hh
  have k₂ := card_collarBase_edgeMiddle p' hab' hh'
  have hcard : (Finset.univ.filter fun r => collarBase p (edgeMiddle a b) r = 0).card ≤ 1 := by
    refine Finset.card_le_one.2 fun r hr r' hr' => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hr'
    rcases k₁ with k₁ | ⟨m, -, -, -, -, k₁⟩
    · exact absurd hr (k₁ r)
    · exact (not_not.1 fun u => k₁ r u hr).trans (not_not.1 fun u => k₁ r' u hr').symm
  rcases (eq_of_collarCell_eq h hcard e).2 with ⟨hi, hx⟩ | ⟨k, hk, hi, hk'⟩
  · refine .inl ⟨hi, hx, fun m hp hb ha => ?_⟩
    rcases k₁ with k₁ | ⟨m₁, hp₁, -, -, hm, -⟩
    · subst hp
      have hz : collarBase (some m) (edgeMiddle a b) m = 0 := by
        rw [collarBase_edgeMiddle _ hab.ne, hb]
        fin_cases a <;> simp at ha hab hb ⊢ <;> fin_cases m <;>
          simp [collarCorner, stdSimplex.vertex_coe, Fin.succAbove] at *
      exact absurd hz (k₁ m)
    · obtain rfl : m₁ = m := Option.some.inj (hp₁.symm.trans hp)
      rw [hx] at hm
      rcases k₂ with k₂ | ⟨m₂, hp₂, -, -, -, k₂⟩
      · exact absurd hm (k₂ m₁)
      · rw [hp₂, not_not.1 fun u => k₂ m₁ (Ne.symm u) hm]
  · rcases k₁ with k₁ | ⟨m, hp, hb, ha, -, k₁⟩
    · exact absurd hk (k₁ k)
    obtain rfl : k = m := not_not.1 fun u => k₁ k u hk
    refine .inr ⟨k, hp, hb, ha, ?_, hi⟩
    rcases k₂ with k₂ | ⟨m₂, hp₂, -, -, -, k₂⟩
    · exact absurd hk' (k₂ _)
    · rw [hp₂, not_not.1 fun u => k₂ _ u hk']

/-- Different edges of one tetrahedron have different middles, unless both are at the bottom. -/
theorem collarCell_edgeMiddle_ne {i : Fin n} {p : Option (Fin 3)} {a b a' b' : Fin 4}
    (hab : a < b) (hab' : a' < b') (hh : collarHeight p (edgeMiddle a b) ≠ 0)
    (hne : (a, b) ≠ (a', b')) :
    collarCell tri (i, p) (edgeMiddle a b) ≠ collarCell tri (i, p) (edgeMiddle a' b') := fun e => by
  have he := congrArg (fun z : collarSpace tri => z.1.2) e
  rcases eq_of_edgeMiddle_eq h hab hab' hh e with ⟨-, hx, -⟩ | ⟨m, hp, -, -, hp', hi⟩
  · exact collarBase_edgeMiddle_ne p hab hab' hh hne he.symm hx
  · exact h.mate_ne (i, m) (Prod.ext hi.symm (Option.some.inj (hp.symm.trans hp')).symm)

/-! ### The sweep -/

theorem exists_collarMate_of_mate {t : Fin (n * 4)} {j : Fin 4}
    {b : Fin (subdivisionCollar h).card × Fin 4}
    (hm : (subdivisionCollar h).mate (t, j) = some b) :
    ∃ c, collarMate mate (collarIndex n t, j) = some c ∧ b = ((collarIndex n).symm c.1, c.2) :=
  let ⟨c, hc, e⟩ := Option.map_eq_some_iff.1 hm
  ⟨c, hc, e.symm⟩

theorem mate_eq_none_iff_collarMate (t : Fin (n * 4)) (j : Fin 4) :
    (subdivisionCollar h).mate (t, j) = none ↔ collarMate mate (collarIndex n t, j) = none :=
  Option.map_eq_none_iff

theorem edgeCentre_subdivisionCollar (t : Fin (subdivisionCollar h).card) (a b : Fin 4) :
    (subdivisionCollar h).edgeCentre t a b = collarCell tri (collarIndex n t) (edgeMiddle a b) :=
  rfl

theorem faceCentre_injective_collar (t : Fin (n * 4)) :
    Injective ((subdivisionCollar h).faceCentre t) := by
  refine faceCentre_injective fun j b hm => ?_
  obtain ⟨⟨i, p⟩, rfl⟩ := (collarIndex n).symm.surjective t
  obtain ⟨c, hc, rfl⟩ := exists_collarMate_of_mate h hm
  rw [Equiv.apply_symm_apply] at hc
  intro e
  have e' : c.1 = (i, p) := (collarIndex n).symm.injective e
  rcases p with _ | m
  · induction j using Fin.lastCases with
    | last => simp only [collarMate, Fin.lastCases_last, reduceCtorEq] at hc
    | cast m =>
      simp only [collarMate, Fin.lastCases_castSucc, Option.some.injEq] at hc
      subst hc
      simp at e'
  · fin_cases j <;> simp [collarMate] at hc <;> subst hc <;> simp at e'
    exact h.mate_ne (i, m) (Prod.ext e'.1 e'.2)

/-- The new edges of a tetrahedron of the sweep. -/
theorem exists_of_mem_newEdges {t : Fin (n * 4)} {x : collarSpace tri}
    (hx : x ∈ newEdges (subdivisionCollar h) (fun t => collarLower mate (collarIndex n t)) t) :
    ∃ a : Fin 4, a < 3 ∧ x = collarCell tri (collarIndex n t) (edgeMiddle a 3) ∧
      ((collarLower mate (collarIndex n t)) = {3} ∨ a = 2) := by
  obtain ⟨hx, hlow⟩ := mem_newEdges.1 hx
  obtain ⟨-, -, f2, f3⟩ := faceEdges_cell (T := subdivisionCollar h) t
  have h3 : x ∉ faceEdges (subdivisionCollar h) (t, 3) := fun hx' => hlow (mem_rimEdges.2
    ⟨(t, 3), mem_cellFaces.2 ⟨rfl, by
      rcases collarIndex n t with ⟨i, _ | m⟩
      · simp [collarLower]
      · cases hs : isFirstSide mate (i, m) <;> simp [collarLower, hs]⟩, hx'⟩)
  rw [f3] at h3
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h3
  have h2 : collarLower mate (collarIndex n t) ≠ {3} →
      x ∉ faceEdges (subdivisionCollar h) (t, 2) := fun hne hx' => hlow (mem_rimEdges.2
    ⟨(t, 2), mem_cellFaces.2 ⟨rfl, by
      revert hne
      show collarLower mate (collarIndex n t) ≠ {3} →
        (2 : Fin 4) ∈ collarLower mate (collarIndex n t)
      rcases collarIndex n t with ⟨i, _ | m⟩
      · simp [collarLower]
      · cases hs : isFirstSide mate (i, m) <;> simp [collarLower, hs]⟩, hx'⟩)
  rw [f2] at h2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
  rcases mem_cellEdges_iff.1 hx with e | e | e | e | e | e
  · exact absurd e h3.2.2
  · exact absurd e h3.2.1
  · exact absurd e h3.1
  · exact ⟨2, by decide, e, .inr rfl⟩
  · exact ⟨1, by decide, e, .inl (not_not.1 fun hne => (h2 hne).1 e)⟩
  · exact ⟨0, by decide, e, .inl (not_not.1 fun hne => (h2 hne).2.1 e)⟩

/-- The free lower faces are the bottom of the stars. -/
theorem mem_lowerRim_collar {b : Fin (n * 4) × Fin 4} :
    b ∈ lowerRim (subdivisionCollar h) (fun t => collarLower mate (collarIndex n t)) ↔
      ∃ i, b = ((collarIndex n).symm (i, none), 3) := by
  obtain ⟨t, j⟩ := b
  obtain ⟨⟨i, p⟩, rfl⟩ := (collarIndex n).symm.surjective t
  refine mem_lowerRim.trans ((and_congr_left' (mate_eq_none_iff_collarMate h _ _)).trans ?_)
  simp only [Equiv.apply_symm_apply, Prod.mk.injEq, (collarIndex n).symm.injective.eq_iff]
  constructor
  · rintro ⟨hm, hl⟩
    rcases p with _ | m
    · exact ⟨i, ⟨rfl, rfl⟩, by simpa [collarLower] using hl⟩
    · cases hs : isFirstSide mate (i, m) <;> simp [collarLower, hs] at hl
      · rcases hl with rfl | rfl <;> simp [collarMate] at hm
      · subst hl; simp [collarMate] at hm
  · rintro ⟨i', ⟨rfl, rfl⟩, rfl⟩
    exact ⟨rfl, by simp [collarLower]⟩

/-- The free upper faces are the tops of the sides. -/
theorem mem_upperRim_collar {b : Fin (n * 4) × Fin 4} :
    b ∈ upperRim (subdivisionCollar h) (fun t => collarLower mate (collarIndex n t)) ↔
      ∃ (a : Fin n × Fin 3) (s : Fin 2), b = ((collarIndex n).symm (a.1, some a.2),
        (![1, 0] : Fin 2 → Fin 4) s) := by
  obtain ⟨t, j⟩ := b
  obtain ⟨⟨i, p⟩, rfl⟩ := (collarIndex n).symm.surjective t
  refine mem_upperRim.trans ((and_congr_left' (mate_eq_none_iff_collarMate h _ _)).trans ?_)
  simp only [Equiv.apply_symm_apply, Prod.mk.injEq, (collarIndex n).symm.injective.eq_iff]
  constructor
  · rintro ⟨hm, hl⟩
    rcases p with _ | m
    · induction j using Fin.lastCases with
      | last => simp [collarLower] at hl
      | cast m => simp [collarMate] at hm
    · refine ⟨(i, m), ?_⟩
      fin_cases j <;> simp [collarMate] at hm
      exacts [⟨1, ⟨rfl, rfl⟩, rfl⟩, ⟨0, ⟨rfl, rfl⟩, rfl⟩]
  · rintro ⟨⟨i', m⟩, s, ⟨rfl, rfl⟩, rfl⟩
    refine ⟨by fin_cases s <;> rfl, ?_⟩
    cases hs : isFirstSide mate (i, m) <;> fin_cases s <;> simp [collarLower, hs]

/-- **The collar is swept.** -/
theorem isSweep_subdivisionCollar :
    IsSweep (subdivisionCollar h) (fun t => collarLower mate (collarIndex n t))
      fun t => collarRank mate (collarIndex n t) := by
  have faces : ∀ a b, (subdivisionCollar h).mate a = some b →
      (b.2 ∈ collarLower mate (collarIndex n b.1) ↔
        a.2 ∉ collarLower mate (collarIndex n a.1)) ∧
      (a.2 ∉ collarLower mate (collarIndex n a.1) →
        collarRank mate (collarIndex n a.1) < collarRank mate (collarIndex n b.1)) := by
    rintro ⟨t, j⟩ b hm
    obtain ⟨c, hc, rfl⟩ := exists_collarMate_of_mate h hm
    simp only [Equiv.apply_symm_apply]
    generalize collarIndex n t = q at hc
    obtain ⟨i, _ | m⟩ := q
    · induction j using Fin.lastCases with
      | last => simp only [collarMate, Fin.lastCases_last, reduceCtorEq] at hc
      | cast m =>
        simp only [collarMate, Fin.lastCases_castSucc, Option.some.injEq] at hc
        subst hc
        have : m.castSucc ≠ (3 : Fin 4) := (show ∀ m : Fin 3, m.castSucc ≠ (3 : Fin 4) by decide) m
        cases hs : isFirstSide mate (i, m) <;> simp [collarLower, collarRank, hs, this]
    · fin_cases j <;> simp [collarMate] at hc <;> subst hc
      · have hm' := h.isFirstSide_mate (i, m)
        cases hs : isFirstSide mate (i, m) <;> simp [hs] at hm' <;>
          simp [collarLower, collarRank, hs, hm']
      · have : m.castSucc ≠ (3 : Fin 4) :=
          (show ∀ m : Fin 3, m.castSucc ≠ (3 : Fin 4) by decide) m
        cases hs : isFirstSide mate (i, m) <;> simp [collarLower, collarRank, hs, this]
  refine ⟨fun a b hm => (faces a b hm).1, fun a b hm => (faces a b hm).2, fun t => ?_,
    fun t t' hne hle => ?_⟩
  · refine Finset.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨a, ha, rfl, -⟩ := exists_of_mem_newEdges h hx
    obtain ⟨b, hb, hxb⟩ := mem_rimEdges.1 hx'
    obtain ⟨i, rfl⟩ := (mem_lowerRim_collar h).1 hb
    obtain ⟨m, e⟩ := mem_faceEdges.1 hxb
    have key : ∀ (p : Option (Fin 3)) (m : Fin 3) (a : Fin 4), a < 3 →
        collarHeight none (edgeMiddle ((3 : Fin 4).succAbove (m.succAbove 0))
          ((3 : Fin 4).succAbove (m.succAbove 1))) ≠ collarHeight p (edgeMiddle a 3) := by
      intro p m a ha
      rw [collarHeight_edgeMiddle _ ha, collarHeight_edgeMiddle _
        (Fin.strictMono_succAbove _ (Fin.strictMono_succAbove m Fin.zero_lt_one))]
      cases p <;> fin_cases m <;> fin_cases a <;> simp [Fin.succAbove] at ha ⊢
    refine key (collarIndex n t).2 m a ha ?_
    dsimp only at e
    replace e := (edgeCentre_subdivisionCollar h _ _ _).symm.trans e
    rw [Equiv.apply_symm_apply] at e
    exact congrArg (fun z : collarSpace tri => z.1.2) e
  · refine Finset.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨a, ha, rfl, hshape⟩ := exists_of_mem_newEdges h hx
    obtain ⟨j, hj⟩ := mem_cellEdges.1 hx'
    obtain ⟨l, hl⟩ := mem_faceEdges.1 hj
    dsimp only at hl
    rw [edgeCentre_subdivisionCollar] at hl
    have hl₁ := Fin.strictMono_succAbove j (Fin.strictMono_succAbove l Fin.zero_lt_one)
    generalize j.succAbove (l.succAbove 0) = a' at hl hl₁
    generalize j.succAbove (l.succAbove 1) = b' at hl hl₁
    have hne' : collarIndex n t' ≠ collarIndex n t := (collarIndex n).injective.ne hne
    generalize collarIndex n t = q at ha hshape hle hne' hl
    generalize collarIndex n t' = q' at hle hne' hl
    obtain ⟨i, p⟩ := q
    obtain ⟨i', p'⟩ := q'
    have hh : collarHeight p (edgeMiddle a 3) ≠ 0 := by
      rw [collarHeight_edgeMiddle p ha]
      cases p <;> dsimp only <;> split_ifs <;> norm_num at *
    have he := congrArg (fun z : collarSpace tri => z.1.2) hl
    change collarHeight p' _ = collarHeight p _ at he
    rcases eq_of_edgeMiddle_eq h ha hl₁ hh hl.symm with
      ⟨rfl, hx, hhalf⟩ | ⟨m, rfl, -, ha2, rfl, rfl⟩
    · refine hne' (congrArg (Prod.mk i) ?_)
      rcases p with _ | m
      · rcases p' with _ | m'
        · rfl
        · cases hs : isFirstSide mate (i, m') <;> simp [collarRank, hs] at hle
      by_cases ha2 : a = 2
      · subst ha2
        rw [collarHeight_edgeMiddle _ ha, collarHeight_edgeMiddle _ hl₁] at he
        rcases p' with _ | m' <;> simp at he
        · split_ifs at he <;> norm_num at he
        · split_ifs at he with u v <;> try norm_num at he
          subst u v
          rw [eq_of_collarBase_radius hx]
      · exact hhalf m rfl rfl ha2
    · rcases hshape with hs | hs
      · have hfirst : isFirstSide mate (i, m) = true := by
          cases hc : isFirstSide mate (i, m)
          · exact absurd hs (by simp [collarLower, hc])
          · rfl
        have hm' := h.isFirstSide_mate (i, m)
        simp [hfirst] at hm'
        simp [collarRank, hfirst, hm'] at hle
      · exact ha2 hs

/-- **The tetrahedra of the collar are solvable.** -/
theorem isSolvableCell_subdivisionCollar {G : Type w'} [Group G]
    {ρ : PathDegree (collarSpace tri) G} {k : Type*} [Field k] {J I₀ : Type*} [Nonempty I₀]
    {gp gn : TetWeights k J I₀} {col : G → Finset J} {st : J → J → J → Finset I₀} {d : J → k}
    {degs : Set G} (hflip : IsFlipUndone gp gn col st d degs) (htri : HasTriangles col st degs)
    (hdeg : ∀ t a b, ρ.deg ((subdivisionCollar h).edge t a b) ∈ degs)
    (hd : ∀ a, ∀ j ∈ col a, d j ≠ 0) (t : Fin (n * 4)) :
    IsSolvableCell (subdivisionCollar h) (fun t => collarLower mate (collarIndex n t)) st ρ gp gn
      col d t := by
  obtain ⟨⟨i, p⟩, rfl⟩ := (collarIndex n).symm.surjective t
  set t := (collarIndex n).symm (i, p) with ht
  have hq : collarIndex n t = (i, p) := Equiv.apply_symm_apply _ _
  have ne : ∀ {a b a' b' : Fin 4}, a < b → a' < b' → collarHeight p (edgeMiddle a b) ≠ 0 →
      (a, b) ≠ (a', b') →
      (subdivisionCollar h).edgeCentre t a b ≠ (subdivisionCollar h).edgeCentre t a' b' := by
    intro a b a' b' hab hab' hh hne
    change collarCell tri (collarIndex n t) _ ≠ collarCell tri (collarIndex n t) _
    rw [hq]
    exact collarCell_edgeMiddle_ne h hab hab' hh hne
  have hh : ∀ a, a < 3 → collarHeight p (edgeMiddle a 3) ≠ 0 := fun a ha => by
    rw [collarHeight_edgeMiddle p ha]
    cases p <;> dsimp only <;> split_ifs <;> norm_num at *
  have h0 := hh 0 (by decide)
  have h1 := hh 1 (by decide)
  have h2 := hh 2 (by decide)
  by_cases hs : collarLower mate (i, p) = {3}
  · exact isSolvableCell_star hflip htri (fun a b => hdeg t a b) hd
      (isGlued_subdivisionCollar h) (by show collarLower mate (collarIndex n t) = _; rw [hq, hs])
      (faceCentre_injective_collar h t)
      ⟨ne (by decide) (by decide) h0 (by decide), ne (by decide) (by decide) h0 (by decide),
        ne (by decide) (by decide) h0 (by decide), ne (by decide) (by decide) h0 (by decide),
        ne (by decide) (by decide) h0 (by decide)⟩
      ⟨ne (by decide) (by decide) h1 (by decide), ne (by decide) (by decide) h1 (by decide),
        ne (by decide) (by decide) h1 (by decide), ne (by decide) (by decide) h1 (by decide)⟩
      ⟨ne (by decide) (by decide) h2 (by decide), ne (by decide) (by decide) h2 (by decide),
        ne (by decide) (by decide) h2 (by decide)⟩
  · rcases p with _ | m
    · exact absurd rfl hs
    have hL : collarLower mate (i, some m) = {2, 3} := by
      cases hc : isFirstSide mate (i, m) <;> simp [collarLower, hc] at hs ⊢
    have h02 : collarHeight (some m) (edgeMiddle 0 2) ≠ 0 := by
      rw [collarHeight_edgeMiddle _ (by decide)]; simp
    have h12 : collarHeight (some m) (edgeMiddle 1 2) ≠ 0 := by
      rw [collarHeight_edgeMiddle _ (by decide)]; simp
    exact isSolvableCell_flip hflip (fun a b => hdeg t a b) hd (isGlued_subdivisionCollar h)
      (by show collarLower mate (collarIndex n t) = _; rw [hq, hL])
      (faceCentre_injective_collar h t)
      ⟨(ne (by decide) (by decide) h02 (by decide)).symm,
        (ne (by decide) (by decide) h12 (by decide)).symm,
        (ne (by decide) (by decide) h1 (by decide)).symm,
        (ne (by decide) (by decide) h0 (by decide)).symm⟩
      ⟨ne (by decide) (by decide) h2 (by decide), ne (by decide) (by decide) h2 (by decide),
        ne (by decide) (by decide) h2 (by decide), ne (by decide) (by decide) h2 (by decide),
        ne (by decide) (by decide) h2 (by decide)⟩

/-! ### The two rims -/

omit h in
theorem edgeMiddle_succAbove (m : Fin 3) :
    edgeMiddle (m.succAbove 0) (m.succAbove 1) = sideMiddlePoint m := by
  refine stdSimplex.ext (funext fun r => ?_)
  show edgeMiddle (m.succAbove 0) (m.succAbove 1) r = sideMiddlePoint m r
  rw [edgeMiddle_apply (Fin.succAbove_right_injective.ne (by decide)), sideMiddlePoint_apply]
  fin_cases m <;> fin_cases r <;> simp [Fin.succAbove]

/-- The middles of the edges of a face of the collar. -/
theorem mem_faceEdges_subdivisionCollar {t : Fin (subdivisionCollar h).card} {j : Fin 4}
    {x : collarSpace tri} :
    x ∈ faceEdges (subdivisionCollar h) (t, j) ↔ ∃ m : Fin 3,
      collarCell tri (collarIndex n t) (stdSimplex.map j.succAbove (sideMiddlePoint m)) = x := by
  refine mem_faceEdges.trans (exists_congr fun m => ?_)
  rw [← edgeMiddle_succAbove, map_edgeMiddle]
  rfl

/-- The states of the first rim are at the middles of the old triangles. -/
theorem mem_rimFaces_lowerRim {x : collarSpace tri} :
    x ∈ rimFaces (subdivisionCollar h)
        (lowerRim (subdivisionCollar h) fun t => collarLower mate (collarIndex n t)) ↔
      ∃ i, bottomFace tri i stdSimplex.barycenter = x := by
  refine mem_rimFaces.trans ⟨?_, ?_⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨i, rfl⟩ := (mem_lowerRim_collar h).1 hb
    exact ⟨i, by simp [bottomFace, faceCentre, faceMiddle, subdivisionCollar,
      FieldTheoryResults.Orbifold.systemOfGluing]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, (mem_lowerRim_collar h).2 ⟨i, rfl⟩, by simp [bottomFace, faceCentre, faceMiddle,
      subdivisionCollar, FieldTheoryResults.Orbifold.systemOfGluing]⟩

/-- The labels of the first rim are at the middles of the old sides. -/
theorem mem_rimEdges_lowerRim {x : collarSpace tri} :
    x ∈ rimEdges (subdivisionCollar h)
        (lowerRim (subdivisionCollar h) fun t => collarLower mate (collarIndex n t)) ↔
      ∃ a : Fin n × Fin 3, bottomFace tri a.1 (sideMiddlePoint a.2) = x := by
  refine mem_rimEdges.trans ⟨?_, ?_⟩
  · rintro ⟨b, hb, hx⟩
    obtain ⟨i, rfl⟩ := (mem_lowerRim_collar h).1 hb
    obtain ⟨m, rfl⟩ := (mem_faceEdges_subdivisionCollar h).1 hx
    exact ⟨(i, m), by simp [bottomFace]⟩
  · rintro ⟨⟨i, m⟩, rfl⟩
    exact ⟨_, (mem_lowerRim_collar h).2 ⟨i, rfl⟩,
      (mem_faceEdges_subdivisionCollar h).2 ⟨m, by simp [bottomFace]⟩⟩

/-- The states of the last rim are at the middles of the pieces. -/
theorem mem_rimFaces_upperRim {x : collarSpace tri} :
    x ∈ rimFaces (subdivisionCollar h)
        (upperRim (subdivisionCollar h) fun t => collarLower mate (collarIndex n t)) ↔
      ∃ a, topFace tri a stdSimplex.barycenter = x := by
  refine mem_rimFaces.trans ⟨?_, ?_⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, s, rfl⟩ := (mem_upperRim_collar h).1 hb
    exact ⟨(a.1, (a.2, s)), by simp [topFace, faceCentre, faceMiddle, subdivisionCollar,
      FieldTheoryResults.Orbifold.systemOfGluing]⟩
  · rintro ⟨⟨i, m, s⟩, rfl⟩
    exact ⟨_, (mem_upperRim_collar h).2 ⟨(i, m), s, rfl⟩, by simp [topFace, faceCentre, faceMiddle,
      subdivisionCollar, FieldTheoryResults.Orbifold.systemOfGluing]⟩

/-- The labels of the last rim are at the middles of the sides of the pieces. -/
theorem mem_rimEdges_upperRim {x : collarSpace tri} :
    x ∈ rimEdges (subdivisionCollar h)
        (upperRim (subdivisionCollar h) fun t => collarLower mate (collarIndex n t)) ↔
      ∃ a : (Fin n × (Fin 3 × Fin 2)) × Fin 3, topFace tri a.1 (sideMiddlePoint a.2) = x := by
  refine mem_rimEdges.trans ⟨?_, ?_⟩
  · rintro ⟨b, hb, hx⟩
    obtain ⟨a, s, rfl⟩ := (mem_upperRim_collar h).1 hb
    obtain ⟨m, rfl⟩ := (mem_faceEdges_subdivisionCollar h).1 hx
    exact ⟨((a.1, (a.2, s)), m), by simp [topFace]⟩
  · rintro ⟨⟨⟨i, m, s⟩, m'⟩, rfl⟩
    exact ⟨_, (mem_upperRim_collar h).2 ⟨(i, m), s, rfl⟩,
      (mem_faceEdges_subdivisionCollar h).2 ⟨m', by simp [topFace]⟩⟩

omit h in
/-- A piece lies at an end. -/
theorem topFace_mem_collarEnds (a : Fin n × (Fin 3 × Fin 2)) (q : stdSimplex ℝ (Fin 3)) :
    topFace tri a q ∈ collarEnds tri :=
  Or.inr ⟨a.1, pieceMap a.2 q, (congrArg Prod.fst (fst_topFace a q)).symm,
    congrArg Prod.snd (fst_topFace a q)⟩

/-- **The state sum of the collar is onto**: every function of the labels and states of the old
triangles is the sum with these frozen and a rim functional of those of the pieces. -/
theorem exists_systemSumWith_subdivisionCollar {G : Type w'} [Group G]
    (ρ : PathDegree (collarSpace tri) G) {k : Type*} [Field k] {J I₀ : Type*} [Nonempty J]
    [Nonempty I₀] {gp gn : TetWeights k J I₀} {col : G → Finset J}
    {st : J → J → J → Finset I₀} {d : J → k} {degs : Set G}
    (hflip : IsFlipUndone gp gn col st d degs) (htri : HasTriangles col st degs)
    (hdeg : ∀ t a b, ρ.deg ((subdivisionCollar h).edge t a b) ∈ degs)
    (hd : ∀ a, ∀ j ∈ col a, d j ≠ 0) (c : k) (hc : c ≠ 0) {E F : Finset (collarSpace tri)}
    (hE : E = Finset.univ.image fun a : Fin n × Fin 3 => bottomFace tri a.1 (sideMiddlePoint a.2))
    (hF : F = Finset.univ.image fun i => bottomFace tri i stdSimplex.barycenter)
    (f : (collarSpace tri → J) → (collarSpace tri → I₀) → k)
    (hf : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑E → EqOn s s' ↑F → f χ s = f χ' s') :
    ∃ Φ : (collarSpace tri → J) → (collarSpace tri → I₀) → k,
      (∀ ⦃χ χ' s s'⦄,
        EqOn χ χ' ↑(Finset.univ.image fun a : (Fin n × (Fin 3 × Fin 2)) × Fin 3 =>
          topFace tri a.1 (sideMiddlePoint a.2)) →
        EqOn s s' ↑(Finset.univ.image fun a => topFace tri a stdSimplex.barycenter) →
        Φ χ s = Φ χ' s') ∧
      IsRimFunctional (collarEnds tri) Φ ∧
      ∀ χ₀ s₀, (∀ x ∈ E, χ₀ x ∈ col (colourDeg ρ (subdivisionCollar h) x)) →
        (∀ y ∈ F, s₀ y ∈ stateSet (subdivisionCollar h) st χ₀ y) →
        systemSumWith ρ (subdivisionCollar h) gp gn col st d c
          (fun χ s => frozenAt E F χ₀ s₀ χ s * Φ χ s) = f χ₀ s₀ := by
  obtain rfl : E = rimEdges (subdivisionCollar h)
      (lowerRim (subdivisionCollar h) fun t => collarLower mate (collarIndex n t)) :=
    Finset.ext fun x => by rw [mem_rimEdges_lowerRim h]; simp [hE]
  obtain rfl : F = rimFaces (subdivisionCollar h)
      (lowerRim (subdivisionCollar h) fun t => collarLower mate (collarIndex n t)) :=
    Finset.ext fun x => by rw [mem_rimFaces_lowerRim h]; simp [hF]
  obtain ⟨Φ, hΦ, hsum⟩ := (isSweep_subdivisionCollar h).exists_systemSumWith_eq
    (isSolvableCell_subdivisionCollar h hflip htri hdeg hd) c hc hd f hf
  refine ⟨Φ, fun χ χ' s s' he hs => hΦ (fun x hx => ?_) fun x hx => ?_,
    fun χ χ' s s' he hs => hΦ (fun x hx => ?_) fun x hx => ?_, hsum⟩
  · exact he (by simpa using (mem_rimEdges_upperRim h).1 hx)
  · exact hs (by simpa using (mem_rimFaces_upperRim h).1 hx)
  · obtain ⟨a, rfl⟩ := (mem_rimEdges_upperRim h).1 hx
    exact he (topFace_mem_collarEnds _ _)
  · obtain ⟨a, rfl⟩ := (mem_rimFaces_upperRim h).1 hx
    exact hs (topFace_mem_collarEnds _ _)

end FieldTheoryResults.DeltaSurface

end

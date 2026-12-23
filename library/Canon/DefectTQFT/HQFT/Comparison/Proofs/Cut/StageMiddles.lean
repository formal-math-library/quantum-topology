/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.SharedLabels

/-!
# The middles of the stages in a cut book

Outside the quadrilateral of a flip the middles of the sides before and after it are the same.  So
in the system of a cut book every class of edges is an upper diagonal, or the middle of a side of
the first stage at the time `0`; the free faces are at the middles of the first stage at the time
`0` and of the last stage at the time `1`.

## Main definitions

* `FieldTheoryResults.CutBook.stageMiddle`: the middle of a side of a triangle of a stage.

## Main results

* `FieldTheoryResults.CutBook.sideCentre_firstFace`: the sides of the free faces at the start.
* `FieldTheoryResults.CutBook.exists_diag_eq_of_pos`: the classes at positive times.
* `FieldTheoryResults.CutBook.exists_diag_or_stageMiddle`: all classes of edges.
-/

open Set Function

noncomputable section

namespace FieldTheoryResults.CutBook

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook

variable {Y M N : Type} [TopologicalSpace Y] [TopologicalSpace M] [TopologicalSpace N] {U : Set Y}
  {μ : Y → Y} {T : Layering Y U μ} {S : Set (Fin T.size)} {f : C(Y × Icc (0 : ℝ) 1, M)}
  {g : C(Y × Icc (0 : ℝ) 1, N)}

variable (T) in
/-- The middle of the side opposite the corner `m` of a triangle of a stage. -/
def stageMiddle (k : ℕ) (i : Fin T.size) (m : Fin 3) : Y :=
  T.tri k i (edgeMiddle (m.succAbove 0) (m.succAbove 1))

/-- A middle of an edge on a face of a tetrahedron is a middle of a side of the face. -/
theorem exists_sideMiddle {a b j : Fin 4} (hab : a ≠ b) {q : stdSimplex ℝ (Fin 3)}
    (hq : stdSimplex.map j.succAbove q = edgeMiddle a b) :
    ∃ m : Fin 3, q = edgeMiddle (m.succAbove 0) (m.succAbove 1) := by
  have hne : ∀ c, c = a ∨ c = b → c ≠ j := fun c hc e => by
    have h := stdSimplex.map_succAbove_apply_self j q
    rw [hq, ← e] at h
    have h' := (edgeMiddle_apply hab c).symm.trans h
    rw [if_pos hc] at h'
    norm_num at h'
  obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq (hne a (Or.inl rfl))
  obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq (hne b (Or.inr rfl))
  have hq' : q = edgeMiddle a' b' := stdSimplex.ext (funext fun c => by
    have h := congrArg (fun y : stdSimplex ℝ (Fin 4) => y (j.succAbove c))
      (hq.trans (map_edgeMiddle j.succAbove a' b').symm)
    exact (stdSimplex.map_succAbove_apply j q c).symm.trans
      (h.trans (stdSimplex.map_succAbove_apply j _ c)))
  obtain ⟨m, h⟩ := (show ∀ a b : Fin 3, a ≠ b → ∃ m : Fin 3,
      (m.succAbove 0 = a ∧ m.succAbove 1 = b) ∨ (m.succAbove 0 = b ∧ m.succAbove 1 = a) by decide)
    a' b' fun e => hab (congrArg _ e)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨m, hq'⟩
  · exact ⟨m, hq'.trans (edgeMiddle_comm _ _)⟩

/-- The middle of an edge on a lower face is a middle of the stage before the flip. -/
theorem exists_middle_of_lowWeight {k : Fin T.flips} {a b : Fin 4} (hab : a ≠ b)
    (h : lowWeight (T.order k) (T.ratios k) (edgeMiddle a b) = 0) :
    ∃ i m, stageMiddle T k i m =
      T.quad k (proj (T.order k) (T.ratios k) (edgeMiddle a b)) := by
  obtain ⟨β, q, hq⟩ := exists_lowerFace _ _ _ h
  obtain ⟨m, rfl⟩ := exists_sideMiddle hab hq
  exact ⟨T.pair k β, m, (T.tri_lower k β _).trans (by rw [hq])⟩

/-- The middle of an edge on an upper face is a middle of the stage after the flip. -/
theorem exists_middle_of_highWeight {k : Fin T.flips} {a b : Fin 4} (hab : a ≠ b)
    (h : highWeight (T.order k) (T.ratios k) (edgeMiddle a b) = 0) :
    ∃ i m, stageMiddle T (k + 1) i m =
      T.quad k (proj (T.order k) (T.ratios k) (edgeMiddle a b)) := by
  obtain ⟨β, q, hq⟩ := exists_upperFace _ _ _ h
  obtain ⟨m, rfl⟩ := exists_sideMiddle hab hq
  exact ⟨T.pair k β, m, (T.tri_upper k β _).trans (by rw [hq])⟩

/-- **Outside the quadrilateral of a flip** the middles before and after it are the same. -/
theorem middle_succ_iff {k : Fin T.flips} {P : Y} (hP : P ∉ T.quad k '' innerSquare) :
    (∃ i m, stageMiddle T k i m = P) ↔ ∃ i m, stageMiddle T (k + 1) i m = P := by
  constructor
  · rintro ⟨i, m, rfl⟩
    by_cases hk : T.Keeps k i
    · exact ⟨i, m, by rw [stageMiddle, stageMiddle, (T.tri_succ k i hk).1]⟩
    obtain ⟨β, rfl⟩ := not_forall_not.1 hk
    rw [stageMiddle, T.tri_lower, map_edgeMiddle] at hP ⊢
    set l := lowerFace (T.order k) β
    refine exists_middle_of_highWeight ((Fin.succAbove_right_injective (p := l)).ne
      (Fin.succAbove_right_injective.ne (by decide))) (le_antisymm ?_ (highWeight_nonneg _ _ _))
    have h := fun h => hP ⟨_, (proj_mem_innerSquare _ _ _).2 h, rfl⟩
    linarith [not_lt.1 h, lowWeight_nonneg (T.order k) (T.ratios k)
      (edgeMiddle (l.succAbove (m.succAbove 0)) (l.succAbove (m.succAbove 1)))]
  · rintro ⟨i, m, rfl⟩
    by_cases hk : T.Keeps k i
    · exact ⟨i, m, by rw [stageMiddle, stageMiddle, (T.tri_succ k i hk).1]⟩
    obtain ⟨β, rfl⟩ := not_forall_not.1 hk
    rw [stageMiddle, T.tri_upper, map_edgeMiddle] at hP ⊢
    set l := upperFace (T.order k) β
    refine exists_middle_of_lowWeight ((Fin.succAbove_right_injective (p := l)).ne
      (Fin.succAbove_right_injective.ne (by decide))) (le_antisymm ?_ (lowWeight_nonneg _ _ _))
    have h := fun h => hP ⟨_, (proj_mem_innerSquare _ _ _).2 h, rfl⟩
    linarith [not_lt.1 h, highWeight_nonneg (T.order k) (T.ratios k)
      (edgeMiddle (l.succAbove (m.succAbove 0)) (l.succAbove (m.succAbove 1)))]

/-- Outside the quadrilaterals of some flips the middles before and after all of them are the
same. -/
theorem middle_iff_of_notMem {k : ℕ} (hk : k ≤ T.flips) {P : Y}
    (hP : ∀ l : Fin T.flips, (l : ℕ) < k → P ∉ T.quad l '' innerSquare) :
    (∃ i m, stageMiddle T 0 i m = P) ↔ ∃ i m, stageMiddle T k i m = P := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    exact (ih (Nat.le_of_succ_le hk) fun l hl => hP l (Nat.lt_succ_of_lt hl)).trans
      (middle_succ_iff (k := ⟨k, hk⟩) (hP _ (Nat.lt_succ_self k)))

variable [T2Space M] [T2Space N] (hf : IsBookMap U μ f) (hg : T.IsCutMap S f g)

/-- **The free faces at the start** lie at the time `0` on the first stage. -/
theorem sideCentre_firstFace (i : Fin T.size) (m : Fin 3) :
    (Layering.cutSystem hf hg).sideCentre (firstFace T i) m =
      g (stageMiddle T 0 (T.closing i) m, 0) :=
  cutSide_zero hf hg (T.closing i) m

/-- The middles of the first stage are classes of edges. -/
theorem stageMiddle_zero_mem_edgeCentres (i : Fin T.size) (m : Fin 3) :
    g (stageMiddle T 0 i m, 0) ∈ (Layering.cutSystem hf hg).edgeCentres := by
  rw [← T.closing.apply_symm_apply i, ← sideCentre_firstFace hf hg]
  exact TetraSystem.sideCentre_mem _ _ _

/-- An upper diagonal is off the binding at a positive time. -/
theorem exists_diag_point (k : Fin T.flips) :
    ∃ (p : Y) (t : Icc (0 : ℝ) 1), p ∈ U ∧ 0 < (t : ℝ) ∧
      (Layering.cutSystem hf hg).edgeCentre k (T.order k 0) (T.order k 2) = g (p, t) ∧
      T.diagCentre hf k = f (p, t) := by
  obtain ⟨hin, hl⟩ := T.proj_diag k
  refine ⟨_, _, T.quad_mem k _ hin, ?_, rfl, rfl⟩
  show 0 < T.height k _ + level _ _ * _
  rw [hl, one_mul, add_sub_cancel]
  exact (T.height_mem k.isLt.le _).1.trans_lt
    ((T.height_lt_succ_iff k _ (T.quad_mem k _ hin)).2 ⟨_, hin, rfl⟩)

/-- **A class met off the binding at a positive time** is an upper diagonal. -/
theorem exists_diag_eq_of_pos (hgl : (T.system hf).IsGlued) {p : Y} (hp : p ∈ U)
    {s : Icc (0 : ℝ) 1} (hs : 0 < (s : ℝ))
    (hmem : g (p, s) ∈ (Layering.cutSystem hf hg).edgeCentres) :
    ∃ k, (Layering.cutSystem hf hg).edgeCentre k (T.order k 0) (T.order k 2) = g (p, s) := by
  obtain ⟨t, a, b, hab, e⟩ := TetraSystem.mem_edgeCentres _ |>.1 hmem
  have hb : (T.system hf).edgeCentre t a b = f (p, s) := hg.factor _ _ e
  obtain ⟨k, hk⟩ := T.exists_diagCentre_eq hf hgl (t := t) hab (by
    intro hmem
    replace hmem : f (p, s) ∈ f '' (Uᶜ ×ˢ univ) := hb ▸ hmem
    revert hmem
    rintro ⟨⟨p', t'⟩, ⟨hp', -⟩, e'⟩
    rw [hf.collapse p' hp' t' 0] at e'
    rcases (hf.eq_iff p hp p' s 0).1 e'.symm with ⟨rfl, -⟩ | ⟨-, -, h⟩ | ⟨h, -, -⟩
    · exact hp' hp
    · exact hp' (h ▸ hf.mapsTo hp)
    · linarith)
  obtain ⟨p', t', hp', ht', e₁, e₂⟩ := exists_diag_point hf hg k
  refine ⟨k, e₁.trans ?_⟩
  replace hk : f (p', t') = f (p, s) := e₂.symm.trans (hk.trans hb)
  rcases (hf.eq_iff p' hp' p t' s).1 hk with ⟨rfl, rfl⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
  · rfl
  all_goals linarith

/-- **Every class of edges** is an upper diagonal or at a middle of the first stage. -/
theorem exists_diag_or_stageMiddle (hgl : (T.system hf).IsGlued) {z : N}
    (hz : z ∈ (Layering.cutSystem hf hg).edgeCentres) :
    (∃ k, (Layering.cutSystem hf hg).edgeCentre k (T.order k 0) (T.order k 2) = z) ∨
      ∃ i m, g (stageMiddle T 0 i m, 0) = z := by
  obtain ⟨k, a, b, hab, rfl⟩ := TetraSystem.mem_edgeCentres _ |>.1 hz
  set y := edgeMiddle a b with hy
  set P := T.quad k (proj (T.order k) (T.ratios k) y) with hP
  by_cases hpos : P ∈ U ∧ 0 < (T.cellHeight k y : ℝ)
  · obtain ⟨j, hj⟩ := exists_diag_eq_of_pos hf hg hgl hpos.1 hpos.2 hz
    exact Or.inl ⟨j, hj⟩
  right
  -- otherwise the point has not moved yet
  obtain ⟨hlow, hout⟩ : lowWeight (T.order k) (T.ratios k) y = 0 ∧
      ∀ l : Fin T.flips, (l : ℕ) < k → P ∉ T.quad l '' innerSquare := by
    by_cases hU : P ∈ U
    · have hc : T.height k P + level (T.order k) y * (T.height (k + 1) P - T.height k P) = 0 :=
        le_antisymm (not_lt.1 fun h => hpos ⟨hU, h⟩) (T.cellHeight k y).2.1
      have hd := T.height_le_succ k P
      have hl := level_mem (T.order k) y
      have h0 := (T.height_mem k.isLt.le P).1
      have h0' := mul_nonneg hl.1 (sub_nonneg.2 hd)
      refine ⟨?_, fun l hl' hin => ?_⟩
      · by_cases hin : proj (T.order k) (T.ratios k) y ∈ innerSquare
        · refine (level_eq_zero_iff _ _ _ hin).1 ((mul_eq_zero.1 (show level (T.order k) y *
            (T.height (k + 1) P - T.height k P) = 0 by linarith)).resolve_right ?_)
          exact (sub_pos.2 ((T.height_lt_succ_iff k P hU).2 ⟨_, hin, rfl⟩)).ne'
        · have h := mt (proj_mem_innerSquare _ _ _).2 hin
          linarith [not_lt.1 h, lowWeight_nonneg (T.order k) (T.ratios k) y,
            highWeight_nonneg (T.order k) (T.ratios k) y]
      · have h₁ := (T.height_lt_succ_iff l P hU).2 hin
        have h₂ := T.height_mono (show (l : ℕ) + 1 ≤ k from hl') k.isLt.le P
        linarith [(T.height_mem l.isLt.le P).1]
    · refine ⟨?_, fun l _ ⟨x, hx, e⟩ => hU (e ▸ T.quad_mem l x hx)⟩
      have h := fun h => hU (T.quad_mem k _ ((proj_mem_innerSquare _ _ _).2 h))
      linarith [not_lt.1 h, lowWeight_nonneg (T.order k) (T.ratios k) y,
        highWeight_nonneg (T.order k) (T.ratios k) y]
  obtain ⟨i, m, e⟩ :=
    (middle_iff_of_notMem k.isLt.le hout).2 (exists_middle_of_lowWeight hab.ne hlow)
  refine ⟨i, m, ?_⟩
  show g (stageMiddle T 0 i m, 0) = g (P, T.cellHeight k y)
  rw [e]
  by_cases hU : P ∈ U
  · exact congrArg g (Prod.ext rfl (Subtype.ext
      (le_antisymm (T.cellHeight k y).2.1 (not_lt.1 fun h => hpos ⟨hU, h⟩))))
  · exact hg.collapse P hU _ _

end FieldTheoryResults.CutBook

end

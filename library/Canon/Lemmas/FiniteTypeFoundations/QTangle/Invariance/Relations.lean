/-
The relations between words of slabs give diagrams with the same value.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Coherence
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations.Interchange
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations.Same
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Whisker

/-!
# The relations do not change the value

The two sides of the interchange, of the two zigzags and of every relation of the ribbon category
of framed tangles are words of slabs whose diagrams have the same values. One pair of diagrams is
enough for two words, as brackets do not matter.

## Main results

* `FiniteTypeFoundations.wordsAgree_interchange`.
* `FiniteTypeFoundations.wordsAgree_zig`, `wordsAgree_zag`.
* `FiniteTypeFoundations.wordsAgree_of_rel`.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi Kontsevich QTangleDecomposition
open Autonomous.WordCat (Slab Gen IsPath Word homMk)
open TangleB (RibbonCat)

variable {X Y : Type}

/-- The ends of a path with a slab are read off from the slabs. -/
theorem eq_of_isPath_isPath {v v' w w' : List Bool} {W : List (Slab RibbonCat.sig)} (hW : W ≠ [])
    (h : IsPath v W w) (h' : IsPath v' W w') : v = v' ∧ w = w' := by
  rcases W with _ | ⟨s, W⟩
  · exact absurd rfl hW
  obtain ⟨rfl, h⟩ := h
  obtain ⟨rfl, h'⟩ := h'
  refine ⟨rfl, ?_⟩
  generalize Slab.tgt s = u at h h'
  clear hW
  induction W generalizing u with
  | nil => exact h.symm.trans h'
  | cons a W ih => exact ih _ h.2 h'.2

variable {K : Type*} [Field K] [Algebra ℚ K] {Φ : CompletedChordAlgebra K (Fin 3)}

/-- **One pair of diagrams with the same value makes two words agree**, as brackets do not
matter. -/
theorem wordsAgree_of_sameValue (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ) [Fintype X]
    [DecidableEq X] [Fintype Y] [DecidableEq Y] {W W' : List (Slab RibbonCat.sig)} (hW : W ≠ [])
    {D₀ : QTangleDecomposition X} {D₀' : QTangleDecomposition Y} (h : D₀.slabWord = W)
    (h' : D₀'.slabWord = W') (hv : SameValue Φ D₀ D₀') : WordsAgree Φ W W' := by
  intro P Q _ _ _ _ D D' hD hD' ht hb
  obtain ⟨eb, et⟩ := eq_of_isPath_isPath hW (hD ▸ isPath_slabWord D) (h ▸ isPath_slabWord D₀)
  obtain ⟨a, T, hT, hTt, hTb⟩ := exists_slabWord_eq (t := D.top) (b := D₀.top) (W := []) et.symm
  obtain ⟨b, M, hM, hMt, hMb⟩ :=
    exists_slabWord_eq (t := D₀.bottom) (b := D.bottom) (W := []) eb
  obtain ⟨n, E, c, hE, hEw, -⟩ := exists_stack T D₀ hTb
  obtain ⟨n', E', c', hE', hEw', -⟩ := exists_stack T D₀' (hTb.trans hv.top)
  have hv' : SameValue Φ E E' := SameValue.stack hE hE' (SameValue.refl T) hv
  obtain ⟨m, F, d, hF, hFw, -⟩ := exists_stack E M (by rw [hE.bottom, hMt])
  obtain ⟨m', F', d', hF', hFw', -⟩ := exists_stack E' M (by rw [hE'.bottom, ← hv.bottom, hMt])
  have hFF : SameValue Φ F F' := SameValue.stack hF hF' hv' (SameValue.refl M)
  have e1 : SameValue Φ D F := wordsAgree_self hΦ hG W P (Fin m) D F hD
    (by simp [hFw, hEw, hT, hM, h]) (by rw [hF.top, hE.top, hTt]) (by rw [hF.bottom, hMb])
  have e2 : SameValue Φ F' D' := wordsAgree_self hΦ hG W' (Fin m') Q F' D'
    (by simp [hFw', hEw', hT, hM, h']) hD' (by rw [hF'.top, hE'.top, hTt, ht])
    (by rw [hF'.bottom, hMb, hb])
  exact (e1.trans hFF).trans e2

/-- **Distant slabs may be done in either order.** -/
theorem wordsAgree_interchange (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ) (m : List Bool)
    (g g' : Gen RibbonCat.sig) :
    WordsAgree Φ [⟨[], g, m ++ g'.dom⟩, ⟨g.cod ++ m, g', []⟩]
      [⟨g.dom ++ m, g', []⟩, ⟨[], g, m ++ g'.cod⟩] := by
  obtain ⟨tA, htA⟩ := exists_boundarySigns_eq g.cod
  obtain ⟨bA, hbA⟩ := exists_boundarySigns_eq g.dom
  obtain ⟨tB, htB⟩ := exists_boundarySigns_eq (m ++ g'.cod)
  obtain ⟨bB, hbB⟩ := exists_boundarySigns_eq (m ++ g'.dom)
  obtain ⟨a, A, hA, hAt, hAb⟩ := exists_slabWord_eq (t := tA) (b := bA) (W := [⟨[], g, []⟩])
    (by simp [IsPath, Slab.src, Slab.tgt, htA, hbA])
  obtain ⟨b, B, hB, hBt, hBb⟩ := exists_slabWord_eq (t := tB) (b := bB) (W := [⟨m, g', []⟩])
    (by simp [IsPath, Slab.src, Slab.tgt, htB, hbB])
  obtain ⟨u, Ut, hUt, hUtt, hUtb⟩ := exists_of_levels A.top A.top [] rfl
  obtain ⟨v, Ub, hUb, hUbt, hUbb⟩ := exists_of_levels B.bottom B.bottom [] rfl
  obtain ⟨D, hD⟩ := exists_isBeside A B
  obtain ⟨S₁, h₁⟩ := exists_isBeside Ut B
  obtain ⟨S₂, h₂⟩ := exists_isBeside A Ub
  obtain ⟨n, E, c, hE, hEw, -⟩ := exists_stack S₁ S₂ (by rw [h₁.bottom, h₂.top, hUtb, hUbt])
  refine wordsAgree_of_sameValue hΦ hG (by simp) ?_ ?_
    (IsBeside.sameValue_interchange hUt hUtt hUb hUbt h₁ h₂ hD hE)
  · simp [hEw, h₁.slabWord_eq, h₂.slabWord_eq, show Ut.slabWord = [] by simp [slabWord, hUt],
      show Ub.slabWord = [] by simp [slabWord, hUb], hA, hB, Slab.addLeft, Slab.addRight, hUtb,
      hUbt, hAt, hBb, htA, hbB]
  · simp [hD.slabWord_eq, hA, hB, Slab.addLeft, Slab.addRight, hAb, hBt, hbA, htB]

/-- **A minimum and a maximum straighten.** -/
theorem wordsAgree_zig (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ) (x : Bool) :
    WordsAgree Φ [⟨[], .cup x, [x]⟩, ⟨[x], .cap x, []⟩] [] :=
  wordsAgree_of_sameValue hΦ hG (List.cons_ne_nil _ _)
    (show (Relations.zig (!x)).slabWord = _ by cases x <;> rfl) rfl
    (Relations.sameValue_zig hΦ hG (!x))

/-- **A minimum and a maximum straighten**, the other way round. -/
theorem wordsAgree_zag (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ) (x : Bool) :
    WordsAgree Φ [⟨[!x], .cup x, []⟩, ⟨[], .cap x, [!x]⟩] [] :=
  wordsAgree_of_sameValue hΦ hG (List.cons_ne_nil _ _)
    (show (Relations.zag x).slabWord = _ by cases x <;> rfl) rfl
    (Relations.sameValue_zag hΦ hG x)



/-- Two diagrams with the same value give the words of a relation between their slabs. -/
theorem exists_words_of_sameValue (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ) [Fintype X]
    [DecidableEq X] [Fintype Y] [DecidableEq Y] {A B : RibbonCat.Diag} {f g : A ⟶ B}
    {W W' : List (Slab RibbonCat.sig)} {D : QTangleDecomposition X} {D' : QTangleDecomposition Y}
    (hv : SameValue Φ D D') (hD : D.slabWord = W) (hD' : D'.slabWord = W') (hW : W ≠ [])
    (hA : boundarySigns D.bottom = A.as) (hB : boundarySigns D.top = B.as)
    (hf : ∀ h, homMk (⟨W, h⟩ : Word A B) = f) (hg : ∀ h, homMk (⟨W', h⟩ : Word A B) = g) :
    ∃ wf wg : Word A B, homMk wf = f ∧ homMk wg = g ∧ WordsAgree Φ wf.slabs wg.slabs := by
  have h := isPath_slabWord D
  have h' := isPath_slabWord D'
  rw [hA, hB, hD] at h
  rw [← hv.bottom, ← hv.top, hA, hB, hD'] at h'
  exact ⟨⟨W, h⟩, ⟨W', h'⟩, hf h, hg h', wordsAgree_of_sameValue hΦ hG hW hD hD' hv⟩

/-- **The relations of the ribbon category keep the values.** -/
theorem wordsAgree_of_rel (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ)
    {A B : RibbonCat.Diag} {f g : A ⟶ B} (h : RibbonCat.Rel f g) :
    ∃ wf wg : Word A B, homMk wf = f ∧ homMk wg = g ∧ WordsAgree Φ wf.slabs wg.slabs := by
  cases h with
  | inv p s t =>
    refine exists_words_of_sameValue hΦ hG (Relations.sameValue_doubleCrossing p (!s) (!t))
      rfl rfl ?_ ?_ ?_ (fun _ => ?_) fun _ => ?_ <;>
      cases p <;> cases s <;> cases t <;> first | rfl | exact List.cons_ne_nil _ _
  | yangBaxter s t u =>
    refine exists_words_of_sameValue hΦ hG (Relations.sameValue_braid hΦ (!s) (!t) (!u))
      rfl rfl ?_ ?_ ?_ (fun _ => ?_) fun _ => ?_ <;>
      cases s <;> cases t <;> cases u <;> first | rfl | exact List.cons_ne_nil _ _
  | cupRight s t =>
    refine exists_words_of_sameValue hΦ hG (Relations.sameValue_cupSlideOver hΦ (!s) (!t))
      rfl rfl ?_ ?_ ?_ (fun _ => ?_) fun _ => ?_ <;>
      cases s <;> cases t <;> first | rfl | exact List.cons_ne_nil _ _
  | cupLeft s t =>
    refine exists_words_of_sameValue hΦ hG (Relations.sameValue_cupSlideUnder hΦ (!s) (!t))
      rfl rfl ?_ ?_ ?_ (fun _ => ?_) fun _ => ?_ <;>
      cases s <;> cases t <;> first | rfl | exact List.cons_ne_nil _ _
  | capRight s t =>
    refine exists_words_of_sameValue hΦ hG (Relations.sameValue_capSlideOver hΦ s (!t))
      rfl rfl ?_ ?_ ?_ (fun _ => ?_) fun _ => ?_ <;>
      cases s <;> cases t <;> first | rfl | exact List.cons_ne_nil _ _
  | capLeft s t =>
    refine exists_words_of_sameValue hΦ hG (Relations.sameValue_capSlideUnder hΦ s (!t))
      rfl rfl ?_ ?_ ?_ (fun _ => ?_) fun _ => ?_ <;>
      cases s <;> cases t <;> first | rfl | exact List.cons_ne_nil _ _
  | curlL_pos s =>
    refine exists_words_of_sameValue hΦ hG (Relations.sameValue_curl hΦ hG true (!s))
      rfl rfl ?_ ?_ ?_ (fun _ => ?_) fun _ => ?_ <;>
      cases s <;> first | rfl | exact List.cons_ne_nil _ _
  | curlL_neg s =>
    refine exists_words_of_sameValue hΦ hG (Relations.sameValue_curl hΦ hG false (!s))
      rfl rfl ?_ ?_ ?_ (fun _ => ?_) fun _ => ?_ <;>
      cases s <;> first | rfl | exact List.cons_ne_nil _ _
  | curlR_pos_neg s =>
    obtain ⟨n, E, c, hE, hEw, -⟩ := exists_stack (Relations.curlRight false (!s))
      (Relations.curlRight true (!s)) rfl
    refine exists_words_of_sameValue hΦ hG
      (Relations.sameValue_opposite_curls hΦ hG true (!s) hE.levels hE.top hE.bottom).symm
      hEw rfl ?_ ?_ ?_ (fun _ => ?_) fun _ => ?_
    case refine_2 => rw [hE.bottom]; cases s <;> rfl
    case refine_3 => rw [hE.top]; cases s <;> rfl
    all_goals cases s <;> first | rfl | exact List.cons_ne_nil _ _
  | curlR_neg_pos s =>
    obtain ⟨n, E, c, hE, hEw, -⟩ := exists_stack (Relations.curlRight true (!s))
      (Relations.curlRight false (!s)) rfl
    refine exists_words_of_sameValue hΦ hG
      (Relations.sameValue_opposite_curls hΦ hG false (!s) hE.levels hE.top hE.bottom).symm
      hEw rfl ?_ ?_ ?_ (fun _ => ?_) fun _ => ?_
    case refine_2 => rw [hE.bottom]; cases s <;> rfl
    case refine_3 => rw [hE.top]; cases s <;> rfl
    all_goals cases s <;> first | rfl | exact List.cons_ne_nil _ _

end FiniteTypeFoundations

end

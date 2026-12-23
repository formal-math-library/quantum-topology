/-
Agreement of words of slabs is kept by passive strands.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.BesideSame
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Stacks
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Coherence

/-!
# Passive strands

A word of slabs with passive strands is drawn as the word beside two diagrams without levels,
between two changes of brackets, so agreement of words is kept by passive strands.

## Main results

* `FiniteTypeFoundations.WordsAgree.whisker`: passive strands.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi Kontsevich
open Autonomous.WordCat (Slab IsPath)
open TangleB (RibbonCat)

/-- Every list of signs is the list of the signs of a bracketed word. -/
theorem exists_boundarySigns_eq (l : List Bool) :
    ∃ w : NonAssocWord Bool, boundarySigns w = l := by
  induction l with
  | nil => exact ⟨1, rfl⟩
  | cons s l ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨NonAssocWord.of (!s) * w, ?_⟩
    have e : FreeMonoid.toList (NonAssocWord.toFreeMonoid (NonAssocWord.of (!s))) = [!s] := rfl
    simp [boundarySigns, Level.signList, e] at hw ⊢
    exact hw

/-- The signs of a product of words. -/
theorem boundarySigns_mul (u v : NonAssocWord Bool) :
    boundarySigns (u * v) = boundarySigns u ++ boundarySigns v := by
  rw [boundarySigns, Level.signList_mul, List.map_append]
  rfl

/-- A path between passive strands is a path with passive strands added. -/
theorem exists_isPath_of_map_pad {L R u y : List Bool} {W : List (Slab RibbonCat.sig)}
    (h : IsPath (L ++ u ++ R) (W.map (Slab.addLeft L ∘ Slab.addRight R)) y) :
    ∃ w, y = L ++ w ++ R ∧ IsPath u W w := by
  induction W generalizing u with
  | nil => exact ⟨u, h.symm, rfl⟩
  | cons s W ih =>
    obtain ⟨h1, h2⟩ := h
    simp only [Function.comp_apply, Slab.addLeft_src, Slab.addLeft_tgt, Slab.addRight_src,
      Slab.addRight_tgt, ← List.append_assoc] at h1 h2
    obtain ⟨w, hw, hp⟩ := ih h2
    exact ⟨w, hw, List.append_cancel_left (List.append_cancel_right h1), hp⟩

variable {K : Type*} [CommRing K] [Algebra ℚ K] {Φ : CompletedChordAlgebra K (Fin 3)}

/-- **Agreement is kept by passive strands.** -/
theorem WordsAgree.whisker (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ) (L R : List Bool)
    {W W' : List (Slab RibbonCat.sig)} (h : WordsAgree Φ W W') :
    WordsAgree Φ (W.map (Slab.addLeft L ∘ Slab.addRight R))
      (W'.map (Slab.addLeft L ∘ Slab.addRight R)) := by
  intro X Y _ _ _ _ D D' hD hD' ht hb
  by_cases hne : W = [] ∧ W' = []
  · obtain ⟨rfl, rfl⟩ := hne
    exact wordsAgree_self hΦ hG _ X Y D D' hD hD' ht hb
  have hq := hD ▸ D.isPath_slabWord
  have hq' := hD' ▸ D'.isPath_slabWord
  rw [← ht, ← hb] at hq'
  obtain ⟨u, hu⟩ : ∃ u, boundarySigns D.bottom = L ++ u ++ R := by
    rcases W with _ | ⟨s, W⟩
    · rcases W' with _ | ⟨s, W'⟩
      · exact absurd ⟨rfl, rfl⟩ hne
      · exact ⟨s.src, hq'.1.trans (by simp [List.append_assoc])⟩
    · exact ⟨s.src, hq.1.trans (by simp [List.append_assoc])⟩
  rw [hu] at hq hq'
  obtain ⟨w, hw, hp⟩ := exists_isPath_of_map_pad hq
  obtain ⟨w', hw', hp'⟩ := exists_isPath_of_map_pad hq'
  obtain rfl : w = w' := List.append_cancel_left (List.append_cancel_right (hw.symm.trans hw'))
  obtain ⟨l, hl⟩ := exists_boundarySigns_eq L
  obtain ⟨r, hr⟩ := exists_boundarySigns_eq R
  obtain ⟨b, hb0⟩ := exists_boundarySigns_eq u
  obtain ⟨t, ht0⟩ := exists_boundarySigns_eq w
  obtain ⟨a, A, hA, hAt, hAb⟩ :=
    exists_slabWord_eq (t := t) (b := b) (W := W) (by rw [hb0, ht0]; exact hp)
  obtain ⟨a', A', hA', hAt', hAb'⟩ :=
    exists_slabWord_eq (t := t) (b := b) (W := W') (by rw [hb0, ht0]; exact hp')
  obtain ⟨m, P, hP, hPt, hPb⟩ := exists_slabWord_eq (t := r) (b := r) (W := []) rfl
  obtain ⟨k, Q, hQ, hQt, hQb⟩ := exists_slabWord_eq (t := l) (b := l) (W := []) rfl
  obtain ⟨M, hM⟩ := QTangleDecomposition.exists_isBeside A P
  obtain ⟨M', hM'⟩ := QTangleDecomposition.exists_isBeside A' P
  obtain ⟨N, hN⟩ := QTangleDecomposition.exists_isBeside Q M
  obtain ⟨N', hN'⟩ := QTangleDecomposition.exists_isBeside Q M'
  have hMM : QTangleDecomposition.SameValue Φ M M' :=
    .beside hM hM' (h _ _ A A' hA hA' (hAt.trans hAt'.symm) (hAb.trans hAb'.symm)) (.refl P)
  have hNN : QTangleDecomposition.SameValue Φ N N' := .beside hN hN' (.refl Q) hMM
  have hNt : N.top = l * (t * r) := by rw [hN.top, hM.top, hQt, hAt, hPt]
  have hNb : N.bottom = l * (b * r) := by rw [hN.bottom, hM.bottom, hQb, hAb, hPb]
  have hNw : N.slabWord = W.map (Slab.addLeft L ∘ Slab.addRight R) := by
    simp [hN.slabWord_eq, hM.slabWord_eq, hA, hP, hQ, hQb, hPt, hl, hr]
  have hNw' : N'.slabWord = W'.map (Slab.addLeft L ∘ Slab.addRight R) := by
    simp [hN'.slabWord_eq, hM'.slabWord_eq, hA', hP, hQ, hQb, hPt, hl, hr]
  obtain ⟨i, T, hT, hTt, hTb⟩ := exists_slabWord_eq (t := D.top) (b := N.top) (W := []) (by
    show boundarySigns N.top = boundarySigns D.top
    simp only [hNt, boundarySigns_mul, hl, hr, ht0, hw, List.append_assoc])
  obtain ⟨j, S, hS, hSt, hSb⟩ := exists_slabWord_eq (t := N.bottom) (b := D.bottom) (W := []) (by
    show boundarySigns D.bottom = boundarySigns N.bottom
    simp only [hNb, boundarySigns_mul, hl, hr, hb0, hu, List.append_assoc])
  obtain ⟨e₁, E₁, c₁, hc₁, hE₁, hEt₁, hEb₁⟩ := QTangleDecomposition.exists_stack T N hTb
  obtain ⟨e, E, c, hc, hE, hEt, hEb⟩ := QTangleDecomposition.exists_stack E₁ S (hEb₁.trans hSt.symm)
  obtain ⟨e₁', E₁', c₁', hc₁', hE₁', hEt₁', hEb₁'⟩ := QTangleDecomposition.exists_stack T N' (hTb.trans hNN.top)
  obtain ⟨e', E', c', hc', hE', hEt', hEb'⟩ :=
    QTangleDecomposition.exists_stack E₁' S (hEb₁'.trans (hNN.bottom.symm.trans hSt.symm))
  rw [hS, hE₁, hT, hNw, List.nil_append, List.append_nil] at hE
  rw [hS, hE₁', hT, hNw', List.nil_append, List.append_nil] at hE'
  refine ((wordsAgree_self hΦ hG _ X _ D E hD hE ?_ ?_).trans
    (QTangleDecomposition.SameValue.stack hc hc'
      (QTangleDecomposition.SameValue.stack hc₁ hc₁' (.refl T) hNN) (.refl S))).trans
    (wordsAgree_self hΦ hG _ _ Y E' D' hE' hD' ?_ ?_)
  · rw [hEt, hEt₁, hTt]
  · rw [hEb, hSb]
  · rw [hEt', hEt₁', hTt, ht]
  · rw [hEb', hSb, hb]

end FiniteTypeFoundations

end

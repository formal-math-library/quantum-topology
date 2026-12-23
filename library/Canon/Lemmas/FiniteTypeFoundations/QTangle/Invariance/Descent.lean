import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Congruence
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Stacks
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Whisker

/-!
# Equal morphisms of the ribbon category have agreeing words

Agreement of words of slabs is transitive on paths with common ends and is kept by composition
and by passive strands. So it holds along every chain of the moves that present the ribbon
category, that is for all words with one morphism.

## Main results

* `FiniteTypeFoundations.WordsAgree.append`: composition.
* `FiniteTypeFoundations.wordsAgree_of_ofWord_eq`: words with one morphism agree.
-/

noncomputable section

namespace FiniteTypeFoundations

open CategoryTheory MonoidalCategory
open StrandChord Kontsevich
open Autonomous.WordCat (Slab Gen IsPath Word homMk)
open TangleB (RibbonCat)

variable {K : Type*} [Field K] [Algebra ℚ K] {Φ : CompletedChordAlgebra K (Fin 3)}
  {u v w : List Bool} {W W' W'' W₁ W₁' W₂ W₂' : List (Slab RibbonCat.sig)}

/-- A diagram of a path that is not empty carries the ends of the path. -/
theorem boundarySigns_eq_of_slabWord {X : Type} (D : QTangleDecomposition X) (hW : W ≠ [])
    (hD : D.slabWord = W) (h : IsPath v W w) :
    boundarySigns D.bottom = v ∧ boundarySigns D.top = w := by
  have hp := hD ▸ D.isPath_slabWord
  have hb : boundarySigns D.bottom = v := by
    rcases W with _ | ⟨s, W⟩
    · exact absurd rfl hW
    · exact hp.1.trans h.1.symm
  exact ⟨hb, RibbonCat.isPath_tgt_unique (hb ▸ hp) h⟩

/-- Agreement is transitive on paths with common ends. -/
theorem WordsAgree.trans (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ) (hp : IsPath v W w)
    (hp' : IsPath v W' w) (hp'' : IsPath v W'' w) (h : WordsAgree Φ W W')
    (h' : WordsAgree Φ W' W'') : WordsAgree Φ W W'' := by
  intro X Z _ _ _ _ D D'' hD hD'' ht hb
  by_cases hne : W = [] ∧ W'' = []
  · obtain ⟨rfl, rfl⟩ := hne
    exact wordsAgree_self hΦ hG _ X Z D D'' hD hD'' ht hb
  have hends : boundarySigns D.bottom = v ∧ boundarySigns D.top = w := by
    by_cases h1 : W = []
    · rw [ht, hb]
      exact boundarySigns_eq_of_slabWord D'' (fun e => hne ⟨h1, e⟩) hD'' hp''
    · exact boundarySigns_eq_of_slabWord D h1 hD hp
  obtain ⟨n, E, hE, hEt, hEb⟩ :=
    exists_slabWord_eq (t := D.top) (b := D.bottom) (W := W') (by rw [hends.1, hends.2]; exact hp')
  exact (h X (Fin n) D E hD hE hEt.symm hEb.symm).trans
    (h' (Fin n) Z E D'' hE hD'' (hEt.trans ht) (hEb.trans hb))

/-- **Agreement is kept by composition.** -/
theorem WordsAgree.append (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ) (hp₁ : IsPath u W₁ v)
    (hp₁' : IsPath u W₁' v) (hp₂ : IsPath v W₂ w) (hp₂' : IsPath v W₂' w)
    (h₁ : WordsAgree Φ W₁ W₁') (h₂ : WordsAgree Φ W₂ W₂') :
    WordsAgree Φ (W₁ ++ W₂) (W₁' ++ W₂') := by
  intro X Y _ _ _ _ D D' hD hD' ht hb
  by_cases hne : W₁ ++ W₂ = [] ∧ W₁' ++ W₂' = []
  · rw [hne.1] at hD
    rw [hne.2] at hD'
    exact wordsAgree_self hΦ hG _ X Y D D' hD hD' ht hb
  have hends : boundarySigns D.bottom = u ∧ boundarySigns D.top = w := by
    by_cases h1 : W₁ ++ W₂ = []
    · rw [ht, hb]
      exact boundarySigns_eq_of_slabWord D' (fun e => hne ⟨h1, e⟩) hD' (hp₁'.append hp₂')
    · exact boundarySigns_eq_of_slabWord D h1 hD (hp₁.append hp₂)
  obtain ⟨m, hm⟩ := exists_boundarySigns_eq v
  obtain ⟨a, A, hA, hAt, hAb⟩ :=
    exists_slabWord_eq (t := D.top) (b := m) (W := W₂) (by rw [hm, hends.2]; exact hp₂)
  obtain ⟨a', A', hA', hAt', hAb'⟩ :=
    exists_slabWord_eq (t := D.top) (b := m) (W := W₂') (by rw [hm, hends.2]; exact hp₂')
  obtain ⟨b, B, hB, hBt, hBb⟩ :=
    exists_slabWord_eq (t := m) (b := D.bottom) (W := W₁) (by rw [hm, hends.1]; exact hp₁)
  obtain ⟨b', B', hB', hBt', hBb'⟩ :=
    exists_slabWord_eq (t := m) (b := D.bottom) (W := W₁') (by rw [hm, hends.1]; exact hp₁')
  obtain ⟨e, E, c, hc, hE, hEt, hEb⟩ := QTangleDecomposition.exists_stack A B (hAb.trans hBt.symm)
  obtain ⟨e', E', c', hc', hE', hEt', hEb'⟩ := QTangleDecomposition.exists_stack A' B' (hAb'.trans hBt'.symm)
  rw [hA, hB] at hE
  rw [hA', hB'] at hE'
  refine ((wordsAgree_self hΦ hG _ X _ D E hD hE (hAt.symm.trans hEt.symm)
    (hBb.symm.trans hEb.symm)).trans (QTangleDecomposition.SameValue.stack hc hc'
      (h₂ _ _ A A' hA hA' (hAt.trans hAt'.symm) (hAb.trans hAb'.symm))
      (h₁ _ _ B B' hB hB' (hBt.trans hBt'.symm) (hBb.trans hBb'.symm)))).trans
    (wordsAgree_self hΦ hG _ _ Y E' D' hE' hD' ?_ ?_)
  · rw [hEt', hAt', ht]
  · rw [hEb', hBb', hb]

variable (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ)
include hΦ hG

/-- The two sides of a basic relation agree. -/
theorem wordsAgree_of_basic {u' v' : List (Slab RibbonCat.sig)}
    (h : Autonomous.WordCat.Basic u' v') : WordsAgree Φ u' v' := by
  cases h with
  | interchange l m r g g' =>
    simpa [Slab.addLeft, Slab.addRight] using
      (wordsAgree_interchange hΦ hG m g g').whisker hΦ hG l r
  | zig l r x =>
    simpa [Slab.addLeft, Slab.addRight] using (wordsAgree_zig hΦ hG x).whisker hΦ hG l r
  | zag l r x =>
    simpa [Slab.addLeft, Slab.addRight] using (wordsAgree_zag hΦ hG x).whisker hΦ hG l r

/-- One rewriting step keeps agreement. -/
theorem wordsAgree_of_step (h : Autonomous.WordCat.Step W W') (hp : IsPath v W w) :
    WordsAgree Φ W W' := by
  obtain ⟨p, q, hb⟩ := h
  obtain ⟨a, h1, h2⟩ := Autonomous.WordCat.isPath_append_iff.mp hp
  obtain ⟨b, h3, h4⟩ := Autonomous.WordCat.isPath_append_iff.mp h2
  exact (wordsAgree_self hΦ hG p).append hΦ hG h1 h1 (h3.append h4)
    ((hb.isPath h3).append h4) ((wordsAgree_of_basic hΦ hG hb).append hΦ hG h3 (hb.isPath h3) h4 h4
      (wordsAgree_self hΦ hG q))

/-- Words with one class in the free category agree. -/
theorem wordsAgree_of_homMk_eq {A B : RibbonCat.Diag} {f g : Word A B}
    (e : homMk f = homMk g) : WordsAgree Φ f.slabs g.slabs := by
  have h : Relation.EqvGen (Word.Rel (X := A) (Y := B)) f g := Quot.eqvGen_exact e
  clear e
  induction h with
  | rel f g h => exact wordsAgree_of_step hΦ hG h f.isPath
  | refl f => exact wordsAgree_self hΦ hG _
  | symm f g _ ih => exact ih.symm
  | trans f g h _ _ ih ih' => exact ih.trans hΦ hG f.isPath g.isPath h.isPath ih'

/-- Words whose classes are related by the closure of the relations agree. -/
theorem wordsAgree_of_closure {A B : RibbonCat.Diag} {f g : A ⟶ B}
    (h : MonoidalQuotient.Closure RibbonCat.Rel f g) :
    ∃ wf wg : Word A B, homMk wf = f ∧ homMk wg = g ∧ WordsAgree Φ wf.slabs wg.slabs := by
  induction h with
  | of h => exact wordsAgree_of_rel hΦ hG h
  | @whiskerLeft X a b f g _ ih =>
    obtain ⟨wf, wg, rfl, rfl, h⟩ := ih
    refine ⟨wf.whiskerLeft X, wg.whiskerLeft X, rfl, rfl, ?_⟩
    have h2 := h.whisker hΦ hG X.as []
    rw [Slab.addRight_nil, Function.comp_id] at h2
    exact h2
  | @whiskerRight a b f g Z _ ih =>
    obtain ⟨wf, wg, rfl, rfl, h⟩ := ih
    refine ⟨wf.whiskerRight Z, wg.whiskerRight Z, rfl, rfl, ?_⟩
    have h2 := h.whisker hΦ hG [] Z.as
    rw [Slab.addLeft_nil, Function.id_comp] at h2
    exact h2
  | @comp_left a b c f g g' _ ih =>
    obtain ⟨wg, wg', rfl, rfl, h⟩ := ih
    induction f using Autonomous.WordCat.hom_induction with
    | h wf =>
      exact ⟨wf.comp wg, wf.comp wg', rfl, rfl,
        (wordsAgree_self hΦ hG wf.slabs).append hΦ hG wf.isPath wf.isPath wg.isPath wg'.isPath h⟩
  | @comp_right a b c f f' g _ ih =>
    obtain ⟨wf, wf', rfl, rfl, h⟩ := ih
    induction g using Autonomous.WordCat.hom_induction with
    | h wg =>
      exact ⟨wf.comp wg, wf'.comp wg, rfl, rfl,
        h.append hΦ hG wf.isPath wf'.isPath wg.isPath wg.isPath (wordsAgree_self hΦ hG _)⟩

/-- **Words with one morphism of the ribbon category agree.** -/
theorem wordsAgree_of_ofWord_eq (h : IsPath v W w) (h' : IsPath v W' w)
    (e : RibbonCat.ofWord W h = RibbonCat.ofWord W' h') : WordsAgree Φ W W' := by
  have key : ∀ {A B : RibbonCat.Diag} {f g : A ⟶ B},
      Relation.EqvGen (@MonoidalQuotient.Closure _ _ _ RibbonCat.Rel A B) f g →
      ∀ wf wg : Word A B, homMk wf = f → homMk wg = g → WordsAgree Φ wf.slabs wg.slabs := by
    intro A B f g hfg
    induction hfg with
    | rel f g h =>
      intro wf wg ef eg
      obtain ⟨uf, ug, ef', eg', hu⟩ := wordsAgree_of_closure hΦ hG h
      exact ((wordsAgree_of_homMk_eq hΦ hG (ef.trans ef'.symm)).trans hΦ hG wf.isPath uf.isPath
        ug.isPath hu).trans hΦ hG wf.isPath ug.isPath wg.isPath
          (wordsAgree_of_homMk_eq hΦ hG (eg'.trans eg.symm))
    | refl f => exact fun wf wg ef eg => wordsAgree_of_homMk_eq hΦ hG (ef.trans eg.symm)
    | symm f g _ ih => exact fun wf wg ef eg => (ih wg wf eg ef).symm
    | trans f g k _ _ ih ih' =>
      intro wf wk ef ek
      induction g using Autonomous.WordCat.hom_induction with
      | h wg =>
        exact (ih wf wg ef rfl).trans hΦ hG wf.isPath wg.isPath wk.isPath (ih' wg wk rfl ek)
  exact key (Quot.eqvGen_exact e) ⟨W, h⟩ ⟨W', h'⟩ rfl rfl

end FiniteTypeFoundations

end

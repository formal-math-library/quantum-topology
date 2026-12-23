/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookStages
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.RowDims
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.WordPage
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.LowerClasses

/-!
# The loops of the letters of an open book

Of the nine flips of a letter the lower diagonals have the degrees of the loops of its crossing,
so the dimensions over the lower diagonals of all flips are those of the excursions at rest times
the loops of the word.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.lowerDim`: the dimension at a flip.

## Main results

* `Presentation.prod_lowerDim_letter`: the nine flips of a letter.
* `Presentation.prod_lowerDim`: all flips.
-/

open Set CategoryTheory TensorCat
open scoped Manifold ContDiff

universe w'' w' v' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

open BookPage Stages
open PivotalCategoryB (scalarDim)
open ReshetikhinTuraev (Component)

namespace Presentation

variable {n : ℕ} {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
  {o : Manifold.Orientation J M} {g : C(M, X)} (P : Presentation φ w t d o g)
  {C : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) C h)
  {k : Type w''} [Field k] {C' : Type u} [Category.{v} C'] [Preadditive C'] [Linear k C']
  [MonoidalCategory C'] [RightRigidCategory C'] [PivotalCategoryB C']
  (S : BraidedGCrossed k G C') (c : ∀ g, (S.grading.component g).FullSubcategory)
  (ρ : PathDegree M G)

/-- The dimension of the colour of the lower diagonal of a flip, one beyond the flips. -/
def lowerDim (m : ℕ) : k :=
  if hm : m < (bookFlips w).length then
    scalarDim k (col S c
      (((bookLayering w).withHeights hh).lowerDiagDegree P.isBookMap_bookMap ρ ⟨m, hm⟩))
  else 1

/-- At a flip the dimension is that of the edge between the two ends of the removed diagonal. -/
theorem lowerDim_eq (m : Fin (bookFlips w).length) : P.lowerDim hh S c ρ m.val =
    scalarDim k (col S c (P.flipDegree hh ρ m
      (min ((bookFlips w)[m.val].order 1) ((bookFlips w)[m.val].order 3))
      (max ((bookFlips w)[m.val].order 1) ((bookFlips w)[m.val].order 3)))) := by
  rw [lowerDim, dif_pos m.isLt]
  rfl

variable {ρ} (hρ : P.IsRowLabelled ρ t d)

include hρ

/-- **The flips of a letter have the loops of its crossing.** -/
theorem prod_lowerDim_letter {j : ℕ} (hj : j < (bookWord w).length) :
    ∏ m : Fin 9, P.lowerDim hh S c ρ (letterStart n j + m) =
      letterDims d (rimOf (P.rowEdge hh ρ)) S c (letterCode (bookWord w)[j])
        (P.stageRow hh ρ j) (P.stageRow hh ρ (j + 1)) := by
  have hord : ∀ m : Fin 9, (bookFlips w)[letterStart n j + m.val]'(letterFlip_lt hj m) =
      Flip.map _ _ ((letterFlips (bookWord w)[j])[m.val]'(by
        rw [length_letterFlips]; exact m.isLt)) :=
    fun m => getElem_bookFlips hj m.isLt (letterFlip_lt hj m)
  cases hb : (bookWord w)[j].2 with
  | false =>
    rw [show letterCode (bookWord w)[j] = ((bookWord w)[j].1.val, false) from
        Prod.ext rfl hb, letterDims, stageRow, min_eq_left hj.le, ← P.rimOf_stageEdge hh hρ hj.le,
      ((P.isEdgeDegree_stageEdge hh hρ hj.le).rowDims_rowOf _).1]
    have e : ∀ m : Fin 9, P.lowerDim hh S c ρ (letterStart n j + m) =
        scalarDim k (col S c ((crossingTetra d (stageLab w j) (P.stageEdge hh ρ j)
          (bookWord w)[j].1 m).deg (min ((lowFlip m).order 1) ((lowFlip m).order 3))
          (max ((lowFlip m).order 1) ((lowFlip m).order 3)))) := fun m => by
      rw [P.lowerDim_eq hh S c ρ ⟨_, letterFlip_lt hj m⟩]
      simp only [hord, Flip.map, letterFlips, List.getElem_map, hb, windowFlips,
        List.getElem_ofFn, Fin.eta]
      rw [P.flipDegree_crossing hh hρ hj hb m
        (min_lt_max.2 ((lowFlip m).order.injective.ne (by decide)))]
    simp only [e, Fin.prod_univ_castSucc, Fin.prod_univ_zero, one_mul]
    rfl
  | true =>
    rw [show letterCode (bookWord w)[j] = ((bookWord w)[j].1.val, true) from
        Prod.ext rfl hb, letterDims, stageRow, min_eq_left (Nat.succ_le_of_lt hj),
      ← P.rimOf_stageEdge hh hρ (Nat.succ_le_of_lt hj),
      ((P.isEdgeDegree_stageEdge hh hρ (Nat.succ_le_of_lt hj)).rowDims_rowOf _).2]
    have e : ∀ m : Fin 9, P.lowerDim hh S c ρ (letterStart n j + (Fin.revPerm m).val) =
        scalarDim k (col S c ((crossingTetra d (stageLab w (j + 1)) (P.stageEdge hh ρ (j + 1))
          (bookWord w)[j].1 m).deg (min ((lowFlip m).order 0) ((lowFlip m).order 2))
          (max ((lowFlip m).order 0) ((lowFlip m).order 2)))) := fun m => by
      rw [Fin.revPerm_apply, P.lowerDim_eq hh S c ρ ⟨_, letterFlip_lt hj m.rev⟩]
      simp only [hord, Flip.map, Flip.back, letterFlips, List.getElem_map, hb, windowFlips,
        List.getElem_ofFn, Fin.eta, Fin.rev_rev]
      simp only [Equiv.Perm.mul_apply,
        show Equiv.swap (2 : Fin 4) 3 1 = 1 from by decide,
        show Equiv.swap (2 : Fin 4) 3 3 = 2 from by decide,
        show Equiv.swap (0 : Fin 4) 1 1 = 0 from by decide,
        show Equiv.swap (0 : Fin 4) 1 2 = 2 from by decide]
      rw [P.flipDegree_crossingBack hh hρ hj hb m
          (min_lt_max.2 ((lowFlip m).order.injective.ne (by decide)))]
    rw [← Equiv.prod_comp Fin.revPerm]
    simp only [e, Fin.prod_univ_castSucc, Fin.prod_univ_zero, one_mul]
    rfl

/-- **The dimensions over all flips** are those of the excursions at rest times the loops of the
word. -/
theorem prod_lowerDim :
    ∏ m : Fin (bookFlips w).length, P.lowerDim hh S c ρ m.val =
      (∏ m : Fin (staticFlips n).length, P.lowerDim hh S c ρ m.val) *
        wordDims d (rimOf (P.rowEdge hh ρ)) S c ((bookWord w).map letterCode)
          (P.stageRow hh ρ) := by
  have key : ∀ (l : List (Fin (n - 1) × Bool)) (i : ℕ), (bookWord w).drop i = l →
      ∏ m ∈ Finset.range (9 * l.length), P.lowerDim hh S c ρ (letterStart n i + m) =
        wordDims d (rimOf (P.rowEdge hh ρ)) S c (l.map letterCode)
          fun j => P.stageRow hh ρ (i + j) := by
    intro l
    induction l with
    | nil => intro i _; rfl
    | cons a l ih =>
      intro i hi
      have hlt : i < (bookWord w).length := by
        by_contra! hle
        rw [List.drop_eq_nil_of_le hle] at hi
        simp at hi
      rw [List.drop_eq_getElem_cons hlt, List.cons.injEq] at hi
      obtain ⟨rfl, hl⟩ := hi
      rw [List.length_cons, show 9 * (l.length + 1) = 9 + 9 * l.length by ring,
        Finset.prod_range_add, ← Fin.prod_univ_eq_prod_range,
        P.prod_lowerDim_letter hh S c hρ hlt, List.map_cons, wordDims, mul_comm]
      have hs : ∀ m, letterStart n i + (9 + m) = letterStart n (i + 1) + m := fun m => by
        simp only [letterStart]; ring
      simp only [hs, ih (i + 1) hl, Nat.add_zero]
      rw [show (fun j => P.stageRow hh ρ (i + (j + 1))) = fun j => P.stageRow hh ρ (i + 1 + j) from
        funext fun j => by rw [Nat.add_assoc, Nat.add_comm 1 j]]
  rw [Fin.prod_univ_eq_prod_range (fun m => P.lowerDim hh S c ρ m),
    Fin.prod_univ_eq_prod_range (fun m => P.lowerDim hh S c ρ m),
    show (bookFlips w).length = (staticFlips n).length + 9 * (bookWord w).length by
      rw [bookFlips, List.length_append, length_wordFlips],
    Finset.prod_range_add]
  refine congrArg (_ * ·) ?_
  have := key (bookWord w) 0 (List.drop_zero ..)
  simpa [letterStart] using this

end Presentation

end DefectTQFT.SurgeryHQFT.OpenBook

end

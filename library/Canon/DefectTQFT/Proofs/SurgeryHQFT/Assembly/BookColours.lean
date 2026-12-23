/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookStages
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.TetraColours

/-!
# The colours of the labelled open book as those of its pages

Carried by a homeomorphism that fixes the boundaries of its tetrahedra, the labelled system of an
open book has at a flip the degrees of the book.  So its tetrahedra in a letter are those of the
crossing of the rows and its strands before a letter have the colours of the triangles of the row.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.labelling_deg`: the degrees at a flip.
* `Presentation.ofDeg_labelling`, `ofDeg_labelling_back`: the tetrahedra of a letter.
* `Presentation.colour_letterStart`: the colours of the strands before a letter.
-/

open Set CategoryTheory TensorCat
open scoped Manifold ContDiff

universe w' v' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Presentation

open BookPage TetraSystem Stages
open ReshetikhinTuraev (Component)

variable {n : ℕ} {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
  {o : Manifold.Orientation J M} {g : C(M, X)} (P : Presentation φ w t d o g)
  {C : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) C h) {ρ : PathDegree M G}
  {B B' : Set M} (hB : B = ∅) {e : M ≃ₜ M} (he : e '' B = B')
  (hfix : ∀ k y, (∃ j, (y : stdSimplex ℝ (Fin 4)) j = 0) →
    e (((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap k y) =
      ((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap k y)

include hfix

/-- **The labelling at a flip** has the degrees of the book. -/
theorem labelling_deg (m : Fin (bookFlips w).length) :
    (ρ.labelling ((P.system hh hB).map e he)).deg m = P.flipDegree hh ρ m := by
  funext p q
  refine ρ.deg_eq_of_apply_eq _ _ fun s => hfix m _ ?_
  obtain ⟨j, hj⟩ : ∃ j, ∀ i, ![p, q] i ≠ j := by revert p q; decide
  refine ⟨j, ?_⟩
  show (stdSimplex.map ![p, q] _ : Fin 4 → ℝ) j = 0
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.filter_false_of_mem fun i _ => hj i, Finset.sum_empty]

variable (hρ : P.IsRowLabelled ρ t d) {j : ℕ} (hj : j < (bookWord w).length)

include hρ

/-- **The tetrahedra of a letter with the left slot below** are those of the crossing. -/
theorem ofDeg_labelling (hb : (bookWord w)[j].2 = false) (m : Fin 9) :
    Tetra.ofDeg ((ρ.labelling ((P.system hh hB).map e he)).deg
        ⟨letterStart n j + m, letterFlip_lt hj m⟩) =
      crossingTetra d (stageLab w j) (P.stageEdge hh ρ j) (bookWord w)[j].1 m :=
  Tetra.ofDeg_eq fun p l hpl =>
    (congrFun₂ (P.labelling_deg hh hB he hfix _) p l).trans (P.flipDegree_crossing hh hρ hj hb m hpl)

/-- **The tetrahedra of a letter with the left slot above** are those of the crossing, the last
first. -/
theorem ofDeg_labelling_back (hb : (bookWord w)[j].2 = true) (m : Fin 9) :
    Tetra.ofDeg ((ρ.labelling ((P.system hh hB).map e he)).deg
        ⟨letterStart n j + m.rev, letterFlip_lt hj m.rev⟩) =
      crossingTetra d (stageLab w (j + 1)) (P.stageEdge hh ρ (j + 1)) (bookWord w)[j].1 m :=
  Tetra.ofDeg_eq fun p l hpl =>
    (congrFun₂ (P.labelling_deg hh hB he hfix _) p l).trans (P.flipDegree_crossingBack hh hρ hj hb m hpl)

omit hj in
/-- **The colours of the strands before a letter** are those of the triangles of its row. -/
theorem colour_letterStart {C' : Type u} [Category.{v} C'] [Preadditive C'] [MonoidalCategory C']
    [MonoidalPreadditive C'] [RightRigidCategory C'] [PivotalCategoryB C'] {γ : Grading G C'}
    (c : ∀ g, (γ.component g).FullSubcategory) (N : NeutralBraiding C')
    (hN : ∀ {Y : C'}, γ.component 1 Y → N.mem Y) (hj : j ≤ (bookWord w).length) (y : Index n) :
    ((bookLayering w).withHeights hh).colour
        ((ρ.labelling ((P.system hh hB).map e he)).data c N hN).obj (letterStart n j)
        ((wordIndex ((bookWord w).take j)).symm (number n y)) =
      triangleColour c (P.stageEdge hh ρ j y 0 1) (P.stageEdge hh ρ j y 1 2)
        (P.stageEdge hh ρ j y 0 2) ((P.isEdgeDegree_stageEdge hh hρ hj).trans y) :=
  P.colour_labelling hh ρ hB c N hN e he hfix (letterStart_le hj) _

end DefectTQFT.SurgeryHQFT.OpenBook.Presentation

end

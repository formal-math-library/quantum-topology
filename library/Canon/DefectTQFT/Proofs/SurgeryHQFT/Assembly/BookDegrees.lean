/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.RowLabels
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.StageDegrees
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.WithHeights

/-!
# The degrees of the stages of an open book

The degrees of the sides of the triangles of the stages of a presentation start with those of
its first row, multiply round every triangle, are the same in two triangles at a side that is no
slit, and follow the tables of the flips and the closing.  They give the colours of the strands.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.bookDegree`: the degree of a side at a stage.

## Main results

* `Presentation.bookDegree_zero`: the first stage is the first row.
* `Presentation.bookDegree_congr`: a common side.
* `Presentation.colour_labelling`: the colours.
-/

open Set CategoryTheory TensorCat
open scoped Manifold ContDiff

universe w' v' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

open TetraSystem Stages
open Model (Vertex)

variable {n : ℕ}

/-- The weights of a point of a side of an ordered triangle. -/
theorem weight_edgeCurve {N : ℕ} (T : Fin N → Ordered (Vertex n)) (i : Fin N) (a b : Fin 3)
    (s : unitInterval) (u : Vertex n) :
    Model.weight (fun j => anticlockwise (T j)) i
        (stdSimplex.map (turnover (T i).2) (edgeCurve a b s)) u =
      (if (T i).1 a = u then (stdSimplexHomeomorphUnitInterval.symm s) 0 else 0) +
        if (T i).1 b = u then (stdSimplexHomeomorphUnitInterval.symm s) 1 else 0 := by
  have e : ∀ q : stdSimplex ℝ (Fin 3), Model.weight (fun j => anticlockwise (T j)) i q u =
      ∑ l, q l • if anticlockwise (T i) l = u then (1 : ℝ) else 0 := fun q =>
    Finset.sum_congr rfl fun l _ => by split <;> simp
  rw [e, Model.sum_map_smul (turnover (T i).2) (edgeCurve a b s)
    fun l => if anticlockwise (T i) l = u then (1 : ℝ) else 0]
  simp only [anticlockwise_turnover]
  refine (Model.sum_map_smul ![a, b] (stdSimplexHomeomorphUnitInterval.symm s)
    fun l => if (T i).1 l = u then (1 : ℝ) else 0).trans ?_
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  congr!

namespace Presentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  {o : Manifold.Orientation J M} {g : C(M, X)} (P : Presentation φ w t d o g)
  {C : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) C h) (ρ : PathDegree M G)

/-- **The degree of a side of a triangle** at a stage of the book. -/
def bookDegree (k : ℕ) (i : Fin (4 * (n + 1))) (a b : Fin 3) : G :=
  ((bookLayering w).withHeights hh).stageDegree P.isBookMap_bookMap ρ k i a b

/-- **The first stage is the first row.** -/
theorem bookDegree_zero (x : Index n) (a b : Fin 3) :
    P.bookDegree hh ρ 0 (number n x) a b = P.rowDegree ρ x a b := by
  refine ρ.deg_eq_of_apply_eq _ _ fun s => ?_
  show P.quot ((bookSchedule w).isotopy (_, (bookSchedule w).tri 0 _ (edgeCurve a b s)), _) =
    P.quot ((bookSchedule w).tri 0 _ (edgeCurve a b s), _)
  have e : ∀ p, ((bookLayering w).withHeights hh).stageHeight 0 p = ⟨0, le_rfl, zero_le_one⟩ :=
    fun p => Subtype.ext
      ((Layering.stageHeight_coe _ (Nat.zero_le _) _).trans (Layering.height_zero _ _))
  simp only [e]
  exact congrArg (fun p => P.quot (p, _))
    ((bookSchedule w).isFixedIsotopy_isotopy.apply_zero _)

/-- **Two triangles have the same degree at a common side** that is no slit. -/
theorem bookDegree_congr {k : ℕ} (hk : k ≤ (bookFlips w).length) {i i' : Fin (4 * (n + 1))}
    {a b a' b' : Fin 3}
    (ha : (after (rowTable n) ((bookFlips w).take k) i).1 a =
      (after (rowTable n) ((bookFlips w).take k) i').1 a')
    (hb : (after (rowTable n) ((bookFlips w).take k) i).1 b =
      (after (rowTable n) ((bookFlips w).take k) i').1 b')
    (hne : ∀ j, s((after (rowTable n) ((bookFlips w).take k) i).1 a,
        (after (rowTable n) ((bookFlips w).take k) i).1 b) ≠
      s(Vertex.leftEnd j, Vertex.rightEnd j)) :
    P.bookDegree hh ρ k i a b = P.bookDegree hh ρ k i' a' b' := by
  classical
  refine Layering.stageDegree_congr _ P.isBookMap_bookMap ρ fun s => ?_
  show (bookSchedule w).tri k i _ = (bookSchedule w).tri k i' _
  generalize bookSchedule w = hr
  refine ((hr.isFixedIsotopy_motion k).bijective 1).1 ?_
  show hr.motion k (1, _) = hr.motion k (1, _)
  rw [hr.motion_tri hk, hr.motion_tri hk, Model.stage_eq_iff]
  set T := after (rowTable n) ((bookFlips w).take k)
  refine ⟨funext fun u => ?_, fun j hj => ?_⟩
  · rw [weight_edgeCurve T, weight_edgeCurve T, ha, hb]
  obtain ⟨-, hl, hr'⟩ := hj
  rw [weight_edgeCurve T] at hl hr'
  exfalso
  have hl' : (T i).1 a = Vertex.leftEnd j ∨ (T i).1 b = Vertex.leftEnd j := by
    by_contra! h'
    simp [h'.1, h'.2] at hl
  have hr'' : (T i).1 a = Vertex.rightEnd j ∨ (T i).1 b = Vertex.rightEnd j := by
    by_contra! h'
    simp [h'.1, h'.2] at hr'
  refine hne j ?_
  rcases hl' with h₁ | h₁ <;> rcases hr'' with h₂ | h₂
  · rw [h₁] at h₂; simp at h₂
  · rw [h₁, h₂]
  · rw [h₁, h₂, Sym2.eq_swap]
  · rw [h₁] at h₂; simp at h₂

variable [T2Space M] {B B' : Set M} (hB : B = ∅)

variable {C' : Type u} [Category.{v} C'] [Preadditive C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] [RightRigidCategory C'] [PivotalCategoryB C'] {γ : Grading G C'}
  (c : ∀ g, (γ.component g).FullSubcategory) (N : NeutralBraiding C')
  (hN : ∀ {Y : C'}, γ.component 1 Y → N.mem Y)

/-- **The colour of a strand of the labelled book** is that of the degrees of its triangle. -/
theorem colour_labelling (e : M ≃ₜ M) (he : e '' B = B')
    (hfix : ∀ k y, (∃ j, (y : stdSimplex ℝ (Fin 4)) j = 0) →
      e (((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap k y) =
        ((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap k y)
    {k : ℕ} (hk : k ≤ (bookFlips w).length) (i : Fin (4 * (n + 1))) :
    ((bookLayering w).withHeights hh).colour
        ((ρ.labelling ((P.system hh hB).map e he)).data c N hN).obj k i =
      triangleColour c (P.bookDegree hh ρ k i 0 1) (P.bookDegree hh ρ k i 1 2)
        (P.bookDegree hh ρ k i 0 2)
        (Layering.stageDegree_trans ((bookLayering w).withHeights hh) P.isBookMap_bookMap ρ hk i 0 1
          2) := by
  refine Layering.colour_eq_triangleColour _ P.isBookMap_bookMap ρ c
    ((ρ.labelling ((P.system hh hB).map e he)).deg) (fun t p q => ?_)
    ((ρ.labelling ((P.system hh hB).map e he)).trans) (fun _ => rfl) hk i
  refine ρ.deg_eq_of_apply_eq _ _ fun s => hfix t _ ?_
  obtain ⟨j, hj⟩ : ∃ j, ∀ i, ![p, q] i ≠ j := by revert p q; decide
  refine ⟨j, ?_⟩
  show (stdSimplex.map ![p, q] _ : Fin 4 → ℝ) j = 0
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.filter_false_of_mem fun i _ => hj i, Finset.sum_empty]

end Presentation

end DefectTQFT.SurgeryHQFT.OpenBook

end

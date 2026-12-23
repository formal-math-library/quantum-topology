/-
The tetrahedron of a new vertex under a corner of a triangle.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.VertexWeight

/-!
# The tetrahedron under a corner

A new vertex under the corner `k` of a triangle stands directly after or before it in the order.
The tetrahedron of the two has the triangle as the face opposite the new vertex, and as the face
opposite the old one the triangle with the new vertex in place of the old; the other faces lie
over the edges at the corner.

## Main definitions

* `FieldTheoryResults.Orbifold.freshPosition`, `FieldTheoryResults.Orbifold.oldPosition`: the places of the two.
* `FieldTheoryResults.Orbifold.SurfacePattern.layerPoint`: the tetrahedron in the cylinder.

## Main results

* `FieldTheoryResults.Orbifold.eq_of_collapse`: a point is known by its place and new weight.
* `FieldTheoryResults.Orbifold.exists_collapse`: every place and division of the weight occurs.
-/

open Set Function

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The place of the new vertex under the corner `k`. -/
def freshPosition (after : Bool) (k : Fin 3) : Fin 4 :=
  if after then k.succ else k.castSucc

/-- The place of the old vertex. -/
def oldPosition (after : Bool) (k : Fin 3) : Fin 4 :=
  if after then k.castSucc else k.succ

/-- The place of another vertex of the triangle. -/
def liftPosition (k p : Fin 3) : Fin 4 :=
  if p < k then p.castSucc else p.succ

/-- The two new places fall on the corner, the faces opposite them are the triangle. -/
theorem position_spec : ∀ (after : Bool) (k : Fin 3),
    oldPosition after k ≠ freshPosition after k ∧ k.predAbove (oldPosition after k) = k ∧
      k.predAbove (freshPosition after k) = k ∧
      (∀ m, k.predAbove ((freshPosition after k).succAbove m) = m) ∧
      (∀ m, k.predAbove ((oldPosition after k).succAbove m) = m) ∧
      decide ((oldPosition after k : ℕ) % 2 = 1) =
        !decide ((freshPosition after k : ℕ) % 2 = 1) := by
  decide

/-- The other places are those of the other corners. -/
theorem liftPosition_predAbove : ∀ (after : Bool) (k : Fin 3) (l : Fin 4),
    l ≠ freshPosition after k → l ≠ oldPosition after k →
      k.predAbove l ≠ k ∧ liftPosition k (k.predAbove l) = l := by
  decide

/-- The place of another corner is none of the two. -/
theorem liftPosition_spec : ∀ (after : Bool) (k p : Fin 3), p ≠ k →
    liftPosition k p ≠ freshPosition after k ∧ liftPosition k p ≠ oldPosition after k ∧
      k.predAbove (liftPosition k p) = p ∧
      ∀ m, k.predAbove ((liftPosition k p).succAbove m) ≠ p := by
  decide

/-- Across an edge at the corner the places correspond, and the faces lie on opposite sides. -/
theorem liftPosition_transfer : ∀ (after : Bool) (k p p' : Fin 3), p ≠ k →
    edgeTransfer p p' k ≠ p' ∧
      (∀ m, (edgeTransfer p p' k).predAbove
          ((liftPosition (edgeTransfer p p' k) p').succAbove m) =
        edgeTransfer p p' (k.predAbove ((liftPosition k p).succAbove m))) ∧
      (∀ m, freshPosition after k = (liftPosition k p).succAbove m ↔
        freshPosition after (edgeTransfer p p' k) =
          (liftPosition (edgeTransfer p p' k) p').succAbove m) ∧
      ((decide ((freshPosition after k : ℕ) % 2 = 1) ==
            decide ((liftPosition k p : ℕ) % 2 = 1)) == decide (p = 1)) =
        ((decide ((freshPosition after (edgeTransfer p p' k) : ℕ) % 2 = 1) ==
            decide ((liftPosition (edgeTransfer p p' k) p' : ℕ) % 2 = 1)) == decide (p' = 1)) := by
  decide +kernel

/-- The collapse of the two places onto the corner. -/
theorem predAbove_apply : ∀ (k : Fin 3) (l : Fin 4),
    k.predAbove l = ![![0, 0, 1, 2], ![0, 1, 1, 2], ![0, 1, 2, 2]] k l := by
  decide

/-- Coordinates after a map of the vertices. -/
theorem map_coord {n m : ℕ} (f : Fin n → Fin m) (y : stdSimplex ℝ (Fin n)) (r : Fin m) :
    stdSimplex.map f y r = ∑ a, if f a = r then y a else 0 := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

/-- The weight of the corner is divided among the two vertices. -/
theorem collapse_apply_corner (after : Bool) (k : Fin 3) (y : stdSimplex ℝ (Fin 4)) :
    stdSimplex.map k.predAbove y k = y (oldPosition after k) + y (freshPosition after k) := by
  rw [map_coord, Fin.sum_univ_four]
  cases after <;> fin_cases k <;> simp [oldPosition, freshPosition, predAbove_apply] <;> ring

/-- The other weights are kept. -/
theorem collapse_apply_other (k p : Fin 3) (hp : p ≠ k) (y : stdSimplex ℝ (Fin 4)) :
    stdSimplex.map k.predAbove y p = y (liftPosition k p) := by
  rw [map_coord, Fin.sum_univ_four]
  fin_cases k <;> fin_cases p <;>
    first
    | exact absurd rfl hp
    | simp [liftPosition, predAbove_apply]

/-- **A point is known by its place and its new weight.** -/
theorem eq_of_collapse {after : Bool} {k : Fin 3} {y y' : stdSimplex ℝ (Fin 4)}
    (h : stdSimplex.map k.predAbove y = stdSimplex.map k.predAbove y')
    (hf : y (freshPosition after k) = y' (freshPosition after k)) : y = y' := by
  refine Subtype.ext (funext fun l => ?_)
  show y l = y' l
  by_cases h₁ : l = freshPosition after k
  · rw [h₁]; exact hf
  by_cases h₂ : l = oldPosition after k
  · have e := collapse_apply_corner after k y
    rw [h, collapse_apply_corner after k y', hf] at e
    rw [h₂]
    linarith
  · obtain ⟨hp, hl⟩ := liftPosition_predAbove after k l h₁ h₂
    rw [← hl, ← collapse_apply_other k _ hp y, h, collapse_apply_other k _ hp y']

/-- **Every place and division of the weight of the corner occurs.** -/
theorem exists_collapse (after : Bool) (k : Fin 3) (z : stdSimplex ℝ (Fin 3)) {b : ℝ} (hb : 0 ≤ b)
    (hbz : b ≤ z k) : ∃ y : stdSimplex ℝ (Fin 4),
      stdSimplex.map k.predAbove y = z ∧ y (freshPosition after k) = b := by
  let v : Fin 4 → ℝ := fun l => if l = freshPosition after k then b
    else if l = oldPosition after k then z k - b else z (k.predAbove l)
  have hv : ∀ l, 0 ≤ v l := fun l => by
    simp only [v]
    split_ifs <;> [exact hb; linarith; exact stdSimplex.zero_le z _]
  have hsum : ∑ l, v l = 1 := by
    have e := stdSimplex.sum_eq_one z
    rw [Fin.sum_univ_three] at e
    rw [Fin.sum_univ_four]
    cases after <;> fin_cases k <;>
      simp [v, oldPosition, freshPosition, predAbove_apply] at e ⊢ <;> linarith
  have hf : v (freshPosition after k) = b := if_pos rfl
  refine ⟨⟨v, hv, hsum⟩, Subtype.ext (funext fun r => ?_), hf⟩
  show stdSimplex.map k.predAbove ⟨v, hv, hsum⟩ r = z r
  rcases eq_or_ne r k with rfl | hr
  · rw [collapse_apply_corner after]
    show v (oldPosition after r) + v (freshPosition after r) = z r
    rw [hf]
    simp [v, (position_spec after r).1]
  · rw [collapse_apply_other k r hr]
    obtain ⟨h₁, h₂, h₃, -⟩ := liftPosition_spec after k r hr
    show v (liftPosition k r) = z r
    simp [v, h₁, h₂, h₃]

namespace SurfacePattern

variable {S : BordismB.ClosedOrientedManifold 2} (P : SurfacePattern S)

/-- The tetrahedron under a corner: the triangle above, the new vertex half way down. -/
def layerPoint (after : Bool) (a : Fin P.card × Fin 3) :
    C(stdSimplex ℝ (Fin 4), (BordismB.cylinder S).carrier) :=
  (cylinderLevel S).comp
    ⟨fun y => (⟨1 - y (freshPosition after a.2) / 2,
      by linarith [stdSimplex.le_one y (freshPosition after a.2)],
      by linarith [stdSimplex.zero_le y (freshPosition after a.2)]⟩,
        P.tri a.1 (stdSimplex.map a.2.predAbove y)),
      ((continuous_const.sub (((continuous_apply _).comp continuous_subtype_val).div_const 2)
        ).subtype_mk _).prodMk
        ((P.tri a.1).continuous.comp (stdSimplex.continuous_map _))⟩

/-- Height and place of a point of the tetrahedron. -/
theorem cylinderDiffeomorph_layerPoint (after : Bool) (a : Fin P.card × Fin 3)
    (y : stdSimplex ℝ (Fin 4)) :
    ((BordismB.cylinderDiffeomorph S (P.layerPoint after a y)).1 : ℝ) =
        1 - y (freshPosition after a.2) / 2 ∧
      (BordismB.cylinderDiffeomorph S (P.layerPoint after a y)).2 =
        P.tri a.1 (stdSimplex.map a.2.predAbove y) := by
  rw [layerPoint, ContinuousMap.comp_apply, cylinderDiffeomorph_level]
  exact ⟨rfl, rfl⟩

/-- The corner across an edge at a corner. -/
theorem corner_transfer {x : S.carrier} {i : Fin P.card} {k p : Fin 3} (hp : p ≠ k)
    (hk : P.tri i (stdSimplex.vertex k) = x) :
    P.tri (P.mate (i, p)).1 (stdSimplex.vertex (P.opposite (i, p) k)) = x := by
  have h0 : stdSimplex.vertex (S := ℝ) k p = 0 := by
    rw [stdSimplex.vertex_coe, Pi.single_eq_of_ne hp]
  have h := P.tri_eq_of_step (P.step_transfer (i := i) h0)
  rw [stdSimplex.map_vertex] at h
  exact h.symm.trans hk

end SurfacePattern

end FieldTheoryResults.Orbifold

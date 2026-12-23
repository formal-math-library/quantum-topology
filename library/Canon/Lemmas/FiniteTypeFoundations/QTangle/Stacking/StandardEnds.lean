import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Existence
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.EndPlaces

/-!
# Diagrams of tangles with standard end points

The arcs of a framed tangle whose end points are those of the standard pairs of the cube are
entered and left by a diagram of it at places that only depend on their numbers.

## Main definitions and results

* `FiniteTypeFoundations.endPlace`: the place of an end of an arc.
* `FiniteTypeFoundations.HasStandardEnds.entryPlace_eq`, `exitPlace_eq`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Set TangleB

variable {g f k : ℕ}

/-- The number of points of `n` pairs on the left of the point `r` of the pair `j`. -/
def pairRank (n : ℕ) (j : Fin n) (r : Bool) : ℕ :=
  {p : Fin n × Bool | pairPoint n p.1 p.2 < pairPoint n j r}.ncard

/-- The place on the boundary of an end of an arc with standard end points: the line and the
number of end points on the left. -/
def endPlace : ArcIndex g f → Bool → Bool × ℕ
  | .inl j, b => (true, pairRank g j b)
  | .inr j, b => (false, pairRank f j !b)

namespace HasStandardEnds

variable {T : FramedTangleB (g + f) k} (h : HasStandardEnds T)

include h

/-- The ends on the left on the same line are the points of pairs on the left. -/
theorem endRank_eq (a : ArcIndex g f) (b : Bool) :
    endRank T.toTangleB (finSumFinEquiv a, b) = (endPlace a b).2 := by
  have hlt : ∀ (a' : ArcIndex g f) (b' : Bool),
      (T.endPoint (finSumFinEquiv a', b')).1 < (T.endPoint (finSumFinEquiv a, b)).1 ↔
        ArcIndex.endX a' b' < ArcIndex.endX a b := fun a' b' => by
    rw [h.endPoint_fst, h.endPoint_fst]
    constructor <;> intro e <;> nlinarith [T.width_pos]
  rcases a with j | j
  · let F : Fin g × Bool → Fin (g + f) × Bool := fun p => (finSumFinEquiv (Sum.inl p.1), p.2)
    have hF : Function.Injective F := fun p q e => by
      simp only [F, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq] at e
      exact Prod.ext e.1 e.2
    rw [endRank, endPlace, pairRank, ← ncard_image_of_injective _ hF]
    congr 1
    ext ⟨i, b'⟩
    obtain ⟨a', rfl⟩ := (finSumFinEquiv (m := g) (n := f)).surjective i
    simp only [mem_ofPred_eq, h.isTopEnd_iff, hlt]
    rcases a' with j' | j' <;>
      simp [F, ArcIndex.isTop, ArcIndex.endX, ArcIndex.rightEnd, -finSumFinEquiv_apply_left,
        -finSumFinEquiv_apply_right]
  · let F : Fin f × Bool → Fin (g + f) × Bool := fun p => (finSumFinEquiv (Sum.inr p.1), !p.2)
    have hF : Function.Injective F := fun p q e => by
      simp only [F, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq,
        Bool.not_inj_iff] at e
      exact Prod.ext e.1 e.2
    rw [endRank, endPlace, pairRank, ← ncard_image_of_injective _ hF]
    congr 1
    ext ⟨i, b'⟩
    obtain ⟨a', rfl⟩ := (finSumFinEquiv (m := g) (n := f)).surjective i
    simp only [mem_ofPred_eq, h.isTopEnd_iff, hlt]
    rcases a' with j' | j' <;> cases b' <;>
      simp [F, ArcIndex.isTop, ArcIndex.endX, ArcIndex.rightEnd, -finSumFinEquiv_apply_left,
        -finSumFinEquiv_apply_right]

variable {X : Type} {D : QTangleDecomposition X} {e : X ≃ Fin (g + f) ⊕ Fin k}
  (hD : D.Presents e T) {x : X} {a : ArcIndex g f} (hx : e x = Sum.inl (finSumFinEquiv a))

include hD hx

/-- The place where an arc enters. -/
theorem entryPlace_eq : D.entryPlace x = endPlace a false := by
  obtain ⟨h1, h2⟩ := hD.entryPlace_eq hx
  refine Prod.ext (Bool.eq_iff_iff.2 (h1.trans ((h.isTopEnd_iff a false).trans ?_)))
    (h2.trans (h.endRank_eq a false))
  rcases a with j | j <;> simp [ArcIndex.isTop, endPlace]

/-- The place where an arc leaves. -/
theorem exitPlace_eq : D.exitPlace x = endPlace a true := by
  obtain ⟨h1, h2⟩ := hD.exitPlace_eq hx
  refine Prod.ext (Bool.eq_iff_iff.2 (h1.trans ((h.isTopEnd_iff a true).trans ?_)))
    (h2.trans (h.endRank_eq a true))
  rcases a with j | j <;> simp [ArcIndex.isTop, endPlace]

end HasStandardEnds

end FiniteTypeFoundations

end

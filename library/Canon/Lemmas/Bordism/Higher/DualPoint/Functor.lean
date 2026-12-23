import Canon.HigherCat.Duals
import Canon.Lemmas.Bordism.Higher.DualPoint.Curve
import Canon.Lemmas.AdditionalLemmas.Planar.Basic
import Canon.Lemmas.AdditionalLemmas.PlanePullback.Intervals

/-!
# Planar functions as cells of the delooping of framed bordisms

A planar function `φ` gives the curve `y = φ x + 1 / 2` of the plane. Its pieces between the
intervals of the first coordinate are framed bordisms cut along the second one: a cell of the
delooping of the framed bordisms, whose first direction composes objects by disjoint union.

## Main definitions

* `HigherBord.DualPoint.planarCurves n ε`: the map from planar functions to the delooping.
-/

open CategoryTheory Simplicial Opposite Set Bundle HigherCat AdditionalLemmas AdditionalLemmas.PBordSegal
open scoped ContDiff

noncomputable section

namespace HigherBord.DualPoint

variable {l : ℕ} {K : SimplexCategory × SimplexCategory}

/-- The intervals of a cell of the delooping: those of a planar function in the first two directions
and unit intervals in the others. -/
def curveIntervals (n : ℕ) (P : PlanarSimplex K.1.len K.2.len l) (i : Fin (n + 2)) :
    IntSimplex ((cellIndexFunctor 1 (n + 2)).obj K i).len l :=
  cellIntervals (fun _ => IntSimplex.unitFamily _ l) P.I P.J i

/-- A planar function gives a curve that avoids its intervals. -/
theorem isCurve (n : ℕ) (P : PlanarSimplex K.1.len K.2.len l) :
    IsCurve (curveIntervals n P 0) (fun i : Fin (n + 1) => curveIntervals n P i.succ) P.φ where
  smooth := P.isSmooth
  cut s x hx hy := by
    obtain ⟨h₁, h₂, h₃⟩ := cellIntervals_fst (m := 1) (N := n + 2) (i := 0)
      (J := fun _ => IntSimplex.unitFamily _ l) (A := P.I) (B := P.J) rfl s
    obtain ⟨h₄, h₅, h₆⟩ := cellIntervals_snd (m := 1) (N := n + 2) (i := (0 : Fin (n + 1)).succ)
      (J := fun _ => IntSimplex.unitFamily _ l) (A := P.I) (B := P.J) rfl s
    simp only [curveIntervals] at hx hy ⊢
    rw [h₁, h₂] at hx
    rw [h₄, h₅] at hy
    rw [h₃, h₆]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      rcases P.first_cut s (x, P.φ s x + 1 / 2) ⟨hx, hy⟩ j hj.1 hj.2 with h | h <;>
        simp only at h <;> linarith
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      rcases P.second_cut s (x, P.φ s x + 1 / 2) ⟨hx, hy⟩ j hj.1 hj.2 with h | h | h
      · simp only at h
        linarith
      · simp only at h
        linarith
      · exact h

/-- Restricting the intervals. -/
theorem curveIntervals_spatial {l' : ℕ} (n : ℕ) (P : PlanarSimplex K.1.len K.2.len l)
    (f : Fin (l' + 1) → Fin (l + 1)) (i : Fin (n + 2)) :
    curveIntervals n (K := K) (P.spatial f) i = (curveIntervals n P i).spatial f :=
  (cellIntervals_spatial (J := fun _ => IntSimplex.unitFamily _ l) f i).symm

/-- Selecting intervals. -/
theorem curveIntervals_reindex {K' : SimplexCategory × SimplexCategory} (n : ℕ)
    (P : PlanarSimplex K.1.len K.2.len l) (g : K' ⟶ K) (i : Fin (n + 2)) :
    curveIntervals n (K := K') (P.reindex g.1.toOrderHom g.2.toOrderHom) i =
      (curveIntervals n P i).reindex ((cellIndexFunctor 1 (n + 2)).map g i).toOrderHom :=
  (cellIntervals_reindex g i).symm

/-- The map from planar functions to the delooping of the framed bordisms of dimension `n + 1`: a
function goes to the tuple of the pieces of its curve, framed with the sign `ε`. -/
def planarCurves (n : ℕ) (ε : ℤˣ) :
    planar ⟶ (cellIndexFunctor 1 (n + 2)).op ⋙ deloopingSpace (PBordFrGamma (n + 1) (n + 1)) where
  app K :=
    { app := fun L => ↾fun (P : PlanarSimplex K.unop.1.len K.unop.2.len L.unop.len) =>
        curveTuple ε (isCurve n P)
      naturality := fun L L' g => by
        ext P : 3
        exact Subtype.ext (congrArg (fun I : ∀ i, IntSimplex _ _ => (fun i : Fin (n + 1) =>
          I i.succ, curveGraph ε (I 0) (fun i => I i.succ) (P.spatial g.unop.toOrderHom).φ))
            (funext (curveIntervals_spatial (K := K.unop) n P g.unop.toOrderHom))) }
  naturality K K' g := by
    ext L P : 4
    refine Subtype.ext ((congrArg (fun I : ∀ i, IntSimplex _ _ => (fun i : Fin (n + 1) =>
      I i.succ, curveGraph ε (I 0) (fun i => I i.succ) P.φ))
        (funext (curveIntervals_reindex (K := K.unop) n P g.unop))).trans
          (Prod.ext rfl (funext fun c => ?_)))
    exact (isCurve n (K := K.unop) P).curveGraph_reindex ε _ _ c

end HigherBord.DualPoint

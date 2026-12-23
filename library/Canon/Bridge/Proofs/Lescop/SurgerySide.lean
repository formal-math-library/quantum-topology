/-
Surgery presentations of diffeomorphic oriented manifolds.
-/
import Canon.Aarhus.Proofs.SurgerySide
import Canon.Kirby.Proofs.FennRourke
import Canon.Manifold.OrientedDiffeomorphic

/-!
# Presentations of diffeomorphic manifolds

Framed links that give, by surgery, closed oriented manifolds related by an orientation-preserving
diffeomorphism are joined by isotopies and Fenn–Rourke moves.

## Main results

* `Kirby.fennRourkeEquivalent_of_diffeomorphic`.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Kirby

variable {m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {M M' : BordismB.ClosedOrientedManifold 3}

/-- **Presentations of diffeomorphic manifolds are related by Fenn–Rourke moves.** -/
theorem fennRourkeEquivalent_of_diffeomorphic (h : IsSurgery L M.carrier M.orientation)
    (h' : IsSurgery L' M'.carrier M'.orientation) (hd : M.orientation.Diffeomorphic M'.orientation) :
    FennRourkeEquivalent L L' := by
  obtain ⟨P, _, _, _, _, _, _, _, _, o, hP⟩ := exists_isSurgery_halfSpace L
  obtain ⟨P', _, _, _, _, _, _, _, _, o', hP'⟩ := exists_isSurgery_halfSpace L'
  obtain ⟨f, hf⟩ := (hP.overEuclidean.areOrientedHomeomorphic (h.of_diffeomorphic hd)).trans
    (h'.areOrientedHomeomorphic hP'.overEuclidean)
  let g : P ≃ₜ P' := ((Manifold.ModelChange.homeomorph _ P _).trans f).trans
    (Manifold.ModelChange.homeomorph _ P' _).symm
  exact (exists_homeomorphPreserves_iff_fennRourkeEquivalent_proved.2 _ _ _ _ P o P' o' hP hP').1
    ⟨g, (Manifold.OverEuclidean.homeomorphPreserves_iff (h := g) (h' := f) fun _ => rfl).1
      (((Manifold.OverEuclidean.orientation 3 o).homeomorphPreserves_toOther_iff _ f).1 hf)⟩

end Kirby

import Canon.CobordismProgram.DomainWall.Proofs.PairsForm
import Canon.CobordismProgram.DomainWall.Proofs.Step
import Canon.CobordismProgram.DomainWall.Proofs.StrongInduction
import Canon.CobordismProgram.Wall.Proofs.Base.Base
import Canon.CobordismProgram.Wall.Proofs.Collar.RegularConstant
import Canon.CobordismProgram.Wall.Proofs.Labels.Local

/-!
# The step of the induction through pairs

The description carried by the induction on the dimension of the wall is that theories with a
wall are pairs of a theory with regular wall and a universal cap on the corner.  With evaluation
at the collared crossing a weak equivalence on such pairs, the comparison of the collared
bordisms with those with a wall gives evaluation at the crossing and the pairs one dimension up.
So the hypothesis with domain walls follows from the description for a wall of dimension one.

## Main results

* `CobordismProgram.Wall.evalCrossing_and_wallPairs_of_base`: the step.
* `CobordismProgram.Wall.cobordism_hypothesis_framed_domain_wall_of_pairsTwo`: every dimension
  from pairs for a wall of dimension one.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord CobordismLow
open Canon (mapSpace componentsSubcomplex)
open CobordismLow.Local (Sub part part_mono)
open CobordismGeneral.Generation (cubeCorner cubeCornerBoundary cubeCornerBoundary_le)
open CobordismGeneral.Values (presentedCaps cubeAll)
open CobordismProgram.Collar (wallCapBoundary)
open CobordismProgram.Walls (IsWallPairsForm collarCrossing)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Wall

attribute [local instance] Collar.collarHost

/-- **The step from the base.**  When evaluation at the collared crossing is a weak equivalence
on the pairs of a theory with regular wall and a universal cap, so is evaluation at the crossing,
and theories with a wall are pairs. -/
theorem evalCrossing_and_wallPairs_of_base {j : ℕ}
    {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (hbase : Canon.IsWeakEquivalence
      ((componentsSubcomplex (pullback (mapSpace.precomp (wallCapBoundary (j + 1)) (Local.model C))
        (mapSpace.precomp (Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1))))
          (Local.model C))) (SSet.mapπ₀ (pullback.snd _ _) ⁻¹'
            presentedCaps (B := (part (cubeCorner (j + 1))).toDiagram) hC
              (cubeAll Local.pairCorner (j + 1)))).ι ≫
        pullback.fst _ _ ≫
          mapSpace.precomp (Slices.elementMap (collarCrossing (j + 1))) (Local.model C))) :
    HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing (j + 2) C) ∧
      IsWallPairsForm (j + 1) C hC := by
  have := Collar.isConstantHost_collarHost
  have hx := Walls.π₀_mk_forgetCollar_collarCrossing (j + 1)
  obtain ⟨φ, Y, ψ, y, hφ, hlocal, hxy, hy⟩ := exists_local_toCollarTop (collarCrossing (j + 1)) hx
  have heval := isWeakEquivalence_evalCrossing_of_base φ hC hd ψ hlocal _ y hxy hy hbase
  exact ⟨heval, isWallPairsForm_of_evaluation hC heval _ hx
    (fun c hc G ↦ π₀_mk_wallFrameCorner_mem φ hφ hC hd c hc G) hbase⟩

/-- **Every dimension from pairs for a wall of dimension one.**  When theories with a wall of
dimension one are pairs of a theory with regular wall and a universal cap, the cobordism
hypothesis with domain walls holds in every dimension. -/
theorem cobordism_hypothesis_framed_domain_wall_of_pairsTwo
    (htwo : ∀ (C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
      (hC : IsSymmetricMonoidalComplete C), HasDuals C → IsWallPairsForm 0 C hC)
    (n : ℕ) (C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1))
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (PBordFrWallGamma n (n + 1)) C) ∧
      HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing n C) :=
  cobordism_hypothesis_framed_domain_wall_of_step (fun j C hC ↦ IsWallPairsForm j C hC) htwo
    (fun _ _ hwalls hpairs _ hC hd ↦ evalCrossing_and_wallPairs_of_base hC hd
      (Walls.isWeakEquivalence_wallBase hC hd
        (fun m D hD hd' ↦ ((cobordism_hypothesis_framed_proved m D hD).2 hd').2) hwalls hpairs))
    n C hC hd

end CobordismProgram.Wall

end

/-
Dots on parallels carried to dots on strands at targets.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.SaddleLocal.ParallelDots
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.Targets

/-!
# Dots at targets

Motions carry the dots on parallels to the dots on their strands, so the maps to targets do.

## Main definitions and results

* `FoamCat.KirbyColour.DotsAtTargets`: the dots at targets.
* `FoamCat.KirbyColour.dotsAtTargets`: the dots at every target.
-/

open scoped DirectSum Manifold

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {k : Type} [Field k]
  {p : ℤ × ℤ}

/-- At every target the dot on a parallel is the dot on its strand. -/
abbrev DotsAtTargets (A : Lasagna.Theory.{0} k 2) (T : Knot.Tube L)
    (hfac : ∀ q, A.FactorsThroughSymmetricGroups T.toSphere q)
    (x : A.space Lasagna.roundUnknot p) : Prop :=
  ∀ (m : Fin n → ℕ) (c : (Fin n → ℕ) × (Fin n → ℕ)) (g : Parallel m ≃ Lasagna.Strand c)
    (hg : IsTarget g) (a : Parallel m) (v : ⨁ d, A.space (framedCable T m) d),
    targetMap T hfac hg (parallelDot T A a x v) =
      A.strandDot T.toSphere (g a) x (targetMap T hfac hg v)

/-- **The dots at targets**: at every target the dot on a parallel is the dot on its strand. -/
theorem dotsAtTargets {A : Lasagna.Theory.{0} k 2} (T : Knot.Tube L)
    (hfac : ∀ q, A.FactorsThroughSymmetricGroups T.toSphere q) (hp : Even p.1)
    (x : A.space Lasagna.roundUnknot p) : DotsAtTargets A T hfac x := fun m c g hg a v => by
  obtain ⟨P, hP⟩ := exists_isTargetMotion hg
  exact LinearMap.congr_fun (comp_parallelDot_of_isMotionMap hP.motion hP.apply_zero g
    (fun q => ⟨(hg q).1, (hg q).2, hP.apply_one q⟩) (isMotionMap_targetMap hfac hg hP) a hp x) v

end FoamCat.KirbyColour

end

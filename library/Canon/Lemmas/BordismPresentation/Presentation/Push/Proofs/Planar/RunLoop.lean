/-
A loop at one of the pairs of a component, carried to its surface.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.RowPairs

/-!
# Loops at the pairs of a component on its surface

An automorphism of the pair with `n` pairs of a component before it, in front of a state, is a
twist at the torus `n + 1` of the surface of the component when it is the scan of that twist.

## Main results

* `Push.runFront_loopsAt`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalComputad (LayerReading)
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Push

open MappingClass

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q : ℕ}

/-- **A loop at a pair of the loops of a component is, on its surface, a twist at a torus.** -/
theorem runFront_loopsAt (h : D.RigidityLaw) {g n : ℕ} (ps : List (Fin q × Fin q)) (hn : n < g)
    {z : Aut (pathValue D (torusPath.{w, v, u₁, u} D h))}
    {y : Aut (newestPair (D := D) q)} {b : Aut (torus D)}
    (hy : carryHom (torusScan D h q) (afterHom _ _ z) = beforeHom _ _ y)
    (hb : (ribbonReading D h).Matches (f := toLayered.{u} (RibbonGen₁.m.comp RibbonGen₁.Δ))
      (g := toLayered (RibbonGen₁.m.comp RibbonGen₁.Δ)) b.hom [] z.hom) :
    runFront D h g ps
        (beforeHom (row D.mul D.unit (0 : Fin (q + 1)) ([] : List PUnit.{u + 1})) _
          (loopsAt D q g n y)) =
      afterHom (surface D g) _ (surfaceHom D g (torusAt D g (n + 1) b)) := by
  let O := row D.mul D.unit (0 : Fin (q + 1)) ([] : List PUnit.{u + 1})
  let i := pairsRunAppend D (loops q g) (olderPairs ps)
  have e : afterHom _ (pairsRun D (olderPairs ps)) (beforeHom O _ (loopsAt D q g n y)) =
      carryHom (whiskerLeftIso O i ≪≫ (α_ O _ _).symm)
        (beforeHom O _ (runAt D q g n (olderPairs ps) y)) := by
    rw [carryHom_trans, carryHom_whiskerLeft_beforeHom,
      carryHom_pairsRunAppend q (olderPairs ps) y g n, carryHom_assoc_symm_middle]
  refine Eq.trans ?_ (componentState_runAt h g ⟨q, PUnit.unit, ps⟩ hn hy hb)
  refine congrArg (carryHom (componentState D h g ⟨q, PUnit.unit, ps⟩)) ?_
  refine Eq.trans (congrArg (fun w => carryHom (α_ O _ _)
    (afterHom _ (Forest.dropAll D.counit (q + 1))
      (carryHom (whiskerLeftIso O i ≪≫ (α_ O _ _).symm).symm w))) e) ?_
  rw [carryHom_symm_carryHom]
  exact carryHom_assoc_middle O _ _ _

end BordismPresentation.Push

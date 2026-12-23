/-
The product with one end reparametrised by the twist of a handle.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Identity
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.FiniteTypeFoundations.Examples.TopReparametrisation
import Canon.Lemmas.FiniteTypeFoundations.Examples.TwistWinding

/-!
# A cobordism with ends of different action in homology

The product `F_g × [-1, 1]` with the top reparametrised by the twist of a handle still has ends
inducing isomorphisms in first homology, but they differ.

## Main results

* `FiniteTypeFoundations.exists_twistedProduct`.
-/

open CategoryTheory AlgebraicTopology

noncomputable section

namespace FiniteTypeFoundations

/-- Reparametrising the top of a cobordism whose ends induce one isomorphism by the twist. -/
theorem exists_twisted_of_ends {g : ℕ} (i : Fin g) (M : Cobordism g g)
    (bt : Function.Bijective (firstHomologyMap M.top))
    (bb : Function.Bijective (firstHomologyMap M.bottom))
    (he : firstHomologyMap M.top = firstHomologyMap M.bottom) :
    ∃ N : Cobordism g g, Function.Bijective (firstHomologyMap N.top) ∧
      Function.Bijective (firstHomologyMap N.bottom) ∧
      firstHomologyMap N.top ≠ firstHomologyMap N.bottom := by
  obtain ⟨N, e, ht, hb⟩ := exists_reparametrised M (handleTwist i)
    fun x hx => handleTwist_of_eq_zero i (apply_two_of_rim x.2 hx)
  have et : firstHomologyMap N.top = (firstHomologyMap (e : C(M.carrier, N.carrier))).comp
      ((firstHomologyMap M.top).comp
        (firstHomologyMap (handleTwist i : C(standardSurface g, standardSurface g)))) := by
    rw [show N.top = ((e : C(M.carrier, N.carrier)).comp M.top).comp (handleTwist i : C(standardSurface g, standardSurface g))
      from ContinuousMap.ext fun x => ht x]
    rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  have eb : firstHomologyMap N.bottom = (firstHomologyMap (e : C(M.carrier, N.carrier))).comp
      (firstHomologyMap M.bottom) := by
    rw [show N.bottom = (e : C(M.carrier, N.carrier)).comp M.bottom
      from ContinuousMap.ext fun x => hb x]
    rw [← ModuleCat.hom_comp, ← Functor.map_comp]
    rfl
  have be : Function.Bijective (firstHomologyMap (e : C(M.carrier, N.carrier))) :=
    ConcreteCategory.bijective_of_isIso
      (singularHomologyIsoOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 e).hom
  have bφ : Function.Bijective
      (firstHomologyMap (handleTwist i : C(standardSurface g, standardSurface g))) :=
    ConcreteCategory.bijective_of_isIso
      (singularHomologyIsoOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 (handleTwist i)).hom
  refine ⟨N, ?_, ?_, fun h => HandleTwist.angleMap_moves i ?_⟩
  · rw [et]; exact be.comp (bt.comp bφ)
  · rw [eb]; exact be.comp bb
  · have h1 := LinearMap.congr_fun h (parallelClass i)
    rw [et, eb, ← he] at h1
    exact congrArg _ (bt.1 (be.1 h1))

/-- **The twisted product**: both ends induce isomorphisms in first homology and they differ. -/
theorem exists_twistedProduct {g : ℕ} (i : Fin g) :
    ∃ N : Cobordism g g, Function.Bijective (firstHomologyMap N.top) ∧
      Function.Bijective (firstHomologyMap N.bottom) ∧
      firstHomologyMap N.top ≠ firstHomologyMap N.bottom :=
  have h := Cobordism.firstHomologyMap_identity_ends g
  exists_twisted_of_ends i _ h.1 h.2.1 h.2.2

end FiniteTypeFoundations

end

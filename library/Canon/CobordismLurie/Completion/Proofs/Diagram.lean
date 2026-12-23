import Canon.Bridge.Proofs.HigherCat.Completion.Extension

/-!
# Functors on Segal's category as diagrams

A functor on Segal's category maps isomorphically to the one read off its diagram over finite
pointed sets, and the diagram of a symmetric monoidal `n`-fold Segal space with Kan levels is one.

## Main results

* `CobordismLurie.Completion.toDiagramAndBack`
* `CobordismLurie.Completion.isSymmetricMonoidal_toGammaSpace`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.Bridge

namespace CobordismLurie.Completion

variable {n : ℕ}

/-- A functor on Segal's category maps isomorphically to the one read off its diagram. -/
noncomputable def toDiagramAndBack (S : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    S ⟶ ofGammaSpace (toGammaSpace S) :=
  (NatIso.ofComponents (F := ofGammaSpace (toGammaSpace S)) (G := S)
    (fun m : SegalGamma ↦ toGammaSpaceLevel S m) fun {m k} f ↦ NatTrans.ext (funext fun K ↦ by
      change ((S.map (fromCanonGamma.map (toCanonGamma.map f))).app K ≫
        (S.obj k).map (𝟙 K)) ≫ 𝟙 _ = 𝟙 _ ≫ (S.map f).app K
      rw [fromCanonGamma_map_toCanonGamma, (S.obj k).map_id, Category.comp_id]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)).inv

/-- A symmetric monoidal `n`-fold Segal space with Kan levels, read as a diagram, is one. -/
theorem isSymmetricMonoidal_toGammaSpace {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hS : IsSymmetricMonoidal S) (kS : ∀ m K, SSet.KanComplex ((S.obj m).obj K)) :
    (toGammaSpace S).IsSymmetricMonoidalNFoldSegalSpace := by
  refine ⟨fun m => (canon_isNFoldSegalSpace (hS.1 m) (kS m)).of_levelwise
    (F := (toGammaSpaceLevel S m).inv)
    (fun K => Canon.IsWeakEquivalence.of_isIso ((toGammaSpaceLevel S m).inv.app K))
    fun K => kS m K, fun m k => ?_⟩
  have e : (fun β : Fin m => ((toGammaSpace S).levelMap (Canon.SegalGamma.proj m β)).app k) =
      fun β : Fin m => (S.map (SegalGamma.segalMorphism m β)).app k := funext fun β => by
    rw [← toCanonGamma_map_segalMorphism]
    change (S.map (fromCanonGamma.map (toCanonGamma.map _))).app k ≫
      (S.obj (1 : ℕ)).map (𝟙 k) = _
    rw [fromCanonGamma_map_toCanonGamma, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  refine (isWeakEquivalence_iff _).2 ?_
  rw [Canon.GammaSpace.segalMap, e]
  exact hS.2 m k

end CobordismLurie.Completion

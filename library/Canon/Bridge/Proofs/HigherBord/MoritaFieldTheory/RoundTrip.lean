import Canon.Bridge.Proofs.HigherCat.Completion.Extension
import Canon.Bridge.Proofs.HigherCat.HoMonoidal.Diagram
import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.Monoidal

/-!
# Functors on Segal's category, read as diagrams and back

A functor on Segal's category of finite pointed sets is recovered from the diagram it gives.

## Main definitions

* `HigherBord.fromToGammaSpace`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace HigherBord

variable {n : ℕ}

/-- A functor on Segal's category, read as a diagram and back. -/
noncomputable def fromToGammaSpace (T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) :
    ofGammaSpace (toGammaSpace T) ≅ T :=
  NatIso.ofComponents (fun m : SegalGamma ↦ toGammaSpaceLevel T m)
    fun {m k} f ↦ NatTrans.ext (funext fun K ↦ by
      change ((T.map (fromCanonGamma.map (toCanonGamma.map f))).app K ≫
        (T.obj k).map (𝟙 K)) ≫ 𝟙 _ = 𝟙 _ ≫ (T.map f).app K
      rw [fromCanonGamma_map_toCanonGamma, (T.obj k).map_id, Category.comp_id]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

end HigherBord

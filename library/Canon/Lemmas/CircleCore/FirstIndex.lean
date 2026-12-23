/-
Multi-indices as a first index and the others.
-/
import Canon.HigherCat.NUple
import Canon.Lemmas.CircleCore.Fillers.Indices

/-!
# The first index of a multiple simplicial space

## Main results

* `AdditionalLemmas.CircleCore.isInjectivelyFibrant_curry`: split off the first index of an injectively
  fibrant multiple simplicial space.
-/

universe u

open CategoryTheory Opposite HigherCat
open Published3 (IsInjectivelyFibrant)

namespace AdditionalLemmas.CircleCore

variable {n : ℕ}

/-- A multi-index is a first index and a multi-index. -/
instance isEquivalence_consFunctor : (consFunctor n).IsEquivalence where
  faithful := ⟨fun h => Prod.ext (congrFun h 0) (funext fun i => congrFun h i.succ)⟩
  full := ⟨fun {_ _} g => ⟨Prod.mkHom (g 0) fun i => g i.succ,
    funext (Fin.cases rfl fun _ => rfl)⟩⟩
  essSurj := ⟨fun K => ⟨(K 0, fun i => K i.succ),
    ⟨⟨Fin.cases (𝟙 (K 0)) fun i => 𝟙 (K i.succ), Fin.cases (𝟙 (K 0)) fun i => 𝟙 (K i.succ),
      funext (Fin.cases (Category.comp_id (𝟙 (K 0))) fun i => Category.comp_id (𝟙 (K i.succ))),
      funext (Fin.cases (Category.comp_id (𝟙 (K 0))) fun i => Category.comp_id (𝟙 (K i.succ)))⟩⟩⟩⟩

/-- **Split off the first index** of an injectively fibrant multiple simplicial space. -/
theorem isInjectivelyFibrant_curry {Y : NUpleSimplicialSpace.{u} (n + 1)}
    (hY : IsInjectivelyFibrant Y) : IsInjectivelyFibrant (Functor.uncurry.obj Y.curry) :=
  isInjectivelyFibrant_of_iso (isInjectivelyFibrant_comp hY
    ((prodOpEquiv SimplexCategory).symm.trans (consFunctor n).asEquivalence.op))
    (Functor.currying.counitIso.app _).symm

end AdditionalLemmas.CircleCore

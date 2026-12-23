/-
Arrows between families over the interval.
-/
import Canon.FusionFieldTheory.Proofs.Core.Endpoints

/-!
# Arrows between paths

In a complete fold Segal space the arrows between two paths of objects are, up to equivalence,
those between their values at either end. So evaluation of paths at an end, and every section of
it such as the constant paths, is an equivalence on the homotopy categories of arrows.

## Main results

* `FusionFieldTheory.isEquivalence_hoCat_map_homSpaceMapOfEq_ev`: evaluations at an end.
* `FusionFieldTheory.isEquivalence_hoCat_map_homSpaceMapOfEq_of_comp_ev`: their sections.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

universe u

namespace FusionFieldTheory

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}

/-- Evaluation of paths at an end is an equivalence on arrows. -/
theorem isEquivalence_hoCat_map_homSpaceMapOfEq_ev (hX : IsCompleteNFoldSegal X) (i : Fin 2)
    {γ δ : (pathUple X).Obj} {x y : X.Obj} (hγ : objMap (pathUple.ev X i) γ = x)
    (hδ : objMap (pathUple.ev X i) δ = y) :
    (hoCat.map (homSpaceMapOfEq (pathUple.ev X i) hγ hδ)).IsEquivalence :=
  Core.isEquivalence_map_homSpaceMapOfEq (Core.isCompleteNFoldSegal_pathUple hX) hX
    (fun M => have := hX.2.1 M.unop; isWeakEquivalence_pathSpace_ev (X.obj M) i) hγ hδ

/-- A section of evaluation of paths at an end is an equivalence on arrows. -/
theorem isEquivalence_hoCat_map_homSpaceMapOfEq_of_comp_ev (hX : IsCompleteNFoldSegal X)
    {σ : X ⟶ pathUple X} {i : Fin 2} (hσ : σ ≫ pathUple.ev X i = 𝟙 X) {x y : X.Obj}
    {γ δ : (pathUple X).Obj} (hγ : objMap σ x = γ) (hδ : objMap σ y = δ) :
    (hoCat.map (homSpaceMapOfEq σ hγ hδ)).IsEquivalence :=
  Core.isEquivalence_map_homSpaceMapOfEq hX (Core.isCompleteNFoldSegal_pathUple hX)
    (fun M => by
      have := hX.2.1 M.unop
      refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_pathSpace_ev (X.obj M) i) ?_
      have e : σ.app M ≫ pathSpace.ev (X.obj M) i = 𝟙 _ := congr_app hσ M
      rw [e]
      exact isWeakEquivalence_of_isIso _) hγ hδ

end FusionFieldTheory

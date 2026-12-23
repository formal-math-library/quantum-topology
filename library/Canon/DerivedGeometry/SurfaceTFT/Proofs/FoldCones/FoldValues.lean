import Canon.Lemmas.InfinityCat.Proofs.BaseChangeFold

/-!
# The apex of the values of an edge of modules over the fold

The cone of values on the bar construction of an edge over the fold has as apex the object under
the end of the edge.

## Main results

* `FieldTheoryResults.SurfaceTFT.foldBarCone_toNerve_app_rightVertex`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.SemiInertOver InfinityCat.MarkedPointed

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- An end over `⟨1⟩` of an edge over the fold. -/
theorem chain_end (z : (commutativeModules q) _⦋1⦌)
    (h : CommutativeModuleSimplex.chain z = SSet.yonedaEquiv.symm foldChain.{u}) :
    CommutativeModuleSimplex.chain ((commutativeModules q).map (SimplexCategory.δ 0).op z) =
      SSet.yonedaEquiv.symm (pointChain.{u} 0) := by
  refine SSet.yonedaEquiv.injective ?_
  change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ 0) ≫
    CommutativeModuleSimplex.chain z) = _
  rw [h, ← SSet.yonedaEquiv_naturality]
  refine (congrArg (NFin.{u}.map _) (Equiv.apply_symm_apply _ _)).trans
    (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm)
  exact ComposableArrows.ext₀ rfl

/-- The identity of `⟨1⟩`. -/
def pointTop : SemiInertOver (pointChain.{u} 0) :=
  ⟨{ left := 0, right := FinPtd.of 1, hom := 𝟙 _ }, FinPtd.isSemiInert_id _⟩

/-- The apex of the cone is the object under the end. -/
theorem foldBarCone_toNerve_app_rightVertex (z : (commutativeModules q) _⦋1⦌)
    (h : CommutativeModuleSimplex.chain z = SSet.yonedaEquiv.symm foldChain.{u}) :
    (nerveMap foldBarCone ≫ CommutativeModuleSimplex.toNerve z h).app _
        (NerveCone.rightVertex _ 0 0) =
      (commutativeModules.forget q).app _ ((commutativeModules q).δ 0 z) := by
  have hv : (commutativeModules.forget q).app _ ((commutativeModules q).δ 0 z) =
      (CommutativeModuleSimplex.toNerve _ (chain_end z h)).app (op ⦋0⦌)
        (ComposableArrows.mk₀ pointTop) := by
    refine congrArg ((CommutativeModuleSimplex.map ((commutativeModules q).δ 0 z)).app _)
      (Subtype.ext (Prod.ext (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
        ?_))
    refine (congrArg (semiInertArrows.diagonal.app _)
      ((congrArg SSet.yonedaEquiv (chain_end z h)).trans (Equiv.apply_symm_apply _ _))).trans ?_
    exact ComposableArrows.ext₀ rfl
  refine Eq.trans ?_ hv.symm
  exact (CommutativeModuleSimplex.toNerve_map_app z h (SimplexCategory.δ 0) (chain_end z h)
    (ComposableArrows.mk₀ pointTop) ((nerveMap foldBarCone).app _ (NerveCone.rightVertex _ 0 0))
    (fun _ ↦ rfl) (ComposableArrows.ext₀ rfl)).symm

end FieldTheoryResults.SurfaceTFT

end

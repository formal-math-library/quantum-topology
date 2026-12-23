import Canon.Lemmas.Checks.FunctorSpace.AllDirections
import Canon.Lemmas.Checks.FunctorSpace.Cells

/-!
# The n-uple simplicial space of symmetric monoidal functors is complete

For every functor `A` from Segal's category `Γ` to n-uple simplicial spaces and every functor `B`
from it to complete n-fold Segal spaces, the n-uple simplicial space of symmetric monoidal functors
from `A` to `B` is a complete n-fold Segal space.

Its walking cells are glued from simplices in single directions.  In one direction coherent
transformations into `B` form a complete Segal space for every source when they do for corepresented
ones, and there they are the power of a slice of a value of `B` by a simplex.

## Main results

* `Checks.FunctorSpace.isCompleteNFoldSegal_symmMonoidalFun`
-/

open CategoryTheory Simplicial Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherCat HigherFusion
open FoundationalLemmas.Joyal (isofibrations llp_isofibrations_end₀)

universe u

namespace Checks.FunctorSpace

variable {E : Type} [SmallCategory E] {n : ℕ} {G : E × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}

/-- Coherent transformations into a diagram whose slices in the direction `i` are complete Segal
spaces form a complete Segal space in that direction. -/
theorem isCompleteSegalSpace_directionSpace (hG : ∀ d, SSet.KanComplex (G.obj d)) (i : Fin n)
    (h : ∀ e l, IsCompleteSegalSpace (sliceInclusion i e l ⋙ G))
    (F : E × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) :
    IsCompleteSegalSpace (directionSpace (direction E i) F G) := by
  have hN {F : E × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} :
      HasFibrantRestrictions (directionSpace (direction E i) F G) :=
    hasFibrantRestrictions_directionSpace hG
  have hα {S T : SSet.{u}} (α : S ⟶ T) [Mono α] (hα : isofibrations.llp α) :
      (MorphismProperty.monomorphisms SSet.{u}).rlp
        (shapeSpace.res α (directionSpace (direction E i) F G)) :=
    rlp_directionSpace hG α (fun d => rlp_res_pairShape α
      ((MorphismProperty.arrow_mk_iso_iff _ (resPowerIso _ _ α)).2
        (rlp_res_powerAt hN (isCompleteSegalSpace_sliceSpace hG (h _ _)) _ α hα))) F
  have := SSet.stdSimplex.isTerminalObj₀.mono_from
    (SSet.stdSimplex.δ 1 ≫ SSet.freeInversionInterval.edge.{u})
  exact (isCompleteSegalSpace_iff_rlp hN (isSegalSpace_of_rlp hN (fun d => hN.kanComplex d)
    fun p => hα _ fun _ _ q hq => innerAnodyne_splitShape p q hq.2.2.1.mem)).2
      (hα _ llp_isofibrations_end₀)

/-- The slice of a diagram of n-uple simplicial spaces at an object of the index category is the
slice of the value. -/
def sliceInclusionUncurryIso (B : E ⥤ NUpleSimplicialSpace.{u} n) (i : Fin n) (e : E)
    (l : Fin n → SimplexCategory) :
    sliceInclusion i e l ⋙ Functor.uncurry.obj B ≅ (B.obj e).slice i l :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change (B.map (𝟙 e)).app _ ≫ (B.obj e).map _ = _
    rw [B.map_id]
    exact Category.id_comp _

/-- **The space of symmetric monoidal functors is complete**, whatever the source, when the values
of the target are complete n-fold Segal spaces. -/
theorem isCompleteNFoldSegal_symmMonoidalFun (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hB : ∀ m, IsCompleteNFoldSegal (B.obj m)) :
    IsCompleteNFoldSegal (symmMonoidalFun A B) :=
  have hG : ∀ d, SSet.KanComplex ((Functor.uncurry.obj B).obj d) := fun d => (hB d.1).2.1 d.2.unop
  isCompleteNFoldSegal_coherentHom _ hG (fun i F => isCompleteSegalSpace_directionSpace hG i
    (fun e l => (isCompleteSegalSpace_slice (hB e) i l).of_iso
      (sliceInclusionUncurryIso B i e l).symm) F) _

end Checks.FunctorSpace

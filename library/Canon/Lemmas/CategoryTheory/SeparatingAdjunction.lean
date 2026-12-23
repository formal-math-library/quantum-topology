import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
import Mathlib.CategoryTheory.Generator.Basic

/-!
# Separating classes of objects and adjunctions

A left adjoint takes separating classes of objects to separating classes if the right adjoint
detects isomorphisms and preserves equalizers.
-/

namespace CategoryTheory

open Limits

variable {C D : Type*} [Category* C] [Category* D] [HasEqualizers C] {F : D ⥤ C} {G : C ⥤ D}

/-- A class of objects is separating if it contains the images of a separating class under a left
adjoint whose right adjoint detects isomorphisms and preserves equalizers. -/
theorem Adjunction.isSeparating (adj : F ⊣ G) [G.ReflectsIsomorphisms]
    [PreservesLimitsOfShape WalkingParallelPair G] {P : ObjectProperty D} (hP : P.IsSeparating)
    {Q : ObjectProperty C} (h : ∀ A, P A → Q (F.obj A)) : Q.IsSeparating := fun X Y f g hfg ↦ by
  have : JointlyFaithful fun _ : Unit ↦ G := JointlyReflectIsomorphisms.jointlyFaithful
    ⟨fun φ hφ ↦ have := hφ (); isIso_of_reflects_iso φ G⟩
  refine this.map_injective fun _ ↦ hP _ _ fun A hA t ↦ (adj.homEquiv _ _).symm.injective ?_
  rw [adj.homEquiv_naturality_right_symm, adj.homEquiv_naturality_right_symm, hfg _ (h A hA)]

end CategoryTheory

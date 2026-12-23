import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityConjugate
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.ObjectProperty.ContainsZero

/-!
# Left adjoints to supports from dualities

A duality which preserves a class of objects restricts to a duality of the full subcategory of
that class, and conjugates a right adjoint of its inclusion into a left adjoint. The objects
killed by a functor commuting with dualities are preserved: this turns sections with support on a
closed subset into a left adjoint of the inclusion of the complexes supported there.

## Main results

* `CategoryTheory.exists_duality_fullSubcategory`
* `CategoryTheory.exists_leftAdjoint_ι_of_duality`
* `CategoryTheory.exists_leftAdjoint_kernel_ι_of_duality`
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Limits Opposite

variable {C : Type u₁} [Category.{v₁} C] (D : Cᵒᵖ ⥤ C) (e : 𝟭 C ≅ D.rightOp ⋙ D)
  (P : ObjectProperty C)

include e in
/-- A duality preserving a class of objects restricts to its full subcategory. -/
theorem exists_duality_fullSubcategory (hP : ∀ X, P X → P (D.obj (op X))) :
    ∃ DP : P.FullSubcategoryᵒᵖ ⥤ P.FullSubcategory,
      Nonempty (DP ⋙ P.ι ≅ P.ι.op ⋙ D) ∧ Nonempty (𝟭 _ ≅ DP.rightOp ⋙ DP) := by
  let DP := P.lift (P.ι.op ⋙ D) fun X => hP _ X.unop.property
  refine ⟨DP, ⟨P.liftCompιIso _ _⟩, ⟨NatIso.ofComponents
    (fun X => P.isoMk (e.app X.obj)) fun f => P.hom_ext ?_⟩⟩
  exact e.hom.naturality f.hom

include e in
/-- **A right adjoint of an inclusion becomes a left adjoint under a duality.** -/
theorem exists_leftAdjoint_ι_of_duality (hP : ∀ X, P X → P (D.obj (op X)))
    {Γ : C ⥤ P.FullSubcategory} (adj : P.ι ⊣ Γ) :
    ∃ (L : C ⥤ P.FullSubcategory) (_ : L ⊣ P.ι), ∀ X,
      Nonempty ((L.obj X).obj ≅ D.obj (op (Γ.obj (D.obj (op X))).obj)) := by
  obtain ⟨DP, ⟨ι₁⟩, ⟨eP⟩⟩ := exists_duality_fullSubcategory D e P hP
  let i : DP.rightOp ⋙ P.ι.op ⋙ D ≅ P.ι :=
    NatIso.ofComponents (fun X => D.mapIso (ι₁.app (op X)).op.symm ≪≫
      (e.app X.obj).symm) fun f => by
      have h₁ := congrArg Quiver.Hom.op (ι₁.inv.naturality f.op)
      have h₂ := e.inv.naturality f.hom
      dsimp at h₁ h₂ ⊢
      rw [Category.assoc, ← h₂, ← Category.assoc, ← Category.assoc, ← D.map_comp, ← D.map_comp]
      exact congrArg (fun g => D.map g ≫ _) h₁.symm
  exact ⟨D.rightOp ⋙ Γ.op ⋙ DP, (adj.conjugateByDuality DP D eP e).ofNatIsoRight i,
    fun X => ⟨ι₁.app (op (Γ.obj (D.obj (op X))))⟩⟩

include e in
/-- The objects killed by a functor commuting with dualities: a right adjoint of their inclusion
gives a left adjoint. -/
theorem exists_leftAdjoint_kernel_ι_of_duality {C' : Type u₂} [Category.{v₂} C']
    [HasZeroMorphisms C'] (r : C ⥤ C') (D' : C'ᵒᵖ ⥤ C') [D'.PreservesZeroMorphisms]
    (hr : ∀ X, Nonempty (r.obj (D.obj (op X)) ≅ D'.obj (op (r.obj X))))
    {Γ : C ⥤ r.kernel.FullSubcategory} (adj : r.kernel.ι ⊣ Γ) :
    ∃ (L : C ⥤ r.kernel.FullSubcategory) (_ : L ⊣ r.kernel.ι), ∀ X,
      Nonempty ((L.obj X).obj ≅ D.obj (op (Γ.obj (D.obj (op X))).obj)) :=
  exists_leftAdjoint_ι_of_duality D e r.kernel
    (fun X hX => (D'.map_isZero (IsZero.op hX)).of_iso (hr X).some) adj

end CategoryTheory

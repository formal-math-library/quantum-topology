/-
Endomorphisms of inserted objects as Hamiltonian reductions.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.Hamiltonian
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MomentMap
import Canon.Other.Proofs.Lemmas.Category.HamiltonianReduction
import Canon.Other.Proofs.Lemmas.Category.InternalEnd.Lineator
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MarkedPointEndomorphisms
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Endomorphisms of inserted objects as Hamiltonian reductions

Let the internal morphisms out of `N` preserve colimits.  The endomorphisms of the object inserted
at `N` are the Hamiltonian reduction of the algebras of internal endomorphisms along the moment map
of the action and that of `N`.

* `FactorizationHomology.Bridge.isInvariantAlgebra_end_of_algEquiv`
* `FactorizationHomology.Bridge.exists_isInvariantAlgebra_end_of_algEquiv`: the same for a right
  module category.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open MonoidalRightAction (internalEnd)
open Canon Canon.RightActionEnd

noncomputable section

namespace FactorizationHomology.Bridge

universe w v u u' uE

variable {k : Type w} [CommRing k]
  {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [Preadditive A]
  [Linear k A] [HasCoequalizers A] [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [∀ X : A, (tensorLeft X).IsLeftAdjoint] {E : Type uE} [Category.{v} E]

attribute [local instance] endofunctorMonoidalCategory

variable {act : A ⥤ E ⥤ E} [act.Monoidal] {O : E} {G : E ⥤ A} (adj : act.flip.obj O ⊣ G)
  {L : LoopedAction act}
  (F : BraidedCategory.CoendAlgebra A) (μB : (coendToOther F).toMon ⟶ algebra adj)
  (hA : RightDualFamily.{v} A)
  (hμ : ∀ (V : A) [HasRightDual V],
    (coendToOther F).ι V ≫ μB.hom = transpose adj (L.contraction O V))
  {D : Type*} [Category* D] [Preadditive D] [Linear k D] {X : D}

section Left

variable {M : Type u'} [Category.{v} M] [MonoidalLeftAction A M]
  [Canon.BraidedModuleCategory A M] [Preadditive M] [Linear k M]
  [HasColimitsOfSize.{v, v} M] [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)]
  [∀ X : A, (actionLeft M X).Additive] [∀ X : A, (actionLeft M X).Linear k]
  {N : M} {U : M ⥤ A} (adjN : actionRight A N ⊣ U) [PreservesColimitsOfSize.{v, v} U]
  [U.Additive] [Functor.Linear k U] [∀ c n, IsIso (InternalEnd.tau adjN c n)]
  (ρ : (coendToOther F).toMon ⟶ InternalEnd.alg adjN)
  (hρ : ∀ (V : A) [HasRightDual V],
    ((coendToOther F).ι V ≫ ρ.hom) ⊵ₗ N ≫ InternalEnd.ev adjN N = loopContraction N V)
  (g : End (((loopTensor adj M (coendToOther F).toCoendCowedge μB.hom hA).obj O).obj N) ≃ₐ[k]
    End X)

include hμ hρ g in
/-- An algebra that is the endomorphisms of an inserted object is the Hamiltonian reduction along
the two moment maps. -/
theorem isInvariantAlgebra_end_of_algEquiv : Bimod.IsInvariantAlgebra k (End X)ᵐᵒᵖ μB ρ := by
  obtain ⟨φ, -, hφ⟩ := exists_linearEquiv_end_loopTensor (k := k) adj L hA adjN
    (coendToOther F) μB ρ hμ hρ
  refine isInvariantAlgebra_of_products (g.symm.toLinearEquiv.trans φ) fun x y h => ?_
  have hxy := hφ (g.symm x) (g.symm y)
  rw [← map_mul] at hxy
  exact ⟨fun w => w.unique hxy, fun e => e ▸ hxy⟩

end Left

section Right

variable {M : Type u'} [Category.{v} M] [MonoidalRightAction A M]
  (EM : TensorCat.BraidedModuleCategory A M)

attribute [local instance] leftActionOfRight

variable [I : Canon.BraidedModuleCategory A M] (hI : I = loopsOfRight EM) [Preadditive M]
  [Linear k M] [HasColimitsOfSize.{v, v} M]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (actionRight A m)]
  [∀ X : A, (actionLeft M X).Additive] [∀ X : A, (actionLeft M X).Linear k]
  [∀ m : M, (actionRight A m).Additive] [∀ m : M, (actionRight A m).Linear k]
  [IsFinitelyAccessibleCategory.{v} A]
  (hdual : ∀ x : A, IsFinitelyPresentable.{v} x → Nonempty (HasRightDual x))
  (N : M) [(MonoidalRightAction.actionLeft A N).IsLeftAdjoint]
  [PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft A N).rightAdjoint]
  (g : End (((loopTensor adj M (coendToOther F).toCoendCowedge μB.hom hA).obj O).obj N) ≃ₐ[k]
    End X)

include hI hμ hdual g in
/-- For a braided right module category an algebra that is the endomorphisms of an inserted object
is the Hamiltonian reduction along the moment map of the action and that of the object. -/
theorem exists_isInvariantAlgebra_end_of_algEquiv :
    ∃ ρ : F.toMon ⟶ Mon.braidedOpposite (internalEnd N),
      (∀ ρ' : F.toMon ⟶ Mon.braidedOpposite (internalEnd N),
          MonoidalRightAction.IsMomentMap F N EM.aut ρ'.hom ↔ ρ' = ρ) ∧
        Bimod.IsInvariantAlgebra k (End X)ᵐᵒᵖ μB ρ := by
  subst hI
  let := loopsOfRight EM
  have : ∀ Y : A, PreservesColimitsOfSize.{v, v} (tensorLeft Y) := fun Y =>
    (Adjunction.ofIsLeftAdjoint (tensorLeft Y)).leftAdjoint_preservesColimits
  have (Y : A) : PreservesColimitsOfSize.{v, v} (tensorRight Y) :=
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)
  have hU : (MonoidalRightAction.actionLeft A N).rightAdjoint.Additive :=
    (adjunctionOfRight N).right_adjoint_additive
  have : (MonoidalRightAction.actionLeft A N).rightAdjoint.Linear k :=
    (Functor.linear_iff k _).2 fun Y r => ((adjunctionOfRight N).homEquiv _ _).symm.injective <| by
      rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Adjunction.counit_naturality,
        Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Linear.smul_comp,
        Category.comp_id, Category.id_comp]
  have (c : A) (n : M) : IsIso (InternalEnd.tau (adjunctionOfRight N) c n) :=
    InternalEnd.isIso_tau_of_isFinitelyPresentable (adjunctionOfRight N) hdual c n
  obtain ⟨ρ₀, hρ₀⟩ := exists_forall_isMomentMap_iff EM N F
  obtain ⟨ρ, -, hρ⟩ :=
    InternalEnd.exists_momentMap (adjunctionOfRight (A := A) N) (coendToOther F)
  have h := isInvariantAlgebra_end_of_algEquiv adj F μB hA hμ (adjunctionOfRight N) ρ hρ g
  have hρ' : ρ ≫ (algIsoBraidedOpposite N).hom = ρ₀ := (hρ₀ _).1 ((isMomentMap_iff EM N F _).2
    fun V _ => by
      rw [hom_comp_algIsoBraidedOpposite]
      exact hρ V)
  exact ⟨ρ₀, hρ₀, isInvariantAlgebra_of_iso (Iso.refl _) (algIsoBraidedOpposite N)
    (Category.comp_id _) hρ' h⟩

end Right

end FactorizationHomology.Bridge

end

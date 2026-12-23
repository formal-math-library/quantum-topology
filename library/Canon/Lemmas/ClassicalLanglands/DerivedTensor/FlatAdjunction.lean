import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveAdjunction
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Derived
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkFlat
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorAcyclic
import Canon.Lemmas.ClassicalLanglands.SixOperations.BoundedAboveComparison
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.StalkExact

/-!
# Bimodules flat from the right

If at every point the stalk of `T` is flat over the stalk of the ring acting from the right, then
on bounded above objects the derived tensor product is the exact functor `M ↦ T ⊗ M`, and it is
left adjoint to the derived functor of `Hom(T, -)`.

## Main results

* `ClassicalLanglands.RelativeBimodule.derivedTensorIsoOfFlat`
* `ClassicalLanglands.RelativeBimodule.derivedSheafTensorAdjunction`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe w w' u

namespace ClassicalLanglands.RelativeBimodule

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (T : RelativeBimodule f S.obj R.obj)

variable {T} (hT : T.IsStalkFlat)

include hT

section Derived

variable {k : Type u} [Field k] (α : constRing Y k ⟶ R.obj)

/-- The augmentation is a quasi-isomorphism on every complex bounded above. -/
theorem IsStalkFlat.quasiIso_tensorComplexAugmentation_app
    (K : CochainComplex (SheafOfModules.{u} R) ℤ) {b : ℤ} (hK : ∀ p, b < p → IsZero (K.X p)) :
    QuasiIso ((tensorComplexAugmentation α T).app K) :=
  RelativeBimodule.quasiIso_tensorComplexAugmentation_app α T K hK fun _ =>
    (quasiIso_tensorResolutionAugmentation_iff α T _).2 fun x =>
      T.isTorAcyclicAt_of_injective (hT x) _

/-- The augmentation is a quasi-isomorphism on every complex in degrees `≤ n` for some `n`. -/
theorem IsStalkFlat.quasiIso_tensorComplexAugmentation_of_isStrictlyLE
    (K : CochainComplex (SheafOfModules.{u} R) ℤ) (hK : ∃ n, K.IsStrictlyLE n) :
    QuasiIso ((tensorComplexAugmentation α T).app K) :=
  hK.elim fun n _ => hT.quasiIso_tensorComplexAugmentation_app α K (b := n) fun p hp =>
    K.isZero_of_isStrictlyLE n p hp

variable [HasDerivedCategory.{w'} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w} (SheafOfModules.{u} S)]
  [PreservesFiniteLimits T.sheafTensorOnSheaves] [PreservesFiniteColimits T.sheafTensorOnSheaves]

/-- On bounded above objects the derived tensor product is the exact tensor product. -/
def IsStalkFlat.derivedTensorIsoOfFlat :
    (DerivedCategory.TStructure.t (C := SheafOfModules.{u} R)).minus.ι ⋙ derivedTensor α T ≅
      (DerivedCategory.TStructure.t (C := SheafOfModules.{u} R)).minus.ι ⋙
        T.sheafTensorOnSheaves.mapDerivedCategory :=
  DerivedCategory.minusIsoOfQuasiIso (derivedTensorFactors α T)
    T.sheafTensorOnSheaves.mapDerivedCategoryFactors (tensorComplexAugmentation α T)
    (hT.quasiIso_tensorComplexAugmentation_of_isStrictlyLE α)

omit hT in
/-- The exact tensor product is left adjoint to the derived functor of `Hom(T, -)`. -/
def derivedSheafTensorAdjunction :
    T.sheafTensorOnSheaves.mapDerivedCategory ⊣
      haveI := SheafOfModules.isGrothendieckAbelian S
      haveI := DerivedCategory.isLeftAdjoint_Qh (A := SheafOfModules.{u} S) fun K =>
        (CochainComplex.exists_functorial_kInjective_resolution.{u}
          (SheafOfModules.{u} S)).elim fun I h => h.elim fun η hη =>
            ⟨I.obj K, η.app K, (hη K).2.2.1, (hη K).2.1⟩
      DerivedCategory.kInjectiveDerived T.sheafHom :=
  haveI := SheafOfModules.isGrothendieckAbelian S
  haveI := DerivedCategory.isLeftAdjoint_Qh (A := SheafOfModules.{u} S) fun K =>
    (CochainComplex.exists_functorial_kInjective_resolution.{u}
      (SheafOfModules.{u} S)).elim fun I h => h.elim fun η hη =>
        ⟨I.obj K, η.app K, (hη K).2.2.1, (hη K).2.1⟩
  Adjunction.mapDerivedCategory (F := T.sheafTensorOnSheaves) (G := T.sheafHom)
    T.sheafTensorAdjunction

end Derived

end ClassicalLanglands.RelativeBimodule

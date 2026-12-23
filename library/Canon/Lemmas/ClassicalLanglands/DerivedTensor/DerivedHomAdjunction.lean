import Canon.Lemmas.ClassicalLanglands.DerivedTensor.AcyclicAdjunction
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Derived
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.DerivedHom
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.InducedComplex

/-!
# Derived homomorphisms and the derived tensor product

Over a field acting centrally, the augmentation `T ⊗^L K ⟶ T ⊗ K` gives a natural map
`T ⊗^L RHom_S(T, N) ⟶ N`, and composing with it identifies the maps `K ⟶ RHom_S(T, N)` with the
maps `T ⊗^L K ⟶ N` for every `K` that is cohomologically bounded above.

## Main results

* `ClassicalLanglands.RelativeBimodule.derivedHomCounit`
* `ClassicalLanglands.RelativeBimodule.bijective_map_comp_derivedHomCounit`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe w w' u

namespace ClassicalLanglands.RelativeBimodule

variable {X Y : TopCat.{u}} {k : Type u} [Field k] {f : X ⟶ Y}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (α : constRing Y k ⟶ R.obj)
  (T : RelativeBimodule f S.obj R.obj)
  [HasDerivedCategory.{w'} (SheafOfModules.{u} R)] [HasDerivedCategory.{w} (SheafOfModules.{u} S)]

/-- The natural map `T ⊗^L RHom_S(T, N) ⟶ N`: the augmentation, then evaluation. -/
def derivedHomCounit : T.derivedHom ⋙ derivedTensor α T ⟶ 𝟭 _ :=
  Functor.whiskerLeft (DerivedCategory.Qh (C := SheafOfModules.{u} S)).rightAdjoint
      (T.sheafTensorHomAdjunction.homotopyEval (tensorComplexAugmentation α T)
        (derivedTensorFactors α T)) ≫
    (Adjunction.ofIsLeftAdjoint (DerivedCategory.Qh (C := SheafOfModules.{u} S))).counit

/-- The adjunction at a complex in degrees `≤ b`. -/
theorem bijective_map_comp_derivedHomCounit_Q (K : CochainComplex (SheafOfModules.{u} R) ℤ)
    (b : ℤ) [K.IsStrictlyLE b] (N : DerivedCategory (SheafOfModules.{u} S)) :
    Function.Bijective (fun g : DerivedCategory.Q.obj K ⟶ T.derivedHom.obj N =>
      (derivedTensor α T).map g ≫ (derivedHomCounit α T).app N) := by
  have := SheafOfModules.isGrothendieckAbelian S
  obtain ⟨J, η, hJ⟩ :=
    CochainComplex.exists_functorial_kInjective_resolution.{u} (SheafOfModules.{u} S)
  exact T.sheafTensorHomAdjunction.bijective_map_comp_homotopyEval (tensorComplexAugmentation α T)
    (derivedTensorFactors α T)
    (sheafResolutionAugmentation α ≫ (Functor.mapHomologicalComplexIdIso _ _).hom) (b := b)
    (fun L _ => by
      have := quasiIso_sheafResolutionAugmentation_app α L
        fun p hp => L.isZero_of_isStrictlyLE b p hp
      rw [NatTrans.comp_app]
      infer_instance)
    (fun s _ => quasiIso_sheafTensor_sheafResolution_map α T s)
    (fun L => ⟨J.obj L, η.app L, (hJ L).2.2.1, (hJ L).2.1⟩)
    (quasiIso_tensorComplexAugmentation_app_sheafResolution α T K
      fun p hp => K.isZero_of_isStrictlyLE b p hp) N

/-- **Derived adjunction**: composing with the counit identifies the maps `K ⟶ RHom_S(T, N)` with
the maps `T ⊗^L K ⟶ N`, for `K` cohomologically bounded above. -/
theorem bijective_map_comp_derivedHomCounit (K : DerivedCategory (SheafOfModules.{u} R)) (b : ℤ)
    [K.IsLE b] (N : DerivedCategory (SheafOfModules.{u} S)) :
    Function.Bijective (fun g : K ⟶ T.derivedHom.obj N =>
      (derivedTensor α T).map g ≫ (derivedHomCounit α T).app N) := by
  obtain ⟨K', _, ⟨e⟩⟩ := K.exists_iso_Q_obj_of_isLE b
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp
    (((((derivedTensor α T).mapIso e).symm.homFromEquiv (Z := N)).bijective.comp
      (bijective_map_comp_derivedHomCounit_Q α T K' b N)).comp
        (e.homFromEquiv (Z := T.derivedHom.obj N)).bijective)
  change (derivedTensor α T).map e.hom ≫ (derivedTensor α T).map (e.inv ≫ g) ≫
    (derivedHomCounit α T).app N = _
  rw [← Functor.map_comp_assoc, e.hom_inv_id_assoc]

end ClassicalLanglands.RelativeBimodule

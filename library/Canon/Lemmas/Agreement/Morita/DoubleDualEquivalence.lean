/-
The canonical functor to the double dual is an equivalence.
-/
import Canon.Agreement.Morita.DoubleDual.Monoidal
import Canon.CategoryTheory.Monoidal.Action.Indecomposable
import Canon.Lemmas.Agreement.Morita.DoubleCommutant
import Canon.Lemmas.TensorCat.DoubleCentralizer.Equivalence
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.TensorCat.Functor

/-!
# The canonical functor to the double dual is an equivalence

* `RefAgreement.isEquivalence_canonicalFunctor`: the canonical functor is an equivalence as soon
  as the unit of some internal endomorphism object has a retraction.
* `RefAgreement.isTensorFunctor_and_isEquivalence_canonicalFunctor`: for a fusion category and an
  indecomposable semisimple module category it is a tensor functor and an equivalence.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open TensorCat

noncomputable section

namespace RefAgreement

section Equivalence

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C] [RigidCategory C] [IsIdempotentComplete C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [ActionLinear k C M] [IsLocallyFinite k M] [TensorCat.IsSemisimple M]
  {m : M} (ih : ∀ p : M, InternalHom C m p) {u' : (ih m).obj ⟶ 𝟙_ C}
  (hu : (ih m).unit ≫ u' = 𝟙 _)

include hu in
/-- **The double dual theorem for one generator.** If the unit `𝟙_ C ⟶ Hom(m, m)` has a
retraction, the canonical functor to the double dual is faithful, full and essentially
surjective. -/
theorem isEquivalence_canonicalFunctor : (canonicalFunctor k C M).1.IsEquivalence :=
  letI := evaluationAction k C M
  haveI := actionLinear_evaluationAction k C M
  have : (canonicalFunctor k C M).1.Faithful := ⟨fun {X Y f g} h =>
    DoubleCentralizer.hom_ext ih hu fun n =>
      congrArg (fun t => (ModuleEnd.natTrans t).app n) h⟩
  have : (canonicalFunctor k C M).1.Full := by
    refine ⟨fun {X Y} f => ?_⟩
    obtain ⟨φ, hφ⟩ := DoubleCentralizer.exists_eq_actionHomLeft (k := k) ih hu
      (fun n => (ModuleEnd.natTrans f).app n)
      (fun g => (ModuleEnd.natTrans f).naturality g)
      (fun H n => ModuleEnd.natTrans_μₗ f H n)
    exact ⟨φ, ModuleEnd.hom_ext hφ⟩
  have : (canonicalFunctor k C M).1.EssSurj := by
    refine ⟨fun G => ?_⟩
    let G' : ModuleEnd k (ModuleEnd k C M) M := G
    obtain ⟨Z, ψ, hψn, hψH⟩ := Morita.exists_action_iso (k := k) ih hu G'.toFunctor
      (fun H n => μₗIso G'.toFunctor H n)
      (fun H _ _ g => μₗ_naturality_right G'.toFunctor H g)
      (fun f n => μₗ_naturality_left G'.toFunctor f n)
      (fun H H' n => by
        have h := μₗ_associativity G'.toFunctor H H' n
        have e1 : G'.toFunctor.map (αₗ H H' n).hom = 𝟙 _ := G'.toFunctor.map_id _
        rw [e1] at h
        exact ((Category.comp_id _).symm.trans h).trans (Category.id_comp _))
    refine ⟨Z, ⟨ModuleEnd.isoMk (NatIso.ofComponents ψ (fun g => hψn g)) fun H n => ?_⟩⟩
    change μₗ H.toFunctor Z n ≫ H.toFunctor.map (ψ n).hom =
      (ψ (H.toFunctor.obj n)).hom ≫ δₗ G'.toFunctor H n
    rw [← cancel_mono (μₗIso G'.toFunctor H n).hom]
    simp only [Category.assoc]
    erw [hψH H n, δₗ_comp_μₗ, Category.comp_id, μₗ_comp_δₗ_assoc]
  { }

end Equivalence

/-- For a fusion category and an indecomposable semisimple module category the canonical functor
to the double dual is a tensor functor and an equivalence. -/
theorem isTensorFunctor_and_isEquivalence_canonicalFunctor (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
    (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
    [IsSemisimple M] [MonoidalLeftAction C M] [ActionLinear k C M]
    (hM : IsIndecomposableModuleCategory C M) :
    IsTensorFunctor k (canonicalFunctor k C M).1 ∧ (canonicalFunctor k C M).1.IsEquivalence := by
  let _ := evaluationAction k C M
  have := actionLinear_evaluationAction k C M
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have : IsIdempotentComplete C := by
    let _ := IsLocallyFinite.toAbelian k C
    infer_instance
  obtain ⟨m, hm⟩ := not_forall.1 hM.1
  have ih : ∀ p : M, InternalHom C m p := fun p => (nonempty_internalHom k m p).some
  obtain ⟨u', hu⟩ := DoubleCentralizer.exists_retraction_unit k hm ih
  have he : (canonicalFunctor k C M).1.IsEquivalence := isEquivalence_canonicalFunctor k ih hu
  have : (canonicalFunctor k C M).1.Additive := ⟨fun {X Y f g} =>
    ModuleEnd.hom_ext fun n => ActionLinear.add_actionHomLeft (k := k) f g n⟩
  have : (canonicalFunctor k C M).1.Linear k := ⟨fun {X Y} f r =>
    ModuleEnd.hom_ext fun n => ActionLinear.smul_actionHomLeft r f n⟩
  exact ⟨IsTensorFunctor.of_isEquivalence _, he⟩

end RefAgreement

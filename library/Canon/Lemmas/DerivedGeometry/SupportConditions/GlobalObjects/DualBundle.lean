import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelBundle
import Canon.Lemmas.RingTheory.BaseChangeMapDual
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Ideal.Cotangent

/-!
# Duals of bundles on a nerve

The forms on the values of a cartesian module over a nerve at nonempty sets make a module paired
with it by evaluation.  When the value at the point is finitely generated projective, so are all
these values, and the module of forms is cartesian.  For the conormal bundle of levels this holds
when the kernel of the retraction at the point is finitely generated with projective conormal
module.

## Main definitions and results

* `DerivedGeometry.SupportConditions.NerveModule.dualBundle`, with `dualPairing`;
* `DerivedGeometry.SupportConditions.NerveModule.isCartesian_dualBundle`;
* `DerivedGeometry.SupportConditions.finite_projective_conormalBundle_point`.
-/

universe u

open CategoryTheory FintypeCat Opposite TensorProduct
open DerivedGeometry.tuplePower (Index SmallIndex singleton)

noncomputable section

namespace DerivedGeometry.SupportConditions

namespace NerveModule

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}}

/-- **Finite projectivity spreads from the point** along a cartesian module. -/
theorem IsCartesian.finite_projective {W : NerveModule U} (hW : IsCartesian W)
    [Module.Finite (U.obj point) ((eval U point).obj W)]
    [Module.Projective (U.obj point) ((eval U point).obj W)] {S : FintypeCat.{0}}
    (hS : Nonempty S) :
    Module.Finite (U.obj S) ((eval U S).obj W) ∧ Module.Projective (U.obj S) ((eval U S).obj W) :=
  let ⟨s⟩ := hS
  (hW.isBaseChangeMap_transition (vertex s) ⟨PUnit.unit⟩).finite_projective

/-- The values of the dual: the forms at a nonempty set, nothing at the empty one. -/
abbrev DualValue (W : NerveModule U) (S : FintypeCat.{0}) : Type u :=
  PLift (Nonempty S) → Module.Dual (U.obj S) ((eval U S).obj W)

variable (W : NerveModule U) (hW : IsCartesian W) {S T : FintypeCat.{0}}

open Classical in
/-- The transition maps of the forms: extension by base change. -/
def dualTransition (f : S ⟶ T) : DualValue W S →+ DualValue W T where
  toFun x _ :=
    if hS : Nonempty S then (hW.isBaseChangeMap_transition f hS).dualMap (x ⟨hS⟩) else 0
  map_zero' := funext fun _ => by
    dsimp only [Pi.zero_apply]
    split_ifs <;> simp
  map_add' x y := funext fun _ => by
    dsimp only [Pi.add_apply]
    split_ifs <;> simp

theorem dualTransition_apply (f : S ⟶ T) (x : DualValue W S) (hS : Nonempty S)
    (hT : PLift (Nonempty T)) :
    dualTransition W hW f x hT = (hW.isBaseChangeMap_transition f hS).dualMap (x ⟨hS⟩) :=
  dif_pos hS

theorem dualTransition_of_not_nonempty (f : S ⟶ T) (x : DualValue W S) (hS : ¬Nonempty S)
    (hT : PLift (Nonempty T)) : dualTransition W hW f x hT = 0 :=
  dif_neg hS

/-- An extended form on the transition of an element. -/
theorem dualTransition_transition (f : S ⟶ T) (x : DualValue W S) (hS : Nonempty S)
    (hT : PLift (Nonempty T)) (z : (eval U S).obj W) :
    dualTransition W hW f x hT (transition W f z) = U.map f (x ⟨hS⟩ z) := by
  rw [dualTransition_apply W hW f x hS hT, RingHom.IsBaseChangeMap.dualMap_apply]

/-- The transition maps are semilinear. -/
theorem dualTransition_smul (f : S ⟶ T) (r : U.obj S) (x : DualValue W S) :
    dualTransition W hW f (r • x) = U.map f r • dualTransition W hW f x :=
  funext fun hT => by
    rw [Pi.smul_apply]
    by_cases hS : Nonempty S
    · rw [dualTransition_apply W hW f _ hS, dualTransition_apply W hW f x hS, Pi.smul_apply,
        RingHom.IsBaseChangeMap.dualMap_smul]
    · rw [dualTransition_of_not_nonempty W hW f _ hS, dualTransition_of_not_nonempty W hW f x hS,
        smul_zero]

/-- The forms as a functor to abelian groups. -/
def dualFunctor : FintypeCat.{0} ⥤ AddCommGrpCat.{u} where
  obj S := AddCommGrpCat.of (DualValue W S)
  map f := AddCommGrpCat.ofHom (dualTransition W hW f)
  map_id S := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => funext fun ⟨hS⟩ => by
    refine (hW.isBaseChangeMap_transition (𝟙 S) hS).hom_ext fun z => ?_
    refine (dualTransition_transition W hW (𝟙 S) x hS ⟨hS⟩ z).trans ?_
    rw [transition_id_apply, U.map_id]
    rfl)
  map_comp {S T R} f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => funext fun ⟨hR⟩ => by
    show dualTransition W hW (f ≫ g) x ⟨hR⟩ =
      dualTransition W hW g (dualTransition W hW f x) ⟨hR⟩
    by_cases hS : Nonempty S
    · refine (hW.isBaseChangeMap_transition (f ≫ g) hS).hom_ext fun z => ?_
      rw [dualTransition_transition W hW (f ≫ g) x hS, transition_comp_apply,
        dualTransition_transition W hW g _ (hS.map f),
        dualTransition_transition W hW f x hS ⟨hS.map f⟩, U.map_comp, CommRingCat.comp_apply]
    · rw [dualTransition_of_not_nonempty W hW (f ≫ g) x hS]
      by_cases hT : Nonempty T
      · rw [dualTransition_apply W hW g _ hT, dualTransition_of_not_nonempty W hW f x hS,
          map_zero]
      · rw [dualTransition_of_not_nonempty W hW g _ hT])

/-- **The dual of a cartesian module over the nerve.** -/
def dualBundle : NerveModule U :=
  @PresheafOfModules.ofPresheaf FintypeCat.{0}ᵒᵖ _
    (ringPresheaf U ⋙ forget₂ CommRingCat RingCat)
    (unopUnop _ ⋙ dualFunctor W hW)
    (fun X => inferInstanceAs (Module (U.obj X.unop.unop) (DualValue W X.unop.unop)))
    (fun _ _ f r x => dualTransition_smul W hW f.unop.unop r x)

/-- The forms at a nonempty set are the value of the dual. -/
def dualEquiv (S : FintypeCat.{0}) (hS : Nonempty S) :
    Module.Dual (U.obj S) ((eval U S).obj W) ≃ₗ[U.obj S] (eval U S).obj (dualBundle W hW) where
  toFun g := (fun _ => g : DualValue W S)
  invFun x := (x : DualValue W S) ⟨hS⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dualEquiv_transition (f : S ⟶ T) (hS : Nonempty S) (hT : Nonempty T)
    (g : Module.Dual (U.obj S) ((eval U S).obj W)) :
    transition (dualBundle W hW) f (dualEquiv W hW S hS g) =
      dualEquiv W hW T hT ((hW.isBaseChangeMap_transition f hS).dualMap g) :=
  funext fun h => dualTransition_apply W hW f (fun _ => g) hS h

/-- **A module is paired with its dual by evaluation.** -/
def dualPairing : Pairing W (dualBundle W hW) where
  app S hS := LinearMap.flip (dualEquiv W hW S hS).symm.toLinearMap
  app_transition {S _} f hS hT x e :=
    dualTransition_transition W hW f (e : DualValue W S) hS ⟨hT⟩ x

theorem dualPairing_app_apply (hS : Nonempty S) (x : (eval U S).obj W)
    (g : Module.Dual (U.obj S) ((eval U S).obj W)) :
    (dualPairing W hW).app S hS x (dualEquiv W hW S hS g) = g x :=
  rfl

variable [Module.Finite (U.obj point) ((eval U point).obj W)]
  [Module.Projective (U.obj point) ((eval U point).obj W)]

/-- **The values of the dual at nonempty sets are finitely generated projective.** -/
theorem finite_projective_dualBundle (hS : Nonempty S) :
    Module.Finite (U.obj S) ((eval U S).obj (dualBundle W hW)) ∧
      Module.Projective (U.obj S) ((eval U S).obj (dualBundle W hW)) :=
  have := (hW.finite_projective hS).1
  have := (hW.finite_projective hS).2
  ⟨Module.Finite.equiv (dualEquiv W hW S hS), Module.Projective.of_equiv (dualEquiv W hW S hS)⟩

/-- **The dual is cartesian** when the value at the point is finitely generated projective. -/
theorem isCartesian_dualBundle : IsCartesian (dualBundle W hW) :=
  isCartesian_of_isBaseChangeMap _ fun S s =>
    (hW.isBaseChangeMap_transition (vertex s) ⟨PUnit.unit⟩).isBaseChangeMap_dualMap.of_addEquiv
      (RingEquiv.refl _) (RingEquiv.refl _) (fun _ => rfl)
      (dualEquiv W hW point ⟨PUnit.unit⟩).toAddEquiv (dualEquiv W hW S ⟨s⟩).toAddEquiv
      (map_smul (dualEquiv W hW point ⟨PUnit.unit⟩)) (map_smul (dualEquiv W hW S ⟨s⟩))
      (dualEquiv_transition W hW (vertex s) ⟨PUnit.unit⟩ ⟨s⟩)

end NerveModule

section Conormal

variable {k A B C : Type u} [CommRing k] [CommRing A] [CommRing B] [CommRing C] [Algebra k A]
  [Algebra k B] [Algebra k C] (ε : B →ₐ[k] A) (γ : B →ₐ[k] C)

/-- **The conormal module is finitely generated projective** when the kernel is finitely generated
with projective cotangent module. -/
theorem finite_projective_conormal (hfg : (RingHom.ker ε).FG)
    [Module.Projective (B ⧸ RingHom.ker ε) (RingHom.ker ε).Cotangent] :
    Module.Finite (ClassicalFibre ε γ) (Conormal ε γ) ∧
      Module.Projective (ClassicalFibre ε γ) (Conormal ε γ) := by
  let I := RingHom.ker ε
  have : Module.Finite B I := ⟨(Submodule.fg_top _).2 hfg⟩
  refine ⟨inferInstance, ?_⟩
  let : Algebra (B ⧸ I) (ClassicalFibre ε γ) :=
    (Ideal.Quotient.lift I (algebraMap B (ClassicalFibre ε γ)) fun b hb => by
      rw [ClassicalFibre.algebraMap_eq_of_eq ε γ (b' := 0) (by rw [RingHom.mem_ker.1 hb, map_zero]),
        map_zero]).toAlgebra
  have : IsScalarTower B (B ⧸ I) (ClassicalFibre ε γ) := .of_algebraMap_eq fun _ => rfl
  let e : (B ⧸ I) ⊗[B] I ≃ₗ[B ⧸ I] (I ⧸ (I • ⊤ : Submodule B I)) :=
    (quotTensorEquivQuotSMul I I).extendScalarsOfSurjective Ideal.Quotient.mk_surjective
  have : Module.Projective (B ⧸ I) (I ⧸ (I • ⊤ : Submodule B I)) :=
    inferInstanceAs (Module.Projective (B ⧸ I) I.Cotangent)
  have : Module.Projective (B ⧸ I) ((B ⧸ I) ⊗[B] I) := .of_equiv e.symm
  exact .of_equiv (AlgebraTensorModule.cancelBaseChange B (B ⧸ I) (ClassicalFibre ε γ)
    (ClassicalFibre ε γ) I)

end Conormal

section Bundle

variable {k : Type u} [CommRing k] {FA FB FC : SmallIndex.{u} ⥤ CommAlgCat.{u} k}
  (ε : FB ⟶ FA) (γ : FB ⟶ FC)

/-- **The conormal bundle is finitely generated projective at the point.** -/
theorem finite_projective_conormalBundle_point (hfg : (RingHom.ker (ε.app singleton).hom).FG)
    [Module.Projective (FB.obj singleton ⧸ RingHom.ker (ε.app singleton).hom)
      (RingHom.ker (ε.app singleton).hom).Cotangent] :
    Module.Finite ((fibreNerve ε γ).obj point)
        ((NerveModule.eval (fibreNerve ε γ) point).obj (conormalBundle ε γ)) ∧
      Module.Projective ((fibreNerve ε γ).obj point)
        ((NerveModule.eval (fibreNerve ε γ) point).obj (conormalBundle ε γ)) := by
  let R := ClassicalFibre (ε.app singleton).hom (γ.app singleton).hom
  let N := Conormal (ε.app singleton).hom (γ.app singleton).hom
  have := (finite_projective_conormal (ε.app singleton).hom (γ.app singleton).hom hfg).1
  have := (finite_projective_conormal (ε.app singleton).hom (γ.app singleton).hom hfg).2
  have h : (RingHom.id R).IsBaseChangeMap (AddMonoidHom.id N) :=
    ⟨fun _ _ => rfl, fun P _ _ v hv =>
      ⟨{ v with map_smul' := hv }, fun _ => rfl, fun _ hw => LinearMap.ext hw⟩⟩
  let e : R ≃+* (fibreNerve ε γ).obj point :=
    (levelNerveIso (fibreDiagram ε γ)
      (AsSmall.down.obj singleton.{u})).commRingCatIsoToRingEquiv.symm
  let v : N ≃+ (NerveModule.eval (fibreNerve ε γ) point).obj (conormalBundle ε γ) :=
    bundleEquiv ε γ singleton
  have hv : e.toRingHom.IsBaseChangeMap v.toAddMonoidHom :=
    h.of_addEquiv (RingEquiv.refl R) e (fun _ => rfl) (AddEquiv.refl N) v (fun _ _ => rfl)
      (bundleEquiv_smul ε γ singleton) fun _ => rfl
  exact hv.finite_projective

end Bundle

end DerivedGeometry.SupportConditions

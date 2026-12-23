/-
The compact endofunctors of the identity of a braided fusion category, restricted to vector spaces.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.UnitCells
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.Export.Category.IndCompletionCompact
import Canon.Lemmas.FurtherProofs.TVRT.Fibonacci.CompactEnd
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.RegularEndEquiv

/-!
# Endofunctors of a central algebra are translations

Let `C` be a braided tensor category with a central structure whose half-braidings are the inverses
of the braiding, and let every object be a value of the central functor. A centred endofunctor of
the regular bimodule category of `C` is tensoring with an object, with the braiding of `C`. This
applies to the identity of a braided tensor category `W`, restricted to vector spaces on one side.

* `FurtherProofs.TVRT.Translation.functor`: tensoring with the objects of `C`.
* `FurtherProofs.TVRT.Translation.nonempty_iso`: every centred endofunctor is of this form.
* `FurtherProofs.TVRT.exists_compactEnd_point`: if `W` is the ind-completion of `A`, then the
  compact endofunctors are the objects of `A`.
-/

open CategoryTheory Limits MonoidalCategory PrTensor TensorCat
open BraidedDualizability.Objects Canon.Bridge.PrTensorCells
open Functor.OplaxLeftLinear Functor.OplaxRightLinear

universe u

noncomputable section

namespace FurtherProofs.TVRT

variable {k : Type u} [Field k]

namespace Translation

/-- The half-braiding of a bimodule endofunctor that commutes with the half-braiding `b`. -/
theorem halfBraidingOfEnd_eq {A : Type*} [Category A] [MonoidalCategory A] [Preadditive A]
    [Linear k A] (F : BimoduleFunctor k A A A A) {P : A} (b : HalfBraiding P)
    (h : F.toFunctor.map (b.β (𝟙_ A)).hom ≫ δᵣ F.toFunctor (𝟙_ A) P =
      δₗ F.toFunctor P (𝟙_ A) ≫ (b.β (F.toFunctor.obj (𝟙_ A))).hom) :
    ((RegularEnd.halfBraidingOfEnd F).β P).hom = (b.β (F.toFunctor.obj (𝟙_ A))).inv := by
  change (RegularEnd.rightIso F P).inv ≫ (RegularEnd.leftIso F P).hom = _
  rw [Iso.inv_comp_eq, Iso.eq_comp_inv, RegularEnd.leftIso_hom, RegularEnd.rightIso_hom,
    Category.assoc]
  refine (congrArg _ h.symm).trans ?_
  rw [halfBraiding_unit_hom, ← Functor.map_comp_assoc, Iso.inv_hom_id_assoc]

/-- The braiding with a product whose first factor `s` has trivial double braiding. -/
theorem braiding_tensor_eq {A : Type*} [Category A] [MonoidalCategory A] [BraidedCategory A]
    {s x : A} (b : A) (h : (β_ s x).hom ≫ (β_ x s).hom = 𝟙 _) :
    (β_ x (s ⊗ b)).hom = (α_ s b x ≪≫ whiskerLeftIso s (β_ x b).symm ≪≫ (α_ s x b).symm ≪≫
      whiskerRightIso (β_ s x) b ≪≫ α_ x s b).inv := by
  simp [(Iso.hom_comp_eq_id (β_ s x)).1 h]

variable {X Y : BrTensCat k}

/-- The tensor product of a central algebra is additive. -/
theorem monoidalPreadditive_carrier (C : CentralAlg X Y) : MonoidalPreadditive C.carrier :=
  C.toTensCat.isPrTensor.monoidalPreadditiveB

/-- Tensoring with an object of a central algebra preserves finite colimits. -/
theorem preservesFiniteColimits_tensorLeft (C : CentralAlg X Y) (x : C.carrier) :
    PreservesFiniteColimits (tensorLeft x) :=
  have := C.toTensCat.isPrTensor.preservesColimits_tensorLeft x
  PreservesColimitsOfSize.preservesFiniteColimits.{u, u} _

attribute [local instance] monoidalPreadditive_carrier preservesFiniteColimits_tensorLeft

/-- The tensor product of a central algebra is linear. -/
theorem monoidalLinear_carrier (C : CentralAlg X Y) : MonoidalLinear k C.carrier :=
  C.toTensCat.isPrTensor.monoidalLinear

attribute [local instance] monoidalLinear_carrier

variable {C : CentralAlg X Y}

/-- The bimodule functor of a centred endofunctor. -/
def toEnd (F : CenteredBimod.regular C ⟶ CenteredBimod.regular C) :
    BimoduleFunctor k C.carrier C.carrier C.carrier C.carrier :=
  F.toHom.toBimoduleFunctor

variable [BraidedCategory C.carrier]
  (hC : ∀ p x, (β_ x (C.functor.obj p).1).hom = ((C.functor.obj p).2.β x).inv)

include hC in
/-- Tensoring with an object commutes with the centred structures. -/
theorem centering_comm (p) (x m : C.carrier) :
    x ◁ ((C.functor.obj p).2.β m).hom ≫ (α_ x m (C.functor.obj p).1).inv =
      ((α_ x (C.functor.obj p).1 m).inv ≫ (β_ x (C.functor.obj p).1).hom ▷ m ≫
        (α_ (C.functor.obj p).1 x m).hom) ≫ ((C.functor.obj p).2.β (x ⊗ m)).hom := by
  rw [(C.functor.obj p).2.monoidal]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, hC, Iso.inv_hom_id]
  simp

/-- Tensoring with the objects of a braided central algebra. -/
def functor : C.carrier ⥤ (CenteredBimod.regular C ⟶ CenteredBimod.regular C) where
  obj x :=
    { toHom := ⟨(RegularEnd.centerMul k ((DrinfeldCenter.ofBraided C.carrier).obj x) :),
        C.toTensCat.isPrTensor.preservesColimits_tensorLeft x⟩
      centering_comm p m := centering_comm hC p x m }
  map f := (DrinfeldCenter.ofBraided C.carrier ⋙ RegularEnd.ofCenter k).map f
  map_id x := (DrinfeldCenter.ofBraided C.carrier ⋙ RegularEnd.ofCenter k).map_id x
  map_comp f g := (DrinfeldCenter.ofBraided C.carrier ⋙ RegularEnd.ofCenter k).map_comp f g

theorem faithful_functor : (functor hC).Faithful where
  map_injective h :=
    have := DrinfeldCenter.faithful_ofBraided (C := C.carrier)
    (DrinfeldCenter.ofBraided C.carrier ⋙ RegularEnd.ofCenter k).map_injective h

theorem full_functor : (functor hC).Full where
  map_surjective f :=
    have := DrinfeldCenter.full_ofBraided (C := C.carrier)
    (DrinfeldCenter.ofBraided C.carrier ⋙ RegularEnd.ofCenter k).map_surjective f

variable (hC' : ∀ x : C.carrier, ∃ p, Nonempty (x ≅ (C.functor.obj p).1))
  (F : CenteredBimod.regular C ⟶ CenteredBimod.regular C)
include hC'

include hC in
/-- The half-braiding of a centred endofunctor is the braiding. -/
theorem halfBraidingOfEnd_toEnd (x : C.carrier) :
    ((RegularEnd.halfBraidingOfEnd (toEnd F)).β x).hom =
      (β_ ((toEnd F).toFunctor.obj (𝟙_ C.carrier)) x).hom := by
  obtain ⟨p, ⟨e⟩⟩ := hC' x
  have h := halfBraidingOfEnd_eq (toEnd F) (C.functor.obj p).2 (F.centering_comm p (𝟙_ C.carrier))
  rw [← hC] at h
  rw [← cancel_mono (e.hom ▷ _), ← HalfBraiding.naturality, h,
    BraidedCategory.braiding_naturality_right]

/-- **Every centred endofunctor is tensoring with an object.** -/
theorem nonempty_iso :
    Nonempty ((functor hC).obj ((toEnd F).toFunctor.obj (𝟙_ C.carrier)) ≅ F) := by
  let f : (DrinfeldCenter.ofBraided C.carrier).obj ((toEnd F).toFunctor.obj (𝟙_ C.carrier)) ⟶
      RegularEnd.toCenter (toEnd F) := DrinfeldCenter.homMk (𝟙 _) fun x =>
    (congrArg (· ≫ _) (id_whiskerRight _ _)).trans ((Category.id_comp _).trans
      ((halfBraidingOfEnd_toEnd hC hC' F x).trans
        ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (whiskerLeft_id _ _).symm))))
  have : IsIso ((DrinfeldCenter.forget C.carrier).map f) :=
    inferInstanceAs (IsIso (𝟙 ((toEnd F).toFunctor.obj (𝟙_ C.carrier))))
  have : IsIso f := isIso_of_reflects_iso f (DrinfeldCenter.forget C.carrier)
  let i := (RegularEnd.ofCenter k).mapIso (asIso f) ≪≫ (RegularEnd.toCenterIso (toEnd F)).symm
  exact ⟨⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩⟩

end Translation

open Translation

attribute [local instance] brBraided hasCoproducts monoidalPreadditive monoidalLinear
  preservesColimits_tensorRight

variable {W : BrTensCat k} {A : Type (u + 1)} [Category.{u} A] [IsIdempotentComplete A]
  [MonoidalCategory A] (I : A ⥤ W.carrier) [I.Monoidal] (hI : IsIndCompletion I)
include hI

/-- **Compact endofunctors of a point.** The compact endofunctors of the identity of `W`, restricted
to vector spaces, are the compact objects of `W`, the identity being the unit object. -/
theorem exists_compactEnd_point : ∃ G : A ⥤ CompactEnd (algBack (point W)), G.IsEquivalence ∧
    Nonempty ((G.obj (𝟙_ A)).1 ≅ 𝟙 _) := by
  have := hI.full
  have := hI.faithful
  let S := PrTensorLemmas.unitFunctor k W.carrier
  let : BraidedCategory (algBack (point W)).carrier := inferInstanceAs (BraidedCategory W.carrier)
  have hC (p) (x : W.carrier) : (β_ x ((algBack (point W)).functor.obj p).1).hom =
      (((algBack (point W)).functor.obj p).2.β x).inv :=
    braiding_tensor_eq (s := S.obj p.1) p.2
      (PrTensorLemmas.braiding_comp_braiding_of_monoidal S p.1 x)
  let T : W.carrier ⥤ _ := Translation.functor (C := algBack (point W)) hC
  have hT (F) : Nonempty (T.obj ((toEnd F).toFunctor.obj (𝟙_ W.carrier)) ≅ F) :=
    nonempty_iso hC (fun x => ⟨(𝟙_ _, x),
      ⟨(λ_ x).symm ≪≫ whiskerRightIso (Functor.Monoidal.εIso S) x⟩⟩) F
  have : T.Full := full_functor _
  have : T.Faithful := faithful_functor _
  have hcompact (x : W.carrier) := Export.isFinitelyPresentable_iff_exists_iso_obj hI x
  have hG (a : A) : SubBrTens.IsBrFus.IsThree (T.obj (I.obj a)) := fun y hy =>
    let ⟨b, ⟨i⟩⟩ := (hcompact y).1 hy
    (hcompact _).2 ⟨a ⊗ b, ⟨whiskerLeftIso _ i ≪≫ Functor.Monoidal.μIso I a b⟩⟩
  refine ⟨ObjectProperty.lift _ (I ⋙ T) hG, ⟨inferInstance, inferInstance, ⟨fun F => ?_⟩⟩, ?_⟩
  · obtain ⟨i⟩ := hT F.1
    obtain ⟨a, ⟨j⟩⟩ := (hcompact ((toEnd F.1).toFunctor.obj (𝟙_ W.carrier))).1
      (F.2 _ ((hcompact _).2 ⟨𝟙_ A, ⟨Functor.Monoidal.εIso I⟩⟩))
    exact ⟨a, ⟨ObjectProperty.isoMk _ (T.mapIso j.symm ≪≫ i)⟩⟩
  · obtain ⟨i⟩ := hT (𝟙 _)
    exact ⟨T.mapIso (Functor.Monoidal.εIso I).symm ≪≫ i⟩

end FurtherProofs.TVRT

end

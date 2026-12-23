import Canon.AlgebraicGeometry.DModule.ClosedImmersion
import Canon.Lemmas.ComplementaryLemmas.DirectImage.Conjugate
import Canon.Lemmas.ComplementaryLemmas.DirectImage.FormalAdjoint

noncomputable section

open CategoryTheory CategoryTheory.Limits MulOpposite TensorProduct

universe u

attribute [local instance 2000] AddCommGroup.toIntModule

namespace ModuleCat

variable {D E : Type u} [Ring D] [Ring E] (T : Type u) [AddCommGroup T] [Module E T]
  [Module Dᵐᵒᵖ T] [SMulCommClass E Dᵐᵒᵖ T]

/-- `T ⊗_D - ⊣ Hom_E(T, -)` from the tensor–hom unit and counit.
Catalogue: rt-con-exceptional-inverse-image-functor. -/
def balancedTensorHomAdjunction : balancedTensor (D := D) (E := E) T ⊣ balancedHom T where
  unit := balancedTensorHomUnit T
  counit := balancedTensorHomCounit T
  left_triangle_components _ := ModuleCat.hom_ext <|
    Submodule.linearMap_qext _ (AlgebraTensorModule.ext fun _ _ => rfl)
  right_triangle_components _ := ModuleCat.hom_ext <|
    LinearMap.ext fun _ => LinearMap.ext fun _ => rfl

end ModuleCat

namespace Algebra

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  (f : B →ₐ[k] A) (hf : Function.Surjective f)

/-- `D_{Y→X} = 0` when `Y = ∅`.
Catalogue: rt-con-direct-image-functor-i-closed-immersion-overloading-earlier-. -/
theorem subsingleton_diffOpAlong [Subsingleton A] : Subsingleton (diffOpAlong f) :=
  ⟨fun _ _ => Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩

/-- The image of `D_Y → D_{Y→X}` is annihilated by `J`: `T(1 ⊗ 1) · b = 0` for `f b = 0`.
Catalogue: rt-con-unit-i-i-adjunction-v-v-i. -/
theorem op_mulDiffOp_smul_diffOpToDiffOpAlong (T : diffOp k A) (b : B) (hb : f b = 0) :
    op (orderZeroMulDiffOp k B b) • diffOpToDiffOpAlong f hf T = 0 :=
  Subtype.ext <| LinearMap.ext fun x => by
    change (T : Module.End k A) (f (b * x)) = 0
    rw [map_mul, hb, zero_mul, map_zero]

/-- `D_Y → D_{Y→X}`, `T ↦ T(1 ⊗ 1)`, is a monomorphism for a closed immersion.
Catalogue: rt-con-unit-i-i-adjunction-v-v-i. -/
theorem diffOpToDiffOpAlong_injective : Function.Injective (diffOpToDiffOpAlong f hf) := by
  refine (injective_iff_map_eq_zero _).2 fun T hT => Subtype.ext (LinearMap.ext fun a => ?_)
  obtain ⟨b, rfl⟩ := hf a
  exact congrArg (fun P : diffOpAlong f => P.1 b) hT

/-- For `Y = X` (`f = id`), every `P ∈ D_{Y→X}` is `(1 ⊗ 1) · P` (auxiliary).
Catalogue: rt-con-unit-i-i-adjunction-v-v-i. -/
theorem op_smul_diffOpToDiffOpAlong_id (P : diffOpAlong (AlgHom.id k A)) :
    op (⟨P.1, P.2⟩ : diffOp k A) • diffOpToDiffOpAlong (AlgHom.id k A) Function.surjective_id 1 =
      P :=
  Subtype.ext (LinearMap.ext fun _ => rfl)

/-- The value formula `α_V(v)(P) = [v ⊗ P]` on every `P ∈ D_{Y→X}`.
Catalogue: rt-con-unit-i-i-adjunction-v-v-i. -/
theorem closedImmersionUnit_app_apply (V : ModuleCat.{u} (diffOp k A)ᵐᵒᵖ) (v : V)
    (P : diffOpAlong f) :
    (show diffOpAlong f →ₗ[(diffOp k B)ᵐᵒᵖ] (closedImmersionDirectImage f hf).obj V from
        ((closedImmersionUnit f hf).app V).hom v) P =
      Submodule.Quotient.mk (p := ModuleCat.balancedRel (D := (diffOp k A)ᵐᵒᵖ)
        (E := (diffOp k B)ᵐᵒᵖ) (diffOpAlong f) V) (P ⊗ₜ[ℤ] v) :=
  rfl

/-- For `Y = X` (`f = id`), `i_+ V → V`, `[P ⊗ v] ↦ v · P` (auxiliary, a retraction of `α_V`).
Catalogue: rt-con-unit-i-i-adjunction-v-v-i. -/
def idDirectImageRetraction (V : ModuleCat.{u} (diffOp k A)ᵐᵒᵖ) :
    (closedImmersionDirectImage (AlgHom.id k A) Function.surjective_id).obj V →ₗ[(diffOp k A)ᵐᵒᵖ]
      V :=
  haveI := @AddCommGroup.intIsScalarTower (diffOp k A)ᵐᵒᵖ (diffOpAlong (AlgHom.id k A)) _ _ _
  haveI := @AddCommGroup.intIsScalarTower (diffOp k A)ᵐᵒᵖ V _ _ _
  (ModuleCat.balancedRel (D := (diffOp k A)ᵐᵒᵖ) (E := (diffOp k A)ᵐᵒᵖ)
    (diffOpAlong (AlgHom.id k A)) V).liftQ
    (AlgebraTensorModule.lift
      { toFun := fun P => AddMonoidHom.toIntLinearMap
          (DistribSMul.toAddMonoidHom V (op (⟨P.1, P.2⟩ : diffOp k A)))
        map_add' := fun P Q => LinearMap.ext fun v => add_smul _ _ v
        map_smul' := fun e P => LinearMap.ext fun v => mul_smul e _ v })
    (Submodule.span_le.2 <| by
      rintro _ ⟨⟨d, t, v⟩, rfl⟩
      refine LinearMap.mem_ker.2 ?_
      rw [map_sub, AlgebraTensorModule.lift_tmul, AlgebraTensorModule.lift_tmul]
      exact sub_eq_zero.2 (mul_smul (op (⟨t.1, t.2⟩ : diffOp k A)) d v))

/-- Degenerate case `Y = X` (`f = id`): `α_V : V → i^! i_+ V` is injective.
Catalogue: rt-con-unit-i-i-adjunction-v-v-i. -/
theorem closedImmersionUnit_app_injective_id (V : ModuleCat.{u} (diffOp k A)ᵐᵒᵖ) :
    Function.Injective
      ((closedImmersionUnit (AlgHom.id k A) Function.surjective_id).app V).hom := by
  intro v w h
  have := congrArg (fun g => idDirectImageRetraction V
    ((show diffOpAlong (AlgHom.id k A) →ₗ[(diffOp k A)ᵐᵒᵖ] _ from g)
      (diffOpToDiffOpAlong (AlgHom.id k A) Function.surjective_id 1))) h
  change (1 : (diffOp k A)ᵐᵒᵖ) • v = (1 : (diffOp k A)ᵐᵒᵖ) • w at this
  rwa [one_smul, one_smul] at this

/-- Left triangle identity `i_+ V → i_+ i^! i_+ V → i_+ V` is the identity.
Catalogue: rt-con-unit-i-i-adjunction-v-v-i. -/
theorem closedImmersionUnit_left_triangle (V : ModuleCat.{u} (diffOp k A)ᵐᵒᵖ) :
    (closedImmersionDirectImage f hf).map ((closedImmersionUnit f hf).app V) ≫
      (closedImmersionCounit f hf).app ((closedImmersionDirectImage f hf).obj V) = 𝟙 _ :=
  (ModuleCat.balancedTensorHomAdjunction (diffOpAlong f)).left_triangle_components V

/-- The value formula `β_W([h ⊗ P]) = h(P)`.
Catalogue: rt-con-counit-i-i-adjunction-w-i-w. -/
theorem closedImmersionCounit_app_apply (W : ModuleCat.{u} (diffOp k B)ᵐᵒᵖ)
    (h : (closedImmersionExceptionalInverseImage f hf).obj W) (P : diffOpAlong f) :
    ((closedImmersionCounit f hf).app W).hom
        (Submodule.Quotient.mk (p := ModuleCat.balancedRel (D := (diffOp k A)ᵐᵒᵖ)
          (E := (diffOp k B)ᵐᵒᵖ) (diffOpAlong f) _) (P ⊗ₜ[ℤ] h)) =
      (show diffOpAlong f →ₗ[(diffOp k B)ᵐᵒᵖ] W from h) P :=
  rfl

/-- Right triangle identity `i^! W → i^! i_+ i^! W → i^! W` is the identity.
Catalogue: rt-con-counit-i-i-adjunction-w-i-w. -/
theorem closedImmersionCounit_right_triangle (W : ModuleCat.{u} (diffOp k B)ᵐᵒᵖ) :
    (closedImmersionUnit f hf).app ((closedImmersionExceptionalInverseImage f hf).obj W) ≫
      (closedImmersionExceptionalInverseImage f hf).map ((closedImmersionCounit f hf).app W) =
        𝟙 _ :=
  (ModuleCat.balancedTensorHomAdjunction (diffOpAlong f)).right_triangle_components W

/-- For `Y = X` (`f = id`), the section `P ↦ w · P` of `i^! W` (auxiliary).
Catalogue: rt-con-counit-i-i-adjunction-w-i-w. -/
def idExceptionalInverseImageOf (W : ModuleCat.{u} (diffOp k A)ᵐᵒᵖ) (w : W) :
    (closedImmersionExceptionalInverseImage (AlgHom.id k A) Function.surjective_id).obj W :=
  show diffOpAlong (AlgHom.id k A) →ₗ[(diffOp k A)ᵐᵒᵖ] W from
  { toFun := fun P => op (⟨P.1, P.2⟩ : diffOp k A) • w
    map_add' := fun _ _ => add_smul _ _ w
    map_smul' := fun R _ => mul_smul R _ w }

/-- Degenerate case `Y = X` (`f = id`): `β_W : i_+ i^! W → W` is surjective,
`w = β_W([(1 ⊗ 1) ⊗ (P ↦ w · P)])`.
Catalogue: rt-con-counit-i-i-adjunction-w-i-w. -/
theorem closedImmersionCounit_app_surjective_id (W : ModuleCat.{u} (diffOp k A)ᵐᵒᵖ) :
    Function.Surjective
      ((closedImmersionCounit (AlgHom.id k A) Function.surjective_id).app W).hom := fun w =>
  ⟨Submodule.Quotient.mk (p := ModuleCat.balancedRel (D := (diffOp k A)ᵐᵒᵖ)
      (E := (diffOp k A)ᵐᵒᵖ) (diffOpAlong (AlgHom.id k A)) _)
    (diffOpToDiffOpAlong (AlgHom.id k A) Function.surjective_id 1 ⊗ₜ[ℤ]
      idExceptionalInverseImageOf W w), one_smul _ w⟩

/-- `i^!` is right adjoint to `i_+`. The adjunction has unit `α` (`closedImmersionUnit`) and
counit `β` (`closedImmersionCounit`).
Catalogue: rt-con-exceptional-inverse-image-functor. -/
theorem exceptionalInverseImage_adjunction :
    Nonempty (closedImmersionDirectImage f hf ⊣ closedImmersionExceptionalInverseImage f hf) :=
  ⟨{ unit := closedImmersionUnit f hf
     counit := closedImmersionCounit f hf
     left_triangle_components := closedImmersionUnit_left_triangle f hf
     right_triangle_components := closedImmersionCounit_right_triangle f hf }⟩

/-- `h ∈ i^! W` gives `h(1 ⊗ 1) ∈ W_0`: annihilated by every `b ∈ J`.
Catalogue: rt-con-exceptional-inverse-image-functor. -/
theorem exceptionalInverseImage_apply_smul_eq_zero (W : ModuleCat.{u} (diffOp k B)ᵐᵒᵖ)
    (h : (closedImmersionExceptionalInverseImage f hf).obj W) (b : B) (hb : f b = 0) :
    op (orderZeroMulDiffOp k B b) • (show diffOpAlong f →ₗ[(diffOp k B)ᵐᵒᵖ] W from h)
      (diffOpToDiffOpAlong f hf 1) = 0 := by
  rw [← LinearMap.map_smul, op_mulDiffOp_smul_diffOpToDiffOpAlong f hf 1 b hb, map_zero]

/-- Degenerate case `Y = X` (`f = id`): `h ↦ h(1 ⊗ 1)` is injective on `i^! W`
(`h(P) = h(1 ⊗ 1) · P`).
Catalogue: rt-con-exceptional-inverse-image-functor. -/
theorem exceptionalInverseImage_apply_injective_id (W : ModuleCat.{u} (diffOp k A)ᵐᵒᵖ) :
    Function.Injective fun h : (closedImmersionExceptionalInverseImage (AlgHom.id k A)
        Function.surjective_id).obj W =>
      (show diffOpAlong (AlgHom.id k A) →ₗ[(diffOp k A)ᵐᵒᵖ] W from h)
        (diffOpToDiffOpAlong (AlgHom.id k A) Function.surjective_id 1) := by
  show ∀ h h' : diffOpAlong (AlgHom.id k A) →ₗ[(diffOp k A)ᵐᵒᵖ] W, h _ = h' _ → h = h'
  intro h h' hh
  refine LinearMap.ext fun P => ?_
  rw [← op_smul_diffOpToDiffOpAlong_id P, LinearMap.map_smul, LinearMap.map_smul]
  exact congrArg _ hh

/-- Bernstein's `i^+` is right adjoint to `i_+ = D_{X←Y} ⊗_{D_Y} -` on left modules.
Catalogue: rt-con-direct-inverse-image-closed-immersion-d-modules. -/
theorem closedImmersionInverseImage_adjunction (sA : SideChange k A) (sB : SideChange k B) :
    Nonempty (directImage sA sB f ⊣ closedImmersionInverseImage f sA sB hf) :=
  ⟨ModuleCat.balancedTensorHomAdjunction (TransferLeft sA sB f)⟩

/-- `h ∈ i^+ F` gives `h(1 ⊗ 1)` killed by `J`: `b · h(1 ⊗ 1) = 0` for `b ∈ J`.
Catalogue: rt-con-direct-inverse-image-closed-immersion-d-modules. -/
theorem closedImmersionInverseImage_apply_smul_eq_zero (sA : SideChange k A)
    (sB : SideChange k B) (F : ModuleCat.{u} (diffOp k B))
    (h : (closedImmersionInverseImage f sA sB hf).obj F) (b : B) (hb : f b = 0) :
    orderZeroMulDiffOp k B b • (show TransferLeft sA sB f →ₗ[diffOp k B] F from h)
      (show TransferLeft sA sB f from diffOpToDiffOpAlong f hf 1) = 0 := by
  have hs : sB.adjoint.symm (orderZeroMulDiffOp k B b) = op (orderZeroMulDiffOp k B b) :=
    sB.adjoint.symm_apply_eq.2 (sB.adjoint_of_mul b _ fun _ => rfl).symm
  have : orderZeroMulDiffOp k B b •
      (show TransferLeft sA sB f from diffOpToDiffOpAlong f hf 1) = 0 := by
    change (sB.adjoint.symm (orderZeroMulDiffOp k B b) • diffOpToDiffOpAlong f hf 1 :
      diffOpAlong f) = 0
    rw [hs]
    exact op_mulDiffOp_smul_diffOpToDiffOpAlong f hf 1 b hb
  rw [← LinearMap.map_smul, this, map_zero]

/-- Degenerate case `Y = X` (`f = id`): `h ↦ h(1 ⊗ 1)` is injective on `i^+ F`.
Catalogue: rt-con-direct-inverse-image-closed-immersion-d-modules. -/
theorem closedImmersionInverseImage_apply_injective_id (sA sB : SideChange k A)
    (F : ModuleCat.{u} (diffOp k A)) :
    Function.Injective fun h : (closedImmersionInverseImage (AlgHom.id k A) sA sB
        Function.surjective_id).obj F =>
      (show TransferLeft sA sB (AlgHom.id k A) →ₗ[diffOp k A] F from h)
        (show TransferLeft sA sB (AlgHom.id k A) from
          diffOpToDiffOpAlong (AlgHom.id k A) Function.surjective_id 1) := by
  show ∀ h h' : TransferLeft sA sB (AlgHom.id k A) →ₗ[diffOp k A] F, h _ = h' _ → h = h'
  intro h h' hh
  refine LinearMap.ext fun P => ?_
  have hP : sB.adjoint (op (⟨P.1, P.2⟩ : diffOp k A)) •
      (show TransferLeft sA sB (AlgHom.id k A) from
        diffOpToDiffOpAlong (AlgHom.id k A) Function.surjective_id 1) = P := by
    change (sB.adjoint.symm (sB.adjoint (op (⟨P.1, P.2⟩ : diffOp k A))) •
      diffOpToDiffOpAlong (AlgHom.id k A) Function.surjective_id 1 :
        diffOpAlong (AlgHom.id k A)) = P
    rw [AlgEquiv.symm_apply_apply]
    exact op_smul_diffOpToDiffOpAlong_id P
  rw [← hP, LinearMap.map_smul, LinearMap.map_smul]
  exact congrArg _ hh

/-- `i_+ V` is supported on `Y`: `(v ⊗ (1 ⊗ 1)) · b = 0` for `b ∈ J`.
Catalogue: rt-con-direct-image-functor-i-closed-immersion-overloading-earlier-. -/
theorem closedImmersionDirectImage_mk_smul_eq_zero (V : ModuleCat.{u} (diffOp k A)ᵐᵒᵖ) (v : V)
    (b : B) (hb : f b = 0) :
    op (orderZeroMulDiffOp k B b) •
      (Submodule.Quotient.mk (p := ModuleCat.balancedRel (D := (diffOp k A)ᵐᵒᵖ)
        (E := (diffOp k B)ᵐᵒᵖ) (diffOpAlong f) V) (diffOpToDiffOpAlong f hf 1 ⊗ₜ[ℤ] v) :
          (closedImmersionDirectImage f hf).obj V) = 0 := by
  change (Submodule.Quotient.mk
      ((op (orderZeroMulDiffOp k B b) • diffOpToDiffOpAlong f hf 1) ⊗ₜ[ℤ] v) :
    diffOpAlong f ⊗[ℤ] V ⧸ ModuleCat.balancedRel (D := (diffOp k A)ᵐᵒᵖ) (E := (diffOp k B)ᵐᵒᵖ)
      (diffOpAlong f) V) = 0
  rw [op_mulDiffOp_smul_diffOpToDiffOpAlong f hf 1 b hb, zero_tmul, Submodule.Quotient.mk_zero]

/-- `i_+ V = 0` when `Y = ∅`.
Catalogue: rt-con-direct-image-functor-i-closed-immersion-overloading-earlier-. -/
theorem closedImmersionDirectImage_isZero_of_subsingleton [Subsingleton A]
    (V : ModuleCat.{u} (diffOp k A)ᵐᵒᵖ) : IsZero ((closedImmersionDirectImage f hf).obj V) := by
  have := subsingleton_diffOpAlong f
  have key (x : diffOpAlong f ⊗[ℤ] V) : x = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul t v => rw [Subsingleton.elim t 0, zero_tmul]
    | add x y hx hy => rw [hx, hy, add_zero]
  refine @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (ModuleCat.balancedRel (D := (diffOp k A)ᵐᵒᵖ)
    (E := (diffOp k B)ᵐᵒᵖ) (diffOpAlong f) V) x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (ModuleCat.balancedRel (D := (diffOp k A)ᵐᵒᵖ)
    (E := (diffOp k B)ᵐᵒᵖ) (diffOpAlong f) V) y
  rw [key x, key y]

/-- On complexes `i_+` acts degreewise with no shift: `(i_+ V·)^p = i_+(V^p)`.
Catalogue: rt-con-direct-image-functor-i-closed-immersion-overloading-earlier-. -/
theorem closedImmersionDirectImageComplex_obj_X
    (K : CochainComplex (ModuleCat.{u} (diffOp k A)ᵐᵒᵖ) ℤ) (p : ℤ) :
    ((closedImmersionDirectImageComplex f hf).obj K).X p =
      (closedImmersionDirectImage f hf).obj (K.X p) :=
  rfl

end Algebra

namespace ComplementaryLemmas.DirectImage

open Algebra

variable {k A B : Type u} [Field k] [CharZero k] [CommRing A] [CommRing B] [Algebra k A]
  [Algebra k B] [Algebra.FormallySmooth k A] [Algebra.FiniteType k A] [Algebra.FormallySmooth k B]
  [Algebra.FiniteType k B]

/-- The inverse image along the identity is the identity, for any two volume forms. -/
theorem nonempty_closedImmersionInverseImage_id (s t : SideChange k A)
    (hs : IsFormalAdjoint s.adjoint) (ht : IsFormalAdjoint t.adjoint) :
    Nonempty (closedImmersionInverseImage (AlgHom.id k A) s t Function.surjective_id ≅ 𝟭 _) := by
  obtain ⟨u, hu⟩ := hs.exists_unit ht (fun a => s.adjoint_of_mul a _ fun _ => rfl)
    fun a => t.adjoint_of_mul a _ fun _ => rfl
  obtain ⟨i⟩ := nonempty_directImage_id_iso s t u hu
  obtain ⟨adj⟩ := closedImmersionInverseImage_adjunction (AlgHom.id k A) Function.surjective_id s t
  exact ⟨(adj.ofNatIsoLeft i).rightAdjointUniq Adjunction.id⟩

/-- The inverse image along a closed immersion does not depend on the volume forms. -/
theorem nonempty_closedImmersionInverseImage_iso (f : B →ₐ[k] A) (hf : Function.Surjective f)
    {s t : SideChange k A} {s' t' : SideChange k B} (hs : IsFormalAdjoint s.adjoint)
    (ht : IsFormalAdjoint t.adjoint) (hs' : IsFormalAdjoint s'.adjoint)
    (ht' : IsFormalAdjoint t'.adjoint) : Nonempty (closedImmersionInverseImage f s s' hf ≅
      closedImmersionInverseImage f t t' hf) := by
  obtain ⟨u, hu⟩ := hs.exists_unit ht (fun a => s.adjoint_of_mul a _ fun _ => rfl)
    fun a => t.adjoint_of_mul a _ fun _ => rfl
  obtain ⟨w, hw⟩ := hs'.exists_unit ht' (fun a => s'.adjoint_of_mul a _ fun _ => rfl)
    fun a => t'.adjoint_of_mul a _ fun _ => rfl
  obtain ⟨adj⟩ := closedImmersionInverseImage_adjunction f hf s s'
  obtain ⟨adj'⟩ := closedImmersionInverseImage_adjunction f hf t t'
  exact ⟨(adj.ofNatIsoLeft (directImageConjugate hu hw f)).rightAdjointUniq adj'⟩

end ComplementaryLemmas.DirectImage

namespace CategoryTheory.Adjunction

variable {R : Type u} [Ring R] {C : Type*} [Category C]

/-- For the identity (`f = id`) the unit functoriality map is the identity.
Catalogue: rt-con-functoriality-maps-homology-unit-counit-adjunction. -/
theorem id_unitCohomologyMap (H : C ⥤ ModuleCat.{u} R) (Q : C) :
    (Adjunction.id (C := C)).unitCohomologyMap H Q = 𝟙 _ := by
  simp only [Functor.id_obj, unitCohomologyMap, id_unit, NatTrans.id_app, Functor.map_id]

/-- For the identity (`f = id`) the counit functoriality map is the identity.
Catalogue: rt-con-functoriality-maps-homology-unit-counit-adjunction. -/
theorem id_counitCohomologyMap (H : C ⥤ ModuleCat.{u} R) (ω : C) :
    (Adjunction.id (C := C)).counitCohomologyMap H ω = 𝟙 _ := by
  simp only [Functor.id_obj, counitCohomologyMap, id_counit, NatTrans.id_app, Functor.comp_obj,
    Functor.map_id]

/-- For composite adjunctions (`(g ∘ f)^* = f^* g^*`) the unit functoriality map factors.
Catalogue: rt-con-functoriality-maps-homology-unit-counit-adjunction. -/
theorem comp_unitCohomologyMap {D E : Type*} [Category D] [Category E] {F : C ⥤ D} {G : D ⥤ C}
    {F' : D ⥤ E} {G' : E ⥤ D} (adj : F ⊣ G) (adj' : F' ⊣ G') (H : C ⥤ ModuleCat.{u} R) (Q : C) :
    (adj.comp adj').unitCohomologyMap H Q =
      adj.unitCohomologyMap H Q ≫ H.map (G.map (adj'.unit.app (F.obj Q))) := by
  rw [unitCohomologyMap, unitCohomologyMap, comp_unit_app, Functor.map_comp]

end CategoryTheory.Adjunction

import Canon.CategoryTheory.Bicategory.Morita.Algebra
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

universe w u₁ u₂ u₃

namespace CategoryTheory.LinearProfunctorRegime

open CategoryTheory MonoidalCategory Limits Opposite TensorProduct

theorem compIntegrand_obj_algClosed (k : Type w) [Field k] [IsAlgClosed k]
    {C : Type u₁} [Category.{w} C] [Preadditive C] [Linear k C]
    {D : Type u₂} [Category.{w} D] [Preadditive D] [Linear k D]
    {E : Type u₃} [Category.{w} E] [Preadditive E] [Linear k E]
    (P : LinearProfunctor k C D) (Q : LinearProfunctor k D E) (e : Eᵒᵖ) (c : C) (d' : Dᵒᵖ)
    (d : D) :
    ((((P.compIntegrand Q).obj e).obj c).obj d').obj d =
      (P.functor.obj d').obj c ⊗ (Q.functor.obj e).obj d :=
  rfl

theorem comp_hasCoend_algClosed (k : Type w) [Field k] [IsAlgClosed k]
    (D : Type w) [Category.{w} D] :
    ∀ F : Dᵒᵖ ⥤ D ⥤ ModuleCat.{w} k, HasCoend F :=
  fun _ => inferInstance

theorem comp_zmod4_probe :
    ¬ IsField (ZMod 4) ∧
      Nontrivial ((((LinearProfunctor.id (ZMod 4) (SingleObj (ZMod 4))).comp
        (LinearProfunctor.id (ZMod 4) (SingleObj (ZMod 4)))).functor.obj
        (op (SingleObj.star (ZMod 4)))).obj (SingleObj.star (ZMod 4))) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := h.mul_inv_cancel (a := (2 : ZMod 4)) (by decide)
    revert b hb
    decide
  · let F := (((LinearProfunctor.id (ZMod 4) (SingleObj (ZMod 4))).compIntegrand
      (LinearProfunctor.id (ZMod 4) (SingleObj (ZMod 4)))).obj
      (op (SingleObj.star (ZMod 4)))).obj (SingleObj.star (ZMod 4))
    let g : ∀ d : SingleObj (ZMod 4), (F.obj (op d)).obj d ⟶ ModuleCat.of (ZMod 4) (ZMod 4) :=
      fun _ => ModuleCat.ofHom (TensorProduct.lift (LinearMap.mul (ZMod 4) (ZMod 4)))
    have hg : ∀ ⦃i j : SingleObj (ZMod 4)⦄ (f : i ⟶ j),
        (F.map f.op).app i ≫ g i = (F.obj (op j)).map f ≫ g j := fun i j f => by
      refine ModuleCat.MonoidalCategory.tensor_ext fun (p : ZMod 4) (q : ZMod 4) => ?_
      change p * (show ZMod 4 from f) * q = p * ((show ZMod 4 from f) * q)
      exact mul_assoc p _ q
    have h1 := congrArg (fun φ => φ.hom ((1 : ZMod 4) ⊗ₜ[ZMod 4] (1 : ZMod 4)))
      (coend.ι_desc g hg (SingleObj.star (ZMod 4)))
    change (coend.desc g hg).hom ((coend.ι F (SingleObj.star (ZMod 4))).hom
      ((1 : ZMod 4) ⊗ₜ[ZMod 4] (1 : ZMod 4))) = (1 : ZMod 4) * 1 at h1
    refine ⟨(coend.ι F (SingleObj.star (ZMod 4))).hom ((1 : ZMod 4) ⊗ₜ[ZMod 4] (1 : ZMod 4)),
      0, fun h0 => ?_⟩
    have h2 := congrArg (fun y => (coend.desc g hg).hom y) h0
    exact absurd (h1.symm.trans (h2.trans (map_zero _))) (by decide)

theorem toLinearProfunctorMap_id (k : Type w) [CommRing k]
    {C : Type u₁} [Category.{w} C] [Preadditive C] [Linear k C]
    {D : Type u₂} [Category.{w} D] [Preadditive D] [Linear k D]
    (F : C ⥤ D) [F.Additive] [F.Linear k] :
    Functor.toLinearProfunctorMap k (𝟙 F) = 𝟙 (F.toLinearProfunctor k) := by
  refine InducedCategory.hom_ext ?_
  ext d c x
  exact Category.comp_id x

theorem toLinearProfunctorMap_comp (k : Type w) [CommRing k]
    {C : Type u₁} [Category.{w} C] [Preadditive C] [Linear k C]
    {D : Type u₂} [Category.{w} D] [Preadditive D] [Linear k D]
    {F G H : C ⥤ D} [F.Additive] [F.Linear k] [G.Additive] [G.Linear k]
    [H.Additive] [H.Linear k] (α : F ⟶ G) (β : G ⟶ H) :
    Functor.toLinearProfunctorMap k (α ≫ β) =
      Functor.toLinearProfunctorMap k α ≫ Functor.toLinearProfunctorMap k β := by
  refine InducedCategory.hom_ext ?_
  ext d c x
  exact (Category.assoc x (α.app c) (β.app c)).symm

theorem isRepresentable_iff_algClosed (k : Type w) [Field k] [IsAlgClosed k]
    {C : Type u₁} [Category.{w} C] [Preadditive C] [Linear k C]
    {D : Type u₂} [Category.{w} D] [Preadditive D] [Linear k D] (P : LinearProfunctor k C D) :
    P.IsRepresentable ↔ ∃ (F : C ⥤ D) (_ : F.Additive) (_ : F.Linear k),
      Nonempty (P ≅ F.toLinearProfunctor k) :=
  Iff.rfl

theorem isRepresentable_zmod4_probe :
    ¬ IsField (ZMod 4) ∧
      ((𝟭 (SingleObj (ZMod 4))).toLinearProfunctor (ZMod 4)).IsRepresentable ∧
      ¬ (LinearProfunctor.ofBimodule (ZMod 4) (ZMod 4) (ZMod 4) PUnit.{1}).IsRepresentable := by
  refine ⟨fun h => ?_, ⟨𝟭 _, inferInstance, inferInstance, ⟨Iso.refl _⟩⟩, ?_⟩
  · obtain ⟨b, hb⟩ := h.mul_inv_cancel (a := (2 : ZMod 4)) (by decide)
    revert b hb
    decide
  · rintro ⟨F, _, _, ⟨e⟩⟩
    have h := fun x : ZMod 4 =>
      congrArg (fun φ => ((φ.hom.app (op (SingleObj.star (ZMod 4)))).app
        (SingleObj.star (ZMod 4))).hom x) e.inv_hom_id
    have h1 : ((e.hom.hom.app (op (SingleObj.star (ZMod 4)))).app (SingleObj.star (ZMod 4))).hom
        (((e.inv.hom.app (op (SingleObj.star (ZMod 4)))).app (SingleObj.star (ZMod 4))).hom
          (1 : ZMod 4)) = (1 : ZMod 4) :=
      h 1
    have h0 : ((e.hom.hom.app (op (SingleObj.star (ZMod 4)))).app (SingleObj.star (ZMod 4))).hom
        (((e.inv.hom.app (op (SingleObj.star (ZMod 4)))).app (SingleObj.star (ZMod 4))).hom
          (0 : ZMod 4)) = (0 : ZMod 4) :=
      h 0
    have hu : ((e.inv.hom.app (op (SingleObj.star (ZMod 4)))).app (SingleObj.star (ZMod 4))).hom
        (1 : ZMod 4) =
        ((e.inv.hom.app (op (SingleObj.star (ZMod 4)))).app (SingleObj.star (ZMod 4))).hom
          (0 : ZMod 4) :=
      rfl
    have h10 : (1 : ZMod 4) = 0 := h1.symm.trans ((congrArg _ hu).trans h0)
    exact absurd h10 (by decide)

theorem isCorepresentable_iff_algClosed (k : Type w) [Field k] [IsAlgClosed k]
    {C : Type u₁} [Category.{w} C] [Preadditive C] [Linear k C]
    {D : Type u₂} [Category.{w} D] [Preadditive D] [Linear k D] (P : LinearProfunctor k D C) :
    P.IsCorepresentable ↔ ∃ (F : C ⥤ D) (_ : F.Additive) (_ : F.Linear k),
      Nonempty (P ≅ F.toLinearProfunctorRev k) :=
  Iff.rfl

theorem isCorepresentable_zmod4_probe :
    ¬ IsField (ZMod 4) ∧
      ((𝟭 (SingleObj (ZMod 4))).toLinearProfunctorRev (ZMod 4)).IsCorepresentable ∧
      ¬ (LinearProfunctor.ofBimodule (ZMod 4) (ZMod 4) (ZMod 4) PUnit.{1}).IsCorepresentable := by
  refine ⟨fun h => ?_, ⟨𝟭 _, inferInstance, inferInstance, ⟨Iso.refl _⟩⟩, ?_⟩
  · obtain ⟨b, hb⟩ := h.mul_inv_cancel (a := (2 : ZMod 4)) (by decide)
    revert b hb
    decide
  · rintro ⟨F, _, _, ⟨e⟩⟩
    have h := fun x : ZMod 4 =>
      congrArg (fun φ => ((φ.hom.app (op (SingleObj.star (ZMod 4)))).app
        (SingleObj.star (ZMod 4))).hom x) e.inv_hom_id
    have h1 : ((e.hom.hom.app (op (SingleObj.star (ZMod 4)))).app (SingleObj.star (ZMod 4))).hom
        (((e.inv.hom.app (op (SingleObj.star (ZMod 4)))).app (SingleObj.star (ZMod 4))).hom
          (1 : ZMod 4)) = (1 : ZMod 4) :=
      h 1
    have h0 : ((e.hom.hom.app (op (SingleObj.star (ZMod 4)))).app (SingleObj.star (ZMod 4))).hom
        (((e.inv.hom.app (op (SingleObj.star (ZMod 4)))).app (SingleObj.star (ZMod 4))).hom
          (0 : ZMod 4)) = (0 : ZMod 4) :=
      h 0
    have hu : ((e.inv.hom.app (op (SingleObj.star (ZMod 4)))).app (SingleObj.star (ZMod 4))).hom
        (1 : ZMod 4) =
        ((e.inv.hom.app (op (SingleObj.star (ZMod 4)))).app (SingleObj.star (ZMod 4))).hom
          (0 : ZMod 4) :=
      rfl
    have h10 : (1 : ZMod 4) = 0 := h1.symm.trans ((congrArg _ hu).trans h0)
    exact absurd h10 (by decide)

theorem singleObj_linear_zmod4_probe :
    ¬ IsField (ZMod 4) ∧
      ((2 : ZMod 4) • (show SingleObj.star (ZMod 4) ⟶ SingleObj.star (ZMod 4) from (3 : ZMod 4))) ≫
          (show SingleObj.star (ZMod 4) ⟶ SingleObj.star (ZMod 4) from (3 : ZMod 4)) =
        (2 : ZMod 4) • ((show SingleObj.star (ZMod 4) ⟶ SingleObj.star (ZMod 4) from (3 : ZMod 4)) ≫
          (show SingleObj.star (ZMod 4) ⟶ SingleObj.star (ZMod 4) from (3 : ZMod 4))) ∧
      ((2 : ZMod 4) • (show SingleObj.star (ZMod 4) ⟶ SingleObj.star (ZMod 4) from (3 : ZMod 4))) ≫
          (show SingleObj.star (ZMod 4) ⟶ SingleObj.star (ZMod 4) from (3 : ZMod 4)) =
        (show SingleObj.star (ZMod 4) ⟶ SingleObj.star (ZMod 4) from (2 : ZMod 4)) := by
  refine ⟨fun h => ?_, Linear.smul_comp _ _ _ _ _ _, rfl⟩
  obtain ⟨b, hb⟩ := h.mul_inv_cancel (a := (2 : ZMod 4)) (by decide)
  revert b hb
  decide

end CategoryTheory.LinearProfunctorRegime

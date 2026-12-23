import Canon.BraidedDualizability.Invertible.Proofs.IndCompletion.SplitFamily
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear.Family
import Canon.Other.Proofs.Lemmas.Category.SplitSimpleFamily.Extension
import Canon.Other.Proofs.Lemmas.Category.TensorExtension.Associator

/-!
# Extending a tensor product to an ind-completion

Let `b : A ⥤ M` be a linear functor carrying a split family of a semisimple category to a split
family of simple objects of an ind-completion. Linear functors on `A` extend along `b` to
cocontinuous linear functors, uniquely up to isomorphism, so a bilinear tensor product on `A`
extends to a tensor product on `M`, cocontinuous in each variable.
-/

universe v u u' u''

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace BraidedDualizability.Invertible

variable {k : Type v} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  {n : ℕ} {S : Fin n → A} (hS : IsSplitFamily k S)
  {M : Type u'} [Category.{v} M] [Abelian M] [Linear k M] [Canon.IsIndFiniteSemisimple k M]
  {b : A ⥤ M} [b.Additive] [b.Linear k]
  (hr : Canon.IsSplitSimpleFamily k fun i => b.obj (S i))

include hS hr

/-- Every family of linear functors on the semisimple category extends along `b` to a family of
cocontinuous linear functors. -/
theorem exists_extension [HasColimitsOfSize.{v, v} M] {Z : Type u''} [Category.{v} Z]
    (F : Z ⥤ A ⥤ M) (hF : ∀ z, (F.obj z).Additive) (hF' : ∀ z, (F.obj z).Linear k) :
    ∃ T : Z ⥤ M ⥤ M, (∀ z, Canon.IsCocontinuousLinear k (T.obj z)) ∧
      Nonempty (T ⋙ (Functor.whiskeringLeft A M M).obj b ≅ F) := by
  choose G hG e using fun z => hr.exists_cocontinuousLinear fun i => (F.obj z).obj (S i)
  have hθ : ∀ z, ∃ η : b ⋙ G z ≅ F.obj z, ∀ i, η.hom.app (S i) = (e z i).some.hom := fun z =>
    have := (hG z).additive
    have := (hG z).linear
    have := hF z
    have := hF' z
    hS.exists_natIso (F := b ⋙ G z) fun i => (e z i).some
  choose θ hθ using hθ
  choose m hm hm' using fun (z z' : Z) (f : z ⟶ z') =>
    hr.existsUnique_natTrans (hG z) (hG z') fun i =>
      (θ z).hom.app (S i) ≫ (F.map f).app (S i) ≫ (θ z').inv.app (S i)
  let T : Z ⥤ M ⥤ M :=
    { obj := G
      map := fun {z z'} f => m z z' f
      map_id := fun z => hr.natTrans_ext (hG z) fun i => by simp [hm]
      map_comp := fun {z z' z''} f g => hr.natTrans_ext (hG z) fun i => by simp [hm] }
  refine ⟨T, hG, ⟨NatIso.ofComponents θ fun {z z'} f => ?_⟩⟩
  have := (hG z).additive
  have : ((T ⋙ (Functor.whiskeringLeft A M M).obj b).obj z).Additive :=
    inferInstanceAs (b ⋙ G z).Additive
  exact hS.natTrans_ext fun i => by simp [T, hm]

omit hS [Preadditive A] [Linear k A] [b.Additive] [b.Linear k] in
/-- An extension of a family which is linear in the parameter is linear in the parameter. -/
theorem additive_flip_obj {Z : Type u''} [Category.{v} Z] [Preadditive Z] [Linear k Z]
    {T : Z ⥤ M ⥤ M} (hT : ∀ z, Canon.IsCocontinuousLinear k (T.obj z))
    {F : Z ⥤ A ⥤ M} (θ : T ⋙ (Functor.whiskeringLeft A M M).obj b ≅ F)
    (hF : ∀ a, (F.flip.obj a).Additive) (hF' : ∀ a, (F.flip.obj a).Linear k) (p : M) :
    (T.flip.obj p).Additive ∧ (T.flip.obj p).Linear k := by
  have hθ : ∀ {z z'} (f : z ⟶ z') (a : A), (T.map f).app (b.obj a) =
      (θ.hom.app z).app a ≫ (F.flip.obj a).map f ≫ (θ.inv.app z').app a := fun f a => by
    have h := congr_app (θ.hom.naturality f) a
    simp only [Functor.comp_map, Functor.whiskeringLeft_obj_map, NatTrans.comp_app,
      Functor.whiskerLeft_app] at h
    simp
  refine ⟨⟨fun {z z' f g} => ?_⟩, ⟨fun {z z'} f c => ?_⟩⟩
  · exact congr_app (hr.natTrans_ext (hT z) (η := T.map (f + g)) (η' := T.map f + T.map g)
      fun i => by
        have := hF (S i)
        rw [NatTrans.app_add, hθ, hθ, hθ, (F.flip.obj (S i)).map_add, Preadditive.add_comp,
          Preadditive.comp_add]) p
  · exact congr_app (hr.natTrans_ext (hT z) (η := T.map (c • f)) (η' := c • T.map f)
      fun i => by
        have := hF (S i)
        have := hF' (S i)
        rw [NatTrans.app_smul, hθ, hθ, (F.flip.obj (S i)).map_smul, Linear.smul_comp,
          Linear.comp_smul]) p

omit hS [Preadditive A] [Linear k A] [b.Additive] [b.Linear k] in
/-- A transformation of cocontinuous linear functors which is invertible at the values at the
members is invertible. -/
theorem isIso_of_isIso_app {G G' : M ⥤ M} (hG : Canon.IsCocontinuousLinear k G)
    (hG' : Canon.IsCocontinuousLinear k G') (φ : G ⟶ G')
    (hφ : ∀ i, IsIso (φ.app (b.obj (S i)))) : IsIso φ := by
  obtain ⟨E, hE⟩ := hr.exists_natIso hG hG' fun i => @asIso _ _ _ _ _ (hφ i)
  rw [show φ = E.hom from hr.natTrans_ext hG fun i => (hE i).symm]
  exact E.isIso_hom

variable [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

/-- The tensor product extends along `b` to a tensor product which is cocontinuous and linear in
each variable. -/
theorem nonempty_tensorExtension [HasColimitsOfSize.{v, v} M] :
    Nonempty (Canon.TensorExtension (fun G : M ⥤ M => Canon.IsCocontinuousLinear k G) b) := by
  let F : A ⥤ A ⥤ M := curriedTensor A ⋙ (Functor.whiskeringRight A A M).obj b
  obtain ⟨T₁, hT₁, ⟨θ₁⟩⟩ := exists_extension hS hr F
    (fun x => inferInstanceAs (tensorLeft x ⋙ b).Additive)
    (fun x => inferInstanceAs ((tensorLeft x ⋙ b).Linear k))
  have hflip := additive_flip_obj hr hT₁ θ₁
    (fun x => inferInstanceAs (tensorRight x ⋙ b).Additive)
    (fun x => inferInstanceAs ((tensorRight x ⋙ b).Linear k))
  obtain ⟨T₂, hT₂, ⟨θ₂⟩⟩ := exists_extension hS hr T₁.flip
    (fun p => (hflip p).1) fun p => (hflip p).2
  have hT : ∀ p, Canon.IsCocontinuousLinear k (T₂.flip.obj p) :=
    Canon.isCocontinuousLinear_flip_obj hT₂ (pts := fun i => b.obj (S i))
      (fun hG _ _ _ h => hr.natTrans_ext hG h) (fun hG hG' => isIso_of_isIso_app hr hG hG')
      fun i => (hT₁ (S i)).of_iso
        (NatIso.ofComponents (fun q => ((θ₂.app q).app (S i)).symm) fun g =>
          congr_app (θ₂.inv.naturality g) (S i))
  refine ⟨{
    T := T₂.flip
    adm := hT
    adm_flip := hT₂
    e := fun x y => (θ₂.app (b.obj y)).app x ≪≫ (θ₁.app x).app y
    e_left := fun {x x'} f y => ?_
    e_right := fun x {y y'} g => ?_ }⟩
  · have h₂ := (θ₂.hom.app (b.obj y)).naturality f
    have h₁ := congr_app (θ₁.hom.naturality f) y
    simp only [Functor.comp_obj, Functor.whiskeringLeft_obj_obj, Functor.whiskeringRight_obj_obj,
      curriedTensor_obj_obj, Functor.comp_map, Functor.whiskeringLeft_obj_map, NatTrans.comp_app,
      Functor.whiskerLeft_app, Functor.whiskeringRight_obj_map, Functor.whiskerRight_app,
      curriedTensor_map_app, Functor.flip_obj_obj, Functor.flip_obj_map, Functor.flip_map_app,
      Iso.trans_hom, Iso.app_hom, Category.assoc, F] at h₁ h₂ ⊢
    rw [reassoc_of% h₂, h₁]
  · have h₂ := congr_app (θ₂.hom.naturality (b.map g)) x
    have h₁ := (θ₁.hom.app x).naturality g
    simp only [Functor.comp_obj, Functor.whiskeringLeft_obj_obj, Functor.whiskeringRight_obj_obj,
      curriedTensor_obj_obj, Functor.comp_map, curriedTensor_obj_map, Functor.flip_obj_obj,
      Functor.whiskeringLeft_obj_map, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.flip_map_app, Functor.flip_obj_map, Iso.trans_hom, Iso.app_hom, Category.assoc,
      F] at h₁ h₂ ⊢
    rw [reassoc_of% h₂, h₁]

omit [b.Linear k] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] in
/-- Cocontinuous linear endofunctors and their transformations form a base for extending tensor
products along `b`. -/
theorem isTensorBase :
    Canon.IsTensorBase (fun G : M ⥤ M => Canon.IsCocontinuousLinear k G) b
      fun _ _ _ => False where
  natTrans_ext hG _ _ _ h := hr.natTrans_ext hG fun i => h (S i)
  exists_natIso {G G'} hG hG' θ _ := by
    obtain ⟨η, hη⟩ := hr.exists_natIso hG hG' fun i => θ.app (S i)
    have := hG.additive
    have h : Functor.whiskerLeft b η.hom = θ.hom := hS.natTrans_ext fun i => by simp [hη]
    exact ⟨η, fun x => congr_app h x⟩
  comp hF hG := hF.comp hG
  id := ⟨inferInstance, inferInstance, inferInstance⟩

end BraidedDualizability.Invertible

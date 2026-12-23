/-
Maps out of unit products and the unit sections.
-/
import Canon.BraidedDualizability.Product
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.EvaluationRestrict
import Canon.PrTensor.Central
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.UnitInclusions

/-!
# Maps out of unit products are the unit sections

A monoidal functor `G` that a product `U` through a unit constraint carries to the product of a
monoidal functor `u` and an identity is, monoidally, a unit section.

* `BraidedDualizability.TensBridge.exists_iso_sectR_of_isLeftUnitProduct`,
  `exists_iso_sectL_of_isRightUnitProduct`.
* `BraidedDualizability.TensBridge.nonempty_equivalence_coevaluation_sectR`,
  `nonempty_equivalence_coevaluation_sectL`: the coevaluation restricted along them.
-/

universe u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.TensBridge

attribute [local instance] sectLMonoidal sectRMonoidal

variable {V : Type u₁} [Category.{v₁} V] [MonoidalCategory V]
  {A : Type u₂} [Category.{v₂} A] [MonoidalCategory A]
  {B : Type u₃} [Category.{v₃} B] [MonoidalCategory B]
  {E : Type u₄} [Category.{v₄} E] [MonoidalCategory E]
  (u : V ⥤ A) [u.Monoidal] (T : A × B ⥤ E) [T.Monoidal]

/-- If a product of `V` and `B` through a unit constraint followed by `G` is the product of `u`
and the identity, then `G` is `b ↦ T (𝟙, b)`. -/
theorem exists_iso_sectR_of_isLeftUnitProduct {U : V × B ⥤ B} [U.Monoidal]
    (hU : IsLeftUnitProduct U) {G : B ⥤ E} [G.Monoidal] (i : U ⋙ G ≅ u.prod (𝟭 B) ⋙ T)
    [NatTrans.IsMonoidal i.hom] :
    ∃ j : Prod.sectR (𝟙_ A) B ⋙ T ≅ G, NatTrans.IsMonoidal j.hom := by
  obtain ⟨ψ, hψ₁, hψ₂, hψ₃⟩ := hU
  let s : Prod.sectR (𝟙_ V) B ⋙ U ≅ 𝟭 B := NatIso.ofComponents ψ fun f => hψ₁ f
  have : NatTrans.IsMonoidal s.hom :=
    ⟨(congrArg (· ≫ (ψ _).hom) ((congrArg (ε U ≫ ·) (U.map_id _)).trans
        (Category.comp_id _))).trans hψ₃,
      fun b b' => (Category.assoc _ _ _).trans ((hψ₂ b b').trans (Category.comp_id _).symm)⟩
  let a : Prod.sectR (𝟙_ A) B ≅ Prod.sectR (𝟙_ V) B ⋙ u.prod (𝟭 B) :=
    NatIso.ofComponents (fun b => Iso.prod (Functor.Monoidal.εIso u) (Iso.refl b))
      (fun {b b'} f => Prod.ext
        (by change 𝟙 _ ≫ ε u = ε u ≫ u.map (𝟙 _); simp)
        (by change f ≫ 𝟙 _ = 𝟙 _ ≫ f; simp))
  have : NatTrans.IsMonoidal a.hom := by
    refine ⟨Prod.ext ?_ ?_, fun b b' => Prod.ext ?_ ?_⟩
    · change 𝟙 _ ≫ ε u = ε u ≫ u.map (𝟙 _)
      simp
    · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
      rfl
    · change (λ_ (𝟙_ A)).hom ≫ ε u =
        (ε u ⊗ₘ ε u) ≫ μ u (𝟙_ V) (𝟙_ V) ≫ u.map (λ_ (𝟙_ V)).hom
      exact (Canon.εε_μ_map_leftUnitor u).symm
    · change 𝟙 (b ⊗ b') ≫ 𝟙 (b ⊗ b') = (𝟙 b ⊗ₘ 𝟙 b') ≫ 𝟙 (b ⊗ b') ≫ 𝟙 (b ⊗ b')
      simp
  refine ⟨Functor.isoWhiskerRight a T ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ i.symm ≪≫ (Functor.associator _ U G).symm ≪≫
      Functor.isoWhiskerRight s G ≪≫ G.leftUnitor, ?_⟩
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Iso.symm_hom]
  infer_instance

/-- If a product of `A` and `V` through a unit constraint followed by `G` is the product of the
identity and a functor `v`, then `G` is `a ↦ T (a, 𝟙)`. -/
theorem exists_iso_sectL_of_isRightUnitProduct (v : V ⥤ B) [v.Monoidal] {U : A × V ⥤ A}
    [U.Monoidal] (hU : IsRightUnitProduct U) {G : A ⥤ E} [G.Monoidal]
    (i : U ⋙ G ≅ (𝟭 A).prod v ⋙ T) [NatTrans.IsMonoidal i.hom] :
    ∃ j : Prod.sectL A (𝟙_ B) ⋙ T ≅ G, NatTrans.IsMonoidal j.hom := by
  obtain ⟨ψ, hψ₁, hψ₂, hψ₃⟩ := hU
  let s : Prod.sectL A (𝟙_ V) ⋙ U ≅ 𝟭 A := NatIso.ofComponents ψ fun f => hψ₁ f
  have : NatTrans.IsMonoidal s.hom :=
    ⟨(congrArg (· ≫ (ψ _).hom) ((congrArg (ε U ≫ ·) (U.map_id _)).trans
        (Category.comp_id _))).trans hψ₃,
      fun b b' => (Category.assoc _ _ _).trans ((hψ₂ b b').trans (Category.comp_id _).symm)⟩
  let a : Prod.sectL A (𝟙_ B) ≅ Prod.sectL A (𝟙_ V) ⋙ (𝟭 A).prod v :=
    NatIso.ofComponents (fun b => Iso.prod (Iso.refl b) (Functor.Monoidal.εIso v))
      (fun {b b'} f => Prod.ext
        (by change f ≫ 𝟙 _ = 𝟙 _ ≫ f; simp)
        (by change 𝟙 _ ≫ ε v = ε v ≫ v.map (𝟙 _); simp))
  have : NatTrans.IsMonoidal a.hom := by
    refine ⟨Prod.ext ?_ ?_, fun b b' => Prod.ext ?_ ?_⟩
    · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
      rfl
    · change 𝟙 _ ≫ ε v = ε v ≫ v.map (𝟙 _)
      simp
    · change 𝟙 (b ⊗ b') ≫ 𝟙 (b ⊗ b') = (𝟙 b ⊗ₘ 𝟙 b') ≫ 𝟙 (b ⊗ b') ≫ 𝟙 (b ⊗ b')
      simp
    · change (λ_ (𝟙_ B)).hom ≫ ε v =
        (ε v ⊗ₘ ε v) ≫ μ v (𝟙_ V) (𝟙_ V) ≫ v.map (λ_ (𝟙_ V)).hom
      exact (Canon.εε_μ_map_leftUnitor v).symm
  refine ⟨Functor.isoWhiskerRight a T ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ i.symm ≪≫ (Functor.associator _ U G).symm ≪≫
      Functor.isoWhiskerRight s G ≪≫ G.leftUnitor, ?_⟩
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Iso.symm_hom]
  infer_instance

section Coevaluation

variable {k : Type u} [Field k] {C F : TensCat k} (P : TensCat.Product (TensDual.mop C) C F)

/-- The coevaluation restricted along `c ↦ 𝟙 ⊠ c`, read over the multiplication opposite, is
the point of `C`. -/
theorem nonempty_equivalence_coevaluation_sectR {G : C.carrier ⥤ F.carrier} [G.Monoidal]
    (hG : IsCocontinuousLinear k G)
    (j : Prod.sectR (𝟙_ C.mulOpposite.carrier) C.carrier ⋙
      (TensDual.leftMopProduct P).functor ≅ G) [NatTrans.IsMonoidal j.hom]
    {w : (BrTensCat.vect k).toTensCat.carrier ⥤ C.carrier} [w.Monoidal]
    (hw : IsCocontinuousLinear k w) :
    Nonempty (Bicategory.Equivalence (restrictLeft w hw (BimodCatB.regular C))
      (restrictRight G hG (TensDual.coevaluation P))) := by
  let a : Prod.sectR (𝟙_ (TensDual.mop C).carrier) C.carrier ⋙ P.functor ≅
      Prod.sectR (𝟙_ C.mulOpposite.carrier) C.carrier ⋙ (TensDual.leftMopProduct P).functor :=
    NatIso.ofComponents (fun c => Iso.refl _) fun {c c'} f =>
      (Category.comp_id _).trans (Category.id_comp _).symm
  have : NatTrans.IsMonoidal a.hom := by
    refine ⟨Category.comp_id _, fun c c' => ?_⟩
    exact (Category.comp_id _).trans ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans
      (Category.id_comp _)).symm
  have : NatTrans.IsMonoidal (a ≪≫ j).hom := by rw [Iso.trans_hom]; infer_instance
  exact nonempty_equivalence_coevaluation_restrictRight_second P hG (a ≪≫ j) hw

/-- The coevaluation restricted along `d ↦ d ⊠ 𝟙` is the point of the multiplication
opposite. -/
theorem nonempty_equivalence_coevaluation_sectL {G : C.mulOpposite.carrier ⥤ F.carrier}
    [G.Monoidal] (hG : IsCocontinuousLinear k G)
    (j : Prod.sectL C.mulOpposite.carrier (𝟙_ C.carrier) ⋙
      (TensDual.leftMopProduct P).functor ≅ G) [NatTrans.IsMonoidal j.hom]
    {w : (BrTensCat.vect k).toTensCat.carrier ⥤ C.mulOpposite.carrier} [w.Monoidal]
    (hw : IsCocontinuousLinear k w) :
    Nonempty (Bicategory.Equivalence (restrictLeft w hw (BimodCatB.regular C.mulOpposite))
      (restrictRight G hG (TensDual.coevaluation P))) := by
  let a : (TensDual.toMop C ⋙ Prod.sectL (TensDual.mop C).carrier (𝟙_ C.carrier)) ⋙ P.functor ≅
      Prod.sectL C.mulOpposite.carrier (𝟙_ C.carrier) ⋙ (TensDual.leftMopProduct P).functor :=
    NatIso.ofComponents (fun c => Iso.refl _) fun {c c'} f =>
      (Category.comp_id _).trans (Category.id_comp _).symm
  have : NatTrans.IsMonoidal a.hom := by
    refine ⟨?_, fun c c' => ?_⟩
    · exact (Category.comp_id _).trans
        (congrArg (fun f => ε P.functor ≫ P.functor.map f) (Category.comp_id _))
    · refine ((Category.comp_id _).trans ?_).trans
        ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm
      exact congrArg (fun f => μ P.functor _ _ ≫ P.functor.map f) (Category.comp_id _)
  have : NatTrans.IsMonoidal (a ≪≫ j).hom := by rw [Iso.trans_hom]; infer_instance
  exact nonempty_equivalence_coevaluation_restrictRight_first P hG (a ≪≫ j) hw

end Coevaluation

end BraidedDualizability.TensBridge

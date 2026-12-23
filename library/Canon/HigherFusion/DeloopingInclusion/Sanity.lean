import Canon.CategoryTheory.Bicategory.IdempotentCompletion.Deloop
import Canon.CategoryTheory.Bicategory.IdempotentCompletion.Sanity
import Canon.HigherFusion.DeloopingInclusion
import Canon.Lemmas.Bicategory.PointwiseEquivalence
import Canon.Lemmas.Bicategory.Whitehead
import Canon.Lemmas.FurtherTheory.DeloopingInclusion.CompletionTransfer
import Canon.Lemmas.FurtherTheory.DeloopingInclusion.FreeOnUnit
import Canon.Lemmas.FurtherTheory.DeloopingInclusion.ModuleCategories
import Canon.Lemmas.FurtherTheory.DeloopingInclusion.PointTensor
import Canon.Lemmas.FurtherTheory.DeloopingInclusion.SplitImages
import Canon.Lemmas.HigherFusion.Suspension.DeloopingNotComplete
import Canon.Lemmas.TensorCat.Dual.SeparableMop
import Canon.Lemmas.TensorCat.EndPairVec
import Canon.Lemmas.TensorCat.SVec
import Canon.Lemmas.TensorCat.Suspension.ModFiniteSemisimple
import Canon.Lemmas.TensorCat.WittRelation.CenterMop

/-!
# Tests for the inclusions of a delooping

The inclusion of the delooping of `A` into the module categories takes the point to `A` acted on by
itself from the right, whose module functors into any module category are their values at the unit;
`X` goes to `a ↦ X ⊗ a` and a morphism to its whiskerings. It loses and gains nothing on
1-morphisms, and for super vector spaces it tells the fermion from the unit. For matrices of vector
spaces, which are not fusion, the image of the point is a sum. The completion of the delooping is
the 2-category of module categories (Proposition 1.3.13 of Douglas and Reutter), and the inclusion
is the one into the completion followed by this equivalence. So every module category is split off
the image of the point, and a 2-functor out of the module categories is fixed on objects by its
restriction to the delooping (Corollary 1.3.14). For a fusion category some module category is not
equivalent to that image, as separable monads split among the module categories and not in the
delooping.

The one-object bicategory of `C` is the delooping of `Cᴹᵒᵖ`, and the inclusion on it is the one of
this delooping: the point goes to `C` acting on itself, and `X` to `c ↦ c ⊗ X`.

The inclusion into the idempotent completion is fully faithful too, and every 2-functor out of the
completion is fixed on objects by its restriction. For a multifusion category the completion is the
2-category of module categories, with the point going to the regular one. The inclusion is an
equivalence exactly when the delooping is idempotent complete (Proposition A.5.4), which the
delooping of a fusion category never is, no more than that of the truth values with disjunction.
-/

namespace HigherFusion.DeloopingInclusionSanity

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite Bicategory TensorCat
open FurtherTheory (deloopingInclusion)
open scoped Pseudofunctor.StrongTrans MonoidalRightAction

section Delooping

variable (k : Type w) [Field k] (A : Type u) [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [IsMultifusion k A]

/-- Every module transformation between images comes from exactly one morphism. -/
theorem deloopingInclusion_map₂_bijective {s t : MonoidalDelooping A} {X Y : s ⟶ t} :
    Function.Bijective fun f : X ⟶ Y => (deloopingInclusion k A).map₂ f := by
  refine ⟨fun f g h => Quiver.Hom.unmop_inj ?_, fun θ => ?_⟩
  · exact (MonoidalCategory.whiskerRight_iff _ _).1 (congrArg (fun m => m.1.app (𝟙_ A)) h)
  · let t : unmop (X : Aᴹᵒᵖ) ⊗ 𝟙_ A ⟶ unmop (Y : Aᴹᵒᵖ) ⊗ 𝟙_ A := θ.1.app (𝟙_ A)
    let f : unmop (X : Aᴹᵒᵖ) ⟶ unmop (Y : Aᴹᵒᵖ) :=
      (MonoidalCategoryStruct.rightUnitor _).inv ≫ t ≫ (MonoidalCategoryStruct.rightUnitor _).hom
    refine ⟨f.mop, TensorCat.Suspension.regularHom_ext ?_⟩
    change f ▷ 𝟙_ A = t
    simp [f]

end Delooping

section DeloopingMatrices

attribute [local instance] EndPair.isMultifusion

/-- The 2 × 2 matrices of vector spaces are multifusion and not fusion. There the identity of the
image of the point has an idempotent besides zero and one: the regular module category is a sum. -/
theorem exists_idempotent_id_deloopingInclusion_obj :
    ∃ p : 𝟙 ((deloopingInclusion ℂ EndPair.Cat).obj (.star _)) ⟶ 𝟙 _,
      p ≫ p = p ∧ p ≠ 0 ∧ p ≠ 𝟙 _ := by
  let F := deloopingInclusion ℂ EndPair.Cat
  let s := MonoidalDelooping.star EndPair.Cat
  let f (t : 𝟙 s ⟶ 𝟙 s) : 𝟙 (F.obj s) ⟶ 𝟙 (F.obj s) :=
    (F.mapId s).inv ≫ F.map₂ t ≫ (F.mapId s).hom
  have hf (t t' : 𝟙 s ⟶ 𝟙 s) : f t ≫ f t' = f (t ≫ t') := by simp [f]
  have hi : Function.Injective f := fun t t' h =>
    (deloopingInclusion_map₂_bijective ℂ EndPair.Cat).1
      ((cancel_epi (F.mapId s).inv).1 ((cancel_mono (F.mapId s).hom).1 (by simpa [f] using h)))
  have h₀ : f (0 : 𝟙_ EndPair.Cat ⟶ 𝟙_ EndPair.Cat).mop = 0 := by
    have : F.map₂ (show 𝟙 s ⟶ 𝟙 s from (0 : 𝟙_ EndPair.Cat ⟶ 𝟙_ EndPair.Cat).mop) = 0 :=
      Subtype.ext (NatTrans.ext (funext fun a =>
        MonoidalPreadditive.zero_whiskerRight (C := EndPair.Cat) (X := a)))
    simp [f, this]
  have h₁ : f (𝟙 _) = 𝟙 _ := by simp [f]
  let p : 𝟙_ EndPair.Cat ⟶ 𝟙_ EndPair.Cat := EndPair.mulEnd (1, 0)
  have hp : p ≫ p = p := EndPair.eq_of_value (by
    change ((1, 0) : ℂ × ℂ) • ((1, 0) : ℂ × ℂ) • ((1, 1) : ℂ × ℂ) =
      ((1, 0) : ℂ × ℂ) • ((1, 1) : ℂ × ℂ)
    simp)
  let q : 𝟙 s ⟶ 𝟙 s := p.mop
  have hq : q ≫ q = q := congrArg Quiver.Hom.mop hp
  refine ⟨f q, (hf q q).trans (congrArg f hq), fun h => ?_, fun h => ?_⟩
  · have h' : p = 0 := Quiver.Hom.mop_inj (hi (h.trans h₀.symm))
    have := congrArg EndPair.value h'
    rw [EndPair.value_mulEnd] at this
    exact one_ne_zero (congrArg Prod.fst this)
  · have h' : p = 𝟙 _ := Quiver.Hom.mop_inj (hi (h.trans h₁.symm))
    have := congrArg EndPair.value h'
    rw [EndPair.value_mulEnd] at this
    exact zero_ne_one (congrArg Prod.snd this)

end DeloopingMatrices

section DeloopingHom

variable (k : Type w) [Field k] (A : Type u) [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [IsMultifusion k A]

/-- The image of the point is free on the unit: module functors out of it into a module category
are the objects of that category. -/
theorem deloopingInclusion_obj_isFree (s : MonoidalDelooping A)
    (T : SemisimpleModuleCat.{v, u} k A) :
    ∃ E : ((deloopingInclusion k A).obj s ⟶ T) ⥤ T.carrier, E.IsEquivalence ∧
      ∀ F, E.obj F = F.functor.obj (𝟙_ A) :=
  FurtherTheory.DeloopingInclusion.exists_isEquivalence_value T

/-- Every module endofunctor of `A` comes from a 1-morphism. -/
theorem exists_deloopingInclusion_map_iso {s t : MonoidalDelooping A}
    (F : (deloopingInclusion k A).obj s ⟶ (deloopingInclusion k A).obj t) :
    ∃ X : s ⟶ t, Nonempty ((deloopingInclusion k A).map X ≅ F) :=
  let X : A := F.functor.obj (𝟙_ A)
  ⟨mop X, ⟨TensorCat.Suspension.regularHomIso _ _ (MonoidalCategoryStruct.rightUnitor X)⟩⟩

/-- The inclusion is an equivalence on the categories of 1-morphisms. -/
theorem isEquivalence_deloopingInclusion_mapFunctor (s t : MonoidalDelooping A) :
    ((deloopingInclusion k A).mapFunctor s t).IsEquivalence where
  faithful := ⟨fun h => (deloopingInclusion_map₂_bijective k A).1 h⟩
  full := ⟨fun θ => (deloopingInclusion_map₂_bijective k A).2 θ⟩
  essSurj := ⟨fun F => exists_deloopingInclusion_map_iso k A F⟩

end DeloopingHom

section DeloopingModules

variable (k : Type w) [Field k] (A : Type (max u v)) [Category.{v} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

section Multifusion

variable [IsMultifusion k A]

/-- Every module category other than zero receives a 1-morphism other than zero from the image of
the point. -/
theorem exists_hom_from_deloopingInclusion_obj (s : MonoidalDelooping A)
    (X : SemisimpleModuleCat.{v, max u v} k A) (hX : ¬ Limits.IsZero (𝟙 X)) :
    ∃ f : (deloopingInclusion k A).obj s ⟶ X, ¬ Limits.IsZero f :=
  SemisimpleModuleCat.exists_hom_from_regular k A X hX

variable [IsAlgClosed k] [CharZero k]

open HigherFusion.Suspension FurtherTheory.DeloopingInclusion SeparableMonad in
set_option backward.isDefEq.respectTransparency false in
/-- The completion of the delooping is the 2-category of module categories, a separable algebra
going to its left modules (Proposition 1.3.13), and the inclusion of the delooping is the one into
the completion followed by this equivalence. -/
theorem exists_isEquivalence_comp_inclusion
    [∀ s t : MonoidalDelooping A, IsIdempotentComplete (s ⟶ t)] :
    ∃ E : SeparableMonad (MonoidalDelooping A) ⥤ᵖ SemisimpleModuleCat.{v, max u v} k A,
      E.IsEquivalence ∧ (∀ P, Nonempty ((E.obj P).carrier ≌ CategoryTheory.Mod A P.algebra.X)) ∧
        Bicategory.Equivalent _ (deloopingInclusion k A)
          ((IdempotentCompletion.inclusion (MonoidalDelooping A)).comp E) := by
  have := IsLocallyFinite.isIdempotentComplete k A
  have := IsMultitensor.hasCoequalizers k A
  have := IsMultitensor.preservesColimits_tensorLeft k (C := A)
  have := IsMultitensor.preservesColimits_tensorRight k (C := A)
  let I := IdempotentCompletion.inclusion (MonoidalDelooping A)
  let E := leftModPseudofunctor k A
  let nat (x : A) :
      mulLeftHom k x ≫ toPointModules k ≅ toPointModules k ≫ leftModMap k (pointBimod x) :=
    TensorCat.Suspension.homIsoMk
      (NatIso.ofComponents (fun a => pointProjection x a) fun f =>
        Mod.hom_ext _ _ (pointProjection_natural x f))
      fun (m : A) c => Mod.hom_ext _ _ ((pointProjection_act x m c).trans
        (congrArg (· ≫ pointπ x m ▷ c) (Category.comp_id (α_ x m c).inv).symm))
  let θ : Pseudofunctor.StrongTrans (deloopingInclusion k A) (I.comp E) :=
    { app := fun _ => toPointModules k
      naturality := fun X => nat (unmop (X : Aᴹᵒᵖ))
      naturality_naturality := fun {_ _ X Y} f =>
        Subtype.ext (NatTrans.ext (funext fun (m : A) => Mod.hom_ext _ _
          (pointProjection_map₂ k (x := unmop (X : Aᴹᵒᵖ)) (y := unmop (Y : Aᴹᵒᵖ)) (I.map₂ f) m)))
      naturality_id := fun a => by
        obtain rfl : a = MonoidalDelooping.star A := rfl
        refine Subtype.ext (NatTrans.ext (funext fun (m : A) => Mod.hom_ext _ _ ?_))
        refine (pointProjection_id k (I.mapId (.star A)).hom rfl m).trans ?_
        change _ = (MonoidalCategoryStruct.leftUnitor m).hom ≫ 𝟙 m ≫ 𝟙 m
        rw [Category.comp_id, Category.comp_id]
      naturality_comp := fun {a b c} X Y => by
        obtain rfl : a = MonoidalDelooping.star A := rfl
        obtain rfl : b = MonoidalDelooping.star A := rfl
        obtain rfl : c = MonoidalDelooping.star A := rfl
        refine Subtype.ext (NatTrans.ext (funext fun (m : A) => Mod.hom_ext _ _ ?_))
        refine (pointProjection_comp k (unmop (X : Aᴹᵒᵖ)) (unmop (Y : Aᴹᵒᵖ)) (I.mapComp X Y).hom
          (congrArg Quiver.Hom.unmop (IdempotentCompletion.ofHomCompIso_hom X Y)) m).trans ?_
        change _ = (MonoidalCategoryStruct.associator (unmop (Y : Aᴹᵒᵖ)) (unmop (X : Aᴹᵒᵖ)) m).hom ≫
          𝟙 _ ≫ pointπ (unmop (Y : Aᴹᵒᵖ)) (unmop (X : Aᴹᵒᵖ) ⊗ m) ≫ 𝟙 _ ≫
            ((Bimod.leftModTensor (bimod (pointBimod (unmop (Y : Aᴹᵒᵖ))))).map
              (pointProjection (unmop (X : Aᴹᵒᵖ)) m).hom).hom ≫ 𝟙 _
        simp only [Category.id_comp, Category.comp_id] }
  exact ⟨E, leftModPseudofunctor_isEquivalence k, fun P => ⟨CategoryTheory.Equivalence.refl⟩,
    Pseudofunctor.StrongTrans.equivalent_of_app θ fun _ =>
      ⟨ofPointModules k, ⟨(pointModulesEquivalence k (A := A)).unit⟩,
        ⟨(pointModulesEquivalence k (A := A)).counit⟩⟩⟩

/-- A 2-functor from the module categories into a 2-category whose idempotent 2-morphisms split is
fixed on objects by its restriction to the delooping (uniqueness in Corollary 1.3.14): every module
category is split off the image of the point. -/
theorem nonempty_equivalence_of_comp_deloopingInclusion {D : Type*} [Bicategory D]
    [∀ a b : D, IsIdempotentComplete (a ⟶ b)]
    (G G' : SemisimpleModuleCat.{v, max u v} k A ⥤ᵖ D)
    (e : Bicategory.Equivalence ((deloopingInclusion k A).comp G)
      ((deloopingInclusion k A).comp G')) (X : SemisimpleModuleCat.{v, max u v} k A) :
    Nonempty (Bicategory.Equivalence (G.obj X) (G'.obj X)) := by
  obtain ⟨t, m, h⟩ := FurtherTheory.DeloopingInclusion.exists_splitsThrough_regular k X
  have := isEquivalence_deloopingInclusion_mapFunctor k A (.star A) (.star A)
  obtain ⟨q, n, h'⟩ := FurtherTheory.DeloopingInclusion.exists_splitsThrough_map
    (deloopingInclusion k A) (a := .star A) h
  exact FurtherTheory.DeloopingInclusion.nonempty_equivalence_of_comp _ G G' e h'

end Multifusion

attribute [local instance] mopPreadditiveStructure mopLinearStructure

/-- For a fusion category over an algebraically closed field the inclusion is no equivalence:
separable monads split among the module categories and not in the delooping. -/
theorem not_isEquivalence_deloopingInclusion [IsAlgClosed k] [IsFusion k A] :
    ¬ (deloopingInclusion k A).IsEquivalence := fun h =>
  have := IsFusion.mop k A
  have : MonoidalPreadditive Aᴹᵒᵖ := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k Aᴹᵒᵖ := IsMultitensor.monoidalLinear
  not_separableMonadsSplit_of_isFusion Aᴹᵒᵖ k
    (FurtherTheory.DeloopingInclusion.separableMonadsSplit_of_isEquivalence _ h
      (SemisimpleModuleCat.separableMonadsSplit k A))

/-- So it does not reach every module category. -/
theorem exists_not_equivalent_deloopingInclusion_obj [IsAlgClosed k] [IsFusion k A] :
    ∃ X : SemisimpleModuleCat.{v, max u v} k A, ∀ s,
      ¬ Bicategory.Equivalent _ ((deloopingInclusion k A).obj s) X := by
  by_contra! h
  exact not_isEquivalence_deloopingInclusion k A
    (Pseudofunctor.isEquivalence_of_essSurj_of_mapFunctor _ h
      (isEquivalence_deloopingInclusion_mapFunctor k A))

end DeloopingModules

section DeloopingValues

variable (k : Type w) [Field k] (A : Type u) [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [IsMultifusion k A]

/-- The point goes to `A`. -/
theorem deloopingInclusion_obj_carrier (s : MonoidalDelooping A) :
    ((deloopingInclusion k A).obj s).carrier = A := rfl

/-- `A` acts there by its tensor product, on the right. -/
theorem deloopingInclusion_obj_act (s : MonoidalDelooping A) (a c : A) :
    (show ((deloopingInclusion k A).obj s).carrier from a) ⊙ᵣ c = a ⊗ c := rfl

/-- A 1-morphism `X` goes to `a ↦ X ⊗ a`. -/
theorem deloopingInclusion_map_obj {s t : MonoidalDelooping A} (X : s ⟶ t) (a : A) :
    ((deloopingInclusion k A).map X).functor.obj a = unmop (X : Aᴹᵒᵖ) ⊗ a := rfl

/-- This functor commutes with the action by the associator of `X`, `a` and `c`. -/
theorem deloopingInclusion_map_μᵣ {s t : MonoidalDelooping A} (X : s ⟶ t) (a c : A) :
    Functor.LaxRightLinear.μᵣ ((deloopingInclusion k A).map X).functor a c =
      (α_ (unmop (X : Aᴹᵒᵖ)) a c).hom := rfl

/-- A morphism `f` goes to the transformation with the components `f ⊗ a`. -/
theorem deloopingInclusion_map₂_app {s t : MonoidalDelooping A} {X Y : s ⟶ t} (f : X ⟶ Y)
    (a : A) :
    ((deloopingInclusion k A).map₂ f).1.app a = Quiver.Hom.unmop (C := A) f ▷ a := rfl

/-- The identity 1-morphism is compared with the identity functor by `𝟙 ⊗ a ≅ a`. -/
theorem deloopingInclusion_mapId_app (s : MonoidalDelooping A) (a : A) :
    ((deloopingInclusion k A).mapId s).hom.1.app a = (λ_ a).hom := rfl

/-- A composite is compared with the composite functor by `(Y ⊗ X) ⊗ a ≅ Y ⊗ (X ⊗ a)`. -/
theorem deloopingInclusion_mapComp_app {r s t : MonoidalDelooping A} (X : r ⟶ s) (Y : s ⟶ t)
    (a : A) :
    ((deloopingInclusion k A).mapComp X Y).hom.1.app a =
      (α_ (unmop (Y : Aᴹᵒᵖ)) (unmop (X : Aᴹᵒᵖ)) a).hom := rfl

/-- At the unit, where `X ⊗ 𝟙` is `X`, the comparison of a composite is the identity. -/
theorem deloopingInclusion_mapComp_app_unit {r s t : MonoidalDelooping A} (X : r ⟶ s)
    (Y : s ⟶ t) :
    (show (unmop (Y : Aᴹᵒᵖ) ⊗ unmop (X : Aᴹᵒᵖ)) ⊗ 𝟙_ A ⟶ _ ⊗ _ ⊗ 𝟙_ A from
        ((deloopingInclusion k A).mapComp X Y).hom.1.app (𝟙_ A)) ≫
          unmop (Y : Aᴹᵒᵖ) ◁ (ρ_ (unmop (X : Aᴹᵒᵖ))).hom =
      (ρ_ (unmop (Y : Aᴹᵒᵖ) ⊗ unmop (X : Aᴹᵒᵖ))).hom :=
  (rightUnitor_tensor_hom _ _).symm

end DeloopingValues

section DeloopingSuperVectorSpaces

/-- The fermion as a 1-morphism of the delooping of super vector spaces. -/
abbrev deloopedFermion : MonoidalDelooping.star SVec.1 ⟶ .star SVec.1 := mop SVec.fermion

/-- The fermion does not go to the identity. -/
theorem not_nonempty_deloopingInclusion_map_fermion_iso_id :
    ¬ Nonempty ((deloopingInclusion ℂ SVec.1).map deloopedFermion ≅ 𝟙 _) := by
  rintro ⟨e⟩
  refine SVec.not_nonempty_fermion_iso_unit
    ⟨(MonoidalCategoryStruct.rightUnitor SVec.fermion).symm ≪≫ ?_⟩
  exact ⟨e.hom.1.app (𝟙_ SVec.1), e.inv.1.app (𝟙_ SVec.1),
    congrArg (fun m => m.1.app (𝟙_ SVec.1)) e.hom_inv_id,
    congrArg (fun m => m.1.app (𝟙_ SVec.1)) e.inv_hom_id⟩

end DeloopingSuperVectorSpaces

section SingleObj

open FurtherTheory (onSingleObj)

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The one-object bicategory of `C` is the delooping of `Cᴹᵒᵖ`. -/
theorem isEquivalence_onSingleObj_id :
    (onSingleObj (Pseudofunctor.id (MonoidalDelooping Cᴹᵒᵖ))).IsEquivalence := by
  refine Pseudofunctor.isEquivalence_of_essSurj_of_mapFunctor _
    (fun _ => ⟨.star C, 𝟙 _, 𝟙 _, ⟨(Bicategory.leftUnitor _).symm⟩, ⟨Bicategory.leftUnitor _⟩⟩)
    fun s t => { faithful := ⟨fun h => ?_⟩, full := ⟨fun f => ?_⟩, essSurj := ⟨fun X => ?_⟩ }
  · exact congrArg (fun g => g.unmop.unmop) h
  · exact ⟨f.unmop.unmop, rfl⟩
  · exact ⟨unmop (unmop (X : Cᴹᵒᵖᴹᵒᵖ)), ⟨Iso.refl X⟩⟩

/-- To read a pseudofunctor on the one-object bicategory of `C` is to compose it with this
equivalence. -/
theorem onSingleObj_eq_comp {D : Type*} [Bicategory D] (F : MonoidalDelooping Cᴹᵒᵖ ⥤ᵖ D) :
    onSingleObj F = (onSingleObj (Pseudofunctor.id (MonoidalDelooping Cᴹᵒᵖ))).comp F := by
  have h {F G : MonoidalSingleObj C ⥤ᵖ D} (h : F.toPrelaxFunctor = G.toPrelaxFunctor)
      (hi : HEq F.mapId G.mapId) (hc : HEq (@F.mapComp) (@G.mapComp)) : F = G := by
    cases F; cases G; cases h; cases hi; cases hc; rfl
  have h' {X Y : D} {f g : X ⟶ Y} (i : f ⟶ g) {j : f ⟶ f} (hj : j = 𝟙 f) : i = j ≫ i := by
    rw [hj, Category.id_comp]
  exact h rfl (heq_of_eq (funext fun _ => Iso.ext (h' _ (F.map₂_id _))))
    (heq_of_eq (funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
      Iso.ext (h' _ (F.map₂_id _))))

end SingleObj

section Matrices

attribute [local instance high] Preadditive.monoidalOpposite Linear.monoidalOpposite

attribute [local instance] MonoidalPreadditive.monoidalOpposite MonoidalLinear.monoidalOpposite
  EndPair.isMultifusion

/-- The 2 × 2 matrices of vector spaces, multiplied in the other order, are multifusion. -/
theorem isMultifusion_mop_endPair : IsMultifusion ℂ EndPair.Catᴹᵒᵖ :=
  have : (unmopFunctor EndPair.Cat).Additive := ⟨rfl⟩
  have : (unmopFunctor EndPair.Cat).Linear ℂ := ⟨fun _ _ => rfl⟩
  IsMultifusion.mop ℂ

attribute [local instance] isMultifusion_mop_endPair

/-- The 2 × 2 matrices of vector spaces are multifusion and not fusion. There the identity of the
image of the point has an idempotent besides zero and one: the regular module category is a sum. -/
theorem exists_idempotent_id_inclusion_obj :
    ∃ p : 𝟙 ((HigherFusion.Suspension.inclusion ℂ EndPair.Cat).obj (MonoidalSingleObj.star _)) ⟶
        𝟙 _, p ≫ p = p ∧ p ≠ 0 ∧ p ≠ 𝟙 _ := by
  let F := HigherFusion.Suspension.inclusion ℂ EndPair.Cat
  let s := MonoidalSingleObj.star EndPair.Cat
  let f (t : 𝟙 s ⟶ 𝟙 s) : 𝟙 (F.obj s) ⟶ 𝟙 (F.obj s) :=
    (F.mapId s).inv ≫ F.map₂ t ≫ (F.mapId s).hom
  have hf (t t' : 𝟙 s ⟶ 𝟙 s) : f t ≫ f t' = f (t ≫ t') := by simp [f]
  have hi : Function.Injective f := fun t t' h => by
    have h' : F.map₂ t = F.map₂ t' :=
      (cancel_epi (F.mapId s).inv).1 ((cancel_mono (F.mapId s).hom).1 (by simpa [f] using h))
    exact (MonoidalCategory.whiskerLeft_iff (C := EndPair.Cat) t t').1
      (congrArg (fun m => (m.1.app (mop (𝟙_ EndPair.Cat))).unmop) h')
  have h₀ : f (0 : 𝟙_ EndPair.Cat ⟶ 𝟙_ EndPair.Cat) = 0 := by
    have : F.map₂ (show 𝟙 s ⟶ 𝟙 s from (0 : 𝟙_ EndPair.Cat ⟶ 𝟙_ EndPair.Cat)) = 0 :=
      Subtype.ext (NatTrans.ext (funext fun a =>
        MonoidalPreadditive.zero_whiskerRight (C := EndPair.Catᴹᵒᵖ) (X := a)))
    simp [f, this]
  have h₁ : f (𝟙 _) = 𝟙 _ := by simp [f]
  refine ⟨f (EndPair.mulEnd (1, 0)), ?_, fun h => ?_, fun h => ?_⟩
  · refine (hf _ _).trans (congrArg f (EndPair.eq_of_value ?_))
    change ((1, 0) : ℂ × ℂ) • ((1, 0) : ℂ × ℂ) • ((1, 1) : ℂ × ℂ) =
      ((1, 0) : ℂ × ℂ) • ((1, 1) : ℂ × ℂ)
    simp
  · have := congrArg EndPair.value (hi (h.trans h₀.symm))
    rw [EndPair.value_mulEnd] at this
    exact one_ne_zero (congrArg Prod.fst this)
  · have := congrArg EndPair.value (hi (h.trans h₁.symm))
    rw [EndPair.value_mulEnd] at this
    exact zero_ne_one (congrArg Prod.snd this)

end Matrices

section General

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [Preadditive Cᴹᵒᵖ] [Linear k Cᴹᵒᵖ] [MonoidalPreadditive Cᴹᵒᵖ] [MonoidalLinear k Cᴹᵒᵖ]
  [IsMultifusion k Cᴹᵒᵖ]

/-- The inclusion on the one-object bicategory of `C` is that of the delooping of `Cᴹᵒᵖ`, after an
equivalence of the two bicategories. -/
theorem exists_isEquivalence_comp_deloopingInclusion :
    ∃ E : MonoidalSingleObj C ⥤ᵖ MonoidalDelooping Cᴹᵒᵖ, E.IsEquivalence ∧
      HigherFusion.Suspension.inclusion k C = E.comp (deloopingInclusion k Cᴹᵒᵖ) :=
  ⟨_, isEquivalence_onSingleObj_id C, onSingleObj_eq_comp C _⟩

/-- The image of the point is free on the unit: module functors out of it into a module category
are the objects of that category. -/
theorem inclusion_obj_isFree (s : MonoidalSingleObj C) (T : SemisimpleModuleCat.{v, u} k Cᴹᵒᵖ) :
    ∃ E : (((HigherFusion.Suspension.inclusion k C).obj s ⟶ T) ⥤ T.carrier), E.IsEquivalence ∧
      ∀ F, E.obj F = F.functor.obj (𝟙_ Cᴹᵒᵖ) :=
  FurtherTheory.DeloopingInclusion.exists_isEquivalence_value T

/-- No morphism is lost. -/
theorem inclusion_map₂_injective {a b : MonoidalSingleObj C} {X Y : a ⟶ b} :
    Function.Injective
      (fun η : X ⟶ Y => (HigherFusion.Suspension.inclusion k C).map₂ η) := fun η θ h => by
  have h' : MonoidalCategoryStruct.whiskerLeft (𝟙_ C) (η : (X : C) ⟶ (Y : C)) =
      MonoidalCategoryStruct.whiskerLeft (𝟙_ C) (θ : (X : C) ⟶ (Y : C)) :=
    congrArg (fun m => (m.1.app (mop (𝟙_ C))).unmop) h
  exact (MonoidalCategory.whiskerLeft_iff (C := C) η θ).1 h'

/-- Every module transformation between images comes from exactly one morphism. -/
theorem inclusion_map₂_bijective {a b : MonoidalSingleObj C} {X Y : a ⟶ b} :
    Function.Bijective
      (fun η : X ⟶ Y => (HigherFusion.Suspension.inclusion k C).map₂ η) := by
  refine ⟨inclusion_map₂_injective k C, fun θ => ?_⟩
  let t : 𝟙_ C ⊗ (X : C) ⟶ 𝟙_ C ⊗ (Y : C) := (θ.1.app (mop (𝟙_ C))).unmop
  let η : (X : C) ⟶ (Y : C) := (MonoidalCategoryStruct.leftUnitor _).inv ≫ t ≫
    (MonoidalCategoryStruct.leftUnitor _).hom
  refine ⟨η, TensorCat.Suspension.regularHom_ext (Quiver.Hom.unmop_inj ?_)⟩
  change MonoidalCategoryStruct.whiskerLeft (𝟙_ C) η = t
  simp [η]

/-- Every module endofunctor of `C` comes from a 1-morphism. -/
theorem exists_map_iso {a b : MonoidalSingleObj C}
    (F : (HigherFusion.Suspension.inclusion k C).obj a ⟶
      (HigherFusion.Suspension.inclusion k C).obj b) :
    ∃ X : a ⟶ b, Nonempty ((HigherFusion.Suspension.inclusion k C).map X ≅ F) :=
  let X : C := (F.functor.obj (mop (𝟙_ C))).unmop
  ⟨X, ⟨TensorCat.Suspension.regularHomIso _ _ (MonoidalCategoryStruct.leftUnitor X).mop⟩⟩

/-- The inclusion is an equivalence on the categories of 1-morphisms. -/
theorem isEquivalence_inclusion_mapFunctor (a b : MonoidalSingleObj C) :
    ((HigherFusion.Suspension.inclusion k C).mapFunctor a b).IsEquivalence where
  faithful := ⟨fun h => inclusion_map₂_injective k C h⟩
  full := ⟨fun θ => (inclusion_map₂_bijective k C).2 θ⟩
  essSurj := ⟨fun F => exists_map_iso k C F⟩

/-- The point goes to `C`. -/
theorem inclusion_obj_carrier (s : MonoidalSingleObj C) :
    ((HigherFusion.Suspension.inclusion k C).obj s).carrier = Cᴹᵒᵖ := rfl

/-- A 1-morphism `X` goes to `c ↦ c ⊗ X`. -/
theorem inclusion_map_obj {a b : MonoidalSingleObj C} (X : a ⟶ b) (c : C) :
    ((HigherFusion.Suspension.inclusion k C).map X).functor.obj (mop c) =
      mop (c ⊗ (X : C)) := rfl

/-- A morphism goes to its whiskering by the argument. -/
theorem inclusion_map₂_app {a b : MonoidalSingleObj C} {X Y : a ⟶ b} (η : X ⟶ Y) (c : C) :
    ((HigherFusion.Suspension.inclusion k C).map₂ η).1.app (mop c) =
      Quiver.Hom.mop (C := C) (MonoidalCategoryStruct.whiskerLeft c (η : (X : C) ⟶ (Y : C))) := rfl

/-- The identity 1-morphism is compared with the identity functor by `c ⊗ 𝟙 ≅ c`. -/
theorem inclusion_mapId_app (s : MonoidalSingleObj C) (c : C) :
    (((HigherFusion.Suspension.inclusion k C).mapId s).hom.1.app (mop c)).unmop =
      (MonoidalCategoryStruct.rightUnitor c).hom := rfl

/-- A composite is compared with the composite functor by `c ⊗ (X ⊗ Y) ≅ (c ⊗ X) ⊗ Y`. -/
theorem inclusion_mapComp_app {a b d : MonoidalSingleObj C} (X : a ⟶ b) (Y : b ⟶ d) (c : C) :
    (((HigherFusion.Suspension.inclusion k C).mapComp X Y).hom.1.app (mop c)).unmop =
      (MonoidalCategoryStruct.associator c (X : C) (Y : C)).inv := rfl

/-- At the unit, where `𝟙 ⊗ X` is `X`, the comparison of a composite is the identity. -/
theorem inclusion_mapComp_app_unit {a b d : MonoidalSingleObj C} (X : a ⟶ b) (Y : b ⟶ d) :
    (((HigherFusion.Suspension.inclusion k C).mapComp X Y).hom.1.app (mop (𝟙_ C))).unmop ≫
        MonoidalCategoryStruct.whiskerRight (MonoidalCategoryStruct.leftUnitor (X : C)).hom
          (Y : C) =
      (MonoidalCategoryStruct.leftUnitor
        (MonoidalCategoryStruct.tensorObj (X : C) (Y : C))).hom :=
  (leftUnitor_tensor_hom (C := C) X Y).symm

end General

section ModuleCategories

variable (k : Type w) [Field k] (B : Type (max u v)) [Category.{v} B] [MonoidalCategory B]

/-- A 2-functor from the module categories into a 2-category whose idempotent 2-morphisms split is
fixed on objects by its restriction to the delooping (uniqueness in Corollary 1.3.14): every module
category is split off the image of the point. -/
theorem nonempty_equivalence_of_comp_inclusion [Preadditive Bᴹᵒᵖ] [Linear k Bᴹᵒᵖ]
    [MonoidalPreadditive Bᴹᵒᵖ] [MonoidalLinear k Bᴹᵒᵖ] [IsMultifusion k Bᴹᵒᵖ] [IsAlgClosed k]
    [CharZero k] {D : Type*} [Bicategory D] [∀ a b : D, IsIdempotentComplete (a ⟶ b)]
    (G G' : SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ ⥤ᵖ D)
    (e : Bicategory.Equivalence ((HigherFusion.Suspension.inclusion k B).comp G)
      ((HigherFusion.Suspension.inclusion k B).comp G'))
    (X : SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ) :
    Nonempty (Bicategory.Equivalence (G.obj X) (G'.obj X)) := by
  obtain ⟨t, m, h⟩ := FurtherTheory.DeloopingInclusion.exists_splitsThrough_regular k X
  have := isEquivalence_inclusion_mapFunctor k B (.star B) (.star B)
  obtain ⟨q, n, h'⟩ := FurtherTheory.DeloopingInclusion.exists_splitsThrough_map
    (HigherFusion.Suspension.inclusion k B) (a := .star B) h
  exact FurtherTheory.DeloopingInclusion.nonempty_equivalence_of_comp _ G G' e h'

/-- Every module category other than zero receives a 1-morphism other than zero from the image of
the point. -/
theorem exists_hom_from_inclusion_obj [Preadditive Bᴹᵒᵖ] [Linear k Bᴹᵒᵖ]
    [MonoidalPreadditive Bᴹᵒᵖ] [MonoidalLinear k Bᴹᵒᵖ] [IsMultifusion k Bᴹᵒᵖ]
    (s : MonoidalSingleObj B) (X : SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ)
    (hX : ¬ Limits.IsZero (𝟙 X)) :
    ∃ f : (HigherFusion.Suspension.inclusion k B).obj s ⟶ X, ¬ Limits.IsZero f :=
  SemisimpleModuleCat.exists_hom_from_regular k Bᴹᵒᵖ X hX

attribute [local instance] Preadditive.monoidalOpposite Linear.monoidalOpposite
  MonoidalPreadditive.monoidalOpposite MonoidalLinear.monoidalOpposite

variable [Preadditive B] [Linear k B] [MonoidalPreadditive B] [MonoidalLinear k B]

omit [MonoidalPreadditive B] [MonoidalLinear k B] in
/-- The monoidal opposite of a fusion category is multifusion. -/
theorem isMultifusion_mop [IsFusion k B] : IsMultifusion k Bᴹᵒᵖ :=
  have : (unmopFunctor B).Additive := ⟨rfl⟩
  have : (unmopFunctor B).Linear k := ⟨fun _ _ => rfl⟩
  IsMultifusion.mop k

attribute [local instance] isMultifusion_mop

/-- For a fusion category over an algebraically closed field the inclusion is no equivalence:
separable monads split among the module categories and not in the delooping. -/
theorem not_isEquivalence_inclusion [IsAlgClosed k] [IsFusion k B] :
    ¬ (HigherFusion.Suspension.inclusion k B).IsEquivalence := fun h =>
  not_separableMonadsSplit_of_isFusion B k
    (FurtherTheory.DeloopingInclusion.separableMonadsSplit_of_isEquivalence _ h
      (SemisimpleModuleCat.separableMonadsSplit k Bᴹᵒᵖ))

/-- So it does not reach every module category. -/
theorem exists_not_equivalent_inclusion_obj [IsAlgClosed k] [IsFusion k B] :
    ∃ X : SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ, ∀ s,
      ¬ Bicategory.Equivalent _ ((HigherFusion.Suspension.inclusion k B).obj s) X := by
  by_contra! h
  exact not_isEquivalence_inclusion k B
    (Pseudofunctor.isEquivalence_of_essSurj_of_mapFunctor _ h
      (isEquivalence_inclusion_mapFunctor k B))

end ModuleCategories

section TruthValues

open MonadBimod

/-- The two truth values with disjunction as tensor product. -/
@[instance_reducible]
def boolOr : MonoidalCategory Bool where
  tensorObj a b := a || b
  tensorUnit := false
  whiskerLeft a _ _ f := homOfLE (by have := leOfHom f; revert this; revert a; decide +revert)
  whiskerRight f b := homOfLE (by have := leOfHom f; revert this; revert b; decide +revert)
  tensorHom f g :=
    homOfLE (by have h := leOfHom f; have h' := leOfHom g; revert h h'; decide +revert)
  associator a b c := eqToIso (Bool.or_assoc a b c)
  leftUnitor a := eqToIso (Bool.false_or a)
  rightUnitor a := eqToIso (Bool.or_false a)
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

attribute [local instance] boolOr

/-- Between two 1-morphisms of the delooping of the truth values there is at most one
2-morphism. -/
theorem subsingleton_hom_bool {a b : MonoidalSingleObj Bool} (f g : a ⟶ b) :
    Subsingleton (f ⟶ g) :=
  inferInstanceAs (Subsingleton ((id (α := Bool) f) ⟶ (id (α := Bool) g)))

attribute [local instance] subsingleton_hom_bool

/-- The delooping of the truth values is locally idempotent complete. -/
theorem isIdempotentComplete_hom_bool (a b : MonoidalSingleObj Bool) :
    IsIdempotentComplete (a ⟶ b) :=
  ⟨fun X _ _ => ⟨X, 𝟙 X, 𝟙 X, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

attribute [local instance] isIdempotentComplete_hom_bool

/-- Truth, a 1-morphism of the point to itself. -/
abbrev truth : MonoidalSingleObj.star Bool ⟶ MonoidalSingleObj.star Bool := (true : Bool)

/-- Truth is a monad, disjunction being its multiplication. -/
@[instance_reducible]
def truthMonad : MonObj truth where
  one := (homOfLE (show false ≤ true by decide) : (false : Bool) ⟶ true)
  mul := (homOfLE (show (true || true) ≤ true by decide) : (true || true : Bool) ⟶ true)
  one_mul := Subsingleton.elim _ _
  mul_one := Subsingleton.elim _ _
  mul_assoc := Subsingleton.elim _ _

attribute [local instance] truthMonad

/-- Truth is a separable monad. -/
def truthSeparableMonad : SeparableMonad (MonoidalSingleObj Bool) where
  obj := MonoidalSingleObj.star Bool
  p := truth
  separable := ⟨⟨(homOfLE (show true ≤ (true || true) by decide) : (true : Bool) ⟶ (true || true)),
    Subsingleton.elim _ _,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- A 2-morphism between 1-morphisms of the delooping is an inequality of truth values. -/
theorem le_of_twoHom {a b : MonoidalSingleObj Bool} {f g : a ⟶ b} (η : f ⟶ g) :
    id (α := Bool) f ≤ id (α := Bool) g :=
  leOfHom (show id (α := Bool) f ⟶ id (α := Bool) g from η)

/-- The inclusion is not always essentially surjective: truth is no image of the point. -/
theorem isEmpty_equivalence_truth (s : MonoidalSingleObj Bool) :
    IsEmpty (Bicategory.Equivalence truthSeparableMonad
      ((HigherFusion.Suspension.completionInclusion Bool).obj s)) := by
  refine ⟨fun e => ?_⟩
  have hM : (id (α := Bool) e.hom.X) = true := by
    have h : (true || id (α := Bool) e.hom.X) ≤ id (α := Bool) e.hom.X := le_of_twoHom e.hom.actDom
    revert h; generalize id (α := Bool) e.hom.X = m; revert m; decide
  have h : (id (α := Bool) e.hom.X) ≤ false := by
    have h' := le_of_twoHom ((IdempotentCompletion.rel e.inv e.hom).π ≫ e.counit.hom.hom)
    have h'' : (id (α := Bool) e.inv.X || id (α := Bool) e.hom.X) ≤ false := by
      exact h'
    revert h''; generalize id (α := Bool) e.inv.X = n; generalize id (α := Bool) e.hom.X = m
    revert n m; decide
  rw [hM] at h
  exact absurd h (by decide)

end TruthValues

section Completion

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [∀ a b : MonoidalSingleObj C, IsIdempotentComplete (a ⟶ b)]

/-- A 2-functor from the completion into a 2-category whose idempotent 2-morphisms split is fixed on
objects by its restriction to the delooping: every separable monad is split off the image of the
point. -/
theorem nonempty_equivalence_of_comp_completionInclusion {D : Type*} [Bicategory D]
    [∀ a b : D, IsIdempotentComplete (a ⟶ b)] (G G' : SeparableMonad (MonoidalSingleObj C) ⥤ᵖ D)
    (e : Bicategory.Equivalence ((HigherFusion.Suspension.completionInclusion C).comp G)
      ((HigherFusion.Suspension.completionInclusion C).comp G'))
    (P : SeparableMonad (MonoidalSingleObj C)) :
    Nonempty (Bicategory.Equivalence (G.obj P) (G'.obj P)) :=
  FurtherTheory.DeloopingInclusion.nonempty_equivalence_of_comp
    (HigherFusion.Suspension.completionInclusion C) G G' e (splitsThrough_inclusion P)

/-- If the delooping is idempotent complete, every separable monad is equivalent to the image of
the point. -/
theorem nonempty_equivalence_of_isIdempotentComplete
    [h : Bicategory.IsIdempotentComplete (MonoidalSingleObj C)]
    (P : SeparableMonad (MonoidalSingleObj C)) :
    ∃ s, Nonempty (Bicategory.Equivalence P
      ((HigherFusion.Suspension.completionInclusion C).obj s)) := by
  obtain ⟨b, l, r, S, hS⟩ := h.isSeparablySplit P.obj P.p P.separable
  exact ⟨b, IdempotentCompletionSanity.nonempty_equivalence_trivial S hS⟩

/-- The delooping is idempotent complete if and only if the inclusion into the completion is an
equivalence (Proposition A.5.4). -/
theorem isEquivalence_completionInclusion_iff :
    (HigherFusion.Suspension.completionInclusion C).IsEquivalence ↔
      Bicategory.IsIdempotentComplete (MonoidalSingleObj C) := by
  refine ⟨fun h => FurtherTheory.DeloopingInclusion.isIdempotentComplete_of_separableMonadsSplit
    (HigherFusion.separableMonadsSplit_of_isEquivalence_inclusion h), fun h => ?_⟩
  exact HigherFusion.isEquivalence_inclusion_iff.2 fun P =>
    nonempty_equivalence_of_isIdempotentComplete C P

/-- For a fusion category the inclusion is no equivalence: it does not reach every separable
monad. -/
theorem not_isEquivalence_completionInclusion_of_isFusion (k : Type w) [Field k] [Preadditive C]
    [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] :
    ¬ (HigherFusion.Suspension.completionInclusion C).IsEquivalence :=
  HigherFusion.not_isEquivalence_inclusion_of_isFusion C k

/-- The delooping of a fusion category is not idempotent complete. -/
theorem not_isIdempotentComplete_of_isFusion (k : Type w) [Field k] [Preadditive C]
    [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] :
    ¬ Bicategory.IsIdempotentComplete (MonoidalSingleObj C) := fun h =>
  not_isEquivalence_completionInclusion_of_isFusion C k
    ((isEquivalence_completionInclusion_iff C).2 h)

/-- Every map of bimodules between identity monads comes from exactly one 2-morphism. -/
theorem completionInclusion_map₂_bijective {a b : MonoidalSingleObj C} {f g : a ⟶ b} :
    Function.Bijective fun η : f ⟶ g =>
      (HigherFusion.Suspension.completionInclusion C).map₂ η :=
  ⟨fun _ _ h => congrArg MonadBimod.Hom.hom h, fun θ => ⟨θ.hom, MonadBimod.Hom.ext rfl⟩⟩

/-- Every bimodule between the images of the point comes from a 1-morphism. -/
theorem exists_completionInclusion_map_iso {a b : MonoidalSingleObj C}
    (F : (HigherFusion.Suspension.completionInclusion C).obj a ⟶
      (HigherFusion.Suspension.completionInclusion C).obj b) :
    ∃ f : a ⟶ b, Nonempty ((HigherFusion.Suspension.completionInclusion C).map f ≅ F) := by
  have hd : F.actDom = (Bicategory.leftUnitor F.X).hom := by
    refine (cancel_epi (Bicategory.leftUnitor F.X).inv).1 ?_
    rw [Iso.inv_hom_id]
    have h := F.one_actDom
    change _ ≫ Bicategory.whiskerRight (𝟙 _) _ ≫ _ = _ at h
    erw [Bicategory.id_whiskerRight, Category.id_comp] at h
    exact h
  have hc : F.actCod = (Bicategory.rightUnitor F.X).hom := by
    refine (cancel_epi (Bicategory.rightUnitor F.X).inv).1 ?_
    rw [Iso.inv_hom_id]
    have h := F.actCod_one
    change _ ≫ Bicategory.whiskerLeft _ (𝟙 _) ≫ _ = _ at h
    erw [Bicategory.whiskerLeft_id, Category.id_comp] at h
    exact h
  refine ⟨F.X, ⟨MonadBimod.isoMk ⟨𝟙 _, ?_, ?_⟩ (𝟙 _) (Category.id_comp _) (Category.id_comp _)⟩⟩
  · rw [hd]
    exact ((congrArg (· ≫ _) (Bicategory.whiskerLeft_id _ _)).trans (Category.id_comp _)).trans
      (Category.comp_id _).symm |>.symm
  · rw [hc]
    exact ((congrArg (· ≫ _) (Bicategory.id_whiskerRight _ _)).trans (Category.id_comp _)).trans
      (Category.comp_id _).symm |>.symm

/-- The inclusion is an equivalence on the categories of 1-morphisms. -/
theorem isEquivalence_completionInclusion_mapFunctor (a b : MonoidalSingleObj C) :
    ((HigherFusion.Suspension.completionInclusion C).mapFunctor a b).IsEquivalence where
  faithful := ⟨fun h => congrArg MonadBimod.Hom.hom h⟩
  full := ⟨fun θ => ⟨θ.hom, MonadBimod.Hom.ext rfl⟩⟩
  essSurj := ⟨fun F => exists_completionInclusion_map_iso C F⟩

/-- It is the inclusion of a 2-category into its idempotent completion, for the delooping. -/
theorem completionInclusion_eq_inclusion :
    HigherFusion.Suspension.completionInclusion C =
      IdempotentCompletion.inclusion (MonoidalSingleObj C) := rfl

/-- The point goes to its identity monad. -/
theorem completionInclusion_obj (s : MonoidalSingleObj C) :
    (HigherFusion.Suspension.completionInclusion C).obj s = SeparableMonad.trivial s := rfl

/-- A 1-morphism goes to a bimodule on itself. -/
theorem completionInclusion_map_X {a b : MonoidalSingleObj C} (f : a ⟶ b) :
    ((HigherFusion.Suspension.completionInclusion C).map f).X = f := rfl

/-- A 2-morphism goes to itself. -/
theorem completionInclusion_map₂_hom {a b : MonoidalSingleObj C} {f g : a ⟶ b} (η : f ⟶ g) :
    ((HigherFusion.Suspension.completionInclusion C).map₂ η).hom = η := rfl

/-- The identity 1-morphism is compared with the identity bimodule by the identity. -/
theorem completionInclusion_mapId_hom (s : MonoidalSingleObj C) :
    ((HigherFusion.Suspension.completionInclusion C).mapId s).hom.hom = 𝟙 (𝟙 s) := rfl

/-- A composite is compared with the relative composite by the projection onto it. -/
theorem completionInclusion_mapComp_hom {a b d : MonoidalSingleObj C} (f : a ⟶ b) (g : b ⟶ d) :
    ((HigherFusion.Suspension.completionInclusion C).mapComp f g).hom.hom =
      (IdempotentCompletion.relOfHom f g).π :=
  IdempotentCompletion.ofHomCompIso_hom f g

end Completion

section TruthValuesComplete

attribute [local instance] boolOr subsingleton_hom_bool isIdempotentComplete_hom_bool

/-- The delooping of the truth values is locally idempotent complete and not idempotent
complete. -/
theorem not_isIdempotentComplete_bool :
    ¬ Bicategory.IsIdempotentComplete (MonoidalSingleObj Bool) := fun h => by
  obtain ⟨s, ⟨e⟩⟩ := nonempty_equivalence_of_isIdempotentComplete Bool truthSeparableMonad
  exact (isEmpty_equivalence_truth s).false e

end TruthValuesComplete

section ModuleCompletion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (A : Type (max u v)) [Category.{v} A]
  [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [IsMultifusion k A] [∀ a b : MonoidalSingleObj Aᴹᵒᵖ, IsIdempotentComplete (a ⟶ b)]

/-- For a multifusion category the completion of the delooping is the 2-category of module
categories, and the point goes to the regular one (Proposition 1.3.13). -/
theorem exists_isEquivalence_completionInclusion_obj :
    ∃ E : SeparableMonad (MonoidalSingleObj Aᴹᵒᵖ) ⥤ᵖ SemisimpleModuleCat.{v, max u v} k A,
      E.IsEquivalence ∧ ∀ s, Nonempty (Bicategory.Equivalence (TensorCat.Suspension.regular k A)
        (E.obj ((HigherFusion.Suspension.completionInclusion Aᴹᵒᵖ).obj s))) :=
  have := IsLocallyFinite.isIdempotentComplete k A
  have ⟨E, hE, e⟩ := FurtherTheory.DeloopingInclusion.exists_isEquivalence_regular k (A := A)
  ⟨E, hE, fun _ => e⟩

end ModuleCompletion

section SuperVectorSpaces

attribute [local instance] Preadditive.monoidalOpposite Linear.monoidalOpposite
  MonoidalPreadditive.monoidalOpposite MonoidalLinear.monoidalOpposite isMultifusion_mop

/-- The fermion as a 1-morphism of the delooping of super vector spaces. -/
abbrev fermion : MonoidalSingleObj.star SVec.1 ⟶ MonoidalSingleObj.star SVec.1 := SVec.fermion

/-- The fermion does not go to the identity. -/
theorem not_nonempty_map_fermion_iso_id :
    ¬ Nonempty ((HigherFusion.Suspension.inclusion ℂ SVec.1).map fermion ≅ 𝟙 _) := by
  rintro ⟨e⟩
  refine SVec.not_nonempty_fermion_iso_unit ⟨(λ_ SVec.fermion).symm ≪≫ ?_⟩
  exact ⟨(e.hom.1.app (𝟙_ (SVec.1)ᴹᵒᵖ)).unmop, (e.inv.1.app (𝟙_ (SVec.1)ᴹᵒᵖ)).unmop,
    congrArg (fun m => (m.1.app (𝟙_ (SVec.1)ᴹᵒᵖ)).unmop) e.hom_inv_id,
    congrArg (fun m => (m.1.app (𝟙_ (SVec.1)ᴹᵒᵖ)).unmop) e.inv_hom_id⟩

/-- The hom-categories of the delooping of super vector spaces split idempotents. -/
theorem isIdempotentComplete_hom_sVec (a b : MonoidalSingleObj SVec.1) :
    IsIdempotentComplete (a ⟶ b) :=
  haveI := IsLocallyFinite.isIdempotentComplete ℂ SVec.1
  inferInstanceAs (IsIdempotentComplete SVec.1)

attribute [local instance] isIdempotentComplete_hom_sVec

/-- In the completion the fermion does not go to the identity either. -/
theorem not_nonempty_completion_map_fermion_iso_id :
    ¬ Nonempty ((HigherFusion.Suspension.completionInclusion SVec.1).map fermion ≅ 𝟙 _) := by
  rintro ⟨e⟩
  exact SVec.not_nonempty_fermion_iso_unit ⟨e.hom.hom, e.inv.hom,
    congrArg MonadBimod.Hom.hom e.hom_inv_id, congrArg MonadBimod.Hom.hom e.inv_hom_id⟩

end SuperVectorSpaces

end HigherFusion.DeloopingInclusionSanity

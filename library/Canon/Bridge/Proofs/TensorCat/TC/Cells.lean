import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Other.Proofs.Category.Semisimple
import Canon.Other.Proofs.HigherCategory.TensorMorita.Vect
import Canon.TensorCat.TC.Bicategory
import Canon.TensorCat.TC.Vect

/-!
# The cells of the 3-category of finite tensor categories in the two parts of the library

`TensorCat.FinTensorCat` and `TensorCat.FinBimodCat` bundle linear categories with propositions
saying that they are abelian, rigid and bilinear; `Canon.FiniteTensorCat` and
`Canon.FiniteBimoduleCat` carry an abelian category, and the first a choice of duals, as data.
Bimodule functors and transformations differ only in which direction of the lineators their
axioms mention. The translations below keep the underlying categories, functors and lineators,
so that they commute with identities and composites by definition.

## Main definitions

* `TensorCat.FinTensorCat.toOther`, `TensorCat.FinTensorCat.ofOther`: objects.
* `TensorCat.FinBimodCat.toOther`, `TensorCat.FinBimodCat.ofOther`: 1-morphisms.
* `TensorCat.FinBimodCat.toOtherFunctor`, `TensorCat.FinBimodCat.ofOtherFunctor`: 2-morphisms.
* `TensorCat.FinBimodCat.toOtherTransformation`: 3-morphisms, as a bijection.
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

section Category

/-- A category whose preadditive structure is that of some abelian category is an abelian
category, with that preadditive structure by definition. -/
@[instance_reducible]
def abelianOfExists (C : Type u) [Category.{v} C] [P : Preadditive C]
    (h : ∃ a : Abelian C, a.toPreadditive = P) : Abelian C :=
  { toPreadditive := P
    toIsNormalMonoCategory := by obtain ⟨a, rfl⟩ := h; infer_instance
    toIsNormalEpiCategory := by obtain ⟨a, rfl⟩ := h; infer_instance
    has_finite_products := by obtain ⟨a, rfl⟩ := h; infer_instance
    has_kernels := by obtain ⟨a, rfl⟩ := h; infer_instance
    has_cokernels := by obtain ⟨a, rfl⟩ := h; infer_instance }

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]

/-- A finite abelian category in the sense of `TensorCat.IsFiniteAbelian` is a finite category in
the sense of `Canon.IsFiniteCategory`. -/
theorem IsFiniteAbelian.toOther [IsFiniteAbelian k C] : Canon.IsFiniteCategory k C where
  finiteDimensional_hom X Y := IsLocallyFinite.finite_hom X Y
  hasFiniteLength X :=
    (hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).1
      (IsLocallyFinite.hasFiniteLength (k := k) X)
  enoughProjectives := IsFiniteAbelian.enoughProjectives (k := k)
  finite_simpleClass := by
    obtain ⟨n, S, hS, hex⟩ := IsFiniteAbelian.finite_simples (k := k) (C := C)
    refine Finite.of_surjective
      (fun i => @Canon.SimpleClass.mk C _ _ (S i) (hS i)) fun s => ?_
    obtain ⟨X, hX, rfl⟩ := Canon.SimpleClass.mk_surjective s
    obtain ⟨i, ⟨e⟩⟩ := hex X hX
    have := hS i
    exact ⟨i, Canon.SimpleClass.mk_eq_mk_iff.2 ⟨e.symm⟩⟩

/-- A finite category in the sense of `Canon.IsFiniteCategory` is a finite abelian category in
the sense of `TensorCat.IsFiniteAbelian`. -/
theorem IsFiniteAbelian.ofOther [Canon.IsFiniteCategory k C] : IsFiniteAbelian k C where
  abelian := ⟨inferInstance, rfl⟩
  finite_hom X Y := Canon.IsLocallyFinite.finiteDimensional_hom X Y
  hasFiniteLength X :=
    (hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).2
      (Canon.IsLocallyFinite.hasFiniteLength (k := k) X)
  enoughProjectives := Canon.IsFiniteCategory.enoughProjectives (k := k)
  finite_simples := by
    have := Canon.IsFiniteCategory.finite_simpleClass (k := k) (C := C)
    refine ⟨Nat.card (Canon.SimpleClass C),
      fun i => ((Finite.equivFin (Canon.SimpleClass C)).symm i).rep,
      fun i => inferInstance, fun X hX => ?_⟩
    refine ⟨Finite.equivFin _ (Canon.SimpleClass.mk X), ?_⟩
    obtain ⟨e⟩ := Canon.SimpleClass.rep_mk X
    exact ⟨e.symm ≪≫ eqToIso (by simp only [Equiv.symm_apply_apply])⟩

end Category

section LinearFunctor

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]

/-- The two notions of right exact linear functor agree. -/
theorem isRightExactLinear_iff_other {F : A ⥤ B} :
    IsRightExactLinear k F ↔ Canon.IsRightExactLinear k F :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

end LinearFunctor

namespace FinTensorCat

variable {k : Type w} [Field k]

/-- The abelian structure of a finite tensor category, on its preadditive structure. -/
noncomputable instance instAbelian (C : FinTensorCat.{w, v, u} k) : Abelian C.carrier :=
  abelianOfExists C.carrier C.isFiniteAbelian.abelian

/-- A finite tensor category of ours, with the abelian structure on its preadditive structure and
a choice of duals, as one of the other part of the library. -/
noncomputable abbrev toOther (C : FinTensorCat.{w, v, u} k) : Canon.FiniteTensorCat.{w, v, u} k :=
  letI : RigidCategory C.carrier := C.rigid.some
  haveI : Canon.IsFiniteCategory k C.carrier := IsFiniteAbelian.toOther k C.carrier
  { carrier := C.carrier }

/-- A finite tensor category of the other part of the library as one of ours. -/
noncomputable abbrev ofOther (S : Canon.FiniteTensorCat.{w, v, u} k) : FinTensorCat.{w, v, u} k where
  carrier := S.carrier
  isFiniteAbelian := IsFiniteAbelian.ofOther k S.carrier
  tensor_bilinear := isRightExactBilinear_curriedTensor_of_rigid k S.carrier ⟨S.rigid⟩
  rigid := ⟨S.rigid⟩

end FinTensorCat

namespace FinBimodCat

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k}

/-- The middle associator and the bilinearity of the actions of a finite bimodule category, as a
bimodule category of the other part of the library. -/
instance instOtherBimodule (M : FinBimodCat k C D) :
    Canon.BimoduleCategory k C.carrier D.carrier M.carrier where
  left_actionLeft c := isRightExactLinear_iff_other.1 (M.leftAction_bilinear.1 c)
  left_actionRight m := isRightExactLinear_iff_other.1 (M.leftAction_bilinear.2 m)
  right_actionRight d := isRightExactLinear_iff_other.1 (M.rightAction_bilinear.1 d)
  right_actionLeft m := isRightExactLinear_iff_other.1 (M.rightAction_bilinear.2 m)
  middle c m d := BimoduleCategory.middleAssocIso c m d
  middle_naturality_left f m d := by
    simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
      BimoduleCategory.middleAssocIso_hom_naturality f (𝟙 m) (𝟙 d)
  middle_naturality c _ _ g d := by
    simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
      BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) g (𝟙 d)
  middle_naturality_right c m _ _ h := by
    simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
      BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) (𝟙 m) h
  pentagon_left c c' m d := (BimoduleCategory.pentagon_left c c' m d).symm
  pentagon_right c m d d' := BimoduleCategory.pentagon_right c m d d'
  triangle_left m d := BimoduleCategory.triangle_left m d
  triangle_right c m := BimoduleCategory.triangle_right c m

/-- The abelian structure of a finite bimodule category, on its preadditive structure. -/
noncomputable instance instAbelian (M : FinBimodCat k C D) : Abelian M.carrier :=
  abelianOfExists M.carrier M.isFiniteAbelian.abelian

/-- A finite bimodule category of ours as one of the other part of the library. -/
noncomputable abbrev toOther (M : FinBimodCat k C D) :
    Canon.FiniteBimoduleCat.{w, v, u} k C.toOther.carrier D.toOther.carrier :=
  haveI : Canon.IsFiniteCategory k M.carrier := IsFiniteAbelian.toOther k M.carrier
  { carrier := M.carrier }

/-- A finite bimodule category of the other part of the library as one of ours. -/
noncomputable abbrev ofOther
    (M : Canon.FiniteBimoduleCat.{w, v, u} k C.toOther.carrier D.toOther.carrier) :
    FinBimodCat k C D :=
  letI : BimoduleCategory C.carrier D.carrier M.carrier :=
    { middleAssocIso := fun c m d => M.bimodule.middle c m d
      middleAssocIso_hom_naturality := fun {c c' m m' d d'} f g h => by
        simp only [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def,
          MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
          Category.assoc]
        rw [M.bimodule.middle_naturality_right, reassoc_of% (M.bimodule.middle_naturality c' g d),
          reassoc_of% (M.bimodule.middle_naturality_left f m d)]
      pentagon_left := fun c c' m d => (M.bimodule.pentagon_left c c' m d).symm
      pentagon_right := M.bimodule.pentagon_right
      triangle_left := M.bimodule.triangle_left
      triangle_right := M.bimodule.triangle_right }
  { carrier := M.carrier
    isFiniteAbelian := IsFiniteAbelian.ofOther k M.carrier
    leftAction_bilinear := ⟨fun c => isRightExactLinear_iff_other.2 (M.bimodule.left_actionLeft c),
      fun m => isRightExactLinear_iff_other.2 (M.bimodule.left_actionRight m)⟩
    rightAction_bilinear :=
      ⟨fun d => isRightExactLinear_iff_other.2 (M.bimodule.right_actionRight d),
        fun m => isRightExactLinear_iff_other.2 (M.bimodule.right_actionLeft m)⟩ }

variable {M N P : FinBimodCat k C D}

/-- A right exact bimodule functor of ours as a bimodule functor of the other part of the library. -/
noncomputable abbrev toOtherFunctor (f : M ⟶ N) :
    Canon.BimoduleFunctor k C.toOther.carrier D.toOther.carrier M.toOther.carrier
      N.toOther.carrier where
  toFunctor := f.toFunctor
  rightExactLinear := isRightExactLinear_iff_other.1 f.isRightExactLinear
  leftLinear := f.leftLinear
  rightLinear := f.rightLinear
  μ_middle c m d := by
    change μₗ f.toFunctor c m ⊵ᵣ d ≫ μᵣ f.toFunctor (c ⊙ₗ m) d ≫
        f.toFunctor.map (BimoduleCategory.middleAssocIso c m d).hom =
      (BimoduleCategory.middleAssocIso c (f.toFunctor.obj m) d).hom ≫
        c ⊴ₗ μᵣ f.toFunctor m d ≫ μₗ f.toFunctor c (m ⊙ᵣ d)
    calc _ = (μₗ f.toFunctor c m ⊵ᵣ d ≫ μᵣ f.toFunctor (c ⊙ₗ m) d) ≫
          (f.toFunctor.map (BimoduleCategory.middleAssocIso c m d).hom ≫
            δₗ f.toFunctor c (m ⊙ᵣ d) ≫ (c ⊴ₗ δᵣ f.toFunctor m d)) ≫
          c ⊴ₗ μᵣ f.toFunctor m d ≫ μₗ f.toFunctor c (m ⊙ᵣ d) := by
          simp only [Category.assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc,
            Functor.RightLinear.δᵣ_comp_μᵣ, MonoidalLeftAction.actionHomRight_id,
            Category.id_comp, Functor.LeftLinear.δₗ_comp_μₗ, Category.comp_id]
      _ = _ := by
          rw [f.middle]
          simp only [Category.assoc, Functor.RightLinear.μᵣ_comp_δᵣ_assoc,
            ← MonoidalRightAction.comp_actionHomLeft_assoc, Functor.LeftLinear.μₗ_comp_δₗ,
            MonoidalRightAction.id_actionHomLeft, Category.id_comp]

/-- A bimodule functor of the other part of the library as a right exact bimodule functor of ours. -/
noncomputable abbrev ofOtherFunctor
    (F : Canon.BimoduleFunctor k C.toOther.carrier D.toOther.carrier M.toOther.carrier
      N.toOther.carrier) : M ⟶ N :=
  { toFunctor := F.toFunctor
    leftLinear := F.leftLinear
    rightLinear := F.rightLinear
    isRightExactLinear := isRightExactLinear_iff_other.2 F.rightExactLinear
    middle := fun c m d => by
      have h : μₗ F.toFunctor c m ⊵ᵣ d ≫ μᵣ F.toFunctor (c ⊙ₗ m) d ≫
          F.toFunctor.map (BimoduleCategory.middleAssocIso c m d).hom =
        (BimoduleCategory.middleAssocIso c (F.toFunctor.obj m) d).hom ≫
          c ⊴ₗ μᵣ F.toFunctor m d ≫ μₗ F.toFunctor c (m ⊙ᵣ d) := F.μ_middle c m d
      calc _ = (δᵣ F.toFunctor (c ⊙ₗ m) d ≫ δₗ F.toFunctor c m ⊵ᵣ d) ≫
            (μₗ F.toFunctor c m ⊵ᵣ d ≫ μᵣ F.toFunctor (c ⊙ₗ m) d ≫
              F.toFunctor.map (BimoduleCategory.middleAssocIso c m d).hom) ≫
            δₗ F.toFunctor c (m ⊙ᵣ d) ≫ c ⊴ₗ δᵣ F.toFunctor m d := by
            simp only [Category.assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
              Functor.LeftLinear.δₗ_comp_μₗ, MonoidalRightAction.id_actionHomLeft,
              Category.id_comp, Functor.RightLinear.δᵣ_comp_μᵣ_assoc]
        _ = _ := by
            rw [h]
            simp only [Category.assoc, Functor.LeftLinear.μₗ_comp_δₗ_assoc,
              ← MonoidalLeftAction.actionHomRight_comp, Functor.RightLinear.μᵣ_comp_δᵣ,
              MonoidalLeftAction.actionHomRight_id, Category.comp_id] }

/-- Bimodule transformations of the two parts of the library correspond, with the same components. -/
noncomputable def toOtherTransformation {f g : M ⟶ N} :
    (f ⟶ g) ≃ (toOtherFunctor f ⟶ toOtherFunctor g) where
  toFun η :=
    { toNatTrans := η.1
      left_comm := fun c m => by
        change μₗ f.toFunctor c m ≫ η.1.app (c ⊙ₗ m) =
          c ⊴ₗ η.1.app m ≫ μₗ g.toFunctor c m
        rw [← Category.comp_id (μₗ f.toFunctor c m ≫ η.1.app (c ⊙ₗ m)),
          ← Functor.LeftLinear.δₗ_comp_μₗ g.toFunctor c m, Category.assoc,
          ← reassoc_of% (η.2.1 c m), ← Category.assoc, Functor.LeftLinear.μₗ_comp_δₗ,
          Category.id_comp]
      right_comm := fun m d => by
        change μᵣ f.toFunctor m d ≫ η.1.app (m ⊙ᵣ d) =
          η.1.app m ⊵ᵣ d ≫ μᵣ g.toFunctor m d
        rw [← Category.comp_id (μᵣ f.toFunctor m d ≫ η.1.app (m ⊙ᵣ d)),
          ← Functor.RightLinear.δᵣ_comp_μᵣ g.toFunctor m d, Category.assoc,
          ← reassoc_of% (η.2.2 m d), ← Category.assoc, Functor.RightLinear.μᵣ_comp_δᵣ,
          Category.id_comp] }
  invFun θ := ⟨θ.toNatTrans, by
    refine ⟨fun c m => ?_, fun m d => ?_⟩
    · have h : μₗ f.toFunctor c m ≫ θ.toNatTrans.app (c ⊙ₗ m) =
          c ⊴ₗ θ.toNatTrans.app m ≫ μₗ g.toFunctor c m := θ.left_comm c m
      calc δₗ f.toFunctor c m ≫ c ⊴ₗ θ.toNatTrans.app m
          = δₗ f.toFunctor c m ≫ (c ⊴ₗ θ.toNatTrans.app m ≫ μₗ g.toFunctor c m) ≫
              δₗ g.toFunctor c m := by
            simp only [Category.assoc, Functor.LeftLinear.μₗ_comp_δₗ, Category.comp_id]
        _ = _ := by
            simp only [← h, Category.assoc, Functor.LeftLinear.δₗ_comp_μₗ_assoc]
    · have h : μᵣ f.toFunctor m d ≫ θ.toNatTrans.app (m ⊙ᵣ d) =
          θ.toNatTrans.app m ⊵ᵣ d ≫ μᵣ g.toFunctor m d := θ.right_comm m d
      calc δᵣ f.toFunctor m d ≫ θ.toNatTrans.app m ⊵ᵣ d
          = δᵣ f.toFunctor m d ≫ (θ.toNatTrans.app m ⊵ᵣ d ≫ μᵣ g.toFunctor m d) ≫
              δᵣ g.toFunctor m d := by
            simp only [Category.assoc, Functor.RightLinear.μᵣ_comp_δᵣ, Category.comp_id]
        _ = _ := by
            simp only [← h, Category.assoc, Functor.RightLinear.δᵣ_comp_μᵣ_assoc]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bimodule functors are isomorphic in one library exactly when their translations are
isomorphic in the other. -/
theorem nonempty_iso_toOtherFunctor_iff {f g : M ⟶ N} :
    Nonempty (toOtherFunctor f ≅ toOtherFunctor g) ↔ Nonempty (f ≅ g) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨toOtherTransformation.symm e.hom, toOtherTransformation.symm e.inv,
      toOtherTransformation.injective e.hom_inv_id,
      toOtherTransformation.injective e.inv_hom_id⟩⟩
  · rintro ⟨e⟩
    exact ⟨⟨toOtherTransformation e.hom, toOtherTransformation e.inv,
      congrArg toOtherTransformation e.hom_inv_id, congrArg toOtherTransformation e.inv_hom_id⟩⟩

/-- Finite bimodule categories are equivalent in the bicategory of ours exactly when their
translations are equivalent bimodule categories of the other part of the library. -/
theorem areBimoduleEquivalent_toOther_iff :
    Canon.AreBimoduleEquivalent k C.toOther.carrier D.toOther.carrier M.toOther.carrier
        N.toOther.carrier ↔
      Nonempty (Bicategory.Equivalence M N) := by
  constructor
  · rintro ⟨F, G, ⟨e⟩, ⟨e'⟩⟩
    obtain ⟨η⟩ := (nonempty_iso_toOtherFunctor_iff (f := ofOtherFunctor F ≫ ofOtherFunctor G)
      (g := 𝟙 M)).1 ⟨e⟩
    obtain ⟨ε⟩ := (nonempty_iso_toOtherFunctor_iff (f := ofOtherFunctor G ≫ ofOtherFunctor F)
      (g := 𝟙 N)).1 ⟨e'⟩
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ε⟩
  · rintro ⟨e⟩
    exact ⟨toOtherFunctor e.hom, toOtherFunctor e.inv,
      nonempty_iso_toOtherFunctor_iff.2 ⟨e.unit.symm⟩,
      nonempty_iso_toOtherFunctor_iff.2 ⟨e.counit⟩⟩

end FinBimodCat

end TensorCat

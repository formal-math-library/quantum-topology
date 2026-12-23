import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Skeleton
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.GroupTheory.QuotientGroup.Defs

universe v u v₂ u₂ v₃ u₃ w

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
  Functor.LaxMonoidal Functor.LaxLeftLinear Functor.LaxRightLinear

variable (k : Type w) [Semiring k] (C : Type u) [Category.{v} C] [MonoidalCategory C]

namespace LaxMonoidalFunctor

/-- Lax monoidal endofunctors of `C` with monoidal natural transformations form a monoidal
category under composition, with `F ⊗ G = F ∘ G` (first `G`, then `F`), unit `𝟭 C`, and
identity components for the associator and unitors.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §4.5, unnumbered.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
instance endMonoidalCategory : MonoidalCategory (LaxMonoidalFunctor C C) where
  tensorObj F G := { toFunctor := G.toFunctor ⋙ F.toFunctor }
  whiskerLeft F _ _ β := homMk (Functor.whiskerRight β.hom F.toFunctor)
  whiskerRight α G := homMk (Functor.whiskerLeft G.toFunctor α.hom)
  tensorHom α β := homMk (NatTrans.hcomp β.hom α.hom)
  tensorUnit := { toFunctor := 𝟭 C }
  associator _ _ _ := isoOfComponents fun _ => Iso.refl _
  leftUnitor _ := isoOfComponents fun _ => Iso.refl _
  rightUnitor _ := isoOfComponents fun _ => Iso.refl _

/-- A lax monoidal endofunctor is *strong* (a tensor functor) when `ε` and every `μ X Y` are
isomorphisms.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §4.5, unnumbered.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
def isStrong : ObjectProperty (LaxMonoidalFunctor C C) := fun F =>
  IsIso (ε F.toFunctor) ∧ ∀ X Y : C, IsIso (μ F.toFunctor X Y)

/-- Strong monoidal endofunctors contain `𝟭 C` and are closed under composition.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §4.5, unnumbered.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
instance isStrong_isMonoidal : (isStrong C).IsMonoidal where
  prop_unit := ⟨(inferInstance : IsIso (𝟙 _)), fun _ _ => (inferInstance : IsIso (𝟙 _))⟩
  prop_tensor F G hF hG := by
    obtain ⟨hF₁, hF₂⟩ := hF
    obtain ⟨hG₁, hG₂⟩ := hG
    exact ⟨(inferInstance : IsIso (ε F.toFunctor ≫ F.toFunctor.map (ε G.toFunctor))),
      fun X Y => (inferInstance :
        IsIso (μ F.toFunctor _ _ ≫ F.toFunctor.map (μ G.toFunctor X Y)))⟩

/-- A lax monoidal endofunctor is a *tensor autoequivalence* when it is strong and its class is
invertible in the monoid of isomorphism classes of strong monoidal endofunctors (it has a
quasi-inverse up to monoidal isomorphism). This is the linearity-free general notion; the source's
`k`-linear one is `isLinearTensorAutoequivalence`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §4.5, unnumbered.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
def isTensorAutoequivalence : ObjectProperty (LaxMonoidalFunctor C C) := fun F =>
  ∃ h : isStrong C F, IsUnit (toSkeleton (⟨F, h⟩ : (isStrong C).FullSubcategory))

/-- Tensor autoequivalences contain `𝟭 C` and are closed under composition.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §4.5, unnumbered.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
instance isTensorAutoequivalence_isMonoidal : (isTensorAutoequivalence C).IsMonoidal where
  prop_unit := ⟨(isStrong C).prop_unit, Skeleton.one_eq (C := (isStrong C).FullSubcategory) ▸
    isUnit_one⟩
  prop_tensor F G hF hG := by
    obtain ⟨hF, uF⟩ := hF
    obtain ⟨hG, uG⟩ := hG
    exact ⟨ObjectProperty.prop_tensor hF hG,
      (Skeleton.toSkeleton_tensorObj (⟨F, hF⟩ : (isStrong C).FullSubcategory) ⟨G, hG⟩).symm ▸
        uF.mul uG⟩

section Linear

variable [Preadditive C] [Linear k C]

/-- A lax monoidal endofunctor of a `k`-linear monoidal category is *`k`-linear* when its
underlying functor is additive and `k`-linear on hom-modules.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §4.5, unnumbered.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
def isLinear : ObjectProperty (LaxMonoidalFunctor C C) := fun F =>
  ∃ _ : F.toFunctor.Additive, F.toFunctor.Linear k

/-- `k`-linear monoidal endofunctors contain `𝟭 C` and are closed under composition.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §4.5, unnumbered.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
instance isLinear_isMonoidal : (isLinear k C).IsMonoidal where
  prop_unit := ⟨inferInstanceAs (𝟭 C).Additive, inferInstanceAs ((𝟭 C).Linear k)⟩
  prop_tensor F G hF hG := by
    obtain ⟨_, _⟩ := hF
    obtain ⟨_, _⟩ := hG
    exact ⟨inferInstanceAs (G.toFunctor ⋙ F.toFunctor).Additive,
      inferInstanceAs ((G.toFunctor ⋙ F.toFunctor).Linear k)⟩

/-- Strong `k`-linear monoidal endofunctors contain `𝟭 C` and are closed under composition.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §4.5, unnumbered.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
instance isStrong_inf_isLinear_isMonoidal : (isStrong C ⊓ isLinear k C).IsMonoidal where
  prop_unit := ⟨(isStrong C).prop_unit, (isLinear k C).prop_unit⟩
  prop_tensor _ _ hF hG :=
    ⟨ObjectProperty.prop_tensor hF.1 hG.1, ObjectProperty.prop_tensor hF.2 hG.2⟩

/-- A lax monoidal endofunctor of a `k`-linear monoidal category is a *`k`-linear tensor
autoequivalence* (the source's notion) when it is strong and `k`-linear and its class is invertible
in the monoid of isomorphism classes of strong `k`-linear monoidal endofunctors.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §4.5, unnumbered.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
def isLinearTensorAutoequivalence : ObjectProperty (LaxMonoidalFunctor C C) := fun F =>
  ∃ h : (isStrong C ⊓ isLinear k C) F,
    IsUnit (toSkeleton (⟨F, h⟩ : (isStrong C ⊓ isLinear k C).FullSubcategory))

/-- `k`-linear tensor autoequivalences contain `𝟭 C` and are closed under composition.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §4.5, unnumbered.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
instance isLinearTensorAutoequivalence_isMonoidal :
    (isLinearTensorAutoequivalence k C).IsMonoidal where
  prop_unit := ⟨(isStrong C ⊓ isLinear k C).prop_unit,
    Skeleton.one_eq (C := (isStrong C ⊓ isLinear k C).FullSubcategory) ▸ isUnit_one⟩
  prop_tensor F G hF hG := by
    obtain ⟨hF, uF⟩ := hF
    obtain ⟨hG, uG⟩ := hG
    exact ⟨ObjectProperty.prop_tensor hF hG,
      (Skeleton.toSkeleton_tensorObj (⟨F, hF⟩ : (isStrong C ⊓ isLinear k C).FullSubcategory)
        ⟨G, hG⟩).symm ▸ uF.mul uG⟩

end Linear

end LaxMonoidalFunctor

namespace Core

variable {C}

/-- The core of a monoidal category (same objects, isomorphisms as morphisms) with the tensor
product of `C` on objects and on isomorphisms.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §4.5, unnumbered.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
@[simps!]
instance monoidalCategoryStruct : MonoidalCategoryStruct (Core C) where
  tensorObj X Y := ⟨X.of ⊗ Y.of⟩
  whiskerLeft X _ _ f := ⟨whiskerLeftIso X.of f.iso⟩
  whiskerRight f Y := ⟨whiskerRightIso f.iso Y.of⟩
  tensorHom f g := ⟨f.iso ⊗ᵢ g.iso⟩
  tensorUnit := ⟨𝟙_ C⟩
  associator X Y Z := isoMk (α_ X.of Y.of Z.of)
  leftUnitor X := isoMk (λ_ X.of)
  rightUnitor X := isoMk (ρ_ X.of)

/-- The core of a monoidal category is a monoidal groupoid: each law is that of `C` on the
underlying isomorphisms. -/
instance monoidalCategory : MonoidalCategory (Core C) where
  tensorHom_def _ _ := by ext; simp [tensorHom_def]

end Core

namespace MonoidalCategory

/-- `Aut⊗(C)` (`Eq(C)`) without linearity: the group of isomorphism classes of tensor
autoequivalences of a monoidal `C`, realised as the units of the monoid of monoidal-isomorphism
classes of strong monoidal endofunctors, multiplication `[F] * [G] = [F ∘ G]`. No functor is
required to be linear or additive; the source's group is `LinearTensorAut k C`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §4.5, unnumbered.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
abbrev TensorAut : Type (max u v) := (Skeleton (LaxMonoidalFunctor.isStrong C).FullSubcategory)ˣ

/-- The category `Aut⊗(C)` of monoidal autoequivalences of a monoidal category `C`. Its objects
are the monoidal functors `C ⥤ C` that have an inverse up to monoidal natural isomorphism, which
are the monoidal functors whose underlying functor is an equivalence of categories; its
morphisms are the monoidal natural isomorphisms. With the composition of functors as tensor
product and the identity functor as unit object it is a monoidal groupoid, and `TensorAut C` is
its group of isomorphism classes. No functor is asked to be linear: for a `k`-linear monoidal
category, the `k`-linear monoidal autoequivalences form `LinearTensorAutGroupoid k C`.

See more: egno-tensor-categories p.52
Convention: a monoidal functor is given as a lax monoidal functor whose structure morphisms `ε` and `μ` are isomorphisms; the tensor product `F ⊗ G` is the composite `F ∘ G`, which applies `G` first. -/
abbrev MonoidalAutGroupoid : Type (max u v) :=
  Core (LaxMonoidalFunctor.isTensorAutoequivalence C).FullSubcategory

section Linear

variable [Preadditive C] [Linear k C]

/-- The group `Eq(C)` of tensor autoequivalences of a `k`-linear monoidal category `C`: the
classes, up to monoidal natural isomorphism, of the `k`-linear tensor autoequivalences of `C`,
with composition as product, `[F] * [G] = [F ∘ G]`, and the class of the identity as `1`. They
are the units of the monoid of classes of strong `k`-linear monoidal endofunctors: such a
functor is an autoequivalence exactly when its class is a unit.

See more: standard textbooks
Convention: the entry's `C` is a fusion category over `k`; here `C` is any preadditive `k`-linear monoidal category and its tensor functors are the strong monoidal `k`-linear ones. -/
abbrev LinearTensorAut : Type (max u v) :=
  (Skeleton (LaxMonoidalFunctor.isStrong C ⊓ LaxMonoidalFunctor.isLinear k C).FullSubcategory)ˣ

/-- The categorical group `Eq(C)` of a `k`-linear monoidal category (the source's): the monoidal
groupoid whose objects are the `k`-linear tensor autoequivalences, morphisms their monoidal natural
isomorphisms, and tensor product composition `F ⊗ G = F ∘ G`. Its group of isomorphism classes is
`LinearTensorAut k C`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §4.5, unnumbered.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
abbrev LinearTensorAutGroupoid : Type (max u v) :=
  Core (LaxMonoidalFunctor.isLinearTensorAutoequivalence k C).FullSubcategory

/-- The homomorphism from the `k`-linear group `Aut⊗(C)` to the linearity-free one, induced by the
inclusion of strong `k`-linear monoidal endofunctors into strong monoidal endofunctors.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §4.5, unnumbered.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
noncomputable def LinearTensorAut.toTensorAut : LinearTensorAut k C →* TensorAut C :=
  Units.map (Skeleton.monoidHom (ObjectProperty.ιOfLE
    (inf_le_left : LaxMonoidalFunctor.isStrong C ⊓ LaxMonoidalFunctor.isLinear k C ≤ _)))

end Linear

/-- `Aut⊗(Id_C)`: the group of monoidal natural automorphisms of the identity functor.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Proposition 7.4,
unnumbered (p. 36).
Catalogue: rt-not-group-tensor-automorphisms-identity-functor. -/
abbrev TensorAutIdentity : Type (max u v) := Aut (LaxMonoidalFunctor.of (𝟭 C))

/-- The monoid endomorphism of `(Skeleton C)ˣ` (isomorphism classes of invertible objects)
induced by `Φ ∈ Aut⊗(C)`: `[X] ↦ [Φ X]`, computed on the chosen representative of `Φ`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §11.2, unnumbered (p. 61).
Catalogue: rt-con-automorphism-n-induced-tensor-autoequivalence-d. -/
noncomputable def TensorAut.inducedEnd (x : TensorAut C) : (Skeleton C)ˣ →* (Skeleton C)ˣ :=
  letI F := ((fromSkeleton _).obj x.val).obj.toFunctor
  haveI : IsIso (ε F) := ((fromSkeleton _).obj x.val).property.1
  haveI : ∀ X Y, IsIso (μ F X Y) := ((fromSkeleton _).obj x.val).property.2
  letI : F.Monoidal := Functor.Monoidal.ofLaxMonoidal F
  Units.map (Skeleton.monoidHom F)

/-- The automorphism `φ` of the group `(Skeleton C)ˣ` of isomorphism classes of invertible objects
induced by `Φ ∈ Aut⊗(C)`, `[X] ↦ [Φ X]`, as a homomorphism `Aut⊗(C) → Aut((Skeleton C)ˣ)`. For
`D = Vec_{N,ω}` the invertible classes are the simple objects `V_n`, so this is `φ ∈ Aut(N)`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §11.2, unnumbered (p. 61).
Catalogue: rt-con-automorphism-n-induced-tensor-autoequivalence-d. -/
noncomputable def TensorAut.inducedAut : TensorAut C →* MulAut (Skeleton C)ˣ :=
  have hval (x : TensorAut C) (u : (Skeleton C)ˣ) : (inducedEnd C x u).val =
      toSkeleton (((fromSkeleton _).obj x.val).obj.toFunctor.obj ((fromSkeleton C).obj u.val)) :=
    (congrArg _ (toSkeleton_fromSkeleton_obj u.val).symm).trans
      (Functor.mapSkeleton_obj_toSkeleton _ _)
  have hiso {A B : LaxMonoidalFunctor C C} (e : A ≅ B) (X : C) :
      toSkeleton (A.obj X) = toSkeleton (B.obj X) :=
    congr_toSkeleton_of_iso
      { hom := e.hom.hom.app X
        inv := e.inv.hom.app X
        hom_inv_id := by
          rw [← NatTrans.comp_app, ← LaxMonoidalFunctor.comp_hom, e.hom_inv_id]; rfl
        inv_hom_id := by
          rw [← NatTrans.comp_app, ← LaxMonoidalFunctor.comp_hom, e.inv_hom_id]; rfl }
  have hrep (A : (LaxMonoidalFunctor.isStrong C).FullSubcategory) (X : C) :
      toSkeleton (((fromSkeleton _).obj (toSkeleton A)).obj.toFunctor.obj X) =
        toSkeleton (A.obj.toFunctor.obj X) :=
    hiso ((ObjectProperty.ι _).mapIso (fromSkeletonToSkeletonIso A)) X
  have hone (u : (Skeleton C)ˣ) : inducedEnd C 1 u = u :=
    Units.ext ((hval 1 u).trans ((hrep (𝟙_ _) _).trans (toSkeleton_fromSkeleton_obj u.val)))
  have hmul (x y : TensorAut C) (u : (Skeleton C)ˣ) :
      inducedEnd C (x * y) u = inducedEnd C x (inducedEnd C y u) := by
    refine Units.ext ?_
    rw [hval, hval, hval, Units.val_mul, Skeleton.mul_eq, hrep]
    exact (congr_toSkeleton_of_iso (((fromSkeleton _).obj x.val).obj.toFunctor.mapIso
      (fromSkeletonToSkeletonIso _))).symm
  { toFun x :=
      { toFun := inducedEnd C x
        invFun := inducedEnd C x⁻¹
        left_inv u := by rw [← hmul, inv_mul_cancel, hone]
        right_inv u := by rw [← hmul, mul_inv_cancel, hone]
        map_mul' := (inducedEnd C x).map_mul }
    map_one' := MulEquiv.ext hone
    map_mul' x y := MulEquiv.ext (hmul x y) }

/-- The automorphism `φ` of `(Skeleton C)ˣ` induced by a `k`-linear tensor autoequivalence
`Φ ∈ Aut⊗(C)` (the source's group), `[X] ↦ [Φ X]`: `TensorAut.inducedAut` restricted along
`LinearTensorAut.toTensorAut`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §11.2, unnumbered (p. 61).
Catalogue: rt-con-automorphism-n-induced-tensor-autoequivalence-d. -/
noncomputable def LinearTensorAut.inducedAut [Preadditive C] [Linear k C] :
    LinearTensorAut k C →* MulAut (Skeleton C)ˣ :=
  (TensorAut.inducedAut C).comp (LinearTensorAut.toTensorAut k C)

end MonoidalCategory

variable {C} in
/-- `F` is *conjugation by* the invertible object `V` (`C_V : X ↦ V ⊗ X ⊗ V⁻¹`): a natural
isomorphism `u_X : V ⊗ X ≅ F X ⊗ V` compatible with `μ` and `ε` of `F` (equivalently a monoidal
isomorphism `F ≅ C_V`). `C_n` is the class of any `F` with such data for `V = V_n`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §11.2, unnumbered (p. 62).
Catalogue: rt-con-conjugation-autoequivalence-c-n-homomorphism-con. -/
structure Functor.ConjugationIso (F : C ⥤ C) [F.LaxMonoidal] (V : C) where
  /-- `V` is invertible: some `W` has `V ⊗ W ≅ 𝟙` and `W ⊗ V ≅ 𝟙`. -/
  exists_inverse : ∃ W : C, Nonempty (V ⊗ W ≅ 𝟙_ C) ∧ Nonempty (W ⊗ V ≅ 𝟙_ C)
  /-- The `F`-twisted half-braiding `u_X : V ⊗ X ≅ F X ⊗ V`, natural in `X`. -/
  iso : tensorLeft V ≅ F ⋙ tensorRight V
  /-- `u` is compatible with the tensor structure `μ` of `F`. -/
  iso_hom_tensor (X Y : C) : iso.hom.app (X ⊗ Y) = (α_ V X Y).inv ≫ iso.hom.app X ▷ Y ≫
    (α_ (F.obj X) V Y).hom ≫ F.obj X ◁ iso.hom.app Y ≫ (α_ (F.obj X) (F.obj Y) V).inv ≫
      μ F X Y ▷ V
  /-- `u` is compatible with the unit structure `ε` of `F`. -/
  iso_hom_unit : iso.hom.app (𝟙_ C) = (ρ_ V).hom ≫ (λ_ V).inv ≫ ε F ▷ V

namespace MonoidalCategory

/-- The inner tensor autoequivalences, linearity-free: classes of conjugations by invertible
objects in `TensorAut C`. The source's set is `linearInnerTensorAut k C`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §4.3, unnumbered.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §11.2, unnumbered (p. 62).
Catalogue: rt-def-group-outer-autoequivalences-fusion-category. -/
def innerTensorAut : Set (TensorAut C) :=
  {x | ∃ (F : (LaxMonoidalFunctor.isStrong C).FullSubcategory) (V : C),
    toSkeleton F = x.val ∧ Nonempty (F.obj.toFunctor.ConjugationIso V)}

/-- `Out(C)` without linearity: `TensorAut C` modulo conjugation by invertible objects, the
quotient by the normal subgroup they generate. The source's group is `LinearOuterTensorAut k C`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §4.3, unnumbered.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §11.2, unnumbered (p. 62).
Catalogue: rt-def-group-outer-autoequivalences-fusion-category. -/
abbrev OuterTensorAut : Type (max u v) :=
  TensorAut C ⧸ Subgroup.normalClosure (innerTensorAut C)

/-- The truncation homomorphism `ξ : Eq(C) → Out(C)` without linearity, a tensor autoequivalence
to its outer class. The source's is `LinearTensorAut.toOuter`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.5, unnumbered (p. 32).
Catalogue: rt-con-truncation-homomorphism-eq-out. -/
noncomputable def TensorAut.toOuter : TensorAut C →* OuterTensorAut C := QuotientGroup.mk' _

section Linear

variable [Preadditive C] [Linear k C]

/-- The inner `k`-linear tensor autoequivalences: classes in `LinearTensorAut k C` of strong
`k`-linear endofunctors that are conjugation by an invertible object.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §4.3, unnumbered.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §11.2, unnumbered (p. 62).
Catalogue: rt-def-group-outer-autoequivalences-fusion-category. -/
def linearInnerTensorAut : Set (LinearTensorAut k C) :=
  {x | ∃ (F : _) (V : C), toSkeleton F = x.val ∧ Nonempty (F.obj.toFunctor.ConjugationIso V)}

/-- `Out(C)` of a `k`-linear monoidal category (for pointed `D`, `Out⊗(D) = Aut⊗(D)/im(Con)`):
`k`-linear tensor autoequivalences modulo conjugation by invertible objects, the quotient by the
normal subgroup they generate.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §4.3, unnumbered.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §11.2, unnumbered (p. 62).
Catalogue: rt-def-group-outer-autoequivalences-fusion-category. -/
abbrev LinearOuterTensorAut : Type (max u v) :=
  LinearTensorAut k C ⧸ Subgroup.normalClosure (linearInnerTensorAut k C)

/-- The truncation homomorphism `ξ : Eq(C) → Out(C)` of a `k`-linear monoidal category, a
`k`-linear tensor autoequivalence to its outer class.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.5, unnumbered (p. 32).
Catalogue: rt-con-truncation-homomorphism-eq-out. -/
noncomputable def LinearTensorAut.toOuter : LinearTensorAut k C →* LinearOuterTensorAut k C :=
  QuotientGroup.mk' _

end Linear

attribute [local instance] endofunctorMonoidalCategory in
/-- The twisted module category `M^t`: the action `X ⊗_t m := t(X) ⊗ m`, obtained by composing
the action `C ⥤ (M ⥤ M)ᴹᵒᵖ` with the tensor functor `t`.
See more: Etingof–Nikshych–Ostrik, Weakly group-theoretical and solvable fusion categories, §5,
unnumbered, p. 14.
Catalogue: rt-con-twisted-module-category-tensor-autoequivalence. -/
@[instance_reducible]
def MonoidalLeftAction.twist (M : Type u₂) [Category.{v₂} M] [MonoidalLeftAction C M]
    (t : C ⥤ C) [t.Monoidal] : MonoidalLeftAction C M :=
  MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    (t ⋙ MonoidalLeftAction.curriedActionMop C M)

attribute [local instance] endofunctorMonoidalCategory in
variable {C} in
/-- The induced module functor `F^t : M^t → N^t` of a `C`-module functor `F : M → N`: the same
functor, with lineator `μₗ(t c, m) : t(c) ⊙ₗ F m ≅ F (t(c) ⊙ₗ m)` (and the same `δₗ`).
See more: Etingof–Nikshych–Ostrik, Weakly group-theoretical and solvable fusion categories, §5,
unnumbered, p. 14.
Catalogue: rt-con-twisted-module-category-tensor-autoequivalence. -/
@[instance_reducible]
def _root_.CategoryTheory.Functor.LeftLinear.twist {M : Type u₂} [Category.{v₂} M]
    {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    (t : C ⥤ C) [t.Monoidal] (F : M ⥤ N)
    [F.LeftLinear C] :
    letI := MonoidalLeftAction.twist C M t
    letI := MonoidalLeftAction.twist C N t
    F.LeftLinear C :=
  open Functor.OplaxLeftLinear Functor.OplaxMonoidal in
  have hl {c c' : C} (f : c ⟶ c') (m : M) := μₗ_naturality_left F f m
  have hr (c : C) {m m' : M} (f : m ⟶ m') := μₗ_naturality_right F c f
  have hdl {c c' : C} (f : c ⟶ c') (m : M) := δₗ_naturality_left F f m
  have hdr (c : C) {m m' : M} (f : m ⟶ m') := δₗ_naturality_right F c f
  have hcd (c : C) (m : M) := Functor.LeftLinear.μₗ_comp_δₗ F c m
  have hdc (c : C) (m : M) := Functor.LeftLinear.δₗ_comp_μₗ F c m
  have ha (c c' : C) (m : M) : μₗ F (t.obj (c ⊗ c')) m ≫
      F.map (δ t c c' ⊵ₗ m ≫ (αₗ (t.obj c) (t.obj c') m).hom) =
      (δ t c c' ⊵ₗ F.obj m ≫ (αₗ (t.obj c) (t.obj c') (F.obj m)).hom) ≫
        t.obj c ⊴ₗ μₗ F (t.obj c') m ≫ μₗ F (t.obj c) (t.obj c' ⊙ₗ m) := by
    rw [F.map_comp, ← reassoc_of% (hl (δ t c c') m), μₗ_associativity, Category.assoc]
  have hu (m : M) : η t ⊵ₗ F.obj m ≫ (λₗ (F.obj m)).hom =
      μₗ F (t.obj (𝟙_ C)) m ≫ F.map (η t ⊵ₗ m ≫ (λₗ m).hom) := by
    rw [F.map_comp, ← reassoc_of% (hl (η t) m), ← μₗ_unitality]
  have hda (c c' : C) (m : M) : δₗ F (t.obj (c ⊗ c')) m ≫
      (δ t c c' ⊵ₗ F.obj m ≫ (αₗ (t.obj c) (t.obj c') (F.obj m)).hom) =
      F.map (δ t c c' ⊵ₗ m ≫ (αₗ (t.obj c) (t.obj c') m).hom) ≫
        δₗ F (t.obj c) (t.obj c' ⊙ₗ m) ≫ t.obj c ⊴ₗ δₗ F (t.obj c') m := by
    rw [F.map_comp, Category.assoc, ← reassoc_of% (hdl (δ t c c') m), δₗ_associativity]
  have hdu (m : M) : (λₗ (F.obj m)).inv ≫ ε t ⊵ₗ F.obj m =
      F.map ((λₗ m).inv ≫ ε t ⊵ₗ m) ≫ δₗ F (t.obj (𝟙_ C)) m := by
    rw [F.map_comp, Category.assoc, hdl (ε t) m, δₗ_unitality_inv_assoc]
  let μ₀ (c : C) (m : M) : c ⊙ₗ F.obj m ⟶ F.obj (c ⊙ₗ m) := μₗ F c m
  let δ₀ (c : C) (m : M) : F.obj (c ⊙ₗ m) ⟶ c ⊙ₗ F.obj m := δₗ F c m
  letI := MonoidalLeftAction.twist C M t
  letI := MonoidalLeftAction.twist C N t
  { μₗ c m := μ₀ (t.obj c) m
    δₗ c m := δ₀ (t.obj c) m
    μₗ_naturality_left f m := hl (t.map f) m
    μₗ_naturality_right c _ _ f := hr (t.obj c) f
    μₗ_associativity c c' m := ha c c' m
    μₗ_unitality m := hu m
    δₗ_naturality_left f m := hdl (t.map f) m
    δₗ_naturality_right c _ _ f := hdr (t.obj c) f
    δₗ_associativity c c' m := hda c c' m
    δₗ_unitality_inv m := hdu m
    μₗ_comp_δₗ c m := hcd (t.obj c) m
    δₗ_comp_μₗ c m := hdc (t.obj c) m }

/-- The regular `(C, C)`-bimodule category `C`: left and right multiplication, middle associator
the associator `(c ⊗ m) ⊗ d ≅ c ⊗ (m ⊗ d)` of `C`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §8.2, unnumbered.
Catalogue: rt-not-z-g-group-d-bimodule-autoequivalences-grading-component. -/
instance BimoduleAction.regular : BimoduleAction C C C where
  middleAssoc c m d := α_ c m d
  middleAssoc_naturality_left f m d := by
    simp only [selfLeftAction_actionObj, selRightfAction_actionObj, selfLeftAction_actionHomLeft,
      selRightfAction_actionHomLeft, whiskerRight_tensor, Iso.hom_inv_id_assoc]
  middleAssoc_naturality_mid c m _ g := by
    simp only [selfLeftAction_actionObj, selRightfAction_actionObj, selfLeftAction_actionHomRight,
      selRightfAction_actionHomLeft, whisker_assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, implies_true]
  middleAssoc_naturality_right c m _ _ h := by
    simp only [selfLeftAction_actionObj, selRightfAction_actionObj, selRightfAction_actionHomRight,
      tensor_whiskerLeft, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      selfLeftAction_actionHomRight]
  pentagon_left a a' m b := by
    simp only [selfLeftAction_actionObj, selRightfAction_actionObj, selfLeftAction_actionAssocIso,
      selRightfAction_actionHomLeft, selfLeftAction_actionHomRight, pentagon]
  pentagon_right a m b b' := by
    simp only [selfLeftAction_actionObj, selRightfAction_actionObj,
      selRightfAction_actionAssocIso_hom, selfLeftAction_actionHomRight,
      selRightfAction_actionHomLeft, pentagon_inv_hom_hom_hom_inv]
  triangle_left m b := by
    simp only [selfLeftAction_actionObj, selRightfAction_actionObj, selfLeftAction_actionUnitIso,
      selRightfAction_actionHomLeft, leftUnitor_whiskerRight]
  triangle_right a m := by
    simp only [selfLeftAction_actionObj, selRightfAction_actionObj,
      selRightfAction_actionUnitIso, selfLeftAction_actionHomRight, whiskerLeft_rightUnitor,
      Iso.hom_inv_id_assoc]

variable (M : Type u₂) [Category.{v₂} M] [MonoidalLeftAction C M] [MonoidalRightAction C M]
  [BimoduleAction C C M]

/-- Auxiliary: the `(C, C)`-bimodule category `M` is equivalent to `C` as a left `C`-module
category. Invertibility of `M` is not part of this predicate; the printed notion, which carries
it, is `BimoduleAction.IsQuasiTrivialInvertible`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §4.3, unnumbered
(auxiliary; the printed notion is `BimoduleAction.IsQuasiTrivialInvertible`).
Catalogue: rt-def-quasi-trivial-invertible-bimodule-category. -/
def BimoduleAction.IsQuasiTrivial : Prop :=
  ∃ e : C ≌ M, Nonempty (e.functor.LeftLinear C)

/-- `M` is a quasi-trivial invertible `(C, C)`-bimodule category: it is invertible and, with
the right action forgotten, equivalent to `C` (`BimoduleAction.IsQuasiTrivial`).
Invertibility is carried in the form
of condition (iv) of the source's Proposition 4.2: the functor `R : C ⥤ Fun_C(M, M)`,
`d ↦ (- ⊙ᵣ d)` (`BimoduleAction.rightMul`), is an equivalence. Taking this condition as the
invertibility clause is ours; the source proves it equivalent to invertibility (Definition 4.1)
for fusion `C`, `D` and `M` a `(C, D)`-bimodule category in the source's sense (Proposition 4.2).
Not claimed: its equivalence with `IsInvertibleBimodule` (Definition 4.1) in any generality.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §4.3, unnumbered.
Catalogue: rt-def-quasi-trivial-invertible-bimodule-category. -/
def BimoduleAction.IsQuasiTrivialInvertible : Prop :=
  BimoduleAction.IsQuasiTrivial C M ∧ (BimoduleAction.rightMul C C M).IsEquivalence

/-- A `C`-bimodule endofunctor of `M`: an endofunctor with left and right lineators satisfying
the middle-associativity compatibility. With the natural transformations compatible with both
lineators as morphisms this is the category of `C`-bimodule endofunctors of `M`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §8.2, unnumbered.
Catalogue: rt-not-z-g-group-d-bimodule-autoequivalences-grading-component. -/
structure BimoduleEndofunctor where
  /-- The underlying endofunctor. -/
  toFunctor : M ⥤ M
  /-- The left `C`-module functor structure, lineator `μₗ : c ⊙ₗ F m ≅ F (c ⊙ₗ m)`. -/
  [leftLinear : toFunctor.LeftLinear C]
  /-- The right `C`-module functor structure, lineator `μᵣ : F m ⊙ᵣ d ≅ F (m ⊙ᵣ d)`. -/
  [rightLinear : toFunctor.RightLinear C]
  /-- The two lineators are compatible with the middle associator
  `(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)`. -/
  middle_compat (c : C) (m : M) (d : C) :
    (μₗ toFunctor c m) ⊵ᵣ d ≫ μᵣ toFunctor (c ⊙ₗ m) d ≫
      toFunctor.map (BimoduleAction.middleAssoc c m d).hom =
    (BimoduleAction.middleAssoc c (toFunctor.obj m) d).hom ≫
      c ⊴ₗ (μᵣ toFunctor m d) ≫ μₗ toFunctor c (m ⊙ᵣ d)

attribute [instance] BimoduleEndofunctor.leftLinear BimoduleEndofunctor.rightLinear

/-- Morphisms of bimodule endofunctors: natural transformations `τ` compatible with both
lineators, `c ⊴ₗ τ_m ≫ μₗ_G = μₗ_F ≫ τ_{c ⊙ₗ m}` and `τ_m ⊵ᵣ d ≫ μᵣ_G = μᵣ_F ≫ τ_{m ⊙ᵣ d}`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §8.2, unnumbered.
Catalogue: rt-not-z-g-group-d-bimodule-autoequivalences-grading-component. -/
instance BimoduleEndofunctor.category : Category (BimoduleEndofunctor C M) where
  Hom F G := { τ : F.toFunctor ⟶ G.toFunctor //
    (∀ (c : C) (m : M),
      c ⊴ₗ τ.app m ≫ μₗ G.toFunctor c m = μₗ F.toFunctor c m ≫ τ.app (c ⊙ₗ m)) ∧
    ∀ (m : M) (d : C), τ.app m ⊵ᵣ d ≫ μᵣ G.toFunctor m d = μᵣ F.toFunctor m d ≫ τ.app (m ⊙ᵣ d) }
  id F := ⟨𝟙 _, fun c m => by
    simp only [NatTrans.id_app, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
      Category.comp_id], fun m d => by
    simp only [NatTrans.id_app, MonoidalRightAction.id_actionHomLeft, Category.id_comp,
      Category.comp_id]⟩
  comp τ σ := ⟨τ.1 ≫ σ.1, fun c m => by
    simp only [NatTrans.comp_app, MonoidalLeftAction.actionHomRight_comp, Category.assoc, σ.2.1,
      reassoc_of% (τ.2.1 c m)], fun m d => by
    simp only [NatTrans.comp_app, MonoidalRightAction.comp_actionHomLeft, Category.assoc, σ.2.2,
      reassoc_of% (τ.2.2 m d)]⟩
  id_comp τ := Subtype.ext (Category.id_comp τ.1)
  comp_id τ := Subtype.ext (Category.comp_id τ.1)
  assoc τ σ ρ := Subtype.ext (Category.assoc τ.1 σ.1 ρ.1)

variable {C M} in
/-- An isomorphism of bimodule endofunctors from a natural isomorphism of the underlying
endofunctors compatible with both lineators.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §8.2, unnumbered.
Catalogue: rt-not-z-g-group-d-bimodule-autoequivalences-grading-component. -/
def BimoduleEndofunctor.isoMk {F G : BimoduleEndofunctor C M} (e : F.toFunctor ≅ G.toFunctor)
    (hl : ∀ (c : C) (m : M),
      c ⊴ₗ e.hom.app m ≫ μₗ G.toFunctor c m = μₗ F.toFunctor c m ≫ e.hom.app (c ⊙ₗ m))
    (hr : ∀ (m : M) (d : C),
      e.hom.app m ⊵ᵣ d ≫ μᵣ G.toFunctor m d = μᵣ F.toFunctor m d ≫ e.hom.app (m ⊙ᵣ d)) :
    F ≅ G where
  hom := ⟨e.hom, hl, hr⟩
  inv := ⟨e.inv, fun c m => by
    rw [← cancel_epi (c ⊴ₗ e.hom.app m), ← MonoidalLeftAction.actionHomRight_comp_assoc,
      Iso.hom_inv_id_app, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
      reassoc_of% (hl c m), Iso.hom_inv_id_app, Category.comp_id], fun m d => by
    rw [← cancel_epi (e.hom.app m ⊵ᵣ d), ← MonoidalRightAction.comp_actionHomLeft_assoc,
      Iso.hom_inv_id_app, MonoidalRightAction.id_actionHomLeft, Category.id_comp,
      reassoc_of% (hr m d), Iso.hom_inv_id_app, Category.comp_id]⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

section Monoidal

attribute [local instance] endofunctorMonoidalCategory

/-- The tensor product of bimodule endofunctors is composition, in Mathlib's order
`F ⊗ G = F ⋙ G`, with the composite lineators; the unit is `𝟭 M`. On morphisms, associator and
unitors it is that of `Fun_C(M, M)` and `Fun(M, M)_C` on the underlying transformations.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §8.2, unnumbered.
Catalogue: rt-not-z-g-group-d-bimodule-autoequivalences-grading-component. -/
instance BimoduleEndofunctor.monoidalCategoryStruct :
    MonoidalCategoryStruct (BimoduleEndofunctor C M) where
  tensorObj F G :=
    { toFunctor := F.toFunctor ⋙ G.toFunctor
      middle_compat c m d := by
        have hF := F.middle_compat c m d
        have hG := G.middle_compat c (F.toFunctor.obj m) d
        simp only [Functor.comp_obj, Functor.comp_map, Functor.LeftLinear.comp_μₗ,
          Functor.RightLinear.comp_μᵣ, MonoidalRightAction.comp_actionHomLeft,
          MonoidalLeftAction.actionHomRight_comp, Category.assoc]
        rw [μᵣ_naturality_left_assoc, μₗ_naturality_right_assoc]
        simp only [← Functor.map_comp]
        rw [hF, Functor.map_comp, reassoc_of% hG] }
  whiskerLeft F {G G'} τ := ⟨F.toFunctor ◁ τ.1, fun c m => by
    simp only [endofunctorMonoidalCategory_whiskerLeft_app, Functor.LeftLinear.comp_μₗ,
      Functor.comp_obj, reassoc_of% (τ.2.1 c (F.toFunctor.obj m)), Category.assoc,
      NatTrans.naturality], fun m d => by
    simp only [endofunctorMonoidalCategory_whiskerLeft_app, Functor.RightLinear.comp_μᵣ,
      Functor.comp_obj, reassoc_of% (τ.2.2 (F.toFunctor.obj m) d), Category.assoc,
      NatTrans.naturality]⟩
  whiskerRight {F F'} τ G := ⟨τ.1 ▷ G.toFunctor, fun c m => by
    simp only [endofunctorMonoidalCategory_whiskerRight_app, Functor.LeftLinear.comp_μₗ,
      Functor.comp_obj, μₗ_naturality_right_assoc, ← G.toFunctor.map_comp, τ.2.1]
    rw [G.toFunctor.map_comp, Category.assoc], fun m d => by
    simp only [endofunctorMonoidalCategory_whiskerRight_app, Functor.RightLinear.comp_μᵣ,
      Functor.comp_obj, μᵣ_naturality_left_assoc, ← G.toFunctor.map_comp, τ.2.2]
    rw [G.toFunctor.map_comp, Category.assoc]⟩
  tensorHom {X₁ Y₁ X₂ Y₂} f g := ⟨f.1 ⊗ₘ g.1, fun c m => by
    simp only [endofunctorMonoidalCategory_tensorMap_app, Functor.LeftLinear.comp_μₗ,
      Functor.comp_obj, MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      μₗ_naturality_right_assoc, reassoc_of% (g.2.1 c (X₁.toFunctor.obj m)), ← Functor.map_comp,
      f.2.1, NatTrans.naturality_assoc], fun m d => by
    simp only [endofunctorMonoidalCategory_tensorMap_app, Functor.RightLinear.comp_μᵣ,
      Functor.comp_obj, MonoidalRightAction.comp_actionHomLeft, Category.assoc,
      μᵣ_naturality_left_assoc, reassoc_of% (g.2.2 (X₁.toFunctor.obj m) d), ← Functor.map_comp,
      f.2.2, NatTrans.naturality_assoc]⟩
  tensorUnit :=
    { toFunctor := 𝟭 M
      middle_compat c m d := by
        simp only [Functor.LeftLinear.id_μₗ, Functor.RightLinear.id_μᵣ, Functor.id_map,
          Functor.id_obj, MonoidalRightAction.id_actionHomLeft,
          MonoidalLeftAction.actionHomRight_id, Category.id_comp, Category.comp_id] }
  associator F G H := BimoduleEndofunctor.isoMk (α_ F.toFunctor G.toFunctor H.toFunctor)
    (fun c m => by
      simp only [Functor.comp_obj, endofunctorMonoidalCategory_associator_hom_app,
        endofunctorMonoidalCategory_tensorObj_obj, MonoidalLeftAction.actionHomRight_id,
        Functor.LeftLinear.comp_μₗ, Functor.comp_map, Category.assoc, Category.id_comp,
        Functor.map_comp, Category.comp_id])
    (fun m d => by
      simp only [Functor.comp_obj, endofunctorMonoidalCategory_associator_hom_app,
        endofunctorMonoidalCategory_tensorObj_obj, MonoidalRightAction.id_actionHomLeft,
        Functor.RightLinear.comp_μᵣ, Functor.comp_map, Category.assoc, Category.id_comp,
        Functor.map_comp, Category.comp_id])
  leftUnitor F := BimoduleEndofunctor.isoMk (λ_ F.toFunctor)
    (fun c m => by
      simp only [Functor.comp_obj, Functor.id_obj, endofunctorMonoidalCategory_leftUnitor_hom_app,
        endofunctorMonoidalCategory_tensorObj_obj, endofunctorMonoidalCategory_tensorUnit_obj,
        MonoidalLeftAction.actionHomRight_id, Category.id_comp, Functor.LeftLinear.comp_μₗ,
        Functor.LeftLinear.id_μₗ, Functor.map_id, Category.comp_id])
    (fun m d => by
      simp only [Functor.comp_obj, Functor.id_obj, endofunctorMonoidalCategory_leftUnitor_hom_app,
        endofunctorMonoidalCategory_tensorObj_obj, endofunctorMonoidalCategory_tensorUnit_obj,
        MonoidalRightAction.id_actionHomLeft, Category.id_comp, Functor.RightLinear.comp_μᵣ,
        Functor.RightLinear.id_μᵣ, Functor.map_id, Category.comp_id])
  rightUnitor F := BimoduleEndofunctor.isoMk (ρ_ F.toFunctor)
    (fun c m => by
      simp only [Functor.comp_obj, Functor.id_obj, endofunctorMonoidalCategory_rightUnitor_hom_app,
        endofunctorMonoidalCategory_tensorObj_obj, endofunctorMonoidalCategory_tensorUnit_obj,
        MonoidalLeftAction.actionHomRight_id, Category.id_comp, Functor.LeftLinear.comp_μₗ,
        Functor.LeftLinear.id_μₗ, Functor.id_map, Category.comp_id])
    (fun m d => by
      simp only [Functor.comp_obj, Functor.id_obj, endofunctorMonoidalCategory_rightUnitor_hom_app,
        endofunctorMonoidalCategory_tensorObj_obj, endofunctorMonoidalCategory_tensorUnit_obj,
        MonoidalRightAction.id_actionHomLeft, Category.id_comp, Functor.RightLinear.comp_μᵣ,
        Functor.RightLinear.id_μᵣ, Functor.id_map, Category.comp_id])

/-- Bimodule endofunctors form a monoidal category under composition: each law is that of
`M ⥤ M` on the underlying transformations.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §8.2, unnumbered.
Catalogue: rt-not-z-g-group-d-bimodule-autoequivalences-grading-component. -/
instance BimoduleEndofunctor.monoidalCategory : MonoidalCategory (BimoduleEndofunctor C M) where
  tensorHom_def f g := Subtype.ext (tensorHom_def f.1 g.1)
  id_tensorHom_id F G := Subtype.ext (id_tensorHom_id F.toFunctor G.toFunctor)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Subtype.ext (tensorHom_comp_tensorHom f₁.1 f₂.1 g₁.1 g₂.1)
  whiskerLeft_id F G := Subtype.ext (MonoidalCategory.whiskerLeft_id F.toFunctor G.toFunctor)
  id_whiskerRight F G := Subtype.ext (id_whiskerRight F.toFunctor G.toFunctor)
  associator_naturality f₁ f₂ f₃ := Subtype.ext (associator_naturality f₁.1 f₂.1 f₃.1)
  leftUnitor_naturality f := Subtype.ext (leftUnitor_naturality f.1)
  rightUnitor_naturality f := Subtype.ext (rightUnitor_naturality f.1)
  pentagon F G H K := Subtype.ext (pentagon F.toFunctor G.toFunctor H.toFunctor K.toFunctor)
  triangle F G := Subtype.ext (triangle F.toFunctor G.toFunctor)

end Monoidal

/-- A `C`-bimodule autoequivalence of `M`: an autoequivalence with left and right lineators
satisfying the middle-associativity compatibility.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §8.2, unnumbered.
Catalogue: rt-not-z-g-group-d-bimodule-autoequivalences-grading-component. -/
structure BimoduleAutoequivalence where
  /-- The underlying autoequivalence of `M`. -/
  toEquivalence : M ≌ M
  /-- The left `C`-module functor structure of the underlying functor. -/
  [leftLinear : toEquivalence.functor.LeftLinear C]
  /-- The right `C`-module functor structure of the underlying functor. -/
  [rightLinear : toEquivalence.functor.RightLinear C]
  /-- The two lineators are compatible with the middle associator
  `(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)`. -/
  middle_compat (c : C) (m : M) (d : C) :
    (μₗ toEquivalence.functor c m) ⊵ᵣ d ≫ μᵣ toEquivalence.functor (c ⊙ₗ m) d ≫
      toEquivalence.functor.map (BimoduleAction.middleAssoc c m d).hom =
    (BimoduleAction.middleAssoc c (toEquivalence.functor.obj m) d).hom ≫
      c ⊴ₗ (μᵣ toEquivalence.functor m d) ≫ μₗ toEquivalence.functor c (m ⊙ᵣ d)

attribute [instance] BimoduleAutoequivalence.leftLinear BimoduleAutoequivalence.rightLinear

variable {C M} in
/-- The underlying bimodule endofunctor of a bimodule autoequivalence.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §8.2, unnumbered.
Catalogue: rt-not-z-g-group-d-bimodule-autoequivalences-grading-component. -/
def BimoduleAutoequivalence.toBimoduleEndofunctor (e : BimoduleAutoequivalence C M) :
    BimoduleEndofunctor C M :=
  ⟨e.toEquivalence.functor, e.middle_compat⟩

/-- `Z_g = Aut_D(C_g)`: the group of isomorphism classes of `C`-bimodule autoequivalences of `M`,
realised as the units of the monoid of isomorphism classes of bimodule endofunctors under
composition (a class is a unit iff it contains a bimodule autoequivalence). For the regular
bimodule (`BimoduleAction.regular`) this is `Z = Z_e`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §8.2, unnumbered.
Catalogue: rt-not-z-g-group-d-bimodule-autoequivalences-grading-component. -/
abbrev BimoduleAut : Type _ := (Skeleton (BimoduleEndofunctor C M))ˣ

end MonoidalCategory

end CategoryTheory

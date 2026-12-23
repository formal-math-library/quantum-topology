/-
The category of pairs of objects of two presentable linear categories.
-/
import Canon.CategoryTheory.Linear.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The underlying category of a square-zero extension

For locally presentable linear categories `A` and `M`, the pairs `(a, m)` form a locally
presentable linear category; the projections are cocontinuous and so are the inclusions of the two
summands, which are left adjoint to them.

## Main definitions

* `FactorizationHomology.Bridge.SquareZero A M`, `SquareZero.pr A M`: the category, as an object
  of `Pr k`.
* `SquareZero.fstFunctor`, `sndFunctor`, `inlFunctor`, `inrFunctor`: the projections and the
  inclusions.
-/

universe w v u

open CategoryTheory Limits

noncomputable section

namespace FactorizationHomology.Bridge

variable {k : Type w} [CommRing k]

/-- Pairs of an object of `A` and one of `M`: the objects of the square-zero extension of `A` by
`M`. -/
structure SquareZero (A M : Pr.{w, v, u} k) : Type u where
  /-- The part in `A`. -/
  fst : A.carrier
  /-- The part in `M`. -/
  snd : M.carrier

namespace SquareZero

variable {A M : Pr.{w, v, u} k}

instance hasColimitsOfSize_part (C : Pr.{w, v, u} k) : HasColimitsOfSize.{v, v} C.carrier := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} C.carrier
  infer_instance

instance hasZeroObject_part (C : Pr.{w, v, u} k) : HasZeroObject C.carrier :=
  haveI : HasColimitsOfSize.{0, 0} C.carrier := hasColimitsOfSizeShrink.{0, 0, v, v} C.carrier
  hasZeroObject_of_hasInitial_object

/-- A morphism of pairs. -/
@[ext]
structure Hom (X Y : SquareZero A M) : Type v where
  /-- The part in `A`. -/
  fst : X.fst ⟶ Y.fst
  /-- The part in `M`. -/
  snd : X.snd ⟶ Y.snd

instance category : Category.{v} (SquareZero A M) where
  Hom := Hom
  id X := ⟨𝟙 X.fst, 𝟙 X.snd⟩
  comp f g := ⟨f.fst ≫ g.fst, f.snd ≫ g.snd⟩

variable {X Y Z : SquareZero A M}

@[ext]
theorem hom_ext {f g : X ⟶ Y} (h₁ : f.fst = g.fst) (h₂ : f.snd = g.snd) : f = g :=
  Hom.ext h₁ h₂

@[simp]
theorem id_fst (X : SquareZero A M) : (𝟙 X : X ⟶ X).fst = 𝟙 X.fst :=
  rfl

@[simp]
theorem id_snd (X : SquareZero A M) : (𝟙 X : X ⟶ X).snd = 𝟙 X.snd :=
  rfl

@[simp]
theorem comp_fst (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).fst = f.fst ≫ g.fst :=
  rfl

@[simp]
theorem comp_snd (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).snd = f.snd ≫ g.snd :=
  rfl

/-- An isomorphism of pairs from isomorphisms of the parts. -/
@[simps]
def isoMk (e₁ : X.fst ≅ Y.fst) (e₂ : X.snd ≅ Y.snd) : X ≅ Y where
  hom := ⟨e₁.hom, e₂.hom⟩
  inv := ⟨e₁.inv, e₂.inv⟩
  hom_inv_id := hom_ext e₁.hom_inv_id e₂.hom_inv_id
  inv_hom_id := hom_ext e₁.inv_hom_id e₂.inv_hom_id

/-- A morphism of pairs as a pair of morphisms. -/
def homEquiv (X Y : SquareZero A M) : (X ⟶ Y) ≃ (X.fst ⟶ Y.fst) × (X.snd ⟶ Y.snd) where
  toFun f := (f.fst, f.snd)
  invFun p := ⟨p.1, p.2⟩

instance homAddCommGroup (X Y : SquareZero A M) : AddCommGroup (X ⟶ Y) :=
  (homEquiv X Y).addCommGroup

instance homModule (X Y : SquareZero A M) : Module k (X ⟶ Y) :=
  (homEquiv X Y).module k

@[simp]
theorem add_fst (f g : X ⟶ Y) : (f + g).fst = f.fst + g.fst :=
  rfl

@[simp]
theorem add_snd (f g : X ⟶ Y) : (f + g).snd = f.snd + g.snd :=
  rfl

@[simp]
theorem zero_fst : (0 : X ⟶ Y).fst = 0 :=
  rfl

@[simp]
theorem zero_snd : (0 : X ⟶ Y).snd = 0 :=
  rfl

@[simp]
theorem smul_fst (r : k) (f : X ⟶ Y) : (r • f).fst = r • f.fst :=
  rfl

@[simp]
theorem smul_snd (r : k) (f : X ⟶ Y) : (r • f).snd = r • f.snd :=
  rfl

instance preadditive : Preadditive (SquareZero A M) where
  homGroup X Y := homAddCommGroup X Y
  add_comp _ _ _ _ _ _ := hom_ext (Preadditive.add_comp _ _ _ _ _ _)
    (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := hom_ext (Preadditive.comp_add _ _ _ _ _ _)
    (Preadditive.comp_add _ _ _ _ _ _)

instance linear : Linear k (SquareZero A M) where
  homModule X Y := homModule X Y
  smul_comp _ _ _ _ _ _ := hom_ext (Linear.smul_comp _ _ _ _ _ _) (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := hom_ext (Linear.comp_smul _ _ _ _ _ _) (Linear.comp_smul _ _ _ _ _ _)

variable (A M)

/-- The projection to `A`. -/
@[simps]
def fstFunctor : SquareZero A M ⥤ A.carrier where
  obj X := X.fst
  map f := f.fst

/-- The projection to `M`. -/
@[simps]
def sndFunctor : SquareZero A M ⥤ M.carrier where
  obj X := X.snd
  map f := f.snd

instance : (fstFunctor A M).Additive where

instance : (sndFunctor A M).Additive where

instance : (fstFunctor A M).Linear k where

instance : (sndFunctor A M).Linear k where

variable {A M}

/-- A functor to pairs from its two parts. -/
@[simps]
def lift {J : Type*} [Category J] (F : J ⥤ A.carrier) (G : J ⥤ M.carrier) :
    J ⥤ SquareZero A M where
  obj j := ⟨F.obj j, G.obj j⟩
  map f := ⟨F.map f, G.map f⟩

section Colimits

variable {J : Type*} [Category J] {F : J ⥤ SquareZero A M}

/-- A cocone of pairs is a colimit when both its parts are. -/
def isColimitOfParts {c : Cocone F} (h₁ : IsColimit ((fstFunctor A M).mapCocone c))
    (h₂ : IsColimit ((sndFunctor A M).mapCocone c)) : IsColimit c where
  desc s := ⟨h₁.desc ((fstFunctor A M).mapCocone s), h₂.desc ((sndFunctor A M).mapCocone s)⟩
  fac s j := hom_ext (h₁.fac ((fstFunctor A M).mapCocone s) j)
    (h₂.fac ((sndFunctor A M).mapCocone s) j)
  uniq s m hm := hom_ext
    (h₁.uniq ((fstFunctor A M).mapCocone s) m.fst fun j => congrArg Hom.fst (hm j))
    (h₂.uniq ((sndFunctor A M).mapCocone s) m.snd fun j => congrArg Hom.snd (hm j))

variable (F) in
/-- The cocone of the colimits of the two parts. -/
def colimitCocone [HasColimit (F ⋙ fstFunctor A M)] [HasColimit (F ⋙ sndFunctor A M)] :
    Cocone F where
  pt := ⟨colimit (F ⋙ fstFunctor A M), colimit (F ⋙ sndFunctor A M)⟩
  ι :=
    { app := fun j => ⟨colimit.ι (F ⋙ fstFunctor A M) j, colimit.ι (F ⋙ sndFunctor A M) j⟩
      naturality := fun _ _ f => hom_ext
        ((colimit.w (F ⋙ fstFunctor A M) f).trans (Category.comp_id _).symm)
        ((colimit.w (F ⋙ sndFunctor A M) f).trans (Category.comp_id _).symm) }

variable (F) in
/-- The colimits of the parts give the colimit. -/
def isColimitColimitCocone [HasColimit (F ⋙ fstFunctor A M)] [HasColimit (F ⋙ sndFunctor A M)] :
    IsColimit (colimitCocone F) :=
  isColimitOfParts (IsColimit.ofIsoColimit (colimit.isColimit _) (Cocone.ext (Iso.refl _)
      fun _ => Category.comp_id _))
    (IsColimit.ofIsoColimit (colimit.isColimit _) (Cocone.ext (Iso.refl _)
      fun _ => Category.comp_id _))

instance hasColimitsOfSize : HasColimitsOfSize.{v, v} (SquareZero A M) where
  has_colimits_of_shape _ _ := ⟨fun F => ⟨⟨_, isColimitColimitCocone F⟩⟩⟩

instance preservesColimitsOfSize_fstFunctor :
    PreservesColimitsOfSize.{v, v} (fstFunctor A M) where
  preservesColimitsOfShape := ⟨fun {F} => preservesColimit_of_preserves_colimit_cocone
    (isColimitColimitCocone F) (IsColimit.ofIsoColimit (colimit.isColimit _)
      (Cocone.ext (Iso.refl _) fun _ => Category.comp_id _))⟩

instance preservesColimitsOfSize_sndFunctor :
    PreservesColimitsOfSize.{v, v} (sndFunctor A M) where
  preservesColimitsOfShape := ⟨fun {F} => preservesColimit_of_preserves_colimit_cocone
    (isColimitColimitCocone F) (IsColimit.ofIsoColimit (colimit.isColimit _)
      (Cocone.ext (Iso.refl _) fun _ => Category.comp_id _))⟩

/-- A functor to pairs preserves the colimits that both its parts preserve. -/
theorem preservesColimitsOfSize_of_parts {C : Type*} [Category C] (G : C ⥤ SquareZero A M)
    [PreservesColimitsOfSize.{v, v} (G ⋙ fstFunctor A M)]
    [PreservesColimitsOfSize.{v, v} (G ⋙ sndFunctor A M)] :
    PreservesColimitsOfSize.{v, v} G where
  preservesColimitsOfShape := ⟨fun {_} => ⟨fun hc => ⟨isColimitOfParts
    (IsColimit.ofIsoColimit (isColimitOfPreserves (G ⋙ fstFunctor A M) hc)
      (Cocone.ext (Iso.refl _) fun _ => Category.comp_id _))
    (IsColimit.ofIsoColimit (isColimitOfPreserves (G ⋙ sndFunctor A M) hc)
      (Cocone.ext (Iso.refl _) fun _ => Category.comp_id _))⟩⟩⟩

end Colimits

open ZeroObject

variable (A M)

/-- The inclusion of `A`. -/
@[simps]
def inlFunctor : A.carrier ⥤ SquareZero A M where
  obj a := ⟨a, 0⟩
  map f := ⟨f, 𝟙 0⟩

/-- The inclusion of `M`. -/
@[simps]
def inrFunctor : M.carrier ⥤ SquareZero A M where
  obj m := ⟨0, m⟩
  map f := ⟨𝟙 0, f⟩

/-- The inclusion of `A` is left adjoint to the projection. -/
def inlAdjunction : inlFunctor A M ⊣ fstFunctor A M :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun f => f.fst
          invFun := fun g => ⟨g, 0⟩
          left_inv := fun _ => hom_ext rfl ((isZero_zero M.carrier).eq_of_src _ _)
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ =>
        hom_ext rfl ((isZero_zero M.carrier).eq_of_src _ _)
      homEquiv_naturality_right := fun _ _ => rfl }

/-- The inclusion of `M` is left adjoint to the projection. -/
def inrAdjunction : inrFunctor A M ⊣ sndFunctor A M :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun f => f.snd
          invFun := fun g => ⟨0, g⟩
          left_inv := fun _ => hom_ext ((isZero_zero A.carrier).eq_of_src _ _) rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ =>
        hom_ext ((isZero_zero A.carrier).eq_of_src _ _) rfl
      homEquiv_naturality_right := fun _ _ => rfl }

instance preservesColimitsOfSize_inlFunctor : PreservesColimitsOfSize.{v, v} (inlFunctor A M) :=
  (inlAdjunction A M).leftAdjoint_preservesColimits

instance preservesColimitsOfSize_inrFunctor : PreservesColimitsOfSize.{v, v} (inrFunctor A M) :=
  (inrAdjunction A M).leftAdjoint_preservesColimits

instance : (inlFunctor A M).Additive where
  map_add := hom_ext rfl ((isZero_zero M.carrier).eq_of_src _ _)

instance : (inrFunctor A M).Additive where
  map_add := hom_ext ((isZero_zero A.carrier).eq_of_src _ _) rfl

instance : (inlFunctor A M).Linear k where
  map_smul _ _ := hom_ext rfl ((isZero_zero M.carrier).eq_of_src _ _)

instance : (inrFunctor A M).Linear k where
  map_smul _ _ := hom_ext ((isZero_zero A.carrier).eq_of_src _ _) rfl

/-- The images of generators of both parts generate. -/
theorem isStrongGenerator_map {S : ObjectProperty A.carrier} {T : ObjectProperty M.carrier}
    (hS : S.IsStrongGenerator) (hT : T.IsStrongGenerator) :
    (S.strictMap (inlFunctor A M) ⊔ T.strictMap (inrFunctor A M)).IsStrongGenerator := by
  refine ObjectProperty.isStrongGenerator_iff.2 ⟨fun X Y f g h => hom_ext
    (hS.isSeparating _ _ fun G hG p => ?_) (hT.isSeparating _ _ fun G hG p => ?_),
    fun X Y i _ hi => ?_⟩
  · exact congrArg Hom.fst
      (h _ (Or.inl (S.strictMap_obj (inlFunctor A M) hG)) (⟨p, 0⟩ : (inlFunctor A M).obj G ⟶ X))
  · exact congrArg Hom.snd
      (h _ (Or.inr (T.strictMap_obj (inrFunctor A M) hG)) (⟨0, p⟩ : (inrFunctor A M).obj G ⟶ X))
  have := Functor.preservesMonomorphisms_of_adjunction (inlAdjunction A M)
  have := Functor.preservesMonomorphisms_of_adjunction (inrAdjunction A M)
  have : Mono i.fst := (fstFunctor A M).map_mono i
  have : Mono i.snd := (sndFunctor A M).map_mono i
  have h₁ : IsIso i.fst := hS.isIso_of_mono _ fun G hG q => by
    obtain ⟨f, hf⟩ := hi _ (Or.inl (S.strictMap_obj (inlFunctor A M) hG))
      (⟨q, 0⟩ : (inlFunctor A M).obj G ⟶ Y)
    exact ⟨f.fst, congrArg Hom.fst hf⟩
  have h₂ : IsIso i.snd := hT.isIso_of_mono _ fun G hG q => by
    obtain ⟨f, hf⟩ := hi _ (Or.inr (T.strictMap_obj (inrFunctor A M) hG))
      (⟨0, q⟩ : (inrFunctor A M).obj G ⟶ Y)
    exact ⟨f.snd, congrArg Hom.snd hf⟩
  exact ⟨(isoMk (asIso i.fst) (asIso i.snd)).inv, (isoMk (asIso i.fst) (asIso i.snd)).hom_inv_id,
    (isoMk (asIso i.fst) (asIso i.snd)).inv_hom_id⟩

/-- The pairs form a locally presentable category. -/
instance isLocallyPresentable : IsLocallyPresentable.{v} (SquareZero A M) := by
  obtain ⟨κ₁, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} A.carrier
  obtain ⟨κ₂, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} M.carrier
  obtain ⟨κ, hκ, h₁, h₂⟩ : ∃ κ : Cardinal.{v}, κ.IsRegular ∧ κ₁ ≤ κ ∧ κ₂ ≤ κ := by
    rcases le_total κ₁ κ₂ with h | h
    · exact ⟨κ₂, Fact.out, h, le_rfl⟩
    · exact ⟨κ₁, Fact.out, le_rfl, h⟩
  have : Fact κ.IsRegular := ⟨hκ⟩
  have := IsCardinalLocallyPresentable.of_le A.carrier h₁
  have := IsCardinalLocallyPresentable.of_le M.carrier h₂
  obtain ⟨S, _, hS, hS'⟩ :=
    (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator A.carrier κ).1 inferInstance
  obtain ⟨T, _, hT, hT'⟩ :=
    (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator M.carrier κ).1 inferInstance
  refine ⟨κ, inferInstance,
    (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator (SquareZero A M) κ).2
      ⟨S.strictMap (inlFunctor A M) ⊔ T.strictMap (inrFunctor A M), inferInstance,
        isStrongGenerator_map A M hS hT, sup_le ?_ ?_⟩⟩
  · rintro _ ⟨X, hX⟩
    have : IsCardinalPresentable X κ := (isCardinalPresentable_iff κ X).1 (hS' X hX)
    have := (inlAdjunction A M).isCardinalPresentable_leftAdjoint_obj κ X
    exact (isCardinalPresentable_iff κ _).2 this
  · rintro _ ⟨X, hX⟩
    have : IsCardinalPresentable X κ := (isCardinalPresentable_iff κ X).1 (hT' X hX)
    have := (inrAdjunction A M).isCardinalPresentable_leftAdjoint_obj κ X
    exact (isCardinalPresentable_iff κ _).2 this

/-- The pairs, as a presentable linear category. -/
abbrev pr : Pr.{w, v, u} k :=
  { carrier := SquareZero A M }

end SquareZero

end FactorizationHomology.Bridge

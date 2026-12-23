import Canon.CategoryTheory.Monoidal.Fusion.Autoequivalence
import Canon.CategoryTheory.Monoidal.Basic
import Canon.CategoryTheory.Monoidal.Spherical.Semisimple
import Canon.CategoryTheory.Monoidal.Fusion.Grothendieck
import Canon.CategoryTheory.Monoidal.AlgebraObject
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation


universe v u v₂ u₂ v₃ u₃ v₄ u₄ w

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Limits

section Monoidal

variable (D : Type u) [Category.{v} D] [MonoidalCategory D]

abbrev Center.InvGroup : Type (max u v) := (Skeleton (Center D))ˣ

variable {D} in
structure Functor.CentralLift {A : Type u₂} [Category.{v₂} A] (F : A ⥤ D) where
  lift : A ⥤ Center D
  iso : lift ⋙ Center.forget D ≅ F

end Monoidal

section BraidedEquivalence

variable (k : Type w) [Semiring k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C]

namespace LaxMonoidalFunctor

def isBraidedEndo : ObjectProperty (LaxMonoidalFunctor C C) := fun F =>
  ∀ X Y : C, μ F.toFunctor X Y ≫ F.map (β_ X Y).hom =
    (β_ (F.obj X) (F.obj Y)).hom ≫ μ F.toFunctor Y X

instance isBraidedEndo_isMonoidal : (isBraidedEndo C).IsMonoidal where
  prop_unit X Y := show 𝟙 _ ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 _ by
    simp only [Category.id_comp, Category.comp_id]
  prop_tensor F G hF hG X Y := by
    change (μ F.toFunctor _ _ ≫ F.map (μ G.toFunctor X Y)) ≫ F.map (G.map (β_ X Y).hom) =
      (β_ _ _).hom ≫ μ F.toFunctor _ _ ≫ F.map (μ G.toFunctor Y X)
    rw [Category.assoc, ← F.toFunctor.map_comp, hG X Y, F.toFunctor.map_comp, ← Category.assoc,
      hF, Category.assoc]

instance isStrong_inf_isLinear_inf_isBraidedEndo_isMonoidal [Preadditive C] [Linear k C] :
    (isStrong C ⊓ isLinear k C ⊓ isBraidedEndo C).IsMonoidal where
  prop_unit := ⟨(isStrong C ⊓ isLinear k C).prop_unit, (isBraidedEndo C).prop_unit⟩
  prop_tensor _ _ hF hG :=
    ⟨ObjectProperty.prop_tensor hF.1 hG.1, ObjectProperty.prop_tensor hF.2 hG.2⟩

variable (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

/-- A *braided equivalence* of `k`-linear braided monoidal categories: a monoidal functor that is
`k`-linear, an equivalence of categories, and compatible with the braidings,
`μ_{X,Y} ≫ F c_{X,Y} = c_{FX,FY} ≫ μ_{Y,X}`.  It is a property of the functor with its monoidal
structure (Definition 8.1.7 and Remark 8.1.8), for any pair of such categories.  Between braided
fusion categories these are the 1-morphisms of `MonoidalCategory.BraidedEquivalenceBicategory`.
Over a field it agrees with `TensorCat.IsBraidedEquivalence`, which is stated for a functor with a
braided structure; here the functors are bundled, so that the equivalences form a full subcategory.

See more: egno-tensor-categories p.213
See more: egno-tensor-categories p.83
See more: muger-subfactors-categories-i p.6
Convention: braided equivalences are the 1-morphisms of the 2-groupoid, here between any `k`-linear braided monoidal categories; they are taken `k`-linear, as tensor functors are (EGNO 4.2.5), automatic for `k = ℕ` with finite biproducts; monoidal functors are lax monoidal ones whose `ε` and `μ` are isomorphisms; Definition 8.1.7 has no linear structure. -/
def isBraidedEquivalence [Preadditive C] [Linear k C] [Preadditive D] [Linear k D] :
    ObjectProperty (LaxMonoidalFunctor C D) := fun F =>
  (IsIso (ε F.toFunctor) ∧ ∀ X Y : C, IsIso (μ F.toFunctor X Y)) ∧
    (∃ _ : F.toFunctor.Additive, F.toFunctor.Linear k) ∧ F.toFunctor.IsEquivalence ∧
    ∀ X Y : C, μ F.toFunctor X Y ≫ F.map (β_ X Y).hom =
      (β_ (F.obj X) (F.obj Y)).hom ≫ μ F.toFunctor Y X

variable {k C D} [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]

variable (k C) in
/-- The identity is a braided equivalence. -/
theorem isBraidedEquivalence_id :
    isBraidedEquivalence k C C (LaxMonoidalFunctor.of (𝟭 C)) := by
  refine ⟨⟨?_, fun X Y => ?_⟩, ⟨inferInstanceAs (𝟭 C).Additive,
    inferInstanceAs ((𝟭 C).Linear k)⟩, inferInstanceAs (𝟭 C).IsEquivalence, fun X Y => ?_⟩
  · exact inferInstanceAs (IsIso (ε (𝟭 C)))
  · exact inferInstanceAs (IsIso (μ (𝟭 C) X Y))
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Braided equivalences compose. -/
theorem isBraidedEquivalence_comp {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
    [BraidedCategory E] [Preadditive E] [Linear k E] {F : LaxMonoidalFunctor C D}
    {G : LaxMonoidalFunctor D E} (hF : isBraidedEquivalence k C D F)
    (hG : isBraidedEquivalence k D E G) :
    isBraidedEquivalence k C E (LaxMonoidalFunctor.of (F.toFunctor ⋙ G.toFunctor)) := by
  obtain ⟨⟨hεF, hμF⟩, ⟨_, _⟩, _, hβF⟩ := hF
  obtain ⟨⟨hεG, hμG⟩, ⟨_, _⟩, _, hβG⟩ := hG
  refine ⟨⟨?_, fun X Y => ?_⟩, ⟨?_, ?_⟩, ?_, fun X Y => ?_⟩
  · change IsIso (ε (F.toFunctor ⋙ G.toFunctor))
    rw [Functor.LaxMonoidal.comp_ε]
    infer_instance
  · have := hμG (F.obj X) (F.obj Y)
    have := hμF X Y
    change IsIso (μ (F.toFunctor ⋙ G.toFunctor) X Y)
    rw [Functor.LaxMonoidal.comp_μ]
    infer_instance
  · exact inferInstanceAs (F.toFunctor ⋙ G.toFunctor).Additive
  · exact inferInstanceAs ((F.toFunctor ⋙ G.toFunctor).Linear k)
  · exact inferInstanceAs (F.toFunctor ⋙ G.toFunctor).IsEquivalence
  · change (μ G.toFunctor _ _ ≫ G.map (μ F.toFunctor X Y)) ≫ G.map (F.map (β_ X Y).hom) =
      (β_ _ _).hom ≫ μ G.toFunctor _ _ ≫ G.map (μ F.toFunctor Y X)
    rw [Category.assoc, ← G.toFunctor.map_comp, hβF X Y, G.toFunctor.map_comp, ← Category.assoc,
      hβG, Category.assoc]

/-- The quasi-inverse of a braided equivalence, with the monoidal structure of the adjunction,
is a braided equivalence. -/
theorem isBraidedEquivalence_inverse (e : C ≌ D) [e.functor.Monoidal]
    (he : isBraidedEquivalence k C D (LaxMonoidalFunctor.of e.functor)) :
    letI := e.inverseMonoidal
    isBraidedEquivalence k D C (LaxMonoidalFunctor.of e.inverse) := by
  let := e.inverseMonoidal
  obtain ⟨-, ⟨hA, hL⟩, -, hF⟩ := he
  have : e.functor.Additive := hA
  have : e.functor.Linear k := hL
  refine ⟨⟨inferInstanceAs (IsIso (ε e.inverse)),
    fun X Y => inferInstanceAs (IsIso (μ e.inverse X Y))⟩,
    ⟨inferInstanceAs e.inverse.Additive, inferInstanceAs (e.inverse.Linear k)⟩,
    inferInstanceAs e.inverse.IsEquivalence, fun X Y => ?_⟩
  have hF : ∀ X Y : C, μ e.functor X Y ≫ e.functor.map (β_ X Y).hom =
      (β_ (e.functor.obj X) (e.functor.obj Y)).hom ≫ μ e.functor Y X := hF
  have : e.IsMonoidal := Adjunction.instIsMonoidal e.toAdjunction
  change μ e.inverse X Y ≫ e.inverse.map (β_ X Y).hom =
    (β_ (e.inverse.obj X) (e.inverse.obj Y)).hom ≫ μ e.inverse Y X
  apply e.functor.map_injective
  rw [← cancel_epi (μ e.functor (e.inverse.obj X) (e.inverse.obj Y)),
    ← cancel_mono (e.counit.app (Y ⊗ X))]
  have hc := fun X Y => NatTrans.IsMonoidal.tensor (τ := e.counit) X Y
  simp only [Functor.comp_obj, Functor.id_obj, comp_μ, Category.assoc, id_μ,
    Category.comp_id] at hc
  have hn := e.counit.naturality (β_ X Y).hom
  simp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map] at hn
  simp only [Functor.map_comp, Category.assoc, hn]
  rw [reassoc_of% (hc X Y), reassoc_of% (hF (e.inverse.obj X) (e.inverse.obj Y)), hc Y X]
  exact BraidedCategory.braiding_naturality (C := D) _ _

end LaxMonoidalFunctor

namespace MonoidalCategory

abbrev LinearBraidedTensorAut [Preadditive C] [Linear k C] : Type (max u v) :=
  (Skeleton (LaxMonoidalFunctor.isStrong C ⊓ LaxMonoidalFunctor.isLinear k C ⊓
    LaxMonoidalFunctor.isBraidedEndo C).FullSubcategory)ˣ

variable (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]

abbrev BraidedEquivalenceGroupoid : Type (max u v u₂ v₂) :=
  Core (LaxMonoidalFunctor.isBraidedEquivalence k C D).FullSubcategory

abbrev BraidedEquivalenceClasses : Type (max u v u₂ v₂) :=
  Skeleton (BraidedEquivalenceGroupoid k C D)

namespace BraidedEquivalenceGroupoid

def id : BraidedEquivalenceGroupoid k C C :=
  ⟨⟨LaxMonoidalFunctor.of (𝟭 C), LaxMonoidalFunctor.isBraidedEquivalence_id k C⟩⟩

variable {k C D} (E : Type u₃) [Category.{v₃} E] [MonoidalCategory E] [BraidedCategory E]
  [Preadditive E] [Linear k E]

def comp (F : BraidedEquivalenceGroupoid k C D) (G : BraidedEquivalenceGroupoid k D E) :
    BraidedEquivalenceGroupoid k C E :=
  ⟨⟨LaxMonoidalFunctor.of (F.of.obj.toFunctor ⋙ G.of.obj.toFunctor),
    LaxMonoidalFunctor.isBraidedEquivalence_comp F.of.property G.of.property⟩⟩

variable {E} {E' : Type u₄} [Category.{v₄} E'] [MonoidalCategory E'] [BraidedCategory E']
  [Preadditive E'] [Linear k E']

def isoMk {F G : BraidedEquivalenceGroupoid k C D} (e : F.of.obj.toFunctor ≅ G.of.obj.toFunctor)
    (he : NatTrans.IsMonoidal e.hom := by infer_instance) : F ≅ G :=
  Core.isoMk (ObjectProperty.isoMk _ (LaxMonoidalFunctor.isoMk e))

abbrev natTrans {F G : BraidedEquivalenceGroupoid k C D} (η : F ⟶ G) :
    F.of.obj.toFunctor ⟶ G.of.obj.toFunctor :=
  η.iso.hom.hom.hom

@[ext]
lemma hom_ext {F G : BraidedEquivalenceGroupoid k C D} {η θ : F ⟶ G}
    (h : ∀ X, (natTrans η).app X = (natTrans θ).app X) : η = θ :=
  Core.hom_ext (ObjectProperty.hom_ext _ (LaxMonoidalFunctor.hom_ext (NatTrans.ext (funext h))))

noncomputable def homMk {F G : BraidedEquivalenceGroupoid k C D}
    (τ : F.of.obj.toFunctor ⟶ G.of.obj.toFunctor) (hτ : NatTrans.IsMonoidal τ := by infer_instance)
    (hi : IsIso τ := by infer_instance) : F ⟶ G :=
  ⟨ObjectProperty.isoMk _ (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ _ _ (asIso τ) ‹_›)⟩

instance {F G : BraidedEquivalenceGroupoid k C D} (η : F ⟶ G) : IsIso (natTrans η) :=
  ⟨η.iso.inv.hom.hom, congrArg (fun f => f.hom.hom) η.iso.hom_inv_id,
    congrArg (fun f => f.hom.hom) η.iso.inv_hom_id⟩

noncomputable def whiskerLeft (F : BraidedEquivalenceGroupoid k C D)
    {G H : BraidedEquivalenceGroupoid k D E} (η : G ⟶ H) : comp E F G ⟶ comp E F H :=
  homMk (Functor.whiskerLeft F.of.obj.toFunctor (natTrans η)) (inferInstanceAs
    (NatTrans.IsMonoidal (Functor.whiskerLeft F.of.obj.toFunctor (natTrans η) :
      F.of.obj.toFunctor ⋙ G.of.obj.toFunctor ⟶ F.of.obj.toFunctor ⋙ H.of.obj.toFunctor)))
    (inferInstanceAs (IsIso (Functor.whiskerLeft F.of.obj.toFunctor (natTrans η) :
      F.of.obj.toFunctor ⋙ G.of.obj.toFunctor ⟶ F.of.obj.toFunctor ⋙ H.of.obj.toFunctor)))

noncomputable def whiskerRight {F G : BraidedEquivalenceGroupoid k C D} (η : F ⟶ G)
    (H : BraidedEquivalenceGroupoid k D E) : comp E F H ⟶ comp E G H :=
  homMk (Functor.whiskerRight (natTrans η) H.of.obj.toFunctor) (inferInstanceAs
    (NatTrans.IsMonoidal (Functor.whiskerRight (natTrans η) H.of.obj.toFunctor :
      F.of.obj.toFunctor ⋙ H.of.obj.toFunctor ⟶ G.of.obj.toFunctor ⋙ H.of.obj.toFunctor)))
    (inferInstanceAs (IsIso (Functor.whiskerRight (natTrans η) H.of.obj.toFunctor :
      F.of.obj.toFunctor ⋙ H.of.obj.toFunctor ⟶ G.of.obj.toFunctor ⋙ H.of.obj.toFunctor)))

def associator (F : BraidedEquivalenceGroupoid k C D) (G : BraidedEquivalenceGroupoid k D E)
    (H : BraidedEquivalenceGroupoid k E E') : comp E' (comp E F G) H ≅ comp E' F (comp E' G H) :=
  isoMk (Functor.associator F.of.obj.toFunctor G.of.obj.toFunctor H.of.obj.toFunctor)
    (inferInstanceAs (NatTrans.IsMonoidal
      (Functor.associator F.of.obj.toFunctor G.of.obj.toFunctor H.of.obj.toFunctor).hom))

def leftUnitor (F : BraidedEquivalenceGroupoid k C D) : comp D (id k C) F ≅ F :=
  isoMk F.of.obj.toFunctor.leftUnitor
    (inferInstanceAs (NatTrans.IsMonoidal F.of.obj.toFunctor.leftUnitor.hom))

def rightUnitor (F : BraidedEquivalenceGroupoid k C D) : comp D F (id k D) ≅ F :=
  isoMk F.of.obj.toFunctor.rightUnitor
    (inferInstanceAs (NatTrans.IsMonoidal F.of.obj.toFunctor.rightUnitor.hom))

noncomputable def equivalence (F : BraidedEquivalenceGroupoid k C D) : C ≌ D :=
  haveI := F.of.property.2.2.1
  F.of.obj.toFunctor.asEquivalence

@[instance_reducible]
noncomputable def equivalenceFunctorMonoidal (F : BraidedEquivalenceGroupoid k C D) :
    (equivalence F).functor.Monoidal :=
  haveI := F.of.property.1.1
  haveI := F.of.property.1.2
  Functor.Monoidal.ofLaxMonoidal F.of.obj.toFunctor

noncomputable def inv (F : BraidedEquivalenceGroupoid k C D) : BraidedEquivalenceGroupoid k D C :=
  letI := equivalenceFunctorMonoidal F
  letI := (equivalence F).inverseMonoidal
  ⟨⟨LaxMonoidalFunctor.of (equivalence F).inverse,
    LaxMonoidalFunctor.isBraidedEquivalence_inverse (equivalence F) F.of.property⟩⟩

noncomputable def compInvIso (F : BraidedEquivalenceGroupoid k C D) :
    comp C F (inv F) ≅ id k C :=
  letI := equivalenceFunctorMonoidal F
  letI := (equivalence F).inverseMonoidal
  haveI : (equivalence F).IsMonoidal := Adjunction.instIsMonoidal (equivalence F).toAdjunction
  isoMk (equivalence F).unitIso.symm
    (inferInstanceAs (NatTrans.IsMonoidal (equivalence F).unitIso.inv))

noncomputable def invCompIso (F : BraidedEquivalenceGroupoid k C D) :
    comp D (inv F) F ≅ id k D :=
  letI := equivalenceFunctorMonoidal F
  letI := (equivalence F).inverseMonoidal
  haveI : (equivalence F).IsMonoidal := Adjunction.instIsMonoidal (equivalence F).toAdjunction
  isoMk (equivalence F).counitIso
    (inferInstanceAs (NatTrans.IsMonoidal (equivalence F).counitIso.hom))

end BraidedEquivalenceGroupoid

end MonoidalCategory

end BraidedEquivalence

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

variable {C} in
def ObjectProperty.mugerCentralizer (P : ObjectProperty C) : ObjectProperty C := fun Y =>
  ∀ X, P X → (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)

namespace BraidedCategory

def symmetricCenter : ObjectProperty C := (⊤ : ObjectProperty C).mugerCentralizer

def IsMugerNondegenerate [Preadditive C] [HasFiniteBiproducts C] : Prop :=
  symmetricCenter C = fun X => ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n => 𝟙_ C)

open Classical in
noncomputable def selfBraidingScalarEnd (Z : C) : 𝟙_ C ⟶ 𝟙_ C :=
  if h : ∃ s : 𝟙_ C ⟶ 𝟙_ C, (β_ Z Z).hom = (λ_ (Z ⊗ Z)).inv ≫ s ▷ (Z ⊗ Z) ≫ (λ_ (Z ⊗ Z)).hom
  then h.choose else 𝟙 _

open Classical in
noncomputable def monodromyScalar (Y Z : C) : 𝟙_ C ⟶ 𝟙_ C :=
  if h : ∃ s : 𝟙_ C ⟶ 𝟙_ C, (β_ Y Z).hom ≫ (β_ Z Y).hom =
    (λ_ (Y ⊗ Z)).inv ≫ s ▷ (Y ⊗ Z) ≫ (λ_ (Y ⊗ Z)).hom then h.choose else 𝟙 _

noncomputable def pointedQuadraticForm (a : (Skeleton C)ˣ) : 𝟙_ C ⟶ 𝟙_ C :=
  selfBraidingScalarEnd C ((fromSkeleton C).obj a.val)

noncomputable def pointedBilinearForm (a b : (Skeleton C)ˣ) : 𝟙_ C ⟶ 𝟙_ C :=
  monodromyScalar C ((fromSkeleton C).obj a.val) ((fromSkeleton C).obj b.val)

end BraidedCategory

end CategoryTheory

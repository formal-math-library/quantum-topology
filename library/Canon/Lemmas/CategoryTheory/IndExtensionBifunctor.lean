/-
Functors of two variables extend along an ind-completion.
-/
import Canon.Lemmas.CategoryTheory.IndExtensionTensor
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.CategoryTheory.Limits.Presheaf

/-!
# Extension of the tensor product along an ind-completion

Right exact functors on a small category extend to left adjoints on its ind-objects.  For a category
`C` with a right exact tensor product and an ind-completion `ι : C ⥤ D` with this property, the
tensor product of `C` extends to a functor of two variables on `D` that is cocontinuous in each
variable, by left Kan extension in one variable after the other.

## Main results

* `IndExtension.exists_isLeftAdjoint`, `IndExtension.exists_bifunctor`
-/

universe v u₁ u₂ u₃

namespace IndExtension

open CategoryTheory MonoidalCategory Limits

section Extension

variable {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D] {ι : C ⥤ D} [ι.Full]
  (hd : ∀ M : D, ∃ (J : Type v) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ C)
    (c : Cocone (F ⋙ ι)), c.pt = M ∧ Nonempty (IsColimit c))
  (hp : ∀ X : C, IsFinitelyPresentable.{v} (ι.obj X))
  {A : Type u₃} [Category.{v} A]

include hd hp

/-- A functor that preserves small colimits is the left Kan extension of its restriction to `C`. -/
theorem isLeftKanExtension (F : D ⥤ A) [PreservesColimitsOfSize.{v, v} F] :
    F.IsLeftKanExtension (𝟙 (ι ⋙ F)) := by
  have key (G : Functor.LeftExtension ι (ι ⋙ F)) : ∃ Φ : F ⟶ G.right,
      ∀ X, Φ.app (ι.obj X) = G.hom.app X := exists_natTrans hd hp G.hom
  choose Φ hΦ using key
  refine ⟨⟨IsInitial.ofUniqueHom (fun G => StructuredArrow.homMk (Φ G) ?_) fun G f =>
    StructuredArrow.ext _ _ (NatTrans.ext (funext fun M =>
      map_hom_ext hd F fun X p => ?_))⟩⟩
  · ext X
    exact (Category.id_comp _).trans (hΦ G X)
  · have h : f.right.app (ι.obj X) = (Φ G).app (ι.obj X) :=
      (Category.id_comp _).symm.trans ((congr_app (StructuredArrow.w f) X).trans (hΦ G X).symm)
    exact (f.right.naturality p).trans ((congrArg (· ≫ _) h).trans ((Φ G).naturality p).symm)

end Extension

section Ind

variable {S : Type v} [SmallCategory S] [HasFiniteColimits S] {A : Type u₃} [Category.{v} A]
  [HasColimitsOfSize.{v, v} A] (G : S ⥤ A) [PreservesFiniteColimits G]

/-- A right exact functor extends to a left adjoint on the ind-objects. -/
theorem exists_isLeftAdjoint :
    ∃ L : Ind S ⥤ A, L.IsLeftAdjoint ∧ Nonempty (Ind.yoneda ⋙ L ≅ G) := by
  have h (Y : A) : IsIndObject ((Presheaf.restrictedULiftYoneda.{v} G).obj Y) := by
    rw [isIndObject_iff_preservesFiniteLimits]
    have := preservesFiniteLimits_op G
    have := comp_preservesFiniteLimits (yoneda.obj Y) uliftFunctor.{v}
    exact comp_preservesFiniteLimits G.op (yoneda.obj Y ⋙ uliftFunctor.{v})
  let R : A ⥤ Ind S := ObjectProperty.lift _ (Presheaf.restrictedULiftYoneda.{v} G) h ⋙
    (Ind.equivalence S).inverse
  let r : R ⋙ Ind.inclusion S ≅ Presheaf.restrictedULiftYoneda.{v} G :=
    Functor.isoWhiskerLeft (ObjectProperty.lift _ _ _)
      (Functor.isoWhiskerRight (Ind.equivalence S).counitIso (ObjectProperty.ι _))
  let L := uliftYoneda.{v}.leftKanExtension G
  have adj : L ⊣ Presheaf.restrictedULiftYoneda.{v} G :=
    Presheaf.uliftYonedaAdjunction.{v} L (uliftYoneda.{v}.leftKanExtensionUnit G)
  exact ⟨Ind.inclusion S ⋙ L, ⟨R, ⟨adj.restrictFullyFaithful Ind.inclusion.fullyFaithful (.id A)
    (Iso.refl _) r.symm⟩⟩, ⟨Functor.isoWhiskerRight
      (Ind.yonedaCompInclusion ≪≫ uliftYonedaIsoYoneda.{v}.symm) L ≪≫
        (asIso (uliftYoneda.{v}.leftKanExtensionUnit G)).symm⟩⟩

end Ind

section Tensor

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [EssentiallySmall.{v} C]
  {D : Type u₂} [Category.{v} D] [HasColimitsOfSize.{v, v} D] {ι : C ⥤ D} [ι.Full] [ι.Faithful]
  [PreservesFiniteColimits ι]
  (hd : ∀ M : D, ∃ (J : Type v) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ C)
    (c : Cocone (F ⋙ ι)), c.pt = M ∧ Nonempty (IsColimit c))
  (hp : ∀ X : C, IsFinitelyPresentable.{v} (ι.obj X))
  (hL : ∀ G : C ⥤ D, PreservesFiniteColimits G →
    ∃ L : D ⥤ D, L.IsLeftAdjoint ∧ Nonempty (ι ⋙ L ≅ G))
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

include hd hp hL

/-- If right exact functors on `C` extend to left adjoints on `D`, the tensor product of `C` extends
to a functor of two variables on `D` that is cocontinuous in each variable. -/
theorem exists_bifunctor :
    ∃ T : D ⥤ D ⥤ D, (∀ M, PreservesColimitsOfSize.{v, v} (T.obj M)) ∧
      (∀ N, PreservesColimitsOfSize.{v, v} (T.flip.obj N)) ∧
      ∃ m : ∀ X Y : C, (T.obj (ι.obj X)).obj (ι.obj Y) ≅ ι.obj (X ⊗ Y),
        ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
          map₂ T (ι.map f) (ι.map g) ≫ (m X' Y').hom =
            (m X Y).hom ≫ ι.map (f ⊗ₘ g) := by
  have (G : C ⥤ D) : ι.HasPointwiseLeftKanExtension G := fun Y =>
    have := hasColimitsOfShape_of_equivalence
      (equivSmallModel.{v} (CostructuredArrow ι Y)).symm (C := D)
    inferInstanceAs (HasColimit _)
  have h (G : C ⥤ D) (hG : PreservesFiniteColimits G) :
      PreservesColimitsOfSize.{v, v} (ι.lan.obj G) := by
    obtain ⟨L, hL, ⟨i⟩⟩ := hL G hG
    have := isLeftKanExtension hd hp L
    exact preservesColimits_of_natIso
      (L.leftKanExtensionUnique (𝟙 _) _ (ι.lanUnit.app _) ≪≫ ι.lan.mapIso i)
  let B : C ⥤ C ⥤ D := curriedTensor C ⋙ (Functor.whiskeringRight C C D).obj ι
  let e : 𝟭 (C ⥤ D) ≅ ι.lan ⋙ (Functor.whiskeringLeft C D D).obj ι := asIso ι.lanUnit
  let K : D ⥤ C ⥤ D := (B ⋙ ι.lan).flip
  let T : D ⥤ D ⥤ D := (K ⋙ ι.lan).flip
  let m (X Y : C) : (T.obj (ι.obj X)).obj (ι.obj Y) ≅ ι.obj (X ⊗ Y) :=
    ((e.app (K.obj (ι.obj Y))).app X).symm ≪≫ ((e.app (B.obj X)).app Y).symm
  have hl {X X' : C} (f : X ⟶ X') (Y : C) :
      (T.map (ι.map f)).app (ι.obj Y) ≫ (m X' Y).hom = (m X Y).hom ≫ ι.map (f ▷ Y) := by
    have h1 := (e.inv.app (K.obj (ι.obj Y))).naturality f
    have h2 := congr_app (e.inv.naturality (B.map f)) Y
    exact (CommSq.vert_comp ⟨h1⟩ ⟨h2⟩).w
  have hr (X : C) {Y Y' : C} (g : Y ⟶ Y') :
      (T.obj (ι.obj X)).map (ι.map g) ≫ (m X Y').hom = (m X Y).hom ≫ ι.map (X ◁ g) := by
    have h1 := congr_app (e.inv.naturality (K.map (ι.map g))) X
    have h2 := (e.inv.app (B.obj X)).naturality g
    exact (CommSq.vert_comp ⟨h1⟩ ⟨h2⟩).w
  have hlan : PreservesColimitsOfSize.{v, v} (ι.lan (H := D)) :=
    (ι.lanAdjunction D).leftAdjoint_preservesColimits
  have hlan₀ : PreservesColimitsOfSize.{0, 0} (ι.lan (H := D)) :=
    (ι.lanAdjunction D).leftAdjoint_preservesColimits
  refine ⟨T, fun M => ?_, fun N => h _ ?_, m, fun f g => ?_⟩
  · have : PreservesColimitsOfSize.{v, v} K := preservesColimits_of_evaluation _ fun X =>
      h (tensorLeft X ⋙ ι) (comp_preservesFiniteColimits _ _)
    exact inferInstanceAs (PreservesColimitsOfSize.{v, v} (K ⋙ ι.lan ⋙ (evaluation D D).obj M))
  · have : PreservesFiniteColimits B := preservesFiniteColimits_of_evaluation _ fun Y =>
      comp_preservesFiniteColimits (tensorRight Y) ι
    have := comp_preservesFiniteColimits (ι.lan (H := D)) ((evaluation D D).obj N)
    exact comp_preservesFiniteColimits B (ι.lan ⋙ (evaluation D D).obj N)
  · rw [map₂, Category.assoc, hl, reassoc_of% hr, ← ι.map_comp, tensorHom_def']

end Tensor

end IndExtension

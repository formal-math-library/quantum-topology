/-
Bicolimits of diagrams of locally finitely presentable linear categories and compact functors.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.Existence
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Presentable.StrongGenerator

/-!
# Bicolimits of locally finitely presentable categories

A small diagram of locally finitely presentable linear categories and functors which preserve
compact objects has a bicolimit whose apex is locally finitely presentable, whose insertions
preserve compact objects, and in which compactness of a functor out of the apex is detected on
the insertions.  The apex is presented on the compact objects of the values: then the presheaves
in the image of the nerve are closed under filtered colimits.

## Main results

* `exists_isBicolimit_locallyFinitelyPresentable`
-/

open CategoryTheory Limits Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

universe w v u u'

open Canon

attribute [local instance] Cardinal.fact_isRegular_aleph0
attribute [local instance] Canon.PresentableLinearCategory.isLocallyPresentable

section Nerve

variable (k : Type v) [CommRing k] {𝒦 : Type v} [SmallCategory 𝒦]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- The nerve of a functor with compact values preserves filtered colimits. -/
theorem preservesColimitsOfShape_linearNerve (y : 𝒦 ⥤ P)
    (hy : ∀ x, IsFinitelyPresentable.{v} (y.obj x)) (J : Type v) [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (Canon.linearNerve k y) := by
  have := Canon.isCardinalAccessible_linearNerve k y Cardinal.aleph0 hy
  have : IsCardinalFiltered J Cardinal.aleph0.{v} :=
    (isCardinalFiltered_aleph0_iff J).2 inferInstance
  exact Functor.preservesColimitsOfShape_of_isCardinalAccessible _ Cardinal.aleph0 J

variable [HasColimitsOfSize.{v, v} P] (y : 𝒦 ⥤ P) [(Canon.linearNerve k y).Full]
  [(Canon.linearNerve k y).Faithful]

/-- The image of the nerve of a functor with compact values is closed under filtered colimits. -/
theorem essImage_linearNerve_of_isColimit (hy : ∀ x, IsFinitelyPresentable.{v} (y.obj x))
    {J : Type v} [SmallCategory J] [IsFiltered J] {Φ : J ⥤ 𝒦ᵒᵖ ⥤ ModuleCat.{v} k}
    {c : Cocone Φ} (hc : IsColimit c) (hΦ : ∀ i, (Canon.linearNerve k y).essImage (Φ.obj i)) :
    (Canon.linearNerve k y).essImage c.pt := by
  have := preservesColimitsOfShape_linearNerve k y hy J
  let Ψ := Functor.essImage.liftFunctor Φ (Canon.linearNerve k y) hΦ
  exact ⟨colimit Ψ, ⟨(isColimitOfPreserves (Canon.linearNerve k y)
    (colimit.isColimit Ψ)).coconePointsIsoOfNatIso hc
      (Functor.essImage.liftFunctorCompIso Φ (Canon.linearNerve k y) hΦ)⟩⟩

omit [HasColimitsOfSize.{v, v} P] in
/-- If the image of a fully faithful nerve is closed under filtered colimits, the values of the
functor are compact. -/
theorem isFinitelyPresentable_obj_of_essImage
    (hclosed : ∀ (J : Type v) [SmallCategory J] [IsFiltered J]
      (Φ : J ⥤ 𝒦ᵒᵖ ⥤ ModuleCat.{v} k) (c : Cocone Φ), IsColimit c →
        (∀ i, (Canon.linearNerve k y).essImage (Φ.obj i)) → (Canon.linearNerve k y).essImage c.pt)
    (x : 𝒦) : IsFinitelyPresentable.{v} (y.obj x) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  refine ⟨fun J _ _ => ?_⟩
  have hN : PreservesColimitsOfShape J (Canon.linearNerve k y) := ⟨fun {D} => by
    let N := Canon.linearNerve k y
    obtain ⟨p, ⟨e⟩⟩ := hclosed J (D ⋙ N) (colimit.cocone (D ⋙ N)) (colimit.isColimit _)
      fun i => N.obj_mem_essImage _
    let c : Cocone D :=
      { pt := p
        ι :=
          { app := fun i => N.preimage (colimit.ι (D ⋙ N) i ≫ e.inv)
            naturality := fun i i' f => N.map_injective (by
              have h := colimit.w (D ⋙ N) f
              simp only [Functor.comp_map] at h
              simp [reassoc_of% h]) } }
    have hc : IsColimit (N.mapCocone c) :=
      (colimit.isColimit (D ⋙ N)).ofIsoColimit (Cocone.ext e.symm fun i => by simp [c])
    exact preservesColimit_of_preserves_colimit_cocone (isColimitOfReflects N hc) hc⟩
  have : PreservesColimitsOfShape J (forget (ModuleCat.{v} k)) :=
    ModuleCat.FilteredColimits.forget_preservesFilteredColimits.preserves_filtered_colimits J
  exact (inferInstance : PreservesColimitsOfShape J ((Canon.linearNerve k y ⋙
    (evaluation _ _).obj (op x)) ⋙ forget (ModuleCat.{v} k)))

include k in
/-- A category with a fully faithful nerve at compact objects is locally finitely presentable. -/
theorem isLocallyFinitelyPresentable_of_linearNerve
    (hy : ∀ x, IsFinitelyPresentable.{v} (y.obj x)) [LocallySmall.{v} P] :
    IsLocallyFinitelyPresentable.{v} P := by
  rw [IsLocallyFinitelyPresentable, IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨ObjectProperty.ofObj y.obj, inferInstance,
    ObjectProperty.isStrongGenerator_iff.2 ⟨fun X Y f g h => ?_, fun X Y i _ h => ?_⟩, ?_⟩
  · refine (Canon.linearNerve k y).map_injective (NatTrans.ext (funext fun a =>
      ModuleCat.hom_ext (LinearMap.ext fun u => ?_)))
    exact h _ ⟨a.unop⟩ u
  · have hb (a : 𝒦ᵒᵖ) : IsIso (((Canon.linearNerve k y).map i).app a) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      exact ⟨fun u u' e => (cancel_mono i).1 e, fun u => h _ ⟨a.unop⟩ u⟩
    have : IsIso ((Canon.linearNerve k y).map i) := NatIso.isIso_of_isIso_app _
    exact isIso_of_fully_faithful (Canon.linearNerve k y) i
  · rintro _ ⟨x⟩
    exact hy x

variable {L : Type u'} [Category.{v} L] [Preadditive L] [Linear k L]

omit [HasColimitsOfSize.{v, v} P] in
/-- A linear left adjoint which sends the generators to compact objects preserves compact
objects. -/
theorem isFinitelyPresentable_map_of_linearNerve {G : P ⥤ L} [G.Additive] [G.Linear k]
    [G.IsLeftAdjoint] [HasColimitsOfSize.{v, v} L]
    (hG : ∀ x, IsFinitelyPresentable.{v} (G.obj (y.obj x))) {c : P}
    (hc : IsFinitelyPresentable.{v} c) : IsFinitelyPresentable.{v} (G.obj c) := by
  let adj := Adjunction.ofIsLeftAdjoint G
  rw [isFinitelyPresentable_iff_preservesFilteredColimits] at hc ⊢
  refine ⟨fun J _ _ => ?_⟩
  let e : Canon.linearNerve k (y ⋙ G) ≅ G.rightAdjoint ⋙ Canon.linearNerve k y :=
    NatIso.ofComponents (fun l => Canon.linearNerveCompIso (y := y) adj l) fun {l l'} f =>
      NatTrans.ext (funext fun a => ModuleCat.hom_ext (LinearMap.ext fun u =>
        adj.homEquiv_naturality_right u f))
  have hyG := preservesColimitsOfShape_linearNerve k (y ⋙ G) hG J
  have h₁ : PreservesColimitsOfShape J (G.rightAdjoint ⋙ Canon.linearNerve k y) :=
    preservesColimitsOfShape_of_natIso e
  have : ReflectsColimitsOfShape J (Canon.linearNerve k y) := inferInstance
  have hR : PreservesColimitsOfShape J G.rightAdjoint :=
    preservesColimitsOfShape_of_reflects_of_preserves G.rightAdjoint (Canon.linearNerve k y)
  have := hc.preserves_filtered_colimits J
  let e' : G.rightAdjoint ⋙ coyoneda.obj (op c) ≅ coyoneda.obj (op (G.obj c)) :=
    NatIso.ofComponents (fun l => (adj.homEquiv c l).symm.toIso) fun f => by
      ext u
      exact adj.homEquiv_naturality_right_symm u f
  exact preservesColimitsOfShape_of_natIso e'

end Nerve

variable {k : Type w} [CommRing k] {J : Type w} [SmallCategory J]
  (F : LocallyDiscrete J ⥤ᵖ PresentableLinearCategory.{w, w, w + 1} k)

/-- The compact objects of the values, as dense small families. -/
theorem exists_compact_generators
    (hF : ∀ j : J, IsLocallyFinitelyPresentable.{w} (F.obj ⟨j⟩).carrier) :
    ∃ (B : J → Type w) (obj : ∀ j, B j → (F.obj ⟨j⟩).carrier),
      (∀ j, (Canon.linearNerve k (inducedFunctor (obj j))).Full) ∧
        (∀ j, (Canon.linearNerve k (inducedFunctor (obj j))).Faithful) ∧
          (∀ j b, IsFinitelyPresentable.{w} (obj j b)) ∧
            ∀ j (x : (F.obj ⟨j⟩).carrier), IsFinitelyPresentable.{w} x →
              ∃ b : B j, Nonempty (x ≅ obj j b) := by
  have := hF
  have e (j : J) := equivSmallModel.{w}
    (isCardinalPresentable (F.obj ⟨j⟩).carrier Cardinal.aleph0.{w}).FullSubcategory
  let B (j : J) : Type w :=
    SmallModel.{w} (isCardinalPresentable (F.obj ⟨j⟩).carrier Cardinal.aleph0.{w}).FullSubcategory
  let obj (j : J) (b : B j) : (F.obj ⟨j⟩).carrier := ((e j).inverse.obj b).obj
  have hd (j : J) : (inducedFunctor (obj j)).IsDense :=
    Canon.isDense_of_contains ((e j).inverse ⋙ ObjectProperty.ι _) (inducedFunctor (obj j))
      fun b => ⟨b, ⟨Iso.refl _⟩⟩
  exact ⟨B, obj, fun j => inferInstance, fun j => inferInstance,
    fun j b => ((e j).inverse.obj b).property,
    fun j x hx => ⟨(e j).functor.obj ⟨x, hx⟩,
      ⟨(ObjectProperty.ι _).mapIso ((e j).unitIso.app ⟨x, hx⟩)⟩⟩⟩

/-- **A small diagram of locally finitely presentable linear categories and compact functors has a
bicolimit which is locally finitely presentable, with compact insertions**, and a cocontinuous
linear functor out of it preserves compact objects as soon as it does after every insertion. -/
theorem exists_isBicolimit_locallyFinitelyPresentable
    (hF : ∀ j : J, IsLocallyFinitelyPresentable.{w} (F.obj ⟨j⟩).carrier)
    (hpush : ∀ {i j : J} (f : i ⟶ j) (x : (F.obj ⟨i⟩).carrier),
      IsFinitelyPresentable.{w} x → IsFinitelyPresentable.{w} ((push F f).obj x)) :
    ∃ (D : PresentableLinearCategory.{w, w, w + 1} k)
      (σ : F ⟶ constPseudofunctor (LocallyDiscrete J) D), Canon.IsBicolimit σ ∧
        IsLocallyFinitelyPresentable.{w} D.carrier ∧
        (∀ (j : J) (x : (F.obj ⟨j⟩).carrier), IsFinitelyPresentable.{w} x →
          IsFinitelyPresentable.{w} ((σ.app ⟨j⟩).functor.obj x)) ∧
        ∀ {E : PresentableLinearCategory.{w, w, w + 1} k} (G : D ⟶ E),
          (∀ (j : J) (x : (F.obj ⟨j⟩).carrier), IsFinitelyPresentable.{w} x →
            IsFinitelyPresentable.{w} (G.functor.obj ((σ.app ⟨j⟩).functor.obj x))) →
          ∀ d : D.carrier, IsFinitelyPresentable.{w} d →
            IsFinitelyPresentable.{w} (G.functor.obj d) := by
  obtain ⟨B, obj, hFull, hFaith, hcompact, hall⟩ :=
    exists_compact_generators F hF
  have hclosed {i j : J} (f : i ⟶ j) (b : B i) :
      ∃ c : B j, Nonempty ((push F f).obj (obj i b) ≅ obj j c) :=
    hall j _ (hpush f _ (hcompact i b))
  obtain ⟨D, y, σ, h⟩ := exists_isPresented obj fun f b => hclosed f b
  have := h.full
  have := h.faithful
  have := hasColimitsOfSize_of_isLocallyPresentable D.carrier
  have hy (x : Localised obj) : IsFinitelyPresentable.{w} (y.obj x) :=
    isFinitelyPresentable_obj_of_essImage k y
      (fun K _ _ Φ c hc hΦ => (h.essImage c.pt).2 fun j => by
      have := hasColimitsOfSize_of_isLocallyPresentable (F.obj ⟨j⟩).carrier
      let R : _ ⥤ (Gen obj j)ᵒᵖ ⥤ ModuleCat.{w} k :=
        (Functor.whiskeringLeft _ _ _).obj (genTotal obj j ⋙ (cocartesian obj).Q).op
      exact essImage_linearNerve_of_isColimit k (inducedFunctor (obj j)) (hcompact j)
        (isColimitOfPreserves R hc) fun i => (h.essImage _).1 (hΦ i) j) x
  obtain ⟨ι, -⟩ := h.exists_compatible
  refine ⟨D, σ, h.isBicolimit fun f b => hclosed f b,
    isLocallyFinitelyPresentable_of_linearNerve k y hy, fun j x hx => ?_, fun {E} G hG => ?_⟩
  · obtain ⟨b, ⟨e⟩⟩ := hall j x hx
    exact (isCardinalPresentable _ Cardinal.aleph0.{w}).prop_of_iso
      (((σ.app ⟨j⟩).functor.mapIso e ≪≫ (ι j).app b).symm) (hy _)
  · intro d hd
    have := G.additive
    have := G.linear
    have := G.preservesColimits
    have := hasColimitsOfSize_of_isLocallyPresentable E.carrier
    have := isLeftAdjoint_of_preservesColimits G.functor
    refine isFinitelyPresentable_map_of_linearNerve k y (fun x => ?_) hd
    obtain ⟨⟨j, b⟩, rfl⟩ := (Localization.Construction.objEquiv (cocartesian obj)).surjective x
    exact (isCardinalPresentable _ Cardinal.aleph0.{w}).prop_of_iso
      (G.functor.mapIso ((ι j).app b)) (hG j _ (hcompact j b))

end FactorizationHomology.Bridge

end

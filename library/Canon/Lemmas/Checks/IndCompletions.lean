import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.SatakeTheory.IndCompletion.CompletionNerve
import Canon.PrTensor.IndCompletion
import Mathlib.CategoryTheory.Limits.Indization.FilteredColimits
import Mathlib.CategoryTheory.ObjectProperty.Local

/-!
# Ind-completions of categories and of infinity-categories

`PrTensor.IsIndCompletion` says of a functor, and `InfinityCat.IsIndCompletion` of a functor of
infinity-categories, that it exhibits its target as the Ind-completion of its source. A functor of
categories does so exactly when its nerve does.

The first notion asks that every object is a filtered colimit of values of the functor, the second
that the values generate the objects under filtered colimits. If the values are compact and
generate, the presheaf `X ↦ (I X ⟶ Y)` is an ind-object for every object `Y`, because ind-objects
are closed under filtered colimits, and `Y` is the colimit of the corresponding diagram of values.

## Main results

* `Checks.IndCompletions.exists_isColimit`: every object is a filtered colimit of values.
* `Checks.IndCompletions.isIndCompletion_nerveMap_iff`: the two notions agree.
-/

universe u

open CategoryTheory Limits Opposite Simplicial
open scoped Cardinal

namespace Checks.IndCompletions

variable {M₀ M : Type (u + 1)} [Category.{u} M₀] [Category.{u} M]

/-- The functor that sends an object `Y` of `M` to the presheaf `X ↦ (I X ⟶ Y)` on `M₀`. -/
abbrev restrictedYoneda (I : M₀ ⥤ M) : M ⥤ M₀ᵒᵖ ⥤ Type u :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj I.op

/-- If the values of `I` are compact objects, the restricted Yoneda functor preserves filtered
colimits. -/
theorem preservesColimitsOfShape_restrictedYoneda (I : M₀ ⥤ M)
    (hI : ∀ X, IsFinitelyPresentable.{u} (I.obj X)) (J : Type u) [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (restrictedYoneda I) :=
  preservesColimitsOfShape_of_evaluation _ _ fun X =>
    (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.1 (hI X.unop)).1 J

/-- The restricted Yoneda functor of a fully faithful functor `I` sends `I X` to the presheaf that
`X` represents. -/
noncomputable def compRestrictedYoneda (I : M₀ ⥤ M) [I.Full] [I.Faithful] :
    I ⋙ restrictedYoneda I ≅ yoneda :=
  NatIso.ofComponents (fun X => NatIso.ofComponents
    (fun Y => (Functor.FullyFaithful.ofFullyFaithful I).homEquiv.symm.toIso)
    fun f => by
      ext g
      exact I.map_injective (by simp [restrictedYoneda]))
    fun f => by
      ext Y g
      exact I.map_injective (by simp [restrictedYoneda])


/-- If no proper class of objects of `M` that is closed under filtered colimits contains the values
of `I`, fully faithful with compact values, then `X ↦ (I X ⟶ Y)` is an ind-object for every `Y`. -/
theorem isIndObject_restrictedYoneda (I : M₀ ⥤ M) [I.Full] [I.Faithful]
    (hI : ∀ X, IsFinitelyPresentable.{u} (I.obj X))
    (h : ∀ P : ObjectProperty M, (∀ X, P (I.obj X)) →
      (∀ (J : Type u) [SmallCategory J] [IsFiltered J], P.IsClosedUnderColimitsOfShape J) → P = ⊤)
    (Y : M) : IsIndObject ((restrictedYoneda I).obj Y) := by
  refine (congrFun (h (ObjectProperty.inverseImage IsIndObject (restrictedYoneda I)) (fun X => ?_)
    fun J _ _ => ?_) Y).mpr trivial
  · exact (isIndObject_yoneda X).map ((compRestrictedYoneda I).inv.app X)
  · have := preservesColimitsOfShape_restrictedYoneda I hI J
    have : ObjectProperty.IsClosedUnderColimitsOfShape (IsIndObject (C := M₀)) J :=
      .mk' fun _ ⟨F, hF⟩ => isIndObject_colimit J F hF
    infer_instance

/-- If no proper class of objects of `M` that is closed under filtered colimits contains the values
of `I`, fully faithful with compact values, then every object of `M` is a filtered colimit of
values of `I`. -/
theorem exists_isColimit (I : M₀ ⥤ M) [I.Full] [I.Faithful]
    (hI : ∀ X, IsFinitelyPresentable.{u} (I.obj X)) [HasFilteredColimitsOfSize.{u, u} M]
    (h : ∀ P : ObjectProperty M, (∀ X, P (I.obj X)) →
      (∀ (J : Type u) [SmallCategory J] [IsFiltered J], P.IsClosedUnderColimitsOfShape J) → P = ⊤)
    (Y : M) : ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J)
      (F : J ⥤ M₀) (c : Cocone (F ⋙ I)), Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ Y) := by
  let P := (isIndObject_restrictedYoneda I hI h Y).presentation
  have := HasFilteredColimitsOfSize.HasColimitsOfShape (C := M) P.I
  have := preservesColimitsOfShape_restrictedYoneda I hI P.I
  let e : (P.F ⋙ I) ⋙ restrictedYoneda I ≅ P.F ⋙ yoneda :=
    Functor.isoWhiskerLeft P.F (compRestrictedYoneda I)
  -- the value of the presentation at a morphism
  have hP (j : P.I) {X : M₀} (g : X ⟶ P.F.obj j) : (P.ι.app j).app (op X) g =
      I.map g ≫ (P.ι.app j).app (op (P.F.obj j)) (𝟙 (P.F.obj j)) := by
    have := ConcreteCategory.congr_hom ((P.ι.app j).naturality g.op) (𝟙 (P.F.obj j))
    simpa using this
  let s : Cocone (P.F ⋙ I) :=
    { pt := Y
      ι :=
        { app := fun j => (P.ι.app j).app (op (P.F.obj j)) (𝟙 (P.F.obj j))
          naturality := fun j j' f => by
            have := ConcreteCategory.congr_hom (NatTrans.congr_app (P.ι.naturality f)
              (op (P.F.obj j))) (𝟙 (P.F.obj j))
            exact (hP j' (P.F.map f)).symm.trans (by simpa using this) } }
  let f : colimit (P.F ⋙ I) ⟶ Y := colimit.desc (P.F ⋙ I) s
  let t : Cocone ((P.F ⋙ I) ⋙ restrictedYoneda I) := (Cocone.precompose e.hom).obj P.cocone
  have ht : IsColimit t := (IsColimit.precomposeHomEquiv e _).symm P.coconeIsColimit
  let g : (restrictedYoneda I).mapCocone (colimit.cocone (P.F ⋙ I)) ⟶ t :=
    { hom := (restrictedYoneda I).map f
      w := fun j => by
        ext X x
        have h1 := hP j (I.preimage x)
        rw [I.map_preimage] at h1
        exact ((Category.assoc x (colimit.ι (P.F ⋙ I) j) f).trans
          (congrArg (x ≫ ·) (colimit.ι_desc s j))).trans h1.symm }
  have hg : IsIso g.hom := by
    have := IsColimit.hom_isIso (isColimitOfPreserves (restrictedYoneda I)
      (colimit.isColimit (P.F ⋙ I))) ht g
    exact inferInstanceAs (IsIso ((Cocone.forget _).map g))
  have : IsIso f := by
    refine (isIso_iff_yoneda_map_bijective f).2 fun T => ?_
    have := h (MorphismProperty.single f).isColocal (fun X => ?_) fun J _ _ => inferInstance
    · exact (MorphismProperty.isColocal_single_iff_bijective f T).1 ((congrFun this T).mpr trivial)
    · refine (MorphismProperty.isColocal_single_iff_bijective f _).2 ?_
      exact (isIso_iff_bijective (g.hom.app (op X))).1 inferInstance
  exact ⟨P.I, inferInstance, inferInstance, P.F, _, ⟨colimit.isColimit _⟩, ⟨asIso f⟩⟩

/-- **The two notions of an Ind-completion agree.**  A functor exhibits its target as the
Ind-completion of its source exactly when its nerve does so for infinity-categories. -/
theorem isIndCompletion_nerveMap_iff (I : M₀ ⥤ M) :
    InfinityCat.IsIndCompletion.{u} (nerveMap I) ↔ PrTensor.IsIndCompletion I := by
  have h₁ : InfinityCat.IsIndCompletion.{u} (nerveMap I) ↔
      SatakeTheory.IsCardinalIndCompletion.{u} ℵ₀ (nerveMap I) := by
    constructor
    · rintro ⟨h, h', hcol, hff, hc, hgen⟩
      exact ⟨h, h', fun K hK hfil p => hcol K hK p hfil, hff, hc,
        fun P hP => hgen P (Set.forall_mem_range.1 hP)⟩
    · rintro ⟨h, h', hcol, hff, hc, hgen⟩
      exact ⟨h, h', fun K hK p hfil => hcol K hK hfil p, hff, hc,
        fun P hP => hgen P (Set.forall_mem_range.2 hP)⟩
  have := Cardinal.fact_isRegular_aleph0.{u}
  rw [h₁, SatakeTheory.IndCompletion.isCardinalIndCompletion_nerveMap_iff_functor.{u, u + 1} I,
    HasCardinalFilteredColimits_iff_hasFilteredColimitsOfSize]
  simp only [isCardinalFiltered_aleph0_iff]
  constructor
  · rintro ⟨hcol, ⟨_, _⟩, hI, h⟩
    exact ⟨inferInstance, inferInstance, hI, hcol, exists_isColimit I hI h⟩
  · rintro ⟨hfull, hfaith, hI, hcol, h⟩
    refine ⟨hcol, ⟨hfull, hfaith⟩, hI, fun P hP hcl => eq_top_iff.2 fun Y _ => ?_⟩
    obtain ⟨J, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := h Y
    have := hcl J
    exact P.prop_of_isColimit (IsColimit.extendIso e.hom hc) fun j => hP (F.obj j)

end Checks.IndCompletions

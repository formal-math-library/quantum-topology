import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ConerveSections
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.InfinityCat.LocalOverBaseIso
import Canon.Lemmas.InfinityCat.NerveSections

/-!
# Descent of morphisms and of points gives descent of the simplicial set of points

If morphisms and cosimplicial points of a prestack in groupoids descend along étale coverings,
restriction from augmented conerves to conerves is an equivalence of categories of sections, so
the simplicial set of points satisfies descent along étale coverings.

## Main results

* `DerivedGeometry.ClassicalPrestack.hasClassicalEtaleDescent_pointsProjection`.
-/

universe u

open CategoryTheory Simplicial InfinityCat SSet

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

/-- A category into its small model one universe above `u`. -/
abbrev upSmall {C : Type*} [Category C] : C ⥤ AsSmall.{u + 1} C :=
  AsSmall.up

/-- The small model of a category one universe above `u`, back to the category. -/
abbrev downSmall {C : Type*} [Category C] : AsSmall.{u + 1} C ⥤ C :=
  AsSmall.down

variable {k : Type u} [CommRing k] (P : ClassicalPrestack k)

/-- The projection of a prestack, between small categories. -/
abbrev smallProjection : AsSmall.{u + 1} P.obj ⥤ AsSmall.{u + 1} (CommAlgCat.{u} k) :=
  AsSmall.down ⋙ P.p ⋙ AsSmall.up

/-- A diagram of algebras, between small categories. -/
abbrev smallDiagram (F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k) :
    AsSmall.{u + 1} AugmentedSimplexCategory ⥤ AsSmall.{u + 1} (CommAlgCat.{u} k) :=
  AsSmall.down ⋙ F ⋙ AsSmall.up

variable {P} {F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k}

/-- A section of the small projection, as a functor of points. -/
abbrev sectionPoints {J : Type} [SmallCategory J]
    {D : AsSmall.{u + 1} J ⥤ AsSmall.{u + 1} (CommAlgCat.{u} k)}
    (s : SectionCat P.smallProjection D) : J ⥤ P.obj :=
  upSmall.{u} ⋙ s.toFunctor ⋙ downSmall.{u}

/-- The functor of points of a section lies over its diagram. -/
theorem sectionPoints_comp (s : SectionCat P.smallProjection (smallDiagram F)) :
    sectionPoints s ⋙ P.p = F :=
  congrArg (fun G => upSmall.{u} ⋙ G ⋙ downSmall.{u}) s.comp_eq

/-- The functor of points of a restricted section lies over its diagram. -/
theorem sectionPoints_restricted_comp
    (t : SectionCat P.smallProjection (smallAugmentation.{u + 1} ⋙ smallDiagram F)) :
    sectionPoints t ⋙ P.p = WithInitial.incl ⋙ F :=
  congrArg (fun G => upSmall.{u} ⋙ G ⋙ downSmall.{u}) t.comp_eq

/-- The transformation of functors of points of a map of sections lies over the identity. -/
theorem map_sectionHom {J : Type} [SmallCategory J]
    {D : AsSmall.{u + 1} J ⥤ AsSmall.{u + 1} (CommAlgCat.{u} k)}
    {s t : SectionCat P.smallProjection D} (f : s ⟶ t) (x : J) :
    P.p.map (downSmall.{u}.map (f.app.app (upSmall.{u}.obj x))) =
      eqToHom (congrArg downSmall.{u}.obj (s.obj_eq t (upSmall.{u}.obj x))) :=
  (congrArg downSmall.{u}.map (f.w (upSmall.{u}.obj x))).trans (eqToHom_map _ _)

/-- **Restriction of sections to the conerve is an equivalence.** -/
theorem isEquivalence_restrict_smallAugmentation (hh : P.HasHomDescent)
    (he : P.HasEffectiveDescent) (hF : IsEtaleConerve F) :
    (SectionCat.restrict P.smallProjection (smallDiagram F)
      smallAugmentation.{u + 1}).IsEquivalence := by
  let R := SectionCat.restrict P.smallProjection (smallDiagram F) smallAugmentation.{u + 1}
  have hhom : ∀ (s t : SectionCat P.smallProjection (smallDiagram F)) (g : R.obj s ⟶ R.obj t),
      ∃! f : s ⟶ t, R.map f = g := by
    intro s t g
    let φ : WithInitial.incl ⋙ sectionPoints s ⟶ WithInitial.incl ⋙ sectionPoints t :=
      { app := fun n ↦ downSmall.{u}.map (g.app.app (upSmall.{u}.obj n))
        naturality := fun n m f ↦
          congrArg downSmall.{u}.map (g.app.naturality (upSmall.{u}.map f)) }
    obtain ⟨ψ, ⟨hψ, hψφ⟩, hu⟩ := existsUnique_conerveHom hh hF (sectionPoints s)
      (sectionPoints t) (sectionPoints_comp s) (sectionPoints_comp t) φ
      fun n ↦ map_sectionHom g n
    let f : s ⟶ t :=
      ⟨{ app := fun x ↦ upSmall.{u}.map (ψ.app (downSmall.{u}.obj x))
         naturality := fun x y a ↦
           congrArg upSmall.{u}.map (ψ.naturality (downSmall.{u}.map a)) },
        fun x ↦ (congrArg upSmall.{u}.map (hψ (downSmall.{u}.obj x))).trans (eqToHom_map _ _)⟩
    refine ⟨f, SectionCat.Hom.ext (NatTrans.ext (funext fun x ↦
      congrArg upSmall.{u}.map (congr_app hψφ (downSmall.{u}.obj x)))), fun f' hf' ↦ ?_⟩
    let ψ' : sectionPoints s ⟶ sectionPoints t :=
      { app := fun x ↦ downSmall.{u}.map (f'.app.app (upSmall.{u}.obj x))
        naturality := fun x y a ↦
          congrArg downSmall.{u}.map (f'.app.naturality (upSmall.{u}.map a)) }
    have hψ' := hu ψ' ⟨fun x ↦ map_sectionHom f' x, NatTrans.ext (funext fun n ↦
      congrArg downSmall.{u}.map (congrArg (fun g : R.obj s ⟶ R.obj t ↦
        g.app.app (upSmall.{u}.obj n)) hf'))⟩
    exact SectionCat.Hom.ext (NatTrans.ext (funext fun x ↦
      congrArg upSmall.{u}.map (congr_app hψ' (downSmall.{u}.obj x))))
  have : R.Faithful := ⟨fun {s t} f f' h ↦ (hhom s t (R.map f')).unique h rfl⟩
  have : R.Full := ⟨fun {s t} g ↦ (hhom s t g).exists⟩
  have : R.EssSurj := ⟨fun t ↦ by
    obtain ⟨s, hs, hsF⟩ := exists_conerveExtension he hF (sectionPoints t)
      (sectionPoints_restricted_comp t)
    let S : SectionCat P.smallProjection (smallDiagram F) :=
      ⟨downSmall.{u} ⋙ s ⋙ upSmall.{u},
        congrArg (fun G => downSmall.{u} ⋙ G ⋙ upSmall.{u}) hsF⟩
    have h : (R.obj S).toFunctor = t.toFunctor :=
      congrArg (fun G => downSmall.{u} ⋙ G ⋙ upSmall.{u}) hs
    refine ⟨S, ⟨eqToIso ?_⟩⟩
    generalize R.obj S = a at h ⊢
    obtain ⟨a, _⟩ := a
    obtain ⟨t, _⟩ := t
    obtain rfl : a = t := h
    rfl⟩
  exact { }

/-- **Descent of morphisms and of points gives descent of the space of points.** -/
theorem hasClassicalEtaleDescent_pointsProjection (hh : P.HasHomDescent)
    (he : P.HasEffectiveDescent) :
    HasClassicalEtaleDescent (Over.mk P.pointsProjection) := by
  intro F hF
  have := isEquivalence_restrict_smallAugmentation hh he hF
  let iP : P.points ≅ nerve (AsSmall.{u + 1} P.obj) :=
    ⟨nerveToAsSmall P.obj, nerveOfAsSmall P.obj, rfl, rfl⟩
  have hp : leftFibrations (nerveMap P.smallProjection) := by
    have e : Arrow.mk P.pointsProjection ≅ Arrow.mk (nerveMap P.smallProjection) :=
      Arrow.isoMk iP (asIso (nerveToAsSmall (CommAlgCat.{u} k))) rfl
    exact ((MorphismProperty.arrow_mk_iso_iff (P := leftHornInclusions.rlp)) e).1
      P.leftFibrations_pointsProjection
  have h := isLocalOver_nerveMap_of_sections P.smallProjection (smallDiagram F)
    smallAugmentation.{u + 1} hp
  have : IsIso (nerveOfAsSmall (CommAlgCat.{u} k)) :=
    ⟨⟨nerveToAsSmall (CommAlgCat.{u} k), rfl, rfl⟩⟩
  exact h.of_isIso_base (W' := Over.mk P.pointsProjection) (nerveOfAsSmall (CommAlgCat.{u} k))
    iP.symm rfl

end DerivedGeometry.ClassicalPrestack

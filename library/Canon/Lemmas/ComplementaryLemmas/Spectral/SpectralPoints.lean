import Canon.InfinityFoundations.Yoneda
import Canon.Lemmas.ComplementaryLemmas.Spectral.ClassicalStacks
import Canon.Lemmas.DerivedGeometry.ReducedPoints.ReducedCocone
import Canon.Lemmas.FurtherNotions.MappingSpectrum.TensorAdjoint
import Canon.Lemmas.SatakeTheory.IndCompletion.TwistedArrowNerve

/-!
# Points over an algebra are maps from its spectrum

In an ordinary category the sets of morphisms, as discrete spaces, classify the twisted arrows. In
a geometry that comes from ordinary categories, the points of a space over an algebra are therefore
the maps from the spectrum of the algebra, as a functor of both.

## Main definitions

* `ComplementaryLemmas.Spectral.spectraMap`: the functor that takes an algebra to its spectrum.

## Main results

* `ComplementaryLemmas.Spectral.isClassifiedBySpaces_homValues`: sets of morphisms and twisted arrows.
* `ComplementaryLemmas.Spectral.isClassifiedBySpaces_discretePoints`: points and maps from spectra.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityFoundations

noncomputable section

namespace ComplementaryLemmas.Spectral

/-- The pointed sets over the sets. -/
abbrev pointedSets : (nerve (𝟭 (Type u)).Elements : SSet.{u + 1}) ⟶ nerve (Type u) :=
  nerveMap (CategoryOfElements.π (𝟭 (Type u)))

/-- A one-point set is an initial pointed set. -/
theorem isStronglyInitial_pointedSets :
    IsStronglyInitial (X := (nerve (𝟭 (Type u)).Elements : SSet.{u + 1}))
      (nerveEquiv.symm ⟨PUnit, PUnit.unit⟩) :=
  fun n σ hσ => nerve_boundary_extension_of_isInitial (IsInitial.ofUniqueHom
    (fun X => CategoryOfElements.homMk _ X (↾fun _ : PUnit => (X.2 : X.1)) rfl) fun _ f =>
      CategoryOfElements.ext _ _ _ (ConcreteCategory.hom_ext _ _ fun _ => f.2)) n σ hσ

/-- **The discrete spaces classify the pointed sets over the sets.** -/
theorem isClassifiedBySpaces_pointedSets :
    IsClassifiedBySpaces pointedSets.{u} (discreteMap.{u} : _ ⟶ SSet.kanComplexNerve.{u}) := by
  have hp := DerivedGeometry.leftFibrations_nerveMap_π_small (𝟭 (Type u))
  refine ⟨hp, (SatakeTheory.ClassifiedFibration.exists_isEquivalenceOver_iff hp
    (SatakeTheory.ClassifiedFibration.leftFibrations_proj _) isStronglyInitial_pointedSets).2 ?_⟩
  obtain ⟨g, e, hg, ⟨t⟩⟩ := exists_pointEdge PUnit.unit.{u + 1}
  exact FurtherNotions.MappingSpectrum.exists_isStronglyInitial_of_isUniversalArrow
    (isUniversalArrow_of_edge (T := 𝟭 (Type u)) (w := PUnit) (t := PUnit.unit)
      (fun _ => ⟨fun _ _ h => ConcreteCategory.hom_ext _ _ fun _ => h,
        fun x => ⟨↾fun _ => x, rfl⟩⟩) hg t (Category.id_comp _).symm e rfl)

/-- A simplex of the base of a left fibration lifts to one with a given first vertex. -/
theorem exists_lift_of_first {X S : SSet.{u}} {p : X ⟶ S} (hp : leftFibrations p) {n : ℕ}
    (t : S _⦋n⦌) (x : X _⦋0⦌) (h : p.app _ x = vertexOf t 0) :
    ∃ y : X _⦋n⦌, p.app _ y = t ∧ vertexOf y 0 = x := by
  have := leftAnodyne_vertexZero n _ hp
  have sq : CommSq (SSet.const x)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[n]) p
      (SSet.yonedaEquiv.symm t) := ⟨by
    rw [const_comp, const_comp, h]
    exact congrArg SSet.const (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).symm⟩
  refine ⟨SSet.yonedaEquiv sq.lift, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  · have h := congrArg SSet.yonedaEquiv ((const_comp _ _).symm.trans sq.fac_left)
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
    rw [vertexOf_yonedaEquiv, h]

section Category

variable (C : Type (u + 1)) [Category.{u} C]

/-- The sets of morphisms between two chains of objects. -/
def homValues : (nerve C).op ⊗ nerve C ⟶ nerve (Type u) :=
  (nerveOppositeIso C).inv ▷ _ ≫ pairValues yoneda

/-- A twisted arrow, as an element of a set of morphisms. -/
def twistedElements : edgewiseSubdivision.obj (nerve C) ⟶ nerve (𝟭 (Type u)).Elements :=
  SatakeTheory.twistedChains C ≫ nerveMap (Functor.Elements.precomp (Functor.hom C) (𝟭 _))

/-- A twisted arrow is an element of the set of morphisms between its ends. -/
theorem twistedElements_comp : twistedElements C ≫ pointedSets =
    (nerve C).twistedDiagonal ≫ homValues C := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun s => ?_)
  let t : ComposableArrows (TwistedArrow C) n.unop.len := (SatakeTheory.twistedChains C).app n s
  have h : (nerveOppositeIso C).inv.app n ((nerve C).twistedDiagonal.app n s).1 =
      (t ⋙ CategoryOfElements.π (Functor.hom C) ⋙ CategoryTheory.Prod.fst _ _ :) := by
    rw [← SatakeTheory.twistedChains_fst]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (nerveOppositeIso C).hom_inv_id n) _
  refine Eq.trans ?_ (congrArg (fun z => (pairValues yoneda).app n
    (z, ((nerve C).twistedDiagonal.app n s).2)) h).symm
  exact Functor.hext (fun _ => rfl) fun _ _ _ =>
    heq_of_eq (ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- The twisted arrows with given ends are the elements of the set of morphisms between them. -/
theorem isPullback_twistedElements : IsPullback (twistedElements C) (nerve C).twistedDiagonal
    pointedSets (homValues C) := by
  have hd := ReducedPoints.isDiscreteLeftFibration_elements_small (𝟭 (Type u))
  have hw {n : SimplexCategoryᵒᵖ} (s : (edgewiseSubdivision.obj (nerve C)).obj n) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (twistedElements_comp C) n) s
  have harrow {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'} (hX : X = X') (hY : Y = Y')
      (h : f ≍ g) : Arrow.mk f = Arrow.mk g := by
    subst hX hY
    rw [eq_of_heq h]
  refine IsPullback.of_forall_isPullback_app fun n => (Types.isPullback_iff _ _ _ _).2
    ⟨NatTrans.congr_app (twistedElements_comp C) n, fun s t h => ?_, fun x τ h => ?_⟩
  · refine SatakeTheory.eq_of_twistedDiagonal s t h.2 (harrow ?_ ?_ ?_)
    · exact congrArg (fun z : ComposableArrows C n.unop.len => z.obj (Fin.rev 0))
        (congrArg Prod.fst h.2)
    · exact congrArg (fun z : ComposableArrows C n.unop.len => z.obj 0) (congrArg Prod.snd h.2)
    · exact (Sigma.ext_iff.1 (congrArg (fun z : ComposableArrows (𝟭 (Type u)).Elements n.unop.len =>
        z.obj 0) h.1)).2
  · obtain ⟨y, v⟩ := τ
    obtain ⟨z, rfl⟩ := ((isIso_iff_bijective ((nerveOppositeIso C).hom.app n)).1 inferInstance).2 y
    let z' : ComposableArrows Cᵒᵖ n.unop.len := z
    let v' : ComposableArrows C n.unop.len := v
    have hz : (homValues C).app n ((nerveOppositeIso C).hom.app n z, v) =
        (pairValues yoneda).app n (z, v) := congrArg (fun z => (pairValues yoneda).app n (z, v))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (nerveOppositeIso C).hom_inv_id n) z)
    have hel (X : (𝟭 (Type u)).Elements) (T : Type u) (hT : X.1 = T) : ∃ a : T, X = ⟨T, a⟩ := by
      subst hT
      exact ⟨X.2, rfl⟩
    obtain ⟨f, hf⟩ := hel ((show ComposableArrows (𝟭 (Type u)).Elements n.unop.len from x).obj 0)
      ((z'.obj 0).unop ⟶ v'.obj 0)
      (congrArg (fun w : ComposableArrows (Type u) n.unop.len => w.obj 0) (h.trans hz))
    let e : (edgewiseSubdivision.obj (nerve C)) _⦋0⦌ := ComposableArrows.mk₁ f
    have he : (nerve C).twistedDiagonal.app _ e = vertexOf (X := (nerve C).op ⊗ nerve C)
        ((nerveOppositeIso C).hom.app n z, v) 0 := by
      refine Prod.ext (ComposableArrows.ext₀ (C := C) (Eq.trans ?_ (congrArg
        (fun i => (z'.obj i).unop) (Fin.rev_rev 0).symm))) (ComposableArrows.ext₀ (C := C) rfl)
      rfl
    obtain ⟨s, hs, hs₀⟩ :=
      exists_lift_of_first (SatakeTheory.leftFibrations_twistedDiagonal (nerve C)) _ _ he
    refine ⟨s, hd.simplex_ext ((hw s).trans ((congrArg _ hs).trans h.symm)) ?_, hs⟩
    rw [vertexOf_app, hs₀]
    exact ComposableArrows.ext₀ (C := (𝟭 (Type u)).Elements) hf.symm

/-- **The sets of morphisms classify the twisted arrows.** -/
theorem isClassifiedBySpaces_homValues :
    IsClassifiedBySpaces (nerve C).twistedDiagonal (homValues C ≫ discreteMap) :=
  FurtherNotions.MappingSpectrum.isClassifiedBySpaces_comp isClassifiedBySpaces_pointedSets
    (isPullback_twistedElements C)

end Category

section Spectra

variable {C J : Type (u + 1)} [Category.{u} C] [Category.{u} J] (spec : Jᵒᵖ ⥤ C)

/-- The functor `A ↦ Spec A` from the algebras to the opposite of the spaces. -/
def spectraMap : nerve J ⟶ (nerve C).op :=
  nerveMap spec.rightOp ≫ (nerveOppositeIso C).hom

/-- The points of a space over an algebra are morphisms from its spectrum. -/
theorem spectraMap_comp_homValues :
    spectraMap spec ▷ nerve C ≫ homValues C = pairValues (spectralPoints spec) := by
  rw [homValues, spectraMap, comp_whiskerRight, Category.assoc, hom_inv_whiskerRight_assoc]
  rfl

/-- **The functor of points of a space takes an algebra to the space of maps from its spectrum.** -/
theorem isClassifiedBySpaces_discretePoints : IsClassifiedBySpaces
    (pullback.snd (nerve C).twistedDiagonal (spectraMap spec ▷ nerve C))
    (MonoidalClosed.uncurry (discretePoints (spectralPoints spec))) := by
  rw [discretePoints, MonoidalClosed.uncurry_curry, ← spectraMap_comp_homValues, Category.assoc]
  exact FurtherNotions.MappingSpectrum.isClassifiedBySpaces_comp (isClassifiedBySpaces_homValues C)
    (IsPullback.of_hasPullback _ _)

end Spectra

end ComplementaryLemmas.Spectral

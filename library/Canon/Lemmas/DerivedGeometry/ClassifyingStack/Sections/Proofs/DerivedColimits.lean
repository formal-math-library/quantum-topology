import Canon.Bridge.Proofs.InfinityCat.DerivedColimit.Cocomplete
import Canon.InfinityCat.DerivedCategory.Proofs.ChainLocalization
import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.Comodule.Grothendieck
import Canon.Lemmas.DerivedGeometry.AlgebraPushouts
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.Localisation
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ForgetAdjoint
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.LocalizationExactAdjoint
import Canon.Lemmas.InfinityCat.LocalizationInverse

/-!
# Colimits in the derived category of representations

The derived category of comodules of a bialgebra over a field has all small colimits, being
equivalent to the derived infinity-category of a Grothendieck abelian category, and a functor
induced by forgetting the coactions preserves colimits, being a left adjoint.

## Main results

* `DerivedGeometry.IsDerivedRepresentationCategory.exists_isLocalizationAt_point`
* `DerivedGeometry.IsDerivedRepresentationCategory.hasColimitsOfShape`
* `DerivedGeometry.IsDerivedRepresentationCategory.hasColimitsOfShape_boundary`
* `DerivedGeometry.IsDerivedRepresentationCategory.preservesColimitsOfShape_fibreMap`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Opposite

noncomputable section

namespace DerivedGeometry.IsDerivedRepresentationCategory

open ComoduleTuple

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}} {l : nerve (ComoduleTuple k H) ⟶ L}

/-- The isomorphism with the nerve of the category of complexes is the inclusion of the fibre. -/
theorem _root_.DerivedGeometry.ComoduleTuple.underlyingIso_hom_ι :
    (underlyingIso k H).hom ≫ (underlying (ComoduleTuple.proj k H)).ι =
      nerveMap (Functor.Fiber.fiberInclusion : Point k H ⥤ ComoduleTuple k H) :=
  Subcomplex.lift_ι _ (range_nerveMap_fiberInclusion_le k H)

/-- The derived category of representations is a localisation of the nerve of the category of
complexes, by the map from tuples. -/
theorem exists_isLocalizationAt_point (h : IsDerivedRepresentationCategory k H p l) :
    ∃ i : nerve (Point k H) ⟶ (underlying p : SSet.{u + 1}),
      i ≫ (underlying p).ι =
          nerveMap (Functor.Fiber.fiberInclusion : Point k H ⥤ ComoduleTuple k H) ≫ l ∧
        (underlying p : SSet.{u + 1}).Quasicategory ∧
          IsLocalizationAt (nerveEdges (pointQuasiIsos k H)) i := by
  obtain ⟨l₀, h₀, hl⟩ := h
  have : Quasicategory (underlying p : SSet.{u + 1}) := hl.1
  have : Quasicategory (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) :=
    quasicategory_of_iso (underlyingIso k H)
  refine ⟨(underlyingIso k H).hom ≫ l₀, ?_, inferInstance,
    isLocalizationAt_iso_comp (underlyingIso k H) (fun e => mem_quasiIsoEdges_iff e)
      (isLocalizationAt_mem_of_isLocalization hl)⟩
  rw [Category.assoc, h₀, ← Category.assoc, underlyingIso_hom_ι]

variable (k H) in
/-- Chain complexes of comodules and complexes of comodules form equivalent categories, with the
same quasi-isomorphisms. -/
theorem exists_equivalence_chainComplex :
    ∃ E : ChainComplex (Comod.{u, u, u} k H) ℤ ≌ Point k H,
      (∀ ⦃X Y : ChainComplex (Comod.{u, u, u} k H) ℤ⦄ (f : X ⟶ Y), QuasiIso f →
        pointQuasiIsos k H (E.functor.map f)) ∧
      ∀ ⦃X Y : Point k H⦄ (f : X ⟶ Y), pointQuasiIsos k H f → QuasiIso (E.inverse.map f) := by
  let e := ChainComplex.cochainComplexEquivalence (Comod.{u, u, u} k H)
  let F := (toCochainFunctor k H).asEquivalence
  refine ⟨e.trans F.symm, fun X Y f hf => ?_, fun X Y f hf => ?_⟩
  · exact ((HomologicalComplex.quasiIso (Comod.{u, u, u} k H)
      (ComplexShape.up ℤ)).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso F.counitIso).app (Arrow.mk (e.functor.map f)))).2
      ((quasiIso_cochainComplexEquivalence_functor_map_iff f).2 hf)
  · exact (quasiIso_cochainComplexEquivalence_functor_map_iff _).1
      (((HomologicalComplex.quasiIso (Comod.{u, u, u} k H)
        (ComplexShape.up ℤ)).arrow_mk_iso_iff
        (((Functor.mapArrowFunctor _ _).mapIso e.counitIso).app
          (Arrow.mk ((toCochainFunctor k H).map f)))).2 hf)

/-- The nerve of the identity. -/
private theorem nerveMap_id_eq (A : Type (u + 1)) [Category.{u} A] :
    nerveMap (𝟭 A) = 𝟙 (nerve A) :=
  rfl

/-- The nerve of a square of functors, followed by a map. -/
private theorem nerveMap_square {A B B' C : Type (u + 1)} [Category.{u} A] [Category.{u} B]
    [Category.{u} B'] [Category.{u} C] {F : A ⥤ B} {G : B ⥤ C} {F' : A ⥤ B'} {G' : B' ⥤ C}
    (h : F ⋙ G = F' ⋙ G') {N : SSet.{u + 1}} (m : nerve C ⟶ N) :
    (nerveMap F ≫ nerveMap G) ≫ m = nerveMap F' ≫ nerveMap G' ≫ m :=
  (congrArg (fun T => nerveMap T ≫ m) h).trans (Category.assoc (nerveMap F') (nerveMap G') m)

/-- The derived category of representations has the colimits of small shapes. -/
theorem hasColimitsOfShape (h : IsDerivedRepresentationCategory k H p l) {K : SSet.{u + 1}}
    (hK : ∀ n, Small.{u} (K.obj n)) :
    InfinityCat.HasColimitsOfShape K (underlying p : SSet.{u + 1}) := by
  obtain ⟨i, -, hq, hi⟩ := h.exists_isLocalizationAt_point
  obtain ⟨q, hq'⟩ := exists_isLocalizationAt_derivedInfinityCategory.{u} (Comod.{u, u, u} k H)
  have : Quasicategory (derivedInfinityCategory (Comod.{u, u, u} k H)) :=
    quasicategory_derivedInfinityCategory _
  obtain ⟨E, hE, hE'⟩ := exists_equivalence_chainComplex k H
  have hA := natEquiv_nerveMap_comp_of_app
    (T := HomologicalComplex.quasiIso (Comod.{u, u, u} k H) (ComplexShape.down ℤ)) hq'.1 E.unitInv
    fun c => (inferInstanceAs (QuasiIso (E.unitIso.inv.app c)))
  have hB := natEquiv_nerveMap_comp_of_app (T := pointQuasiIsos k H) hi.1 E.counit
    fun b => (inferInstanceAs (QuasiIso ((toCochainFunctor k H).map (E.counitIso.hom.app b))))
  rw [nerveMap_id_eq, Category.id_comp] at hA
  rw [nerveMap_id_eq, Category.id_comp] at hB
  obtain ⟨F, hF, -⟩ := exists_isEquivalence_of_inverse_functors hq' hi E.functor E.inverse hE hE'
    hA hB
  exact hF.hasColimitsOfShape fun d => exists_isColimitCocone_derived_of_small hK d

/-- The derived category of representations has the colimits over boundaries of simplices. -/
theorem hasColimitsOfShape_boundary (h : IsDerivedRepresentationCategory k H p l) (n : ℕ) :
    InfinityCat.HasColimitsOfShape (∂Δ[n + 1] : SSet.{u + 1}) (underlying p : SSet.{u + 1}) :=
  h.hasColimitsOfShape fun _ => inferInstance

variable {L₀ : SSet.{u + 1}} {p₀ : L₀ ⟶ NFin.{u + 1}} {l₀ : nerve (ComoduleTuple k k) ⟶ L₀}

/-- A functor induced by forgetting the coactions preserves colimits. -/
theorem preservesColimitsOfShape_fibreMap (h : IsDerivedRepresentationCategory k H p l)
    (h₀ : IsDerivedRepresentationCategory k k p₀ l₀) (hl : l ≫ p = ComoduleTuple.proj k H)
    {Φ : L ⟶ L₀} (hΦ : Φ ≫ p₀ = p)
    (he : AreNaturallyEquivalentOver p₀ (l ≫ Φ)
      (nerveMap (ComoduleTuple.restrict (Bialgebra.counitBialgHom k H)) ≫ l₀))
    (K : SSet.{u + 1}) :
    InfinityCat.PreservesColimitsOfShape K (InfinityCat.fibreMap Φ hΦ (NFin.pt 1)) := by
  obtain ⟨i, hi₁, hqi, hi⟩ := h.exists_isLocalizationAt_point
  obtain ⟨j, hj₁, hqj, hj⟩ := h₀.exists_isLocalizationAt_point
  obtain ⟨r, ⟨adj⟩, hr⟩ := exists_rightAdjoint_restrictPoint_counit k H
  have h₁ : (l ≫ Φ) ≫ p₀ = ComoduleTuple.proj k H := by rw [Category.assoc, hΦ, hl]
  have h₂ : (nerveMap (ComoduleTuple.restrict (Bialgebra.counitBialgHom k H)) ≫ l₀) ≫ p₀ =
      ComoduleTuple.proj k H :=
    (InfinityCat.CatTransfer.comp_eq_of_areNaturallyEquivalentOver he).trans h₁
  have key := (he.fibreMap (hF := h₁) (hG := h₂) (NFin.pt 1)).comp_left
    (underlyingIso k H).hom
  have e₁ : (underlyingIso k H).hom ≫ InfinityCat.fibreMap (l ≫ Φ) h₁ (NFin.pt 1) =
      i ≫ InfinityCat.fibreMap Φ hΦ (NFin.pt 1) := by
    rw [← cancel_mono (underlying p₀).ι]
    simp only [Category.assoc, InfinityCat.fibreMap, Subcomplex.lift_ι]
    rw [← Category.assoc i, hi₁, Category.assoc, ← Category.assoc]
    rw [underlyingIso_hom_ι]
  have e₂ : (underlyingIso k H).hom ≫ InfinityCat.fibreMap
      (nerveMap (ComoduleTuple.restrict (Bialgebra.counitBialgHom k H)) ≫ l₀) h₂ (NFin.pt 1) =
      nerveMap (restrictPoint (Bialgebra.counitBialgHom k H)) ≫ j := by
    rw [← cancel_mono (underlying p₀).ι]
    simp only [Category.assoc, InfinityCat.fibreMap, Subcomplex.lift_ι]
    rw [hj₁, ← Category.assoc]
    rw [← Category.assoc, underlyingIso_hom_ι]
    exact nerveMap_square (F := Functor.Fiber.fiberInclusion)
      (G := restrict (Bialgebra.counitBialgHom k H))
      (F' := restrictPoint (Bialgebra.counitBialgHom k H)) (G' := Functor.Fiber.fiberInclusion)
      rfl l₀
  rw [e₁, e₂] at key
  let LA : SSet.QCat.{u + 1} := ⟨_, hqi⟩
  let LB : SSet.QCat.{u + 1} := ⟨_, hqj⟩
  let i' : nerveQCat (Point k H) ⟶ LA := ObjectProperty.homMk i
  let j' : nerveQCat (Point k k) ⟶ LB := ObjectProperty.homMk j
  exact preservesColimitsOfShape_of_localization (i := i') (j := j') hi hj adj
    (fun _ _ f hf => pointQuasiIsos_restrictPoint_map _ f hf) hr
    (Φ := (ObjectProperty.homMk (InfinityCat.fibreMap Φ hΦ (NFin.pt 1)) : LA ⟶ LB)) key K

end DerivedGeometry.IsDerivedRepresentationCategory

end

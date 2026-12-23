import Canon.Lemmas.Algebra.Homology.DerivedCategory.SingleHom
import Canon.Lemmas.Algebra.Homology.TruncationDevissage
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentDerived.EffaceableExt
import Canon.Lemmas.CategoryTheory.Triangulated.GeneratorEquivalence
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# The bounded derived category of a full subcategory

Let `F : C ⥤ D` be an exact functor of abelian categories that is bijective on extensions in all
degrees.  Then the functor it induces from the bounded derived category of `C` to the derived
category of `D` is fully faithful, and its essential image consists of the objects with bounded
cohomology in the essential image of `F`.

## Main results

* `FurtherTheory.full_and_faithful_bounded`
* `FurtherTheory.mem_essImage_bounded`
-/

universe w w' t t' v v' u u'

noncomputable section

open CategoryTheory Limits Abelian DerivedCategory Pretriangulated

namespace FurtherTheory

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasDerivedCategory.{t} C] [HasDerivedCategory.{t'} D]

/-- **Dévissage by truncation**: a triangulated property closed under isomorphisms holds for a
bounded object if it holds for its cohomology objects in degree zero. -/
theorem prop_of_bounded (P : ObjectProperty (DerivedCategory C)) [P.IsClosedUnderIsomorphisms]
    [P.IsTriangulated] {K : DerivedCategory C} (hK : TStructure.t.bounded K)
    (h : ∀ p : ℤ, P ((singleFunctor C 0).obj ((homologyFunctor C p).obj K))) : P K := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hK
  let L := Q.objPreimage K
  let e : Q.obj L ≅ K := Q.objObjPreimageIso K
  have hH (i : ℤ) : (homologyFunctor C i).obj K ≅ L.homology i :=
    (homologyFunctor C i).mapIso e.symm ≪≫ (homologyFunctorFactors C i).app L
  have : L.IsGE a := (isGE_Q_obj_iff L a).1 (TStructure.t.isGE_of_iso e.symm a)
  have : L.IsLE b := (isLE_Q_obj_iff L b).1 (TStructure.t.isLE_of_iso e.symm b)
  refine P.prop_of_iso e ?_
  refine CochainComplex.induction_truncation (a := a) (b := b) (fun M => P (Q.obj M))
    (P.prop_of_isZero (Q.map_isZero (isZero_zero _))) (fun {M M'} f hf => ?_)
    (fun S hS h₁ h₃ => P.ext_of_isTriangulatedClosed₂ _ (triangleOfSES_distinguished hS) h₁ h₃) L
    fun p H ⟨i⟩ => ?_
  · have : IsIso (Q.map f) := (isIso_Q_map_iff_quasiIso _ f).2 hf
    exact P.prop_iff_of_iso (asIso (Q.map f))
  · refine P.prop_of_iso (((singleFunctors C).shiftIso (-p) p 0 (by omega)).app H) ?_
    exact P.le_shift (-p) _ (P.prop_of_iso ((singleFunctor C 0).mapIso (hH p ≪≫ i.symm)) (h p))

/-- A property of bounded objects that is triangulated and closed under isomorphisms holds for all
of them if it holds for the objects of the abelian category in degree zero. -/
theorem triangulatedGenerates_single :
    ObjectProperty.TriangulatedGenerates (C := DerivedCategory.Bounded C)
      fun X => ∃ M : C, Nonempty ((singleFunctor C 0).obj M ≅ X.obj) := by
  intro P _ _ hP X
  obtain ⟨Y, hY, ⟨e⟩⟩ := prop_of_bounded (P.map Bounded.ι) X.property fun p =>
    ⟨⟨(singleFunctor C 0).obj ((homologyFunctor C p).obj X.obj),
      ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩⟩, hP _ ⟨_, ⟨Iso.refl _⟩⟩, ⟨Iso.refl _⟩⟩
  exact P.prop_of_iso (Bounded.ι.preimageIso e) hY

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [HasExt.{w} C] [HasExt.{w'} D]

/-- An exact functor bijective on extensions is bijective on morphisms between shifts of objects in
degree zero. -/
theorem bijective_map_single {M N : C} (hF : ∀ n, Function.Bijective (F.mapExtAddHom M N n))
    (n : ℤ) : Function.Bijective (F.mapDerivedCategory.map :
      ((singleFunctor C 0).obj M ⟶ ((singleFunctor C 0).obj N)⟦n⟧) → _) := by
  let α := (F.mapDerivedCategorySingleFunctor 0).app M
  let β := (F.mapDerivedCategory.commShiftIso n).app ((singleFunctor C 0).obj N) ≪≫
    (shiftFunctor (DerivedCategory D) n).mapIso ((F.mapDerivedCategorySingleFunctor 0).app N)
  by_cases hn : n < 0
  · exact ⟨fun f g _ => (single_hom_shift_eq_zero hn f).trans (single_hom_shift_eq_zero hn g).symm,
      fun g => ⟨0, (α.homCongr β).injective
        ((single_hom_shift_eq_zero hn _).trans (single_hom_shift_eq_zero hn _).symm)⟩⟩
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hn)
  have key : α.homCongr β ∘ F.mapDerivedCategory.map ∘ Ext.homEquiv =
      Ext.homEquiv ∘ F.mapExtAddHom M N n := by
    funext e
    refine ((Ext.mapExactFunctor_hom F e).trans ?_).symm
    simp [α, β, ShiftedHom.map, Iso.homCongr]
  have h := Ext.homEquiv.bijective.comp (hF n)
  rw [← key] at h
  exact (Equiv.bijective_comp Ext.homEquiv _).1 ((Equiv.comp_bijective _ (α.homCongr β)).1 h)

variable (hF : ∀ M N n, Function.Bijective (F.mapExtAddHom M N n))

include hF in
/-- **An exact functor bijective on extensions is fully faithful on bounded derived categories.** -/
theorem full_and_faithful_bounded :
    (Bounded.ι ⋙ F.mapDerivedCategory).Full ∧ (Bounded.ι ⋙ F.mapDerivedCategory).Faithful := by
  refine Functor.full_and_faithful_of_triangulatedGenerates _ triangulatedGenerates_single
    fun X Y ⟨M, ⟨e⟩⟩ ⟨N, ⟨e'⟩⟩ n => ?_
  have h := F.mapDerivedCategory.map_bijective_of_iso e
    ((shiftFunctor _ n).mapIso e' ≪≫ ((Bounded.ι.commShiftIso n).app Y).symm)
    (bijective_map_single F (hF M N) n)
  exact h.comp (TStructure.t.bounded.fullyFaithfulι.map_bijective X (Y⟦n⟧))

include hF in
/-- **The essential image** consists of the bounded objects with cohomology in the essential image
of the functor. -/
theorem mem_essImage_bounded {K : DerivedCategory D} (hK : TStructure.t.bounded K)
    (h : ∀ i, F.essImage ((homologyFunctor D i).obj K)) :
    (Bounded.ι ⋙ F.mapDerivedCategory).essImage K := by
  obtain ⟨_, _⟩ := full_and_faithful_bounded F hF
  refine prop_of_bounded _ hK fun p => ?_
  obtain ⟨M, ⟨e⟩⟩ := h p
  exact ⟨⟨(singleFunctor C 0).obj M, ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩⟩,
    ⟨(F.mapDerivedCategorySingleFunctor 0).app M ≪≫ (singleFunctor D 0).mapIso e⟩⟩

end FurtherTheory

end

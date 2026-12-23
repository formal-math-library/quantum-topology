import Canon.Bridge.Proofs.InfinityCat.LocalizationIso
import Canon.Bridge.Proofs.InfinityCat.PathObjectLocalization
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationOperatorNerve
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationPowers
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Canon.Lemmas.InfinityCat.LocalizationEquivalence

/-!
# Modules over one algebra as a localization of the tuples of semifree modules

The comparison by constant forms exhibits the modules over a semifree algebra `R`, with all
tuples, as the localization of the category of tuples of semifree modules and multilinear chain
maps at the quasi-isomorphisms.

The coherent nerve of the simplicial category of tuples has powers by simplices, the path objects;
their projections are quasi-isomorphisms and the coherent nerve inverts all quasi-isomorphisms,
so it is the localization of the nerve of the tuples.

## Main results

* `DerivedGeometry.isLocalization_constantForms`
* `DerivedGeometry.exists_isLocalization_semifreeOperators`
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat

namespace DerivedGeometry

variable {k : Type u} [Field k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The powers of tuples of semifree modules by simplices: the path objects. -/
noncomputable def operatorPowers : CoherentNerve.Powers (operatorSpaces R).Obj where
  pow Y m := (pathTuple (Y : SemifreeOperators R.1) (op m)).space
  ev Y m := pathEval (Y : SemifreeOperators R.1) (op m)
  bijective X Y m := sComp_pathEval_bijective (Y : SemifreeOperators R.1) (op m) X

/-- The inclusion of the tuples in the simplicial category is an isomorphism of nerves. -/
theorem isIso_nerveMap_operatorFunctor : IsIso (nerveMap (operatorFunctor R)) := by
  have hb := operatorFunctor_bijective (R := R)
  let G : (operatorSpaces R).Obj ⥤ SemifreeOperators R.1 :=
    { obj := fun X => X
      map := fun {X Y} f => (Equiv.ofBijective _ (hb X Y)).symm f
      map_id := fun X => (hb X X).1 (((Equiv.ofBijective _ (hb X X)).apply_symm_apply _).trans
        ((operatorFunctor R).map_id X).symm)
      map_comp := fun {X Y Z} f g => (hb X Z).1 (((Equiv.ofBijective _ (hb X Z)).apply_symm_apply
        _).trans (((congrArg₂ (· ≫ ·) ((Equiv.ofBijective _ (hb X Y)).apply_symm_apply f)
          ((Equiv.ofBijective _ (hb Y Z)).apply_symm_apply g)).symm).trans
            ((operatorFunctor R).map_comp _ _).symm)) }
  refine ⟨nerveMap G, SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_,
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_⟩
  · exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ g =>
      heq_of_eq ((Equiv.ofBijective _ (hb _ _)).symm_apply_apply
        ((show ComposableArrows (SemifreeOperators R.1) _ from x).map g))
  · exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ g =>
      heq_of_eq ((Equiv.ofBijective _ (hb _ _)).apply_symm_apply
        ((show ComposableArrows (operatorSpaces R).Obj _ from x).map g))

variable [CharZero k]

/-- The comparison by constant forms exhibits the modules over `R`, with all tuples, as the
localization of the tuples of semifree modules at the quasi-isomorphisms. -/
theorem isLocalization_constantForms :
    InfinityCat.IsLocalization (constantForms R) (SemifreeOperators.quasiIsos R.1) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have : SSet.Quasicategory (SimplicialNerve (operatorSpaces R).Obj) :=
    quasicategory_operatorSpaces R
  have hN := CoherentNerve.isLocalization_ofNerve_of_powers (operatorPowers R)
    (operatorQuasiIsos R) (fun Y m t => operatorQuasiIsos_projection _)
    fun X Y f hf => isInvertibleEdge_operatorQuasiIsos f hf
  have : SSet.Quasicategory (Mod (algebraVertex R) : SSet.{u + 1}) :=
    InfinityCat.quasicategory_of_iso (asIso (toMod R))
  have := isIso_nerveMap_operatorFunctor R
  have h := isLocalizationAt_comp_of_isEquivalence (isLocalizationAt_iso_precomp
    (asIso (nerveMap (operatorFunctor R))) (isLocalizationAt_mem_of_isLocalization hN))
      (isEquivalence_of_isIso (toMod R))
  have hS : (fun a : (nerve (SemifreeOperators R.1)) _⦋1⦌ =>
      (asIso (nerveMap (operatorFunctor R))).hom.app _ a ∈
        {e : (nerve (operatorSpaces R).Obj) _⦋1⦌ |
          operatorQuasiIsos R (e : ComposableArrows (operatorSpaces R).Obj 1).hom}) =
      (· ∈ SemifreeOperators.quasiIsos R.1) := funext fun a => propext
    ⟨fun ⟨F, hF, hFa⟩ => by
      obtain rfl := (operatorFunctor_bijective (R := R) _ _).1 hFa
      exact hF,
    fun ha => ⟨_, ha, rfl⟩⟩
  rw [hS, Category.assoc, asIso_hom, nerveMap_operatorFunctor_toMod] at h
  exact isLocalization_of_isLocalizationAt_mem h

omit [CharZero k] in
/-- The comparison by constant forms lies over pointed finite sets. -/
theorem constantForms_modProj :
    constantForms R ≫ modProj (algebraVertex R) = SemifreeOperators.toNFin R.1 := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine (CoherentNerve.toNerveApp_ofOrderFunctor _ d.unop.len _).trans ?_
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f =>
    heq_of_eq (levelExtension_indexHom _ _)

/-- For a semifree algebra `R`, the modules over `R` with all tuples are the localization of the
tuples of semifree modules and multilinear chain maps at the quasi-isomorphisms, over pointed
finite sets. -/
theorem exists_isLocalization_semifreeOperators :
    ∃ L : nerve (SemifreeOperators R.1) ⟶ (Mod (algebraVertex R) : SSet.{u + 1}),
      L ≫ modProj (algebraVertex R) = SemifreeOperators.toNFin R.1 ∧
        InfinityCat.IsLocalization L (SemifreeOperators.quasiIsos R.1) :=
  ⟨constantForms R, constantForms_modProj R, isLocalization_constantForms R⟩

end DerivedGeometry

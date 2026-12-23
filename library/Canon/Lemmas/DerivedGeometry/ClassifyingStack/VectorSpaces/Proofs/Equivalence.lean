import Canon.Bridge.Proofs.InfinityCat.ExtensionOverNerve
import Canon.DerivedGeometry.DG.ModuleFamily.Proofs.OperatorsLocalization
import Canon.DerivedGeometry.DGCategory
import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.InvertsQuasiIso
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.Proofs.EveryLocalisation
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.VectorSpaces.Inverse
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.InfinityCat.CoCartesianTransfer
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.LocalizationInverse

/-!
# Vect is the derived category of vector spaces

If `l : nerve (ComoduleTuple k k) ⟶ L` over pointed finite sets is a localisation at the
quasi-isomorphisms of tuples and `L` is symmetric monoidal, there is a symmetric monoidal
equivalence `Vect k ⟶ L` that restricts on semifree complexes, up to natural equivalence over
pointed finite sets, to the passage to complexes of comodules over `k`.

## Main results

* `DerivedGeometry.exists_vectEquivalence_of_isLocalizationAt`
* `DerivedGeometry.exists_vectEquivalence`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat
open CobordismGeneral.Localisation (natEquiv_symm natEquiv_trans natEquiv_of_comp
  natEquiv_of_areNaturallyEquivalent areNaturallyEquivalent_of_natEquiv)

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [Field k]

/-- The quasi-isomorphisms of tuples of semifree complexes of vector spaces. -/
abbrev semifreeTupleQuasiIsos : MorphismProperty (SemifreeOperators (groundAlgebra k)) :=
  fun _ _ F => ModuleTuple.IsQuasiIso F.1

/-- The passage to complexes of comodules over the field keeps the positions. -/
theorem nerveMap_toComoduleTuple_proj :
    nerveMap (SemifreeOperators.toComoduleTuple k) ≫ ComoduleTuple.proj k k =
      SemifreeOperators.toNFin (groundAlgebra k) :=
  rfl

/-- The nerve of the identity functor is the identity. -/
theorem nerveMap_id_comp {A : Type (u + 1)} [Category.{u} A] {D : SSet.{u + 1}}
    (f : nerve A ⟶ D) :
    nerveMap (𝟭 A) ≫ f = f :=
  Category.id_comp f

variable {k} [CharZero k] {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}}
  {l : nerve (ComoduleTuple k k) ⟶ L}

/-- The equivalence of `Vect` with a symmetric monoidal localisation of the complexes of
comodules over the field. -/
theorem exists_vectEquivalence_of_isLocalizationAt (hp : IsSymmetricMonoidal p)
    (hl : l ≫ p = ComoduleTuple.proj k k)
    (hloc : IsLocalizationAt (nerveEdges (comoduleTupleQuasiIsos k k)) l) :
    ∃ J : (Vect k : SSet.{u + 1}) ⟶ L,
      IsSymMonFunctor (vectProj k) p J ∧ InfinityCat.IsEquivalence J ∧
        AreNaturallyEquivalentOver p (constantForms (groundSemifree k) ≫ J)
          (nerveMap (SemifreeOperators.toComoduleTuple k) ≫ l) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  let r := SemifreeOperators.toComoduleTuple k
  have hpc : IsCoCartesianFibration p := hp.isCoCartesianFibration
  have : InnerFibration p := hpc.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory L := quasicategory_of_innerFibration p
  have hv := isLocalization_constantForms (groundSemifree k)
  have : Quasicategory (Vect k : SSet.{u + 1}) := hv.1
  have hi : IsLocalizationAt (nerveEdges (semifreeTupleQuasiIsos k))
      (constantForms (groundSemifree k)) := isLocalizationAt_mem_of_isLocalization hv
  have hA : SSet.NatEquiv
      (nerveMap (r ⋙ ComoduleTuple.models k k) ≫ constantForms (groundSemifree k))
      (constantForms (groundSemifree k)) :=
    by
      have h := natEquiv_nerveMap_comp_of_app (T := semifreeTupleQuasiIsos k) hi.1
        (ComoduleTuple.modelUnit k) ComoduleTuple.isQuasiIso_modelUnit_app
      rw [nerveMap_id_comp] at h
      exact natEquiv_symm h
  have hB : SSet.NatEquiv
      (nerveMap (ComoduleTuple.models k k ⋙ r) ≫ l) l :=
    by
      have h := natEquiv_nerveMap_comp_of_app (T := comoduleTupleQuasiIsos k k) hloc.1
        (ComoduleTuple.modelCounit k) ComoduleTuple.isQuasiIso_modelCounit_app
      rw [nerveMap_id_comp] at h
      exact natEquiv_symm h
  obtain ⟨e, he, hne⟩ := exists_isEquivalence_of_inverse_functors hi hloc r
    (ComoduleTuple.models k k) (fun _ _ _ h => h)
    (fun _ _ f h => ComoduleTuple.isQuasiIso_models_map f h) hA hB
  have hh : (nerveMap r ≫ l) ≫ p = constantForms (groundSemifree k) ≫ vectProj k :=
    ((Category.assoc _ _ _).trans ((congrArg (nerveMap r ≫ ·) hl).trans
      (nerveMap_toComoduleTuple_proj k))).trans (constantForms_modProj (groundSemifree k)).symm
  obtain ⟨J, hJ, hJe⟩ := exists_extension_over_nerve (C := FinPtd.{u + 1}) hi hpc (vectProj k)
    (nerveMap r ≫ l) hh fun x hx => hloc.1 _ hx
  have hJE : InfinityCat.IsEquivalence J :=
    he.of_areNaturallyEquivalent (areNaturallyEquivalent_of_natEquiv
      (natEquiv_of_comp hi ‹Quasicategory L› (natEquiv_trans hne
        (natEquiv_symm (natEquiv_of_areNaturallyEquivalent hJe.areNaturallyEquivalent)))))
  refine ⟨J, ⟨hJ, fun x hx => ?_⟩, hJE, hJe⟩
  refine hJE.isCoCartesianEdge_app (D := FinPtd.{u + 1})
    (fun v => eqToIso (congrArg nerveEquiv
      (congrArg (fun F : (Vect k : SSet.{u + 1}) ⟶ NFin.{u + 1} => F.app _ v) hJ).symm)) ?_ hx
  intro v w e
  have key : ∀ (q' : (Vect k : SSet.{u + 1}) ⟶ NFin.{u + 1}) (hq : J ≫ p = q'),
      nerve.homEquiv (C := FinPtd.{u + 1}) (e.map q') ≫
          eqToHom (congrArg nerveEquiv (congrArg (fun F => F.app _ w) hq).symm) =
        eqToHom (congrArg nerveEquiv (congrArg (fun F => F.app _ v) hq).symm) ≫
          nerve.homEquiv (e.map (J ≫ p)) := by
    rintro _ rfl
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  exact key _ hJ

/-- Every symmetric monoidal derived category of complexes of comodules over the field is
equivalent to `Vect`, compatibly with the semifree complexes. -/
theorem exists_vectEquivalence (hp : IsSymmetricMonoidal p)
    (hl : IsSymMonFunctor (ComoduleTuple.proj k k) p l)
    (hd : IsDerivedRepresentationCategory k k p l) :
    ∃ J : (Vect k : SSet.{u + 1}) ⟶ L,
      IsSymMonFunctor (vectProj k) p J ∧ InfinityCat.IsEquivalence J ∧
        AreNaturallyEquivalentOver p (constantForms (groundSemifree k) ≫ J)
          (nerveMap (SemifreeOperators.toComoduleTuple k) ≫ l) :=
  exists_vectEquivalence_of_isLocalizationAt hp hl.1
    (ComoduleTuple.isLocalizationAt_quasiIsos hp hl hd)

end DerivedGeometry

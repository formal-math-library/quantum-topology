import Canon.Lemmas.InfinityCat.DiscreteFibres
import Canon.Lemmas.InfinityCat.LocalAlongExistence
import Canon.Lemmas.InfinityCat.MappingSpaces.FromPoint
import Canon.Lemmas.SatakeTheory.IndCompletion.ClassifiedFibration
import Canon.Lemmas.SatakeTheory.IndCompletion.TwistedArrowFibre

/-!
# The values of a Yoneda embedding are the mapping spaces

If `j` is a Yoneda embedding of an infinity-category `C`, of any size, then the value at `a` of the
presheaf `j b` is equivalent to the space of maps from `a` to `b`.

## Main results

* `ComplementaryLemmas.exists_isWeakEquivalence_homSpace_value`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
  InfinityCat InfinityFoundations

noncomputable section

namespace ComplementaryLemmas

variable {C : SSet.{u + 1}} [Quasicategory C] {j : C ⟶ presheaves.{u} C}

/-- **The value at `a` of the presheaf of `b` is the space of maps from `a` to `b`**, for a Yoneda
embedding of an infinity-category of any size. -/
theorem exists_isWeakEquivalence_homSpace_value (hj : IsYonedaEmbedding j) (a b : C _⦋0⦌) :
    ∃ f : SSet.homSpace C a b ⟶ SSet.uliftFunctor.{u + 1, u}.obj
      (((j ≫ evalAt _ (opObjEquiv.symm a)).app _ b).obj ⟨⟨0⟩⟩).obj, SSet.IsWeakEquivalence f := by
  obtain ⟨hl, χ, hχ⟩ := hj
  let p : (C.op ⊗ C) _⦋0⦌ := (opObjEquiv.symm a, b)
  let x : infinityCategoryOfSpaces.{u} _⦋0⦌ := (j ≫ evalAt _ (opObjEquiv.symm a)).app _ b
  have hj : lift (SSet.const (opObjEquiv.symm a)) (𝟙 C) ≫ adjointFunctor j =
      j ≫ evalAt kanComplexNerve.{u} (opObjEquiv.symm a) := by
    rw [adjointFunctor, InfinityFoundations.evaluation, lift_whiskerLeft_assoc, Category.id_comp,
      SSet.evalAt, comp_lift_assoc, SSet.comp_const, Category.comp_id]
  have hx : (adjointFunctor j).app _ p = x := by
    refine Eq.trans ?_ (congrArg (fun F : C ⟶ kanComplexNerve.{u} => F.app _ b) hj)
    exact congrArg (fun c => (adjointFunctor j).app (op ⦋0⦌) (c, b))
      (SSet.const_app_vertex _ b).symm
  have := hl.innerFibration
  have := leftFibrations.innerFibration
    (SatakeTheory.ClassifiedFibration.leftFibrations_proj (adjointFunctor j))
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have : KanComplex (uliftFunctor.{u + 1}.obj (simplexSpace x 0)) :=
    (Ulift.kanComplex_iff.{u + 1} _).2 ((x.obj ⟨⟨0⟩⟩).property)
  have := underObjects.kanComplex_mapSpace (C := infinityCategoryOfSpaces.{u})
    kanComplexNerve.point x
  obtain ⟨φ, φ', ⟨H⟩, ⟨K⟩⟩ := SatakeTheory.exists_isHomotopyEquivalence_mapSpace
    (isPullback_fibre_const C.twistedDiagonal p)
  obtain ⟨e⟩ := SatakeTheory.ClassifiedFibration.exists_iso_fibre (adjointFunctor j) p
  rw [hx] at e
  obtain ⟨ψ, hψ⟩ := exists_isWeakEquivalence_mapSpace_point x
  obtain ⟨g, h₁, h₂⟩ := hψ.exists_homotopyInverse
  have hφ := HigherCat.isWeakEquivalence_of_homotopyInverse φ φ'
    (HigherCat.HomotopyClass.mk_eq_of_homotopy H) (HigherCat.HomotopyClass.mk_eq_of_homotopy K)
  exact ⟨_, (Ulift.isWeakEquivalence_iff_higherCat _).2
    (((hφ.comp (hχ.isEquivalence_fibreMap p).isWeakEquivalence).comp
      (HigherCat.isWeakEquivalence_of_isIso ((isPullback_fibre_const
        (classifiedFibration.proj (adjointFunctor j)) p).isoPullback ≪≫ e).hom)).comp
          (HigherCat.isWeakEquivalence_of_homotopyInverse g ψ h₂ h₁))⟩

end ComplementaryLemmas

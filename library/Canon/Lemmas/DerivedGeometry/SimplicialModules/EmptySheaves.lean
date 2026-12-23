import Canon.InfinityCat.ClassifyingFibration
import Canon.Lemmas.DerivedGeometry.SimplicialModules.SheafBasics
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.UnitVertexObject

/-!
# Diagrams that classify sheaves, when all their values are points

The sheaves on a prestack without points lie isomorphically over pointed finite sets, so such a
diagram classifies them.  Where a simplicial point has a nonzero constant algebra it does not:
the unit and the zero sheaf are inequivalent over `{*, 1}`.

## Main results

* `DerivedGeometry.Prestack.exists_isClassifyingEquivalence_of_isEmpty`.
* `DerivedGeometry.Prestack.not_isClassifyingEquivalence_of_isIso_proj`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  InfinityCat.CatTransfer DerivedGeometry.SimplicialModuleTuple

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]
  (p : SSet.uliftFunctor.{u + 2, u + 1}.obj NFin.{u + 1} ⟶ CatInfty.{u + 1})

/-- Over a prestack without points the sheaves are pointed finite sets. -/
theorem isIso_qcProj_of_isEmpty (X : Prestack k) (hX : ∀ n, IsEmpty (X.points _⦋n⦌)) :
    IsIso (qcProj X) := by
  have hK : ∀ d, IsEmpty ((simplicialPointsOf X : SSet.{u + 1}).obj d) := fun d =>
    ⟨fun x => (hX d.unop.len).false x.1.1⟩
  have huniq : ∀ {L Z : SSet.{u + 1}}
      (a b : (simplicialPointsOf X : SSet.{u + 1}) ⊗ L ⟶ Z), a = b :=
    fun a b => SSet.hom_ext fun d => by ext x; exact (hK d).elim x.1
  obtain ⟨g, -, hg⟩ := exists_hom_coCartesianSections (q := simplicialModuleFamilyProj k)
    (g := simplicialPointsOf.algebra X ▷ NFin.{u + 1}) (L := NFin.{u + 1})
    { app := fun d => ↾fun x => (hK d).elim x.1
      naturality := fun d _ _ => by ext x; exact (hK d).elim x.1 }
    (𝟙 _) (huniq _ _) fun e _ => (hK _).elim e
  refine ⟨g, ?_, hg⟩
  exact coCartesianFamilies_hom_ext (huniq _ _)
    ((Category.assoc _ _ _).trans (((congrArg (qcProj X ≫ ·) hg).trans (Category.comp_id _)).trans
      (Category.id_comp (qcProj X)).symm))

/-- A diagram of points classifies the sheaves on a prestack without points. -/
theorem exists_isClassifyingEquivalence_of_isEmpty [IsIso (catElements.proj p)] (X : Prestack k)
    (hX : ∀ n, IsEmpty (X.points _⦋n⦌)) :
    ∃ e, IsClassifyingEquivalence p (qcProj X) e := by
  have := isIso_qcProj_of_isEmpty X hX
  have hp := (isSymmetricMonoidal_qcProj
    (isCoCartesianFamily_simplicialModuleFamilyProj k) X).isCoCartesianFibration
  refine ⟨catElements.proj p ≫ inv (qcProj X), hp, by simp, qcProj X ≫ inv (catElements.proj p),
    by simp, ?_, ?_⟩
  · rw [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id]
    exact areNaturallyEquivalentOver_rfl _
  · rw [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id]
    exact areNaturallyEquivalentOver_rfl _

/-- A diagram of points classifies no sheaves where some simplicial point has a nonzero constant
algebra. -/
theorem not_isClassifyingEquivalence_of_isIso_proj [IsIso (catElements.proj p)] {Y : Prestack k}
    (y : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌) {A : CommAlgCat.{u} k} [Nontrivial A]
    (hy : (simplicialPointsOf.algebra Y).app _ y =
      nerveEquiv.symm ((Functor.const SimplexCategoryᵒᵖ).obj A))
    (e : catElements p ⟶ (QCTensor Y : SSet.{u + 1})) :
    ¬ IsClassifyingEquivalence p (qcProj Y) e := by
  rintro ⟨hp, he, g, hg, -, hge⟩
  have hg' : g = qcProj Y ≫ inv (catElements.proj p) := by
    rw [← hg, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hO := IsUnitVertex.of_areNaturallyEquivalentOver hge
    (a := (freeSheaf PUnit.{u + 1} Y).1) (isUnitVertex_freeSheaves Y)
  refine not_isUnitVertex_zeroSheaf y hy rfl
    (IsUnitVertex.of_areNaturallyEquivalentOver (areNaturallyEquivalentOver_symm hp hge)
      (a := (freeSheaf PEmpty.{u + 1} Y).1) ?_)
  have heq : g.app _ (freeSheaf PEmpty.{u + 1} Y).1 = g.app _ (freeSheaf PUnit.{u + 1} Y).1 := by
    rw [hg']
    exact congrArg ((inv (catElements.proj p)).app (op ⦋0⦌))
      (((vertex_mem_fibre_iff _ _ _).1 (freeSheaf PEmpty.{u + 1} Y).2).trans
        ((vertex_mem_fibre_iff _ _ _).1 (freeSheaf PUnit.{u + 1} Y).2).symm)
  exact ((congrArg (e.app (op ⦋0⦌)) heq).symm ▸ hO :)

end DerivedGeometry.Prestack

end

/-
The span to the relative nerve of the straightening, over the base of monoidal structures.
-/
import Canon.Bridge.Proofs.HigherCat.Morita.Reindexing
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Gaunt
import Canon.Bridge.Proofs.InfinityCat.Rectification.Diagram
import Canon.Bridge.Proofs.InfinityCat.Rectification.Zigzag
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.Quasicategory

/-!
# The span to the relative nerve of a straightened fibration over `N((Δⁿ)ᵒᵖ)`

Invertible paths in a quasicategory over `N((Δⁿ)ᵒᵖ)` are vertical, so the invertible paths from
the simplices with slice sections to the relative nerve of the straightening form, over the base,
a span of trivial fibrations from a coCartesian fibration to that relative nerve.

## Main results

* `InfinityCat.Rectification.exists_straighten_span`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.Rectification

variable {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}

/-- The relative nerve of the straightening of a coCartesian fibration over `N((Δⁿ)ᵒᵖ)` is a
quasicategory. -/
theorem quasicategory_relativeNerve_straighten (hp : IsCoCartesianFibration p) :
    Quasicategory (Canon.relativeNerve (straighten (I := (DeltaN.{u} n)ᵒᵖ) p)) :=
  have := Canon.RelativeNerve.quasicategory_relativeNerve
    ((DeltaN.lift.{u} n).op ⋙ straighten (I := (DeltaN.{u} n)ᵒᵖ) p)
    fun _ => quasicategory_straightenObj hp _
  quasicategory_of_rlp (p := (HigherCat.Bridge.reindexIso _).inv)
    (fun _ _ _ _ => inferInstance)

/-- A coCartesian fibration over `N((Δⁿ)ᵒᵖ)` and the relative nerve of its straightening are
joined by a span of trivial fibrations over the base. -/
theorem exists_straighten_span (hp : IsCoCartesianFibration p) :
    ∃ (E : SSet.{u}) (φ : E ⟶ C)
      (ψ : E ⟶ Canon.relativeNerve (straighten (I := (DeltaN.{u} n)ᵒᵖ) p)),
      φ ≫ p = ψ ≫ relativeNerveBase _ ∧
        (MorphismProperty.monomorphisms SSet.{u}).rlp φ ∧
        (MorphismProperty.monomorphisms SSet.{u}).rlp ψ := by
  have := quasicategory_relativeNerve_straighten hp
  have := quasicategory_elements (I := (DeltaN.{u} n)ᵒᵖ) hp
  let q := elementsToRelativeNerve (I := (DeltaN.{u} n)ᵒᵖ) p
  refine ⟨pathSpace_o q, pathStart q ≫ elementsToTotal p, pathEnd q, ?_,
    MorphismProperty.IsStableUnderComposition.comp_mem _ _ (rlp_pathStart q)
      (rlp_elementsToTotal hp), rlp_pathEnd_elementsToRelativeNerve hp⟩
  obtain ⟨H, hH, -⟩ := exists_homotopy_pathSpace (f := q) (𝟙 (pathSpace_o q))
  have h := (areNaturallyEquivalent_iff.2 ⟨H, hH⟩).comp_right (relativeNerveBase _)
  simp only [Category.id_comp, Category.assoc] at h
  have e := eq_of_areNaturallyEquivalent_nDelta (n := n) h
  exact ((Category.assoc _ _ _).trans
    (congrArg (pathStart q ≫ ·) (elementsToTotal_comp (I := (DeltaN.{u} n)ᵒᵖ)))).trans e

end InfinityCat.Rectification

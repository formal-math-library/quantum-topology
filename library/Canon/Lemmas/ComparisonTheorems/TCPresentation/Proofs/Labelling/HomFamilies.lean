/-
Families of morphisms of Segal spaces.
-/
import Canon.Bridge.Proofs.HigherCat.Completion.Extension
import Canon.Bridge.Proofs.TensorCat.TC.Universe.SegalSpace.HomNerveFibres
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.LevelEdges

/-!
# Families of morphisms of Segal spaces

Families of points of a Segal space with constant ends are families of morphisms.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.exists_hom_family`: a family with constant ends is one of morphisms.
* `ComparisonTheorems.TCPresentation.toGammaSpace_level_map`: the faces of the powers of a functor of
  pointed finite sets.
-/

universe u w

open CategoryTheory Simplicial Opposite Canon Canon.MultiSimplicialSpace HigherCat HigherCat.Bridge

namespace ComparisonTheorems.TCPresentation

section Hom

variable {n : ℕ} {X : MultiSimplicialSpace.{w} (n + 1)} {x y : X.Object} {k : MultiSimplex n}
  {L : SSet.{w}}

/-- The ends of a family of morphisms are constant. -/
theorem hom_family_comp (g : L ⟶ (Hom x y).obj (op k)) (i : Fin 2) :
    (g ≫ (homι x y).app (op k)) ≫ (X.slice.map (SimplexCategory.δ i).op).app (op k) =
      SSet.const (objectSimplex (![y, x] i) k) := by
  ext l σ
  exact (mem_homSubcomplex_iff_ends _).1 (g.app l σ).2 i

/-- A family with constant ends is a family of morphisms. -/
theorem exists_hom_family {f : L ⟶ (X.slice.obj (op ⦋1⦌)).obj (op k)}
    (hf : ∀ i : Fin 2, f ≫ (X.slice.map (SimplexCategory.δ i).op).app (op k) =
      SSet.const (objectSimplex (![y, x] i) k)) :
    ∃ g : L ⟶ (Hom x y).obj (op k), g ≫ (homι x y).app (op k) = f :=
  ⟨SSet.Subcomplex.lift f (by
    rintro l _ ⟨σ, rfl⟩
    exact (mem_homSubcomplex_iff_ends _).2 fun i =>
      congrArg (fun φ : L ⟶ (X.slice.obj (op ⦋0⦌)).obj (op k) => φ.app l σ) (hf i)), rfl⟩

end Hom

/-- The maps of the powers of a functor of pointed finite sets are its maps. -/
theorem toGammaSpace_level_map {n : ℕ} {A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (m : ℕ) {K K' : (Fin n → SimplexCategory)ᵒᵖ} (w : K ⟶ K') :
    ((toGammaSpace A).level m).map w = (A.obj m).map w := by
  refine Eq.trans (b := (A.map (fromCanonGamma.map (𝟙 _))).app K ≫ (A.obj m).map w) rfl ?_
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
  exact Category.id_comp _

end ComparisonTheorems.TCPresentation

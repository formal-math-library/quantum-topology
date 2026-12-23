import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CubeArrow
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.LeadingBoundaryLevels
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.MoritaCells

/-!
# Adjoints over the boundaries of cubes

Restriction of composite algebras to the boundary of a cube is restriction along the union of the
facets of the shape of the maps into it.  So adjoints over the folds of glued shapes give adjoints
for the cells of degree one in the homotopy fibres over the boundaries of cubes.

## Main results

* `HigherCat.Bridge.admitsAdjointCells_fibre_cube`
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon (MultiSimplex glueFold)
open Canon.SymmetricMonoidalQuasicategory (leadingShape)

namespace HigherCat.Bridge

/-- The entries of the ends of the cube are at most `[1]`. -/
theorem len_cubeFacet_le {r : ℕ} (t : Fin r × Fin 2) (j : Fin r) : (cubeFacet t j).len ≤ 1 := by
  unfold cubeFacet
  split <;> simp

variable (T : Canon.SymmetricMonoidalQuasicategory.{u})
  (hgood : Canon.HasGoodEnRelativeTensorProducts (T.underlyingEn 1))

/-- The homotopy fibres over the boundary of the cube have adjoints for their cells of degree one
once the cells of glued shapes have adjoints over the folds. -/
theorem admitsAdjointCells_fibre_cube
    (H : ∀ {ρ : ℕ} {X X' : SSet.{0}} (p : X ⟶ nerve (MultiSimplex ρ)ᵒᵖ) (ι : X' ⟶ X) [Mono ι]
      (e : ℕ), HasDiagonalAdjoints (cellsMap 1 (glueSndSpace T (2 + e) p hgood (by omega) ι))
        (cellsMap 1 (foldSection T (2 + e) p hgood (by omega) ι)))
    (r k : ℕ) (hk : 2 ≤ k) (x) :
    AdmitsAdjointCells (((underlyingSegal (k + 1)).obj (fibre
      ((joinStage k (MultiSimplex.one r) cubeFacet cubeFacetMap).restriction
        ((T.gridDiagram (r + k)).obj (Canon.SegalGamma.mk 1))) x)).cells 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, k = 2 + e := ⟨k - 2, by omega⟩
  obtain ⟨i⟩ := nonempty_arrowIso_restriction_shapeSpaceMap (2 + e) (MultiSimplex.one r) cubeFacet
    cubeFacetMap T len_cubeFacet_le (by omega) hgood (fun _ => le_rfl)
  let p := leadingShape (MultiSimplex.one r)
  let ι := (leadingUnion (MultiSimplex.one r) cubeFacet cubeFacetMap).ι
  exact BoundaryStage.admitsAdjointCells_fibre_restriction T p ι hgood (by omega) _
    (fun _ => (T.underlyingEn (r + (2 + e))).isQuasicategory _) i (H p ι e) x

end HigherCat.Bridge

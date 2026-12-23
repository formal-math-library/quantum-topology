import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.CubeStage
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.MoritaCells

/-!
# Adjoints for higher cells from the boundaries of cubes

The composite algebras in a symmetric monoidal quasicategory with good relative tensor products
have adjoints for their cells of the degrees below `n` once, for each split `n = r + m` with
`2 ≤ m`, the homotopy fibres of the restriction to the boundary of the cube in the first `r`
directions have adjoints for their cells of degree one.

## Main results

* `HigherCat.Bridge.admitsAdjointCells_underlyingSegal_moritaGamma_of_cubes`
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon (MultiSimplex)

namespace HigherCat.Bridge

variable {n m : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (hF : ∀ c, SSet.Quasicategory (F.obj c))

include hF

/-- Isomorphic stages have the same adjoints in their homotopy fibres. -/
theorem BoundaryStage.Iso.admitsAdjointCells_fibre {σ τ : BoundaryStage n m}
    (e : BoundaryStage.Iso σ τ)
    (h : ∀ q, AdmitsAdjointCells
      (((underlyingSegal (m + 1)).obj (fibre (τ.restriction F) q)).cells 1))
    (p : (σ.boundarySpace F).Obj) :
    AdmitsAdjointCells (((underlyingSegal (m + 1)).obj (fibre (σ.restriction F) p)).cells 1) := by
  obtain ⟨a⟩ := e.nonempty_arrowIso F
  have link : ArrowLink (Arrow.mk (σ.restriction F)) (Arrow.mk (τ.restriction F)) :=
    ⟨⟨σ.kanComplex_total hF, σ.kanComplex_boundarySpace hF⟩,
      ⟨τ.kanComplex_total hF, τ.kanComplex_boundarySpace hF⟩, a.hom,
      fun K => isWeakEquivalence_of_isIso (a.hom.left.app K),
      fun K => isWeakEquivalence_of_isIso (a.hom.right.app K)⟩
  obtain ⟨q, hq⟩ := (exists_eqvGen_fibre (.rel _ _ link)
    ⟨σ.kanComplex_total hF, σ.kanComplex_boundarySpace hF⟩).1 p
  exact (admitsAdjointCells_underlyingSegal_iff_of_eqvGen 1 hq).2 (h q)

omit hF

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) (hn : 1 ≤ n)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n))

include hn hgood

/-- Adjoints for the cells of degree one over the boundaries of cubes give adjoints for the cells
of the degrees below `n` of the composite algebras. -/
theorem admitsAdjointCells_underlyingSegal_moritaGamma_of_cubes
    (base : ∀ r m : ℕ, r + m = n → 2 ≤ m → ∀ p,
      AdmitsAdjointCells (((underlyingSegal (m + 1)).obj (fibre
        ((joinStage m (MultiSimplex.one r) cubeFacet cubeFacetMap).restriction
          ((S.gridDiagram (r + m)).obj (Canon.SegalGamma.mk 1))) p)).cells 1))
    {j : ℕ} (hj : 0 < j) (hjn : j < n) :
    AdmitsAdjointCells (((underlyingSegal (n + 1)).obj
      ((ofGammaSpace (S.moritaGamma n)).obj (1 : ℕ))).cells j) := by
  refine admitsAdjointCells_underlyingSegal_moritaGamma S hn hgood (fun {m} σ hσ hm => ?_) hj hjn
  obtain ⟨r, h, ⟨e⟩⟩ := hσ.exists_cubeIso
  subst h
  obtain ⟨e'⟩ := BoundaryStage.nonempty_cubeStage_iso_joinStage (r := r) (m := m)
  exact (e.trans e').admitsAdjointCells_fibre (S.underlyingEn (r + m)).isQuasicategory
    (base r m rfl hm)

end HigherCat.Bridge

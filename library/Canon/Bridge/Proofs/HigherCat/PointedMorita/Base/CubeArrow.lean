import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CubeBase
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.JoinStage

/-!
# Cubes as restrictions along parts of shapes

A boundary stage whose restriction is, up to isomorphism, restriction of composite algebras along
a monomorphism of shapes has adjoints for the 1-morphisms of its homotopy fibres once the cells of
degree one of the glued shape have adjoints over the fold.

## Main results

* `HigherCat.Bridge.admitsAdjointCells_fibre_of_arrowIso`
* `HigherCat.Bridge.BoundaryStage.admitsAdjointCells_fibre_restriction`
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon (MultiSimplex glueFold)

namespace HigherCat.Bridge

/-- Isomorphic maps of uple simplicial spaces with Kan levels have the same adjoints in their
homotopy fibres. -/
theorem admitsAdjointCells_fibre_of_arrowIso {n j : ℕ} {A B A' B' : NUpleSimplicialSpace.{u} n}
    {φ : A ⟶ B} {φ' : A' ⟶ B'} (e : Arrow.mk φ ≅ Arrow.mk φ')
    (kA : ∀ K, SSet.KanComplex (A.obj K)) (kB : ∀ K, SSet.KanComplex (B.obj K))
    (kA' : ∀ K, SSet.KanComplex (A'.obj K)) (kB' : ∀ K, SSet.KanComplex (B'.obj K))
    (h : ∀ q, AdmitsAdjointCells (((underlyingSegal n).obj (fibre φ' q)).cells j)) (p : B.Obj) :
    AdmitsAdjointCells (((underlyingSegal n).obj (fibre φ p)).cells j) := by
  have link : ArrowLink (Arrow.mk φ) (Arrow.mk φ') :=
    ⟨⟨kA, kB⟩, ⟨kA', kB'⟩, e.hom, fun K => isWeakEquivalence_of_isIso (e.hom.left.app K),
      fun K => isWeakEquivalence_of_isIso (e.hom.right.app K)⟩
  obtain ⟨q, hq⟩ := (exists_eqvGen_fibre (.rel _ _ link) ⟨kA, kB⟩).1 p
  exact (admitsAdjointCells_underlyingSegal_iff_of_eqvGen j hq).2 (h q)

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {k ρ n : ℕ} {X X' : SSet.{0}}
  (p : X ⟶ nerve (MultiSimplex ρ)ᵒᵖ) (r : X' ⟶ X) [Mono r]
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 1)) (hk : 1 ≤ k)

/-- The homotopy fibres of a stage which is restriction of composite algebras along a part of a
shape have adjoints once the cells of the glued shape have adjoints over the fold. -/
theorem BoundaryStage.admitsAdjointCells_fibre_restriction (σ : BoundaryStage n k)
    {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (hF : ∀ c, SSet.Quasicategory (F.obj c))
    (e : Arrow.mk (σ.restriction F) ≅ Arrow.mk (shapeSpaceMap S k p hgood hk r))
    (H : HasDiagonalAdjoints (cellsMap 1 (glueSndSpace S k p hgood hk r))
      (cellsMap 1 (foldSection S k p hgood hk r)))
    (q : (σ.boundarySpace F).Obj) :
    AdmitsAdjointCells (((underlyingSegal (k + 1)).obj (fibre (σ.restriction F) q)).cells 1) :=
  admitsAdjointCells_fibre_of_arrowIso e (σ.kanComplex_total hF) (σ.kanComplex_boundarySpace hF)
    (kanComplex_shapeSpace S k p hgood hk) (kanComplex_shapeSpace S k (r ≫ p) hgood hk)
    (admitsAdjointCells_fibre_shapeSpaceMap S k p hgood hk r H) q

end HigherCat.Bridge

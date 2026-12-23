import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CubeGlue
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.FibreDiagonal

/-!
# The homotopy fibres of restriction to a part of a shape

Adjoints over the fold for the cells of degree one of composite algebras of the glued shape give
adjoints for all 1-morphisms of the homotopy fibres of restriction along a monomorphism of shapes.

## Main results

* `HigherCat.Bridge.admitsAdjointCells_fibre_shapeSpaceMap`
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon (MultiSimplex glueFold)

namespace HigherCat.Bridge

/-- A kernel pair whose cells of degree one have adjoints over the diagonal gives adjoints for all
1-morphisms of the homotopy fibres of the map, in every dimension at least two. -/
theorem admitsAdjointCells_fibre_of_hasDiagonalAdjoints_of_le {N : ℕ} (hN : 2 ≤ N)
    {A B Z : NUpleSimplicialSpace.{u} N} (φ : A ⟶ B) {i i' : Z ⟶ A} (d : A ⟶ Z)
    (w : i' ≫ φ = i ≫ φ) (hd : d ≫ i = 𝟙 A) (hd' : d ≫ i' = 𝟙 A) (hZs : IsNUpleSegal Z)
    (hAs : IsNUpleSegal A) (kB : ∀ K, SSet.KanComplex (B.obj K))
    (hZ : ∀ K, IsWeakEquivalence ((hoPullbackFunctor.lift w).app K))
    (H : HasDiagonalAdjoints (cellsMap 1 i) (cellsMap 1 d)) (q : B.Obj) :
    AdmitsAdjointCells (((underlyingSegal N).obj (fibre φ q)).cells 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  exact admitsAdjointCells_fibre_of_hasDiagonalAdjoints i d hd hZs hAs φ w hd' kB hZ H q

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) (n : ℕ) {ρ : ℕ} {X X' : SSet.{0}}
  (p : X ⟶ nerve (MultiSimplex ρ)ᵒᵖ)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 1)) (hn : 1 ≤ n) (r : X' ⟶ X)
  [Mono r]

/-- Adjoints over the fold give adjoints for all 1-morphisms over the restriction to the part. -/
theorem admitsAdjointCells_fibre_shapeSpaceMap
    (H : HasDiagonalAdjoints (cellsMap 1 (glueSndSpace S n p hgood hn r))
      (cellsMap 1 (foldSection S n p hgood hn r)))
    (q : (shapeSpace S n (r ≫ p)).Obj) :
    AdmitsAdjointCells (((underlyingSegal (n + 1)).obj
      (fibre (shapeSpaceMap S n p hgood hn r) q)).cells 1) :=
  admitsAdjointCells_fibre_of_hasDiagonalAdjoints_of_le (Nat.succ_le_succ hn)
    (shapeSpaceMap S n p hgood hn r) (foldSection S n p hgood hn r)
    (glueSndSpace_comp_eq S n p hgood hn r) (foldSection_comp_glueSndSpace S n p hgood hn r)
    (foldSection_comp_glueFstSpace S n p hgood hn r)
    (isNUpleSegal_shapeSpace S n (glueFold r ≫ p) hgood hn)
    (isNUpleSegal_shapeSpace S n p hgood hn) (kanComplex_shapeSpace S n (r ≫ p) hgood hn)
    (isWeakEquivalence_lift_glueSndSpace S n p hgood hn r) H q

end HigherCat.Bridge

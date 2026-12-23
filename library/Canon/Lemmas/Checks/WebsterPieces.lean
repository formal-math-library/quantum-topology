/-
The cohomology of a complex of modules over a block and its pieces.
-/
import Canon.Lemmas.FloerLinks.Webster.ModAbelian

/-!
# Cutting a complex before or after its cohomology

The functor `M ↦ (e(s) M)_j` on the finite-dimensional graded modules over a block is exact. So the
piece `(e(s) H^i K)_j` of the cohomology of a complex `K` is the cohomology of the complex of the
pieces `(e(s) K)_j`, naturally in `K`.

## Main results

* `Checks.WebsterPieces.preservesHomology_piece`: the functor is exact.
* `Checks.WebsterPieces.nonempty_cohomology_iso`: the piece of the cohomology.
-/

universe u v

open CategoryTheory

namespace Checks.WebsterPieces

open KLR KLR.CupCap QuantumGroup FoamCat.Webster FloerLinks.Webster

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} (ls : Fin l → I → ℕ) {ν : Multiset I} (s : StendhalTriple ls ν)

/-- Taking the part of one degree that an idempotent cuts out is exact. -/
theorem preservesHomology_piece (j : ℤ) : (piece C Q D ls s j).PreservesHomology := by
  refine ((Functor.exact_tfae _).out 1 2).1 fun S hS => ?_
  have := preservesHomology_forget C Q D ls ν
  have h := (ShortComplex.moduleCat_exact_iff _).1
    (hS.map (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν))
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  obtain ⟨y, hy⟩ := h x.1 (congrArg Subtype.val hx)
  refine ⟨((pieceπ C Q D ls s j).app S.X₁).hom y, ?_⟩
  have h1 := ConcreteCategory.congr_hom ((pieceπ C Q D ls s j).naturality S.f) y
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (pieceι_pieceπ C Q D ls s j) S.X₂) x
  exact (h1.symm.trans (congrArg ((pieceπ C Q D ls s j).app S.X₂).hom hy)).trans h2

/-- **Cutting before or after cohomology.** The space `(e(s) H^i K)_j` of a complex `K` is the part
of degree `j` of its cohomology `H^i K` that the idempotent `e(s)` cuts out. -/
theorem nonempty_cohomology_iso (i j : ℤ) :
    Nonempty ((scaledQuasiIso C Q D ls ν).Q ⋙ cohomology C Q D ls s i j ≅
      (scaledComplexes C Q D ls ν).ι ⋙
        HomologicalComplex.homologyFunctor (Mod C Q D ls ν) (ComplexShape.up ℤ) i ⋙
          piece C Q D ls s j) := by
  have := preservesHomology_piece C Q D ls s j
  exact ⟨eqToIso (Localization.Construction.fac _ _) ≪≫
    NatIso.ofComponents (fun K => (K.obj.sc i).mapHomologyIso (piece C Q D ls s j)) fun g =>
      ShortComplex.mapHomologyIso_hom_naturality (F := piece C Q D ls s j)
        ((HomologicalComplex.shortComplexFunctor _ (ComplexShape.up ℤ) i).map g.hom)⟩

end Checks.WebsterPieces

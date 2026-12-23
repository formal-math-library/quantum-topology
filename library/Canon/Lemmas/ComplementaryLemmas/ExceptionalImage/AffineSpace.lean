import Canon.Lemmas.ComplementaryLemmas.ConstructibleSheaf.AffinePieces
import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.Euclidean

/-!
# The dualizing complex of an affine space

On the space of complex points of the affine space of dimension `n` every exceptional inverse image
functor `a^!` from the point takes a module `A` to the constant sheaf `A` in degree `-2n`.

## Main results

* `ComplementaryLemmas.nonempty_functor_iso_single_affineSpace`
-/

universe w

open AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas.InfiniteAffine CategoryTheory
open DerivedCategory MicrolocalSheaf

noncomputable section

namespace ComplementaryLemmas

variable {k : Type} [Field k]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{0} k))]

/-- On the complex points of the affine space of dimension `n` the exceptional inverse image of a
module from the point is the constant sheaf in degree `-2n`. -/
theorem nonempty_functor_iso_single_affineSpace (n : ℕ)
    (a : TopCat.Sheaf.ExceptionalInverseImage k (TopCat.isTerminalPUnit.from
      (TopCat.of (ComplexPoints (scheme n) (structureMap n))))) (A : ModuleCat.{0} k) :
    Nonempty (a.functor.obj ((singleFunctor _ 0).obj (constantSheafObj k _ A)) ≅
      (singleFunctor _ (-(2 * n : ℤ))).obj (constantSheafObj k _ A)) := by
  obtain ⟨φ, -⟩ := exists_homeomorph_point n
  have h : (2 * n : ℤ) = (Module.finrank ℝ (Fin n → ℂ) : ℕ) := by
    rw [Module.finrank_pi_fintype]
    simp [mul_comm]
  rw [h]
  exact nonempty_functor_iso_single_of_homeomorph φ a A

end ComplementaryLemmas

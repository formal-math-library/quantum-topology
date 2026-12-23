/-
The vanishing ideal of a subset of an algebraic set, read in coordinates.
-/
import Canon.AlgebraicSet.Zariski
import Mathlib.RingTheory.Nullstellensatz

/-!
# The vanishing ideal in coordinates

A system of regular functions `x i` on an algebraic set `V` with algebra of regular functions `A`
is a map from `V` to affine space. The vanishing ideal of a subset `Z` of `V`, pulled back to the
polynomial ring, is Mathlib's vanishing ideal of the image of `Z` in affine space.
-/

namespace AlgebraicSet

variable {k : Type*} [Field k] {V σ : Type*}

/-- The ideal `AlgebraicSet.vanishingIdeal A Z` in coordinates: for regular functions `x i`, the
polynomials `p` such that `p(x)` vanishes on `Z` are Mathlib's vanishing ideal of the image of `Z`
in the affine space with coordinates `x i`. For `V` in affine space and `x` the coordinate
functions this is the ideal of the polynomials that vanish on `Z`. -/
theorem comap_aeval_vanishingIdeal (A : Subalgebra k (V → k)) (x : σ → A) (Z : Set V) :
    (AlgebraicSet.vanishingIdeal A Z).comap (MvPolynomial.aeval x : MvPolynomial σ k →ₐ[k] A) =
      MvPolynomial.vanishingIdeal k ((fun v i => (x i : V → k) v) '' Z) := by
  ext p
  have h (v : V) : ((MvPolynomial.aeval x p : A) : V → k) v =
      MvPolynomial.aeval (fun i => (x i : V → k) v) p :=
    DFunLike.congr_fun
      (MvPolynomial.comp_aeval x ((Pi.evalAlgHom k (fun _ : V => k) v).comp A.val)) p
  simp only [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_iff, Set.forall_mem_image, ← h]
  rfl

end AlgebraicSet

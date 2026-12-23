/-
Inverses and quotients of points of affine group schemes.
-/
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Points of affine group schemes

The points of the affine group scheme `Spec H` with values in a commutative algebra `R` are the
algebra maps `H → R`, with the convolution as product.  The composite of a point with the antipode
is its inverse.

## Main results

* `ComplementaryLemmas.convMul_antipode`, `ComplementaryLemmas.antipode_convMul`: the inverse of a point.
* `ComplementaryLemmas.comp_antipode_convMul`, `ComplementaryLemmas.comp_convMul`: products and quotients of
  points under a map of algebras.
* `ComplementaryLemmas.antipode_convMul_comp`: quotients of points under a homomorphism of groups.
-/

namespace ComplementaryLemmas

open HopfAlgebra WithConv

variable {k A H R R' : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A] [CommRing H]
  [HopfAlgebra k H] [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

/-- The composite with the antipode is a left inverse of a point. -/
theorem antipode_convMul (f : H →ₐ[k] R) :
    toConv (f.comp (antipodeAlgHom k H)) * toConv f = 1 := by
  have h := AlgHom.comp_convMul_distrib f (toConv (antipodeAlgHom k H)) (toConv (AlgHom.id k H))
  rw [AlgHom.antipode_id_cancel] at h
  refine ofConv_injective (h.symm.trans ?_)
  ext x
  simp

/-- The composite with the antipode is a right inverse of a point. -/
theorem convMul_antipode (f : H →ₐ[k] R) :
    toConv f * toConv (f.comp (antipodeAlgHom k H)) = 1 := by
  have h1 : toConv (AlgHom.id k H) * toConv (antipodeAlgHom k H) = 1 := by
    apply ofConv_injective
    apply AlgHom.toLinearMap_injective
    apply toConv_injective
    rw [AlgHom.toLinearMap_convMul, AlgHom.toLinearMap_convOne]
    exact LinearMap.id_mul_antipode
  have h := AlgHom.comp_convMul_distrib f (toConv (AlgHom.id k H)) (toConv (antipodeAlgHom k H))
  rw [h1] at h
  refine ofConv_injective (h.symm.trans ?_)
  ext x
  simp

/-- A map of algebras that takes the points `f` and `g` to `f'` and to the product `f' n` takes the
quotient of `f` and `g` to `n`. -/
theorem comp_antipode_convMul (φ : R →ₐ[k] R') {f g : H →ₐ[k] R} {f' n : H →ₐ[k] R'}
    (hf : φ.comp f = f') (hg : φ.comp g = (toConv f' * toConv n).ofConv) :
    φ.comp (toConv (f.comp (antipodeAlgHom k H)) * toConv g).ofConv = n := by
  rw [AlgHom.comp_convMul_distrib, ofConv_toConv, ofConv_toConv, hg, toConv_ofConv,
    ← AlgHom.comp_assoc, hf, ← mul_assoc, antipode_convMul, one_mul, ofConv_toConv]

/-- A map of algebras that takes the points `f` and `n` to `f'` and to the quotient of `f'` and `g`
takes the product of `f` and `n` to `g`. -/
theorem comp_convMul (φ : R →ₐ[k] R') {f n : H →ₐ[k] R} {f' g : H →ₐ[k] R'} (hf : φ.comp f = f')
    (hn : φ.comp n = (toConv (f'.comp (antipodeAlgHom k H)) * toConv g).ofConv) :
    φ.comp (toConv f * toConv n).ofConv = g := by
  rw [AlgHom.comp_convMul_distrib, ofConv_toConv, ofConv_toConv, hn, toConv_ofConv, hf,
    ← mul_assoc, convMul_antipode, one_mul, ofConv_toConv]

/-- The product with a point of the kernel has the same image under a homomorphism of groups. -/
theorem convMul_comp_of_eq_one (q : A →ₐc[k] H) {f n : H →ₐ[k] R}
    (hn : n.comp (q : A →ₐ[k] H) = (1 : WithConv (A →ₐ[k] R)).ofConv) :
    (toConv f * toConv n).ofConv.comp (q : A →ₐ[k] H) = f.comp q := by
  rw [AlgHom.convMul_comp_bialgHom_distrib, ofConv_toConv, ofConv_toConv, hn, toConv_ofConv,
    mul_one, ofConv_toConv]

/-- If the image of a point `g` under a homomorphism of groups is the product of the image of a
point `f` with a point `p`, then the image of the quotient of `f` and `g` is `p`. -/
theorem antipode_convMul_comp (q : A →ₐc[k] H) {f g : H →ₐ[k] R} {p : A →ₐ[k] R}
    (h : g.comp (q : A →ₐ[k] H) = (toConv (f.comp (q : A →ₐ[k] H)) * toConv p).ofConv) :
    (toConv (f.comp (antipodeAlgHom k H)) * toConv g).ofConv.comp (q : A →ₐ[k] H) = p := by
  have h1 : toConv ((f.comp (antipodeAlgHom k H)).comp (q : A →ₐ[k] H)) *
      toConv (f.comp (q : A →ₐ[k] H)) = 1 := ofConv_injective <| by
    have h2 := AlgHom.convMul_comp_bialgHom_distrib (toConv (f.comp (antipodeAlgHom k H)))
      (toConv f) q
    rw [antipode_convMul] at h2
    refine h2.symm.trans (AlgHom.ext fun a => ?_)
    simp
  rw [AlgHom.convMul_comp_bialgHom_distrib, ofConv_toConv, ofConv_toConv, h, toConv_ofConv,
    ← mul_assoc, h1, one_mul, ofConv_toConv]

end ComplementaryLemmas

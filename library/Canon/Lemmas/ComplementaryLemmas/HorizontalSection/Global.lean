import Canon.Lemmas.ComplementaryLemmas.HorizontalSection.Parallel
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Global horizontal sections over the line

Let `Spec A` be an affine scheme with a flat connection over `X = Spec R`.  A map of algebras
`A → R` that is compatible with the connection is a global horizontal section.  It restricts to a
horizontal section over every formal completion, and these are compatible with pullback.  For the
affine line, every family of values that comes from horizontal sections at infinitesimally near
points arises in this way.

## Main results

* `ComplementaryLemmas.HorizontalSection.ofHorizontal`, `ComplementaryLemmas.HorizontalSection.map_ofHorizontal`
* `ComplementaryLemmas.HorizontalSection.map_derivative_of_toFun`
-/

universe u

open TensorProduct Polynomial

noncomputable section

namespace ComplementaryLemmas.HorizontalSection

section Restriction

variable {k R A : Type u} [CommRing k] [CommRing R] [Algebra k R] [CommRing A] [Algebra R A]
  {nabla : Derivation k R R → A → A} {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B']
  [Algebra k B'] {I : Ideal (R ⊗[k] B)} {I' : Ideal (R ⊗[k] B')} (f : A →ₐ[R] R)
  (hf : ∀ θ a, f (nabla θ a) = θ (f a))

variable (I) in
/-- A global horizontal section gives a horizontal section over every formal completion. -/
def ofHorizontal : HorizontalSection nabla B I where
  toFun J _ := (Algebra.ofId R _).comp f
  compatible _ _ _ _ := rfl
  horizontal θ J hJ hJ' a g hg := by
    have h := HorizontalFamily.rTensor_mem θ (Ideal.Quotient.eq.1
      (show Ideal.Quotient.mk (J ^ 2) (f a ⊗ₜ 1) = Ideal.Quotient.mk (J ^ 2) g from hg))
    refine Ideal.Quotient.eq.2 (?_ : f (nabla θ a) ⊗ₜ 1 - _ ∈ J)
    rwa [map_sub, LinearMap.rTensor_tmul, Derivation.coeFn_coe, ← hf] at h

/-- Its value at `a` is the function `f a`. -/
theorem ofHorizontal_toFun {J : Ideal (R ⊗[k] B)} (hJ : I ≤ J.radical) (a : A) :
    (ofHorizontal I f hf).toFun J hJ a = Ideal.Quotient.mk J (f a ⊗ₜ 1) := rfl

/-- The sections of a global horizontal section are compatible with pullback. -/
theorem map_ofHorizontal (φ : B →ₐ[k] B') (h : I ≤ I'.comap (baseChange (R := R) φ)) :
    (ofHorizontal I f hf).map φ h = ofHorizontal I' f hf := by
  refine HorizontalSection.ext (funext₂ fun J hJ => AlgHom.ext fun a => ?_)
  refine (map_toFun_eq_mk _ φ h (h.trans ((Ideal.comap_mono hJ).trans (Ideal.comap_radical _ _).le))
    hJ le_rfl (ofHorizontal_toFun f hf _ a)).trans ?_
  simp [ofHorizontal_toFun]

end Restriction

section Line

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k[X] A]
  {nabla : Derivation k k[X] k[X] → A → A}

/-- A point with values in a ring is determined by its image in the functions on its graph. -/
theorem injective_mk_tmul {B : Type u} [CommRing B] [Algebra k B] (b : B) :
    Function.Injective fun c : B =>
      Ideal.Quotient.mk (Ideal.span {graphFun k b}) ((1 : k[X]) ⊗ₜ[k] c) := by
  intro c c' h
  have h' := Ideal.Quotient.eq.1 h
  rw [← ker_evalPoint, RingHom.mem_ker, map_sub, sub_eq_zero] at h'
  simpa [evalPoint] using h'

/-- **Values that come from horizontal sections are horizontal.**  Let `f` attach functions on the
line to the functions on a scheme with a connection.  If a horizontal section has the values of `f`
at two infinitesimally near points, then `f` is compatible with the connection. -/
theorem map_derivative_of_toFun [Algebra ℚ k] (f : A → k[X]) {b : DualNumber k[X]}
    (hb : b = TrivSqZeroExt.inl X) {I : Ideal (k[X] ⊗[k] DualNumber k[X])}
    (s : HorizontalSection nabla (DualNumber k[X]) I)
    (h : I ≤ (Ideal.span {graphFun k b}).radical)
    (h' : I ≤ (Ideal.span {graphFun k (b + DualNumber.eps)}).radical)
    (hs : ∀ a, s.toFun _ h a =
      Ideal.Quotient.mk (Ideal.span {graphFun k b}) (1 ⊗ₜ aeval b (f a)))
    (hs' : ∀ a, s.toFun _ h' a = Ideal.Quotient.mk (Ideal.span {graphFun k (b + DualNumber.eps)})
      (1 ⊗ₜ aeval (b + DualNumber.eps) (f a)))
    (a : A) : f (nabla derivative' a) = derivative (f a) := by
  have hε : (DualNumber.eps : DualNumber k[X]) ^ 2 = 0 := by rw [sq, DualNumber.eps_mul_eps]
  have e := injective_mk_tmul _ ((hs' a).symm.trans
    (s.toFun_graph_add hε h h' (hs a) (hs (nabla derivative' a))))
  rw [aeval_add_of_sq_eq_zero _ _ _ hε, add_right_inj] at e
  have hi (p : k[X]) : aeval b p = TrivSqZeroExt.inl p :=
    AlgHom.congr_fun (φ₂ := TrivSqZeroExt.inlAlgHom k k[X] k[X])
      (Polynomial.algHom_ext (by simp [hb])) p
  rw [hi, hi] at e
  simpa using (congrArg TrivSqZeroExt.snd e).symm

end Line

end ComplementaryLemmas.HorizontalSection

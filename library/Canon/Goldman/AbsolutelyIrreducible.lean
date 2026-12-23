/-
Absolutely irreducible representations in general linear groups over the real or complex numbers.
-/
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RepresentationTheory.Irreducible

/-!
# Absolutely irreducible representations

A representation of a monoid by invertible matrices over `K = ℝ` or `ℂ` acts on `ℂⁿ`.  It is
absolutely irreducible when this complex representation is irreducible in the sense of
`Representation.IsIrreducible`.

## Main definitions

* `Goldman.IsAbsolutelyIrreducible φ`.
-/

noncomputable section

namespace Goldman

/-- The inclusion of `K = ℝ` or `ℂ` in `ℂ`, as a ring homomorphism. -/
def complexEmbedding (K : Type*) [RCLike K] : K →+* ℂ where
  toFun := RCLike.map K ℂ
  map_zero' := map_zero _
  map_one' := by simp
  map_add' := map_add _
  map_mul' a b := by
    simp only [RCLike.map_apply, RCLike.mul_re, RCLike.mul_im]
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := K) with h | h
    · have h' : ∀ z : K, RCLike.im z = 0 := RCLike.im_eq_zero h
      simp [h']
    · refine Complex.ext ?_ ?_ <;> simp

variable {π K : Type*} [Monoid π] [RCLike K] {n : ℕ}

/-- The action on `ℂⁿ` through a representation by invertible matrices over `K`. -/
def complexAction (φ : π →* (Matrix (Fin n) (Fin n) K)ˣ) :
    Representation ℂ π (Fin n → ℂ) :=
  (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).toRingEquiv.toMonoidHom.comp
    ((complexEmbedding K).mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp φ))

/-- The representation `φ` by matrices over `K = ℝ` or `ℂ` is irreducible over `ℂ`: `ℂⁿ` is
nonzero and its only subspaces that all `φ γ` preserve are `0` and `ℂⁿ`.

See more: goldman-invariant-functions p.28 -/
def IsAbsolutelyIrreducible (φ : π →* (Matrix (Fin n) (Fin n) K)ˣ) : Prop :=
  (complexAction φ).IsIrreducible

end Goldman

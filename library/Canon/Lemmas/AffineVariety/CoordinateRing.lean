/-
Coordinate systems identify a set with an algebraic set and its functions with a coordinate ring.
-/
import Canon.AffineVariety.Coordinates
import Canon.Lemmas.AffineVariety.Parametrisation
import Mathlib.RingTheory.Nullstellensatz

/-!
# Coordinate systems and coordinate rings

The coordinate ring of an algebraic subset `X` of affine space is the ring of polynomials modulo
those that vanish on `X`.  A family of functions on a set `V` is a coordinate system for a ring `A`
of functions on `V` exactly if it identifies `V` with an algebraic set and `A` with the coordinate
ring of this set.

## Main results

* `AffineVariety.isCoordinateSystem_iff`
-/

open MvPolynomial Set

namespace AffineVariety

variable {k : Type*} [Field k] {V σ : Type*} {A : Subalgebra k (V → k)} {f : σ → V → k}

/-- **Coordinates and the coordinate ring.**  The functions `f i` are a coordinate system for the
ring `A` of functions on `V` exactly if they are the coordinates of a bijection of `V` with an
algebraic set `X`, and `A` is the coordinate ring of `X`: the class of a polynomial modulo the ideal
of `X` corresponds to the function on `V` that the polynomial defines. -/
theorem isCoordinateSystem_iff : IsCoordinateSystem A f ↔
    ∃ X : Set (σ → k), IsAlgebraicSet X ∧
      ∃ (b : V ≃ X) (e : (MvPolynomial σ k ⧸ vanishingIdeal k X) ≃ₐ[k] A),
        (∀ v i, (b v : σ → k) i = f i v) ∧
          ∀ P v, (e (Ideal.Quotient.mk _ P) : V → k) v = eval (b v : σ → k) P := by
  constructor
  · rintro ⟨hA, hinj, hX⟩
    let φ : MvPolynomial σ k →ₐ[k] (V → k) := aeval f
    have hker : vanishingIdeal k (range fun v i => f i v) = RingHom.ker φ := by
      ext P
      rw [mem_vanishingIdeal_iff, RingHom.mem_ker, forall_mem_range, funext_iff]
      simp [φ, aeval_pi_apply, aeval_eq_eval]
    let e := ((Ideal.quotientEquivAlgOfEq k hker).trans (Ideal.quotientKerEquivRange φ)).trans
      (Subalgebra.equivOfEq _ A ((Algebra.adjoin_range_eq_range_aeval k f).symm.trans hA))
    have he : ∀ P, (e (Ideal.Quotient.mk _ P) : V → k) = φ P := fun P => by
      simp [e, Ideal.quotientKerEquivRange]
    exact ⟨_, hX, .ofInjective _ hinj, e, fun v i => rfl, fun P v => by
      rw [he, aeval_pi_apply]; rfl⟩
  · rintro ⟨X, hX, b, e, hb, he⟩
    have hbf : (fun v i => f i v) = fun v => (b v : σ → k) := funext fun v => funext fun i =>
      (hb v i).symm
    have hef : ∀ P, (e (Ideal.Quotient.mk _ P) : V → k) = aeval f P := fun P => funext fun v => by
      rw [he, aeval_pi_apply, ← congrFun hbf v]
    refine ⟨?_, ?_, ?_⟩
    · rw [Algebra.adjoin_range_eq_range_aeval]
      ext a
      constructor
      · rintro ⟨P, rfl⟩
        exact hef P ▸ (e _).2
      · intro ha
        obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (e.symm ⟨a, ha⟩)
        exact ⟨P, (hef P).symm.trans (by rw [hP, e.apply_symm_apply])⟩
    · rw [hbf]
      exact Subtype.val_injective.comp b.injective
    · rw [hbf, show range (fun v => (b v : σ → k)) = X by
        rw [show (fun v => (b v : σ → k)) = Subtype.val ∘ b from rfl, range_comp, b.range_eq_univ,
          image_univ, Subtype.range_coe]]
      exact hX

end AffineVariety

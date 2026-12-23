import Canon.Lemmas.ComplementaryLemmas.HorizontalSection.Comparison
import Mathlib.RingTheory.Derivation.MapCoeffs

/-!
# Two connections with different factorization spaces

Let `X` be the affine line with coordinate `x`.  The connections with `∇ y = 0` and `∇ y = y` on
the polynomials in `x` and `y` give factorization spaces that are not isomorphic over the Ran space
of `X`, since only the first connection has more than one horizontal section.

## Main results

* `ComplementaryLemmas.HorizontalSection.lineConnection`, `ComplementaryLemmas.HorizontalSection.fibreDerivation`
* `ComplementaryLemmas.ArcPoint.hom_comp_toRan_ne`
-/

universe u

open CategoryTheory Polynomial AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas

namespace HorizontalSection

variable {k : Type u} [CommRing k]

/-- A derivation that extends the derivative of the line gives a flat connection. -/
def lineConnection {A : Type u} [CommRing A] [Algebra k[X] A] [Algebra k A]
    [IsScalarTower k k[X] A] (D : Derivation k A A)
    (hD : ∀ r, D (algebraMap k[X] A r) = algebraMap k[X] A (derivative r)) :
    FlatConnection k k[X] A where
  toFun θ := algebraMap k[X] A (θ X) • D
  map_add' θ η := by rw [Derivation.add_apply, map_add, add_smul]
  map_smul' r θ := by
    ext a
    simp [Algebra.smul_def, IsScalarTower.algebraMap_apply k k[X] A, mul_assoc]
  map_lie' {θ η} := by
    ext a
    rw [Derivation.commutator_apply, derivation_apply θ (η X), derivation_apply η (θ X),
      Derivation.commutator_apply]
    simp only [Derivation.smul_apply, smul_eq_mul, D.leibniz, hD, map_sub, map_mul]
    ring
  map_smul_apply' r θ := by
    ext a
    exact (congrArg (· * D a) (map_mul (algebraMap k[X] A) r (θ X))).trans (mul_assoc _ _ _)
  apply_lie' r θ := by
    change algebraMap k[X] A (θ r) = algebraMap k[X] A (θ X) • D (algebraMap k[X] A r)
    rw [derivation_apply, map_mul, hD, smul_eq_mul]

/-- The connection of a derivation differentiates along the coordinate by this derivation. -/
theorem lineConnection_derivative {A : Type u} [CommRing A] [Algebra k[X] A] [Algebra k A]
    [IsScalarTower k k[X] A] (D : Derivation k A A)
    (hD : ∀ r, D (algebraMap k[X] A r) = algebraMap k[X] A (derivative r)) (a : A) :
    lineConnection D hD derivative' a = D a := by
  change algebraMap k[X] A (derivative X) • D a = _
  rw [derivative_X, map_one, one_smul]

/-- The derivation of the polynomials in `x` and `y` with `x' = 1` and `y' = v`. -/
def fibreDerivation (v : k[X][X]) : Derivation k k[X][X] k[X][X] :=
  PolynomialModule.equivPolynomialSelf.compDer (derivative' : Derivation k k[X] k[X]).mapCoeffs +
    v • (derivative' : Derivation k[X] k[X][X] k[X][X]).restrictScalars k

/-- It extends the derivative with respect to `x`. -/
theorem fibreDerivation_C (v : k[X][X]) (p : k[X]) :
    fibreDerivation v (C p) = C (derivative p) := by
  simp [fibreDerivation]

/-- The derivative of `y` is `v`. -/
theorem fibreDerivation_X (v : k[X][X]) : fibreDerivation v X = v := by
  simp [fibreDerivation]

/-- A map to the line is horizontal if it is compatible with the derivative of the coordinate. -/
theorem map_connection_of_X (c : FlatConnection k k[X] k[X][X]) (f : k[X][X] →ₐ[k[X]] k[X])
    (h : f (c derivative' X) = derivative (f X)) (θ : Derivation k k[X] k[X]) (a : k[X][X]) :
    f (c θ a) = θ (f a) := by
  have hmul {a b : k[X][X]} (ha : f (c derivative' a) = derivative (f a))
      (hb : f (c derivative' b) = derivative (f b)) :
      f (c derivative' (a * b)) = derivative (f (a * b)) := by
    rw [Derivation.leibniz, map_mul, derivative_mul, map_add, smul_eq_mul, smul_eq_mul, map_mul,
      map_mul, ha, hb]
    ring
  have hC (p : k[X]) : f (c derivative' (C p)) = derivative (f (C p)) :=
    (congrArg f (c.apply_lie p derivative').symm).trans
      ((f.commutes _).trans (congrArg derivative (f.commutes p).symm))
  have key : f (c derivative' a) = derivative (f a) := by
    induction a using Polynomial.induction_on with
    | C p => exact hC p
    | add a b ha hb => rw [map_add, map_add, map_add, derivative_add, ha, hb]
    | monomial n p ih =>
      rw [pow_succ, ← mul_assoc]
      exact hmul ih h
  rw [connection_apply, map_smul, key, derivation_apply θ (f a), smul_eq_mul]

/-- Only the zero polynomial is its own derivative. -/
theorem eq_zero_of_eq_derivative {p : k[X]} (h : p = derivative p) : p = 0 := by
  by_contra hp
  have hd : p.natDegree ≠ 0 := fun h₀ => hp (by
    rw [h, eq_C_of_natDegree_eq_zero h₀, derivative_C])
  exact (natDegree_derivative_lt hd).ne (congrArg natDegree h).symm

end HorizontalSection

open HorizontalSection

/-- **The factorization space depends on the connection.**  On the line with coordinate `x`, the
connections with `∇ y = 0` and `∇ y = y` on the polynomials in `x` and `y` give factorization
spaces that are not isomorphic over the Ran space. -/
theorem ArcPoint.hom_comp_toRan_ne {k : Type u} [CommRing k] [Algebra ℚ k] [Nontrivial k]
    {c₀ c₁ : FlatConnection k k[X] k[X][X]} (h₀ : c₀ derivative' X = 0)
    (h₁ : c₁ derivative' X = X) (e : c₀.fact.space ≅ c₁.fact.space) :
    e.hom ≫ c₁.fact.toRan ≠ c₀.fact.toRan := by
  intro he
  obtain ⟨F, hF⟩ := exists_injective_horizontal c₀ c₁ e.hom he fun S =>
    (e.app S).toEquiv.injective
  have hv (v : k) := map_connection_of_X c₀ (aeval (C v)) (by simp [h₀])
  have h₂ (f : {f : k[X][X] →ₐ[k[X]] k[X] // ∀ θ a, f (c₁ θ a) = θ (f a)}) : f.1 X = 0 := by
    have h := f.2 derivative' X
    rw [h₁] at h
    exact eq_zero_of_eq_derivative h
  have h₃ := congrArg (fun f => f.1 X) (hF (a₁ := ⟨_, hv 0⟩) (a₂ := ⟨_, hv 1⟩)
    (Subtype.ext (Polynomial.algHom_ext ((h₂ _).trans (h₂ _).symm))))
  simp at h₃

end ComplementaryLemmas

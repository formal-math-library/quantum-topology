import Canon.MatrixFactorization.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Two properties of graded matrix factorizations

On every graded factorization of `w` the partial derivatives of `w` act by zero up to homotopy, so
that the homomorphisms in the homotopy category are modules over the Jacobian algebra of `w`
(Khovanov and Rozansky, *Matrix factorizations and link homology*, Proposition 5), and for `w ≠ 0`
the two free modules of a factorization have the same rank.
-/

namespace Checks.MatrixFactorization

open MvPolynomial _root_.MatrixFactorization

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {wt : ι → ℤ}

/-- The derivative of the coordinates with respect to the variable `x_i`. -/
noncomputable def coordinateDerivative (M : GradedFactorization ι n w wt) (i : ι) :
    M.carrier →+ M.carrier :=
  M.basis.repr.symm.toLinearMap.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom (pderiv i).toLinearMap.toAddMonoidHom).comp
      M.basis.repr.toLinearMap.toAddMonoidHom)

/-- The coordinates of the derivative are the partial derivatives of the coordinates. -/
theorem repr_coordinateDerivative (M : GradedFactorization ι n w wt) (i : ι) (x : M.carrier)
    (g : M.Gen) : M.basis.repr (coordinateDerivative M i x) g = pderiv i (M.basis.repr x g) := by
  simp [coordinateDerivative]

/-- The derivative of the coordinates satisfies the Leibniz rule for products with polynomials. -/
theorem coordinateDerivative_smul (M : GradedFactorization ι n w wt) (i : ι)
    (p : MvPolynomial ι ℚ) (x : M.carrier) :
    coordinateDerivative M i (p • x) = pderiv i p • x + p • coordinateDerivative M i x := by
  refine M.basis.repr.injective (Finsupp.ext fun g => ?_)
  rw [repr_coordinateDerivative, map_smul, map_add, map_smul, map_smul, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply, repr_coordinateDerivative,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- The derivative of the coordinates kills the basis. -/
theorem coordinateDerivative_basis (M : GradedFactorization ι n w wt) (i : ι) (g : M.Gen) :
    coordinateDerivative M i (M.basis g) = 0 := by
  classical
  refine M.basis.repr.injective (Finsupp.ext fun h => ?_)
  rw [repr_coordinateDerivative, M.basis.repr_self, Finsupp.single_apply, map_zero]
  split_ifs <;> simp

/-- The linear map whose matrix is the derivative with respect to `x_i` of the matrix of the
differential. -/
noncomputable def derivativeOfD (M : GradedFactorization ι n w wt) (i : ι) :
    M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier where
  toFun x := coordinateDerivative M i (M.d x) - M.d (coordinateDerivative M i x)
  map_add' x y := by simp only [map_add]; abel
  map_smul' p x := by
    simp only [map_smul, coordinateDerivative_smul, map_add, RingHom.id_apply, smul_sub]
    abel

/-- Multiplication by a partial derivative of the potential is homotopic to zero on every graded
factorization `M`, by the homotopy whose matrix is the derivative of the matrix of the
differential. -/
theorem exists_homotopy_pderiv (M : GradedFactorization ι n w wt) (i : ι) :
    ∃ h : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier,
      IsGradedMap M.basis M.parity M.deg M.basis M.parity M.deg h 1 (n + 1 - wt i) wt ∧
        pderiv i w • LinearMap.id = h ∘ₗ M.d + M.d ∘ₗ h := by
  refine ⟨derivativeOfD M i, fun g h => ?_, LinearMap.ext fun x => ?_⟩
  · have e : M.basis.repr (derivativeOfD M i (M.basis g)) h
        = pderiv i (M.basis.repr (M.d (M.basis g)) h) := by
      show M.basis.repr (coordinateDerivative M i (M.d (M.basis g))
        - M.d (coordinateDerivative M i (M.basis g))) h = _
      rw [coordinateDerivative_basis, map_zero, sub_zero, repr_coordinateDerivative]
    rw [e]
    refine ⟨fun hne => by rw [(M.d_graded g h).1 hne, map_zero], ?_⟩
    exact (M.d_graded g h).2.pderiv (by ring)
  · show pderiv i w • x = (coordinateDerivative M i (M.d (M.d x))
        - M.d (coordinateDerivative M i (M.d x))) + M.d (coordinateDerivative M i (M.d x)
          - M.d (coordinateDerivative M i x))
    rw [map_sub, M.d_sq, M.d_sq, coordinateDerivative_smul]
    abel

/-- The basis elements of a given parity. -/
abbrev Part (M : GradedFactorization ι n w wt) (ε : ZMod 2) : Type :=
  {g // M.parity g = ε}

/-- The basis elements of parity `ε` are linearly independent. -/
theorem linearIndependent_part (M : GradedFactorization ι n w wt) (ε : ZMod 2) :
    LinearIndependent (MvPolynomial ι ℚ) fun g : Part M ε => M.basis g.1 :=
  M.basis.linearIndependent.comp _ Subtype.val_injective

/-- When the potential is not zero, the differential embeds the part of parity `ε` into the part of
parity `ε + 1`, so there are at least as many basis elements of parity `ε + 1`. -/
theorem mk_part_le (M : GradedFactorization ι n w wt) (hw : w ≠ 0) (ε : ZMod 2) :
    Cardinal.mk (Part M ε) ≤ Cardinal.mk (Part M (ε + 1)) := by
  let S (ε : ZMod 2) := Submodule.span (MvPolynomial ι ℚ)
    (Set.range fun g : Part M ε => M.basis g.1)
  have hd : ∀ x ∈ S ε, M.d x ∈ S (ε + 1) := by
    refine fun x hx => Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => ?_)
      (fun p x _ hx => ?_) hx
    · rintro _ ⟨g, rfl⟩
      refine Submodule.span_mono ?_ (M.basis.mem_span_repr_support (M.d (M.basis g.1)))
      rintro _ ⟨h, hh, rfl⟩
      refine ⟨⟨h, ?_⟩, rfl⟩
      by_contra hne
      exact Finsupp.mem_support_iff.1 hh ((M.d_graded g.1 h).1 (g.2.symm ▸ hne))
    · rw [map_add]
      exact add_mem hx hy
    · rw [map_smul]
      exact Submodule.smul_mem _ _ hx
  have inj : Function.Injective (M.d.restrict hd) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_
    have h0 : M.d x.1 = 0 := congrArg Subtype.val hx
    have h1 : w • x.1 = 0 := by rw [← M.d_sq, h0, map_zero]
    refine M.basis.repr.injective (Finsupp.ext fun g => ?_)
    have h2 := DFunLike.congr_fun (congrArg M.basis.repr h1) g
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero] at h2
    exact ((mul_eq_zero.1 h2).resolve_left hw).trans (by simp)
  rw [(Module.Basis.span (linearIndependent_part M ε)).mk_eq_rank'',
    (Module.Basis.span (linearIndependent_part M (ε + 1))).mk_eq_rank'']
  exact LinearMap.rank_le_of_injective _ inj

/-- When the potential is not zero, the free modules `M⁰` and `M¹` of a graded factorization have
the same rank. -/
theorem nonempty_even_equiv_odd (M : GradedFactorization ι n w wt) (hw : w ≠ 0) :
    Nonempty ({g // M.parity g = 0} ≃ {g // M.parity g = 1}) :=
  Cardinal.eq.1 ((mk_part_le M hw 0).antisymm (mk_part_le M hw 1))

end Checks.MatrixFactorization

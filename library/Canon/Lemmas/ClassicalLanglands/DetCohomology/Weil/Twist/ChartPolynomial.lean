import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Chart
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# A chart over the polynomials in its coordinate

The functions on a chart are a free module of finite rank over the polynomials in the coordinate.

## Main statements

* `DetCohomology.Weil.Chart.free_finite_polynomial`.
-/

open Module Polynomial

universe u

noncomputable section

namespace DetCohomology.Weil

variable {R P : Type u} [CommRing R] [CommRing P] [Algebra R P]

variable {u : Pˣ} (C : Chart R u)

/-- The polynomials in the coordinate act on the functions on the chart. -/
abbrev Chart.algebraPolynomial : Algebra R[X] C.ring :=
  (aeval (R := R) (⟨(u : P), C.coe_mem⟩ : C.ring)).toRingHom.toAlgebra

/-- The functions on a chart are free of finite rank over the polynomials in the coordinate. -/
theorem Chart.free_finite_polynomial :
    letI := C.algebraPolynomial
    Module.Free R[X] C.ring ∧ Module.Finite R[X] C.ring := by
  classical
  let _ := C.algebraPolynomial
  let v : Fin C.rank → C.ring := fun i ↦ ⟨C.basis (i, 0), C.basis_mem le_rfl i⟩
  let Φ : (Fin C.rank → R[X]) →ₗ[R[X]] C.ring := Fintype.linearCombination R[X] v
  let back : P →ₗ[R] Fin C.rank → R[X] :=
    C.basis.constr ℕ fun x ↦ if 0 ≤ x.2 then Pi.single x.1 (X ^ x.2.toNat) else 0
  have hΦ : ∀ (i : Fin C.rank) (l : ℕ),
      (Φ (Pi.single i (X ^ l)) : P) = C.basis (i, (l : ℤ)) := fun i l ↦ by
    rw [Fintype.linearCombination_apply_single]
    change ((aeval (R := R) (⟨(u : P), C.coe_mem⟩ : C.ring) (X ^ l) : C.ring) : P) *
      C.basis (i, 0) = _
    rw [aeval_X_pow, SubmonoidClass.coe_pow, C.basis_apply i l, zpow_natCast,
      Units.val_pow_eq_pow_val]
  let Φ' : (Fin C.rank → R[X]) →ₗ[R] P :=
    { toFun := fun f ↦ Φ f
      map_add' := fun f g ↦ by rw [map_add, AddMemClass.coe_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← algebraMap_smul R[X] c f, map_smul]
        change ((aeval (R := R) (⟨(u : P), C.coe_mem⟩ : C.ring) (algebraMap R R[X] c) : C.ring) :
          P) * (Φ f : P) = _
        rw [AlgHom.commutes, Algebra.smul_def]
        rfl }
  have hleft : back.comp Φ' = LinearMap.id := by
    refine (Pi.basis fun _ : Fin C.rank ↦ Polynomial.basisMonomials R).ext fun ⟨i, l⟩ ↦ ?_
    rw [Pi.basis_apply, Polynomial.coe_basisMonomials]
    simp only [← X_pow_eq_monomial, LinearMap.comp_apply, LinearMap.id_apply]
    change back (Φ (Pi.single i (X ^ l)) : P) = _
    rw [hΦ, Basis.constr_basis, if_pos (Int.natCast_nonneg l), Int.toNat_natCast]
  have hright : ∀ p ∈ C.ring, Φ' (back p) = p := fun p hp ↦ by
    conv_rhs => rw [← C.basis.linearCombination_repr p, Finsupp.linearCombination_apply]
    rw [Basis.constr_apply, map_finsuppSum]
    refine Finset.sum_congr rfl fun ⟨i, l⟩ hx ↦ ?_
    have hl : 0 ≤ l := by
      by_contra h
      exact Finsupp.mem_support_iff.1 hx ((C.mem_iff p).1 hp i l (not_le.1 h))
    lift l to ℕ using hl
    dsimp only
    rw [map_smul, if_pos (Int.natCast_nonneg l), Int.toNat_natCast]
    exact congrArg _ (hΦ i l)
  have hbij : Function.Bijective Φ :=
    ⟨fun f g h ↦ (LinearMap.congr_fun hleft f).symm.trans
      ((congrArg back (congrArg Subtype.val h)).trans (LinearMap.congr_fun hleft g)),
      fun p ↦ ⟨back p, Subtype.ext (hright p p.2)⟩⟩
  let e := LinearEquiv.ofBijective Φ hbij
  exact ⟨Module.Free.of_equiv e, Module.Finite.equiv e⟩

end DetCohomology.Weil

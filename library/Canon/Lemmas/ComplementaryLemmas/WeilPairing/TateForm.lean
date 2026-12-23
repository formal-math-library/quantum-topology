import Canon.Lemmas.ComplementaryLemmas.WeilPairing.NeronSeveri
import Canon.Lemmas.ComplementaryLemmas.WeilPairing.Nondegenerate

/-!
# The form on the Tate module given by a line bundle

## Main definitions and results

* `ComplementaryLemmas.WeilPairing.tateForm`: the pairing `(x, y) ↦ ⟨x, φ_c(y)⟩` of `T_f A` given by
  `c ∈ NS(A)`.
* `ComplementaryLemmas.WeilPairing.polarizationForm_tmul_tmul`: it is the polarization form of `c` on
  `T_f A`.
* `ComplementaryLemmas.WeilPairing.tateForm_self`: it is alternating.
-/

universe u

open CategoryTheory MonObj AlgebraicGeometry
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.WeilPairing

variable {K : Type u} [Field K] {A : IsogenyCategory K ℚ} (N : NeronSeveri A) (c : N.carrier)
  {x x' y y' : adelicTateModule A.toOver}

/-- The pairing `(x, y) ↦ ⟨x, φ_c(y)⟩` of `T_f A` given by `c ∈ NS(A)`. -/
def tateForm : adelicTateModule A.toOver →* adelicTateModule A.toOver →*
    rootsOfUnityLimit (AlgebraicClosure K) :=
  (tatePairing N.isDual N.isTensorLaw).compl₂
    (adelicTateModule.map (IsMonHom.monoidHom (N.toHom c).hom (geometricPointOver K)))

theorem tateForm_apply (n : ℕ+) : (tateForm N c x y).1 n =
    dualValue N.isDual N.isTensorLaw (y := y.1 n ≫ (N.toHom c).hom)
      (adelicTateModule_pow_eq_one x n) (by
        rw [← pow_comp, adelicTateModule_pow_eq_one, one_comp]) :=
  rfl

/-- The pairing of the components of order `n` depends on them only. -/
theorem tateForm_congr {n : ℕ+} (hx : x.1 n = x'.1 n) (hy : y.1 n = y'.1 n) :
    (tateForm N c x y).1 n = (tateForm N c x' y').1 n := by
  rw [tateForm_apply, tateForm_apply]
  exact dualValue_congr N.isDual N.isTensorLaw hx (congrArg (· ≫ (N.toHom c).hom) hy) rfl _ _ _ _

theorem polarizationForm_tmul_tmul (e : N.WeilPairing) :
    N.polarizationForm e (1 ⊗ₜ c) (1 ⊗ₜ .ofMul x) (1 ⊗ₜ .ofMul y) =
      1 ⊗ₜ .ofMul (tateForm N c x y) := by
  rw [polarizationForm_tmul, one_smul]
  refine (rationalPairing_tmul_tmul _ _ 1 1 x (adelicTateModule.map
    (IsMonHom.monoidHom (N.toHom c).hom (geometricPointOver K)) y)).trans ?_
  rw [_root_.one_mul]
  rfl

variable (x) in
/-- The pairing is alternating. -/
theorem tateForm_self : tateForm N c x x = 1 :=
  eq_one_of_tmul_eq_zero ((polarizationForm_tmul_tmul N c default).symm.trans
    (isAlt_polarizationForm N default _ _))

end ComplementaryLemmas.WeilPairing

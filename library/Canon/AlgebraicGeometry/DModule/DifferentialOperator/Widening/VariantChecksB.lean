import Canon.Algebra.Lie.UniversalEnveloping.PBW
import Canon.AlgebraicGeometry.DModule.LambdaModule
import Canon.AlgebraicGeometry.DModule.DifferentialOperator
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Algebra.Polynomial.Derivation

noncomputable section

namespace AlgebraicGeometry.IndAffine

variable (k : Type*) {R : Type*} [CommRing k] [CommRing R] [Algebra k R] {ι : Type*}
  (J : ι → Ideal R) (M : Type*) [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

/-- Not the library's main version. The global sections `Γ(X, M) = lim→ Γ(Y_i, M(Y_i))` of an
`O^!`-module `M` on the ind-affine ind-scheme `X = lim→ Spec(R/J_i)`, without the directedness
argument: the supremum of the parts `M(Y_i)` killed by `J_i`. -/
def globalSectionsOld : Submodule R M := ⨆ i, Submodule.torsionBySet R M (J i)

/-- Not the library's main version. Definition of `Der(O_X, M) = lim→ Der(O_{Y_i}, M(Y_i))`, without the
directedness argument: the supremum of the `derivationsOn`. -/
def derivationsOld : Submodule R (Derivation k R M) := ⨆ i, derivationsOn k J M i

end AlgebraicGeometry.IndAffine

namespace DifferentialOperatorVariantChecks

open CategoryTheory Limits MonoidalCategory TensorProduct Polynomial AlgebraicGeometry

/-- As it stood:
The formal disc at `0`: closed subschemes `Spec ℚ[X]/(X^{n+1})`. -/
abbrev disc : ℕ → Ideal ℚ[X] := fun n => Ideal.span {X ^ (n + 1)}

/-- As it stood:
The reduced point `Spec ℚ[X]/(X)` as a one-piece ind-scheme. -/
abbrev point : Unit → Ideal ℚ[X] := fun _ => Ideal.span {X}

/-- As it stood:
`d/dX|₀ : ℚ[X] → ℚ[X]/(X)`, `f ↦ f'(0)`. -/
def dAtZero : Derivation ℚ ℚ[X] (ℚ[X] ⧸ Ideal.span {(X : ℚ[X])}) :=
  (Submodule.mkQ (Ideal.span {(X : ℚ[X])})).compDer Polynomial.derivative'

/-- As it stood:
`dAtZero f` is the class of `f'`. -/
lemma dAtZero_apply (f : ℚ[X]) :
    dAtZero f = Submodule.mkQ (Ideal.span {(X : ℚ[X])}) (derivative f) := rfl

/-- As it stood:
A multiple of `X` kills `ℚ[X]/(X)`. -/
lemma smul_quot_eq_zero {b : ℚ[X]} (hb : X ∣ b) (y : ℚ[X] ⧸ Ideal.span {(X : ℚ[X])}) :
    b • y = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
  rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul,
    Ideal.mem_span_singleton]
  exact dvd_mul_of_dvd_left hb z

/-- As it stood:
On the formal disc, every element of `ℚ[X]/(X²)` is a global section (it is killed by `X²`). -/
theorem globalSections_disc_quotient_old :
    IndAffine.globalSectionsOld disc (ℚ[X] ⧸ disc 1) = ⊤ := by
  refine eq_top_iff.2 fun x _ => Submodule.mem_iSup_of_mem 1 ?_
  refine (Submodule.mem_torsionBySet_iff _ _).2 fun ⟨a, ha⟩ => ?_
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
  exact Ideal.mul_mem_right z _ (Ideal.mul_mem_left _ c (Ideal.subset_span rfl))

/-- As it stood:
`O_X = ℚ[X]` itself is not an `O^!`-module on the formal disc: it has no global sections. -/
theorem globalSections_disc_polynomial_old : IndAffine.globalSectionsOld disc ℚ[X] = ⊥ := by
  refine le_bot_iff.1 (iSup_le fun i x hx => ?_)
  have h := (Submodule.mem_torsionBySet_iff _ _).1 hx ⟨X ^ (i + 1), Ideal.subset_span rfl⟩
  rw [smul_eq_mul] at h
  exact (Submodule.mem_bot _).2 ((mul_eq_zero.1 h).resolve_left (pow_ne_zero _ X_ne_zero))

/-- As it stood:
The tangent vector `d/dX|₀` is a derivation of `O_X` into the skyscraper `ℚ[X]/(X)` on the
formal disc (it factors through `ℚ[X]/(X²)`). -/
theorem dAtZero_mem_derivations_disc_old :
    dAtZero ∈ IndAffine.derivationsOld ℚ disc (ℚ[X] ⧸ Ideal.span {(X : ℚ[X])}) := by
  refine Submodule.mem_iSup_of_mem (1 : ℕ)
    ((IndAffine.mem_derivationsOn _ _ _).2 ⟨fun a => ?_, fun a ha => ?_⟩)
  · refine (Submodule.mem_torsionBySet_iff _ _).2 fun ⟨b, hb⟩ => smul_quot_eq_zero ?_ _
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    exact Dvd.dvd.mul_left (dvd_pow_self X (by norm_num)) c
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [dAtZero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton,
      X_dvd_iff, coeff_derivative, coeff_mul_X_pow']
    simp

/-- As it stood:
On the reduced point `Spec ℚ[X]/(X)`, `d/dX|₀` is not a derivation of `O_X = ℚ`: it does not
kill `X`, so does not factor through `ℚ[X]/(X)`. -/
theorem dAtZero_not_mem_derivations_point_old :
    dAtZero ∉ IndAffine.derivationsOld ℚ point (ℚ[X] ⧸ Ideal.span {(X : ℚ[X])}) := by
  intro h
  rw [IndAffine.derivationsOld, iSup_unique] at h
  have h3 := ((IndAffine.mem_derivationsOn _ _ _).1 h).2 X (Ideal.subset_span rfl)
  rw [dAtZero_apply, derivative_X, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Ideal.mem_span_singleton, X_dvd_iff, coeff_one_zero] at h3
  exact one_ne_zero h3

end DifferentialOperatorVariantChecks

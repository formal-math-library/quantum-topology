/-
The nilpotent cone of a linear algebraic group.
-/
import Canon.ClassicalLanglands.NilpotentCone
import Canon.Lemmas.AlgebraicGroup.GeneralLinearHopf
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Exponential
import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup
import Mathlib.RingTheory.Finiteness.Nilpotent

/-!
# The nilpotent cone of a linear algebraic group

A tangent vector at the unit of an affine group extends to a left-invariant derivation of the
functions. It lies in the nilpotent cone if and only if a power of this derivation kills each
function. By the Leibniz rule it is enough that this holds for generators, and so the nilpotent cone
of a closed subgroup of `GL_n` consists of the tangent vectors with nilpotent matrices.

## Main results

* `HopfAlgebra.NilpotentTangent.mem_nilpotentCone_iff_functions`: the criterion on functions.
* `HopfAlgebra.NilpotentTangent.mem_nilpotentCone_iff_of_surjective`: closed subgroups of `GL_n`.
* `HopfAlgebra.NilpotentTangent.mem_nilpotentCone_specialLinear_iff`: the groups `SL_n`.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

universe u v

namespace HopfAlgebra.NilpotentTangent

section Derivation

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (D : Derivation k A A)

/-- What a power of a derivation kills, higher powers kill. -/
theorem iterate_eq_zero_of_le {n m : ℕ} (h : n ≤ m) {a : A} (ha : D^[n] a = 0) : D^[m] a = 0 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Function.iterate_add_apply, ha, iterate_map_zero]

/-- The subalgebra of the elements that a power of a derivation kills. -/
def nilSubalgebra : Subalgebra k A where
  carrier := {a | ∃ n : ℕ, D^[n] a = 0}
  mul_mem' := fun ⟨n, hn⟩ ⟨m, hm⟩ => ⟨n + m, by
    rw [D.iterate_apply_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    rcases le_or_gt n ij.1 with h | h
    · rw [iterate_eq_zero_of_le D h hn, zero_mul, smul_zero]
    · have := Finset.mem_antidiagonal.1 hij
      rw [iterate_eq_zero_of_le D (by omega) hm, mul_zero, smul_zero]⟩
  add_mem' := fun ⟨n, hn⟩ ⟨m, hm⟩ => ⟨n + m, by
    rw [iterate_map_add, iterate_eq_zero_of_le D (n.le_add_right m) hn,
      iterate_eq_zero_of_le D (m.le_add_left n) hm, add_zero]⟩
  algebraMap_mem' r := ⟨1, D.map_algebraMap r⟩

end Derivation

section Comatrix

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] {n : ℕ}
  {c : Fin n → Fin n → H}

/-- The matrix of the values of a tangent vector at a matrix of functions. -/
def valueMatrix (c : Fin n → Fin n → H) (ξ : PointDerivation k H) : Matrix (Fin n) (Fin n) k :=
  .of fun i j => PointDerivation.toForm k H ξ (c i j)

/-- The powers of the invariant derivation on a matrix of coefficients. -/
theorem iterate_comatrix (hc : FDComod.IsComatrix (k := k) c) (ξ : PointDerivation k H) (m : ℕ)
    (i j : Fin n) : (invariantDerivation k H ξ)^[m] (c i j) =
      ∑ l, (valueMatrix c ξ ^ m) l j • c i l := by
  have h (i j) : invariantDerivation k H ξ (c i j) = ∑ l, valueMatrix c ξ l j • c i l := by
    change TensorProduct.rid k H
      ((PointDerivation.toForm k H ξ).lTensor H (comul (R := k) (c i j))) = _
    simp [hc.1, valueMatrix]
  induction m with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_sum, pow_succ']
    simp only [Derivation.map_smul, h, Finset.smul_sum, smul_smul, Matrix.mul_apply,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

/-- A tangent vector acts on a representation by its matrix. -/
theorem isNilpotent_differential_iff {M : FDComod k H} (b : Module.Basis (Fin n) k M)
    (h : ∀ j, M.coact (b j) = ∑ i, b i ⊗ₜ[k] c i j) (ξ : PointDerivation k H) :
    IsNilpotent (PointDerivation.differential M ξ) ↔ IsNilpotent (valueMatrix c ξ) := by
  have hM : LinearMap.toMatrixAlgEquiv b (PointDerivation.differential M ξ) = valueMatrix c ξ := by
    ext i j
    rw [LinearMap.toMatrixAlgEquiv_apply, PointDerivation.differential_apply, h]
    simp [valueMatrix, Finsupp.single_apply]
  rw [← hM]
  exact (IsNilpotent.map_iff (LinearMap.toMatrixAlgEquiv b).injective).symm

/-- The values of an element of the nilpotent cone at a matrix of coefficients form a nilpotent
matrix. -/
theorem isNilpotent_valueMatrix (hc : FDComod.IsComatrix (k := k) c) {ξ : PointDerivation k H}
    (h : ξ ∈ nilpotentCone k H) : IsNilpotent (valueMatrix c ξ) :=
  (isNilpotent_differential_iff (M := FDComod.ofMatrix c hc) (Pi.basisFun k (Fin n))
    (fun j => by simp [FDComod.matrixCoact_single]) ξ).1 (h _)

/-- An element of the Lie algebra is in the nilpotent cone if and only if each function is killed by
a power of the invariant derivation. -/
theorem mem_nilpotentCone_iff_functions {ξ : PointDerivation k H} :
    ξ ∈ nilpotentCone k H ↔ ∀ f : H, ∃ n : ℕ, (invariantDerivation k H ξ)^[n] f = 0 := by
  refine ⟨fun h f => ?_, fun h M => ?_⟩
  · obtain ⟨V, hf, _, hV⟩ := (RightComodule.self k H).exists_finite_stable f
    obtain ⟨n, c, hc, hle⟩ := exists_comatrix_of_isStable hV
    obtain ⟨m, hm⟩ := isNilpotent_valueMatrix hc h
    refine ⟨m, ?_⟩
    rw [← Derivation.coeFn_coe, ← Module.End.pow_apply]
    refine (hle.trans (Submodule.span_le.2 ?_) : V ≤ LinearMap.ker _) hf
    rintro _ ⟨⟨i, j⟩, rfl⟩
    refine (Module.End.pow_apply _ _ _).trans ((iterate_comatrix hc ξ m i j).trans ?_)
    simp [hm]
  · let b := Module.finBasis k M
    have hc := FDComod.isComatrix_coeff M b
    refine (isNilpotent_differential_iff b (FDComod.coact_basis M b) ξ).2 ?_
    choose N hN using fun p : Fin _ × Fin _ => h (FDComod.coeff M b p.1 p.2)
    refine ⟨Finset.univ.sup N, Matrix.ext fun i j => ?_⟩
    have h0 := iterate_comatrix hc ξ (Finset.univ.sup N) i j
    rw [iterate_eq_zero_of_le _ (Finset.le_sup (f := N) (Finset.mem_univ (i, j))) (hN _)] at h0
    simpa [hc.2] using (congrArg (counit (R := k)) h0).symm

end Comatrix

section Linear

open Module.GeneralLinearBasis GeneralLinearQuotient

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ}

/-- The nilpotent cone of a closed subgroup of `GL_n` consists of the tangent vectors with a
nilpotent matrix. -/
theorem mem_nilpotentCone_iff_of_surjective {φ : CoordRing k n →ₐc[k] H}
    (hφ : Function.Surjective φ) {ξ : PointDerivation k H} :
    ξ ∈ nilpotentCone k H ↔ IsNilpotent (valueMatrix (fun i j => φ (entry k n i j)) ξ) := by
  have hc : FDComod.IsComatrix (k := k) fun i j => φ (entry k n i j) :=
    ⟨fun i j => by
      rw [← CoalgHomClass.map_comp_comul_apply, comul_entry, map_sum]
      simp, fun i j => by rw [CoalgHomClass.counit_comp_apply, counit_entry]⟩
  refine ⟨isNilpotent_valueMatrix hc, fun h => mem_nilpotentCone_iff_functions.2 fun f => ?_⟩
  let S := nilSubalgebra (invariantDerivation k H ξ)
  have hS {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
      (h : IsNilpotent (valueMatrix c ξ)) (i j : Fin n) : c i j ∈ S := by
    obtain ⟨m, hm⟩ := h
    exact ⟨m, (iterate_comatrix hc ξ m i j).trans (by simp [hm])⟩
  have h' : IsNilpotent (valueMatrix (fun i j => antipode k (φ (entry k n j i))) ξ) := by
    rw [show valueMatrix (fun i j => antipode k (φ (entry k n j i))) ξ =
      -(valueMatrix (fun i j => φ (entry k n i j)) ξ).transpose from
        Matrix.ext fun i j => PointDerivation.toForm_antipode ξ _]
    exact (Matrix.isNilpotent_transpose_iff.2 h).neg
  let U : (Matrix (Fin n) (Fin n) S)ˣ :=
    { val := .of fun i j => ⟨_, hS hc h i j⟩
      inv := .of fun i j => ⟨_, hS hc.transpose_antipode h' j i⟩
      val_inv := Matrix.ext fun i j => Subtype.ext <| by
        simp [Matrix.mul_apply, Matrix.one_apply, hc.sum_mul_antipode, apply_ite Subtype.val]
      inv_val := Matrix.ext fun i j => Subtype.ext <| by
        simp [Matrix.mul_apply, Matrix.one_apply, hc.sum_antipode_mul, apply_ite Subtype.val] }
  obtain ⟨a, rfl⟩ := hφ f
  have hU : S.val.comp ((points k n S).symm U) = φ := GeneralLinearQuotient.algHom_ext fun i j =>
    congrArg (fun V : (Matrix (Fin n) (Fin n) S)ˣ => (V.1 i j : H))
      ((points k n S).apply_symm_apply U)
  exact (DFunLike.congr_fun hU a) ▸ ((points k n S).symm U a).2

/-- The nilpotent cone of `SL_n` consists of the tangent vectors with a nilpotent matrix. -/
theorem mem_nilpotentCone_specialLinear_iff
    {ξ : PointDerivation k (SpecialLinearFunctions k n)} :
    ξ ∈ nilpotentCone k (SpecialLinearFunctions k n) ↔
      IsNilpotent (valueMatrix (SpecialLinearFunctions.entry k n) ξ) := by
  have htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n =>
      SpecialLinearFunctions.entry k n p.1 p.2) = ⊤ := by
    rw [show (fun p : Fin n × Fin n => SpecialLinearFunctions.entry k n p.1 p.2) =
      SpecialLinearFunctions.mk k n ∘ MvPolynomial.X from rfl, Set.range_comp, ← AlgHom.map_adjoin,
      MvPolynomial.adjoin_range_X, Algebra.map_top, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective k _
  obtain ⟨φ, hφ, h⟩ := exists_bialgHom_entry_eq (k := k) (c := SpecialLinearFunctions.entry k n)
    ⟨SpecialLinearFunctions.comulAlg_entry k n, fun i j =>
      (SpecialLinearFunctions.counitAlg_entry k n i j).trans Matrix.one_apply⟩ htop
  rw [mem_nilpotentCone_iff_of_surjective hφ, show (fun i j => φ (entry k n i j)) = _ from
    funext₂ h]

end Linear

end HopfAlgebra.NilpotentTangent

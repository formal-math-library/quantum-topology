import Canon.AlgebraicGeometry.IndCoh.KoszulDuality
import Canon.Lemmas.ComplementaryLemmas.KoszulDuality.QuasiIso
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# Restriction to a point respects quasi-isomorphisms

The restriction of DG modules from a derived zero locus to a point is the tensor product with a
finite free exterior algebra, so it takes quasi-isomorphisms to quasi-isomorphisms.
-/

universe u v w w'

open TensorProduct AlgebraicGeometry.QuasiSmooth

namespace ComplementaryLemmas.KoszulDuality

section Exterior

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The parity automorphism is multiplication by a sign in each degree. -/
theorem involute_eq_smul {p : ℕ} {s : ExteriorAlgebra R M} (hs : s ∈ ⋀[R]^p M) :
    CliffordAlgebra.involute s = (-1 : R) ^ p • s := by
  induction p generalizing s with
  | zero =>
    rw [ExteriorAlgebra.exteriorPower, pow_zero] at hs
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hs
    rw [pow_zero, one_smul, AlgHom.commutes]
  | succ p ih =>
    rw [ExteriorAlgebra.exteriorPower, pow_succ'] at hs
    induction hs using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      obtain ⟨m, rfl⟩ := ha
      rw [map_mul, ih hb, ExteriorAlgebra.ι, CliffordAlgebra.involute_ι, pow_succ', neg_one_mul,
        neg_smul, neg_mul, mul_smul_comm]
    | add x _ y _ hx hy => rw [map_add, hx, hy, smul_add]

/-- The exterior powers of a free module of finite rank are zero in degrees above the rank. -/
theorem exteriorPower_eq_bot {σ : Type*} [Fintype σ] {p : ℕ} (hp : Fintype.card σ < p) :
    ⋀[R]^p (σ → R) = ⊥ := by
  classical
  let : LinearOrder σ := LinearOrder.lift' _ (Fintype.equivFin σ).injective
  have : IsEmpty (Set.powersetCard σ p) := ⟨fun s => (Finset.card_le_univ s.1).not_gt (by
    rw [s.2]; exact hp)⟩
  have := ((Pi.basisFun R σ).exteriorPower p).repr.toEquiv.subsingleton
  exact (Submodule.subsingleton_iff_eq_bot).1 this

variable (R) in
/-- The exterior algebra of a free module of finite rank is free. -/
theorem free_exteriorAlgebra (σ : Type*) [Finite σ] :
    Module.Free R (ExteriorAlgebra R (σ → R)) := by
  classical
  have := Fintype.ofFinite σ
  let : LinearOrder σ := LinearOrder.lift' _ (Fintype.equivFin σ).injective
  exact .of_basis (Pi.basisFun R σ).ExteriorAlgebra

end Exterior

variable {k : Type u} [CommRing k] {σ τ : Type v} [Fintype σ] [Fintype τ]
  {f : τ → MvPolynomial σ k} (P : RelativePointRestriction f) {M : Type w} [AddCommGroup M]
  [Module k M] [Module (MvPolynomial σ k) M] [IsScalarTower k (MvPolynomial σ k) M]
  (A : KoszulModule (Fintype.linearCombination (MvPolynomial σ k) f) M)

/-- The differential of the restriction to a point is that of the module up to sign and terms of
higher degree in the exterior algebra. -/
theorem restrict_d_tmul_sub_mem (p : ℕ) (s : ExteriorAlgebra k (σ → k)) (hs : s ∈ ⋀[k]^p (σ → k))
    (u : M) : (A.restrict P).d (s ⊗ₜ u) - s ⊗ₜ ((-1 : k) ^ p • A.d.restrictScalars k) u ∈
      degreesGE M (fun p : ℕ => ⋀[k]^p (σ → k)) (p + 1) := by
  rw [KoszulModule.restrict, KoszulModule.restrictD_tmul, involute_eq_smul hs, LinearMap.smul_apply,
    tmul_smul, smul_tmul', LinearMap.restrictScalars_apply, add_sub_cancel_left]
  refine sum_mem fun i _ => tmul_mem_degreesGE le_rfl ?_ _
  rw [ExteriorAlgebra.exteriorPower, pow_succ']
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) hs

variable {A} {M' : Type w'} [AddCommGroup M'] [Module k M'] [Module (MvPolynomial σ k) M']
  [IsScalarTower k (MvPolynomial σ k) M']
  {A' : KoszulModule (Fintype.linearCombination (MvPolynomial σ k) f) M'}

/-- **Restriction to a point takes quasi-isomorphisms to quasi-isomorphisms.** -/
theorem isQuasiIso_restrictMap (φ : A.Hom A') (h : IsQuasiIso A.d A'.d φ.toLinearMap) :
    IsQuasiIso (A.restrict P).d (A'.restrict P).d (KoszulModule.restrictMap P φ).toLinearMap := by
  have := free_exteriorAlgebra k σ
  have hd (p : ℕ) : ((-1 : k) ^ p • A.d.restrictScalars k) ∘ₗ
      ((-1 : k) ^ p • A.d.restrictScalars k) = 0 := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, ← LinearMap.restrictScalars_comp, A.d_comp_d,
      LinearMap.restrictScalars_zero, smul_zero, smul_zero]
  have hd' (p : ℕ) : ((-1 : k) ^ p • A'.d.restrictScalars k) ∘ₗ
      ((-1 : k) ^ p • A'.d.restrictScalars k) = 0 := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, ← LinearMap.restrictScalars_comp, A'.d_comp_d,
      LinearMap.restrictScalars_zero, smul_zero, smul_zero]
  have hφ (p : ℕ) : φ.toLinearMap.restrictScalars k ∘ₗ ((-1 : k) ^ p • A.d.restrictScalars k) =
      ((-1 : k) ^ p • A'.d.restrictScalars k) ∘ₗ φ.toLinearMap.restrictScalars k := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, ← LinearMap.restrictScalars_comp, φ.comp_d,
      LinearMap.restrictScalars_comp]
  refine isQuasiIso_of_forall fun x y hx hxy => ?_
  obtain ⟨u, v, hu, hv⟩ := exists_mem_degreesGE_of_isQuasiIso (𝒮 := fun p : ℕ => ⋀[k]^p (σ → k))
    (DirectSum.Decomposition.isInternal _) hd hd' hφ
    (fun p => (h.restrictScalars k).smul (isUnit_one.neg.pow p))
    (A.restrict P).d_comp_d (A'.restrict P).d_comp_d (KoszulModule.restrictMap P φ).comp_d
    (restrict_d_tmul_sub_mem P A) (restrict_d_tmul_sub_mem P A') hx hxy (Fintype.card σ + 1)
  have h₁ (q : ℕ) (hq : Fintype.card σ + 1 ≤ q) : ⋀[k]^q (σ → k) = ⊥ := exteriorPower_eq_bot hq
  rw [degreesGE_eq_bot h₁] at hu hv
  exact ⟨u, v, hu, hv⟩

end ComplementaryLemmas.KoszulDuality

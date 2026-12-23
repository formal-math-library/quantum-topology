import Canon.Lemmas.ClassicalLanglands.DetCohomology.Lattice.Kernel
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Curve
import Mathlib.RingTheory.PicardGroup

/-!
# Line bundles on a curve over an affine base, on two charts

A line bundle on a two-chart curve over `R` is a pair of invertible modules on the charts
identified on the overlap. Its two-term complex is perfect: some finitely generated free module
makes it surjective, the kernel is then finite projective, and a high twist does this by itself.
-/

open Polynomial
open scoped TensorProduct
open ClassicalLanglands.DetCohomology.Lattice (IsChart)

universe u

namespace ClassicalLanglands.Picard

/-- A finite projective module over a free algebra is projective over the base. -/
theorem projective_trans {S B P : Type*} [CommRing S] [CommRing B] [Algebra S B] [Module.Free S B]
    [AddCommGroup P] [Module B P] [Module S P] [IsScalarTower S B P] [Module.Projective B P] :
    Module.Projective S P := by
  obtain ⟨σ, hσ⟩ := Module.projective_def'.1 (‹_› : Module.Projective B P)
  exact Module.Projective.of_split (σ.restrictScalars S)
    ((Finsupp.linearCombination B (id : P → P)).restrictScalars S)
    (LinearMap.ext fun x ↦ LinearMap.congr_fun hσ x)

namespace TwoChartCurve

variable {k : Type u} [Field k] (C : TwoChartCurve k) (R : Type u) [CommRing R] [Algebra k R]

/-- A line bundle on a two-chart curve over `R`. -/
structure Bundle where
  /-- The sections over the first chart. -/
  M₀ : Type u
  /-- The sections over the second chart. -/
  M₁ : Type u
  /-- The sections over the overlap. -/
  M : Type u
  [addCommGroup₀ : AddCommGroup M₀]
  [addCommGroup₁ : AddCommGroup M₁]
  [addCommGroup : AddCommGroup M]
  [moduleChart₀ : Module (R ⊗[k] C.A₀) M₀]
  [moduleChart₁ : Module (R ⊗[k] C.A₁) M₁]
  [moduleChart : Module (R ⊗[k] C.A) M]
  [module₀ : Module R M₀]
  [module₁ : Module R M₁]
  [module : Module R M]
  [tower₀ : IsScalarTower R (R ⊗[k] C.A₀) M₀]
  [tower₁ : IsScalarTower R (R ⊗[k] C.A₁) M₁]
  [tower : IsScalarTower R (R ⊗[k] C.A) M]
  [invertible₀ : Module.Invertible (R ⊗[k] C.A₀) M₀]
  [invertible₁ : Module.Invertible (R ⊗[k] C.A₁) M₁]
  [invertible : Module.Invertible (R ⊗[k] C.A) M]
  /-- Restriction from the first chart. -/
  ι₀ : M₀ →ₗ[R] M
  /-- Restriction from the second chart. -/
  ι₁ : M₁ →ₗ[R] M
  map_smul₀ : ∀ (a : R ⊗[k] C.A₀) p, ι₀ (a • p) = C.res₀ R a • ι₀ p
  map_smul₁ : ∀ (a : R ⊗[k] C.A₁) p, ι₁ (a • p) = C.res₁ R a • ι₁ p
  injective₀ : Function.Injective ι₀
  injective₁ : Function.Injective ι₁
  exists_pow₀ : ∀ m, ∃ n : ℕ, (C.coord R : R ⊗[k] C.A) ^ n • m ∈ LinearMap.range ι₀
  exists_pow₁ : ∀ m, ∃ n : ℕ, (↑(C.coord R)⁻¹ : R ⊗[k] C.A) ^ n • m ∈ LinearMap.range ι₁

namespace Bundle

variable {C R} (L : C.Bundle R)

instance : AddCommGroup L.M₀ := L.addCommGroup₀

instance : AddCommGroup L.M₁ := L.addCommGroup₁

instance : AddCommGroup L.M := L.addCommGroup

instance : Module (R ⊗[k] C.A₀) L.M₀ := L.moduleChart₀

instance : Module (R ⊗[k] C.A₁) L.M₁ := L.moduleChart₁

instance : Module (R ⊗[k] C.A) L.M := L.moduleChart

instance : Module R L.M₀ := L.module₀

instance : Module R L.M₁ := L.module₁

instance : Module R L.M := L.module

instance : IsScalarTower R (R ⊗[k] C.A₀) L.M₀ := L.tower₀

instance : IsScalarTower R (R ⊗[k] C.A₁) L.M₁ := L.tower₁

instance : IsScalarTower R (R ⊗[k] C.A) L.M := L.tower

instance : Module.Invertible (R ⊗[k] C.A₀) L.M₀ := L.invertible₀

instance : Module.Invertible (R ⊗[k] C.A₁) L.M₁ := L.invertible₁

instance : Module.Invertible (R ⊗[k] C.A) L.M := L.invertible

/-- Multiplication by the coordinate on the sections over the overlap. -/
noncomputable def shift : L.M ≃ₗ[R] L.M where
  toFun m := (C.coord R : R ⊗[k] C.A) • m
  invFun m := (↑(C.coord R)⁻¹ : R ⊗[k] C.A) • m
  map_add' := smul_add _
  map_smul' r m := smul_comm _ r m
  left_inv m := by simp only [smul_smul, Units.inv_mul, one_smul]
  right_inv m := by simp only [smul_smul, Units.mul_inv, one_smul]

theorem shift_zpow_natCast (n : ℕ) (m : L.M) :
    (L.shift ^ (n : ℤ)) m = (C.coord R : R ⊗[k] C.A) ^ n • m := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, zpow_add, zpow_one, LinearEquiv.mul_apply, ih, pow_succ, mul_smul]
    rfl

theorem shift_symm_zpow_natCast (n : ℕ) (m : L.M) :
    (L.shift.symm ^ (n : ℤ)) m = (↑(C.coord R)⁻¹ : R ⊗[k] C.A) ^ n • m := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, zpow_add, zpow_one, LinearEquiv.mul_apply, ih, pow_succ, mul_smul]
    rfl

/-- The sections over the overlap are projective over the base. -/
theorem projective_overlap : Module.Projective R L.M :=
  projective_trans (B := R ⊗[k] C.A)

/-- The first chart of a bundle, with its polynomial structure. -/
theorem chart₀ :
    ∃ (_ : Module R[X] L.M₀) (_ : IsScalarTower R R[X] L.M₀),
      Module.Finite R[X] L.M₀ ∧ Module.Projective R[X] L.M₀ ∧ IsChart L.shift L.ι₀ := by
  let := (aeval (R := R) ((1 : R) ⊗ₜ[k] C.t)).toRingHom.toAlgebra
  obtain ⟨n, ⟨b⟩⟩ := exists_basis_aeval_tensor C.finite₀ C.transcendental₀ R
  have : Module.Free R[X] (R ⊗[k] C.A₀) := Module.Free.of_basis b
  have : Module.Finite R[X] (R ⊗[k] C.A₀) := Module.Finite.of_basis b
  let : Module R[X] L.M₀ :=
    Module.compHom L.M₀ (aeval (R := R) ((1 : R) ⊗ₜ[k] C.t)).toRingHom
  have hsmul : ∀ (f : R[X]) (p : L.M₀), f • p = aeval ((1 : R) ⊗ₜ[k] C.t) f • p := fun _ _ ↦ rfl
  have : IsScalarTower R[X] (R ⊗[k] C.A₀) L.M₀ :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R R[X] L.M₀ := IsScalarTower.of_algebraMap_smul fun r p ↦ by
    rw [hsmul, Polynomial.algebraMap_eq, aeval_C, IsScalarTower.algebraMap_smul]
  refine ⟨_, ‹_›, Module.Finite.trans (R ⊗[k] C.A₀) L.M₀,
    projective_trans (B := R ⊗[k] C.A₀), ⟨fun p ↦ ?_, L.injective₀, fun m ↦ ?_⟩⟩
  · rw [hsmul, aeval_X, L.map_smul₀, C.res₀_tmul_t]
    rfl
  · obtain ⟨n, hn⟩ := L.exists_pow₀ m
    exact ⟨n, by rwa [L.shift_zpow_natCast]⟩

/-- The second chart of a bundle, with its polynomial structure. -/
theorem chart₁ :
    ∃ (_ : Module R[X] L.M₁) (_ : IsScalarTower R R[X] L.M₁),
      Module.Finite R[X] L.M₁ ∧ Module.Projective R[X] L.M₁ ∧ IsChart L.shift.symm L.ι₁ := by
  let := (aeval (R := R) ((1 : R) ⊗ₜ[k] C.s)).toRingHom.toAlgebra
  obtain ⟨n, ⟨b⟩⟩ := exists_basis_aeval_tensor C.finite₁ C.transcendental₁ R
  have : Module.Free R[X] (R ⊗[k] C.A₁) := Module.Free.of_basis b
  have : Module.Finite R[X] (R ⊗[k] C.A₁) := Module.Finite.of_basis b
  let : Module R[X] L.M₁ :=
    Module.compHom L.M₁ (aeval (R := R) ((1 : R) ⊗ₜ[k] C.s)).toRingHom
  have hsmul : ∀ (f : R[X]) (p : L.M₁), f • p = aeval ((1 : R) ⊗ₜ[k] C.s) f • p := fun _ _ ↦ rfl
  have : IsScalarTower R[X] (R ⊗[k] C.A₁) L.M₁ :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R R[X] L.M₁ := IsScalarTower.of_algebraMap_smul fun r p ↦ by
    rw [hsmul, Polynomial.algebraMap_eq, aeval_C, IsScalarTower.algebraMap_smul]
  refine ⟨_, ‹_›, Module.Finite.trans (R ⊗[k] C.A₁) L.M₁,
    projective_trans (B := R ⊗[k] C.A₁), ⟨fun p ↦ ?_, L.injective₁, fun m ↦ ?_⟩⟩
  · rw [hsmul, aeval_X, L.map_smul₁, C.res₁_tmul_s]
    rfl
  · obtain ⟨n, hn⟩ := L.exists_pow₁ m
    exact ⟨n, by rwa [L.shift_symm_zpow_natCast]⟩

/-- The two-term Čech complex of a bundle. -/
noncomputable def cech : L.M₀ × L.M₁ →ₗ[R] L.M :=
  L.ι₀.coprod L.ι₁

/-- A finite free module makes the Čech complex surjective. -/
theorem exists_surjective_coprod :
    ∃ (n : ℕ) (ψ : (Fin n → R) →ₗ[R] L.M), Function.Surjective (L.cech.coprod ψ) := by
  obtain ⟨i, ht, hfin, -, h₀⟩ := L.chart₀
  obtain ⟨i', ht', -, -, h₁⟩ := L.chart₁
  exact DetCohomology.Lattice.exists_surjective_coprod (R := R) h₀ h₁

/-- The kernel of a surjective extension of the Čech complex by a finite projective module is
finite projective. -/
theorem finite_projective_ker {P : Type*} [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] (ψ : P →ₗ[R] L.M) (hd : Function.Surjective (L.cech.coprod ψ)) :
    Module.Finite R (LinearMap.ker (L.cech.coprod ψ)) ∧
      Module.Projective R (LinearMap.ker (L.cech.coprod ψ)) := by
  have := L.projective_overlap
  obtain ⟨i, ht, hfin, hproj, h₀⟩ := L.chart₀
  obtain ⟨i', ht', hfin', hproj', h₁⟩ := L.chart₁
  exact DetCohomology.Lattice.finite_projective_ker (R := R) h₀ h₁ ψ hd

/-- Twisting the second chart by a high power of the coordinate makes the complex surjective. -/
theorem exists_surjective_twist :
    ∃ a₀ : ℤ, ∀ a, a₀ ≤ a → Function.Surjective
      (L.ι₀.coprod ((L.shift ^ a : L.M ≃ₗ[R] L.M).toLinearMap.comp L.ι₁)) := by
  obtain ⟨i, ht, hfin, -, h₀⟩ := L.chart₀
  obtain ⟨i', ht', -, -, h₁⟩ := L.chart₁
  exact DetCohomology.Lattice.exists_surjective_twist (R := R) h₀ h₁

end Bundle

end TwoChartCurve

end ClassicalLanglands.Picard

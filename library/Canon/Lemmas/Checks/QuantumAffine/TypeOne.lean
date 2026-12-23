/-
Modules of type 1 over a quantum affine algebra and over the finite quantum group inside it.
-/
import Canon.Lemmas.QuantumAffine.AlgebraRelations
import Canon.Lemmas.QuantumAffine.WeightSpaceIndep
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.QuantumGroup.TypeOne
import Canon.QuantumGroup.QuantumAffineRepGroup
import Canon.QuantumGroup.QuantumAffineRestriction

/-!
# Weight spaces and type 1 by restriction to the finite quantum group

Chari and Pressley call a module over the quantum affine algebra of type 1 when `c^{1/2}` acts as
the identity and the module is of type 1 over the finite quantum group, that is, the direct sum of
its weight spaces. The library defines both notions on the quantum affine algebra itself.

## Main results

For a module `V` over the quantum affine algebra on which the finite quantum group acts through
`QuantumAffine.ofFinite`:

* `Checks.QuantumAffine.weightSpace_eq`: the weight spaces are those over the finite quantum group.
* `Checks.QuantumAffine.isTypeOne_iff`: type 1 is the definition of Chari and Pressley.

For every module `V`:

* `Checks.QuantumAffine.isTypeOne_iff_isInternal`: the sum of the weight spaces is direct.
* `Checks.QuantumAffine.x_smul_mem_weightSpace`: `x^±_{i,r} V_ω ⊆ V_{ω ± α_i}`.

For every finite-dimensional module of type 1:

* `Checks.QuantumAffine.TypeOneModule.h_comm`: the central elements act as the identity and the
  `h_{i,r}` commute.
-/

namespace Checks.QuantumAffine

open QuantumGroup QuantumGroup.QuantumAffine

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

section Restriction

/-- A power of a unit acts on an eigenvector by the power of the eigenvalue. -/
theorem units_zpow_smul {A : Type*} [Ring A] [Algebra ℂ A] [Module A V] [IsScalarTower ℂ A V]
    {u : Aˣ} {a : ℂˣ} {v : V} (h : (u : A) • v = (a : ℂ) • v) (n : ℤ) :
    ((u ^ n : Aˣ) : A) • v = ((a ^ n : ℂˣ) : ℂ) • v := by
  have h' : ((u⁻¹ : Aˣ) : A) • v = ((a⁻¹ : ℂˣ) : ℂ) • v := by
    have := congrArg (fun w => ((a⁻¹ : ℂˣ) : ℂ) • ((u⁻¹ : Aˣ) : A) • w) h
    simp only [← mul_smul, Units.inv_mul, one_smul] at this
    rw [this, smul_comm ((u⁻¹ : Aˣ) : A), smul_smul, Units.inv_mul, one_smul]
  induction n with
  | zero => simp
  | succ n ih => rw [zpow_add_one, zpow_add_one, Units.val_mul, mul_smul, h, smul_comm, ih,
      smul_smul, Units.val_mul, mul_comm]
  | pred n ih => rw [zpow_sub_one, zpow_sub_one, Units.val_mul, mul_smul, h', smul_comm, ih,
      smul_smul, Units.val_mul, mul_comm]

variable [Module (Uq ℂ q (RootDatum.rootLattice C)) V]
  [IsScalarTower ℂ (Uq ℂ q (RootDatum.rootLattice C)) V]
  (hV : ∀ (a : Uq ℂ q (RootDatum.rootLattice C)) (v : V), a • v = ofFinite C q a • v)

include hV

/-- The weight spaces of a module over the quantum affine algebra are its weight spaces over the
finite quantum group. -/
theorem weightSpace_eq (y : I → ℤ) :
    QuantumAffine.weightSpace C q V y =
      QuantumGroup.weightSpace q (RootDatum.rootLattice C) V (C.weight y) := by
  classical
  have hK (μ : I →₀ ℤ) (v : V) : Uq.K ℂ q (RootDatum.rootLattice C) μ • v =
      (kMonomial C q μ : QuantumAffine C q) • v := by
    rw [hV]
    exact congrArg (· • v) (Uq.lift_K ..)
  have hq (i : I) (n : ℤ) :
      q ^ C.weight y (Finsupp.single i n) = (qPow C q i ^ y i) ^ n := by
    rw [CartanDatum.weight_single, mul_comm, zpow_mul, zpow_mul, zpow_natCast]
    rfl
  ext v
  refine ⟨fun hv μ => ?_, fun hv i => ?_⟩
  · rw [hK]
    induction μ using Finsupp.induction_linear with
    | zero => simp
    | add μ ν hμ hν =>
      rw [kMonomial_add, Units.val_mul, mul_smul, hν, smul_comm, hμ, smul_smul, map_add, zpow_add,
        Units.val_mul, mul_comm]
    | single i n =>
      rw [kMonomial_single, hq]
      exact units_zpow_smul (hv i) n
  · have := hv (Finsupp.single i 1)
    rw [hK, kMonomial_single, hq, zpow_one, zpow_one] at this
    exact this

/-- A module over the quantum affine algebra is of type 1 exactly when `c^{1/2}` acts as the
identity and the module is of type 1 over the finite quantum group. -/
theorem isTypeOne_iff : QuantumAffine.IsTypeOne C q V ↔
    (∀ v : V, cHalf C q 1 • v = v) ∧
      QuantumGroup.IsTypeOne q (RootDatum.rootLattice C) V := by
  refine and_congr_right fun _ => ?_
  rw [isTypeOne_iff_iSup]
  refine Eq.congr_left (le_antisymm (iSup_le fun y => ?_) (iSup₂_le fun wt hwt => ?_))
  · rw [weightSpace_eq hV]
    exact le_iSup₂_of_le (C.weight y) (fun i => ⟨y i, LatticeDatum.weight_rootLattice_root ..⟩)
      le_rfl
  · obtain ⟨y, rfl⟩ := C.exists_weight_eq fun i => by simpa using hwt i
    exact le_iSup_of_le y (weightSpace_eq hV y).ge

end Restriction

/-- A module is of type 1 exactly when `c^{1/2}` acts as the identity and the module is the direct
sum of its weight spaces. -/
theorem isTypeOne_iff_isInternal (hq : ¬ IsOfFinOrder q) [DecidableEq (I → ℤ)] :
    QuantumAffine.IsTypeOne C q V ↔ (∀ v : V, cHalf C q 1 • v = v) ∧
      DirectSum.IsInternal (QuantumAffine.weightSpace C q V) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  exact and_congr_right fun _ => (and_iff_right <|
    iSupIndep_weightSpace fun i h => hq (h.of_pow (C.d_pos i).ne')).symm

/-- The generators `x^±_{i,r}` shift the weights by the simple root `± α_i`. -/
theorem x_smul_mem_weightSpace {y : I → ℤ} {v : V} (hv : v ∈ QuantumAffine.weightSpace C q V y)
    (s : ℤˣ) (j : I) (r : ℤ) :
    x C q s j r • v ∈ QuantumAffine.weightSpace C q V (y + (s : ℤ) • C.simpleRoot j) := by
  intro i
  rw [← mul_smul, k_mul_x, smul_assoc, mul_smul, hv i, smul_comm (x C q s j r), smul_smul,
    ← Units.val_mul, ← zpow_add]
  congr 3
  simp [CartanDatum.simpleRoot]
  ring

/-- On a finite-dimensional module of type 1 the powers of `c^{1/2}` are the identity, and the
`h_{i,r}` commute. -/
theorem TypeOneModule.h_comm {I : Type} {C : CartanDatum I} {q : ℂˣ} (V : TypeOneModule C q)
    (v : V) : (∀ n, cHalfPow C q n • v = v) ∧
      ∀ i j r t, h C q i r • h C q j t • v = h C q j t • h C q i r • v := by
  have hπ : Algebra.lsmul ℂ ℂ V (cHalf C q 1) = 1 := LinearMap.ext V.typeOne.1
  refine ⟨fun n => LinearMap.congr_fun (map_cHalfPow hπ n) v, fun i j r t => ?_⟩
  have hrel := congrArg (Algebra.lsmul ℂ ℂ V) (mk_eq_of_rel (C := C) (q := q)
    (u := freeH i r * freeH j t - freeH j t * freeH i r)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨i, j, r, t, rfl, rfl⟩))
  have h0 : Algebra.lsmul ℂ ℂ V (h C q i r * h C q j t - h C q j t * h C q i r) = 0 := by
    refine Eq.trans (by simp [h]) (hrel.trans ?_)
    split_ifs
    · have := map_cHalfPow hπ (2 * r)
      have := map_cHalfPow hπ (-(2 * r))
      simp_all [cHalfPow]
    · simp
  have := LinearMap.congr_fun h0 v
  simpa [sub_smul, mul_smul, sub_eq_zero] using this

end Checks.QuantumAffine

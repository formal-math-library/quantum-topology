import Canon.Lemmas.ComplementaryLemmas.Majorana.EvenStates
import Canon.Lemmas.ComplementaryLemmas.SpinField.Chiral
import Canon.Lemmas.ComplementaryLemmas.SpinField.TwoSectors
import Canon.Lemmas.Virasoro.OuterTensor

/-!
# The spin field of the Ising model

The states of the Ising model are those of two copies of a free Majorana fermion, one for each
chirality, that are even: in the Neveu-Schwarz sector under the total parity, in the Ramond sector
under the parity of each factor. Two copies of the Virasoro algebra act on them. The spin field
exchanges the two sectors. It creates the ground state of the Ramond sector from the vacuum.

## Main definitions

* `ComplementaryLemmas.SpinField.IsingSpace`: the states.
* `ComplementaryLemmas.SpinField.isingSpinField`: the spin field.

## Main results

* `ComplementaryLemmas.SpinField.isingField_spinState`,
  `ComplementaryLemmas.SpinField.isingField_spinState_energy`: on the spin state the spin field begins with
  the vacuum and half the energy state.
-/

open MajoranaFermion FermionSector TensorProduct VirasoroAlgebra

noncomputable section

namespace ComplementaryLemmas.SpinField

open Majorana IsingRamond

/-- The states of the Neveu-Schwarz sector of the Ising model: those that are even under the total
parity. -/
def neveuSchwarzStates :
    Submodule ℂ (SectorSpace neveuSchwarz ⊗[ℂ] SectorSpace neveuSchwarz) :=
  LinearMap.ker (TensorProduct.map (parity neveuSchwarz) (parity neveuSchwarz) - LinearMap.id)

/-- The states that are even under the total parity. -/
theorem mem_neveuSchwarzStates {t : SectorSpace neveuSchwarz ⊗[ℂ] SectorSpace neveuSchwarz} :
    t ∈ neveuSchwarzStates ↔
      TensorProduct.map (parity neveuSchwarz) (parity neveuSchwarz) t = t := by
  rw [neveuSchwarzStates, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

/-- The Virasoro modes of the first chirality keep the total parity. -/
theorem rTensor_mem_neveuSchwarzStates (m : ℤ) :
    ∀ t ∈ neveuSchwarzStates, (virasoroMode neveuSchwarz m).rTensor _ t ∈ neveuSchwarzStates := by
  intro t ht
  rw [mem_neveuSchwarzStates, ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply] at ht ⊢
  rw [rTensor_rTensor_comm (parity_mul_virasoroMode _ m), lTensor_rTensor_comm, ht]

/-- The Virasoro modes of the second chirality keep the total parity. -/
theorem lTensor_mem_neveuSchwarzStates (m : ℤ) :
    ∀ t ∈ neveuSchwarzStates, (virasoroMode neveuSchwarz m).lTensor _ t ∈ neveuSchwarzStates := by
  intro t ht
  rw [mem_neveuSchwarzStates, ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply] at ht ⊢
  rw [← lTensor_rTensor_comm, lTensor_lTensor_comm (parity_mul_virasoroMode _ m), ht]

/-- The Virasoro modes of the first chirality keep the parity of each factor. -/
theorem rTensor_mem_ramondEvenStates (m : ℤ) :
    ∀ t ∈ ramondEvenStates, (virasoroMode ramond m).rTensor _ t ∈ ramondEvenStates := by
  intro t ht
  rw [mem_ramondEvenStates] at ht ⊢
  rw [rTensor_rTensor_comm (parity_mul_virasoroMode _ m), lTensor_rTensor_comm, ht.1, ht.2]
  exact ⟨rfl, rfl⟩

/-- The Virasoro modes of the second chirality keep the parity of each factor. -/
theorem lTensor_mem_ramondEvenStates (m : ℤ) :
    ∀ t ∈ ramondEvenStates, (virasoroMode ramond m).lTensor _ t ∈ ramondEvenStates := by
  intro t ht
  rw [mem_ramondEvenStates] at ht ⊢
  rw [lTensor_lTensor_comm (parity_mul_virasoroMode _ m), ← lTensor_rTensor_comm, ht.1, ht.2]
  exact ⟨rfl, rfl⟩

/-- The states of the Ising model: the even states of the Neveu-Schwarz and of the Ramond sector. -/
abbrev IsingSpace : Type := TwoSectors neveuSchwarzStates ramondEvenStates

namespace IsingSpace

/-- The Virasoro modes of a sector satisfy the relations of central charge `1 / 2`. -/
theorem virasoroRelations (s : FermionSector) : VirasoroRelations 2⁻¹ (virasoroMode s) :=
  fun m n => by
    rw [virasoroMode_mul_sub]
    congr 2
    split_ifs <;> ring

/-- The Virasoro modes of the first chirality. -/
def leftMode : ℤ → Module.End ℂ IsingSpace :=
  leftOp (virasoroMode neveuSchwarz) (virasoroMode ramond) rTensor_mem_neveuSchwarzStates
    rTensor_mem_ramondEvenStates

/-- The Virasoro modes of the second chirality. -/
def rightMode : ℤ → Module.End ℂ IsingSpace :=
  rightOp (virasoroMode neveuSchwarz) (virasoroMode ramond) lTensor_mem_neveuSchwarzStates
    lTensor_mem_ramondEvenStates

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The action of two copies of the Virasoro algebra on the states of the Ising model. -/
def rep : VirasoroAlgebra × VirasoroAlgebra →ₗ⁅ℂ⁆ Module.End ℂ IsingSpace :=
  twoSectorsRep (virasoroRelations neveuSchwarz) (virasoroRelations ramond)
    rTensor_mem_neveuSchwarzStates rTensor_mem_ramondEvenStates lTensor_mem_neveuSchwarzStates
    lTensor_mem_ramondEvenStates

instance : LieRingModule (VirasoroAlgebra × VirasoroAlgebra) IsingSpace :=
  LieRingModule.compLieHom IsingSpace rep

instance : LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) IsingSpace :=
  LieModule.compLieHom IsingSpace rep

/-- The first copy of the Virasoro algebra acts on the first chirality. -/
theorem lie_L_zero (m : ℤ) (v : IsingSpace) :
    ⁅((L m, 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ = leftMode m v :=
  congrArg (fun T : Module.End ℂ IsingSpace => T v) (twoSectorsRep_L_zero (virasoroRelations _)
    (virasoroRelations _) _ _ _ _ m)

/-- The second copy of the Virasoro algebra acts on the second chirality. -/
theorem lie_zero_L (m : ℤ) (v : IsingSpace) :
    ⁅((0, L m) : VirasoroAlgebra × VirasoroAlgebra), v⁆ = rightMode m v :=
  congrArg (fun T : Module.End ℂ IsingSpace => T v) (twoSectorsRep_zero_L (virasoroRelations _)
    (virasoroRelations _) _ _ _ _ m)

/-- The operators of the first copy of the Virasoro algebra. -/
theorem toEnd_L_zero (m : ℤ) :
    LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) IsingSpace (L m, 0) = leftMode m :=
  LinearMap.ext (lie_L_zero m)

/-- The operators of the second copy of the Virasoro algebra. -/
theorem toEnd_zero_L (m : ℤ) :
    LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) IsingSpace (0, L m) = rightMode m :=
  LinearMap.ext (lie_zero_L m)

/-- The first central charge is `1 / 2`. -/
theorem lie_C_zero (v : IsingSpace) :
    ⁅((C, 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ = (2⁻¹ : ℂ) • v :=
  congrArg (fun T : Module.End ℂ IsingSpace => T v) (twoSectorsRep_C_zero (virasoroRelations _)
    (virasoroRelations _) _ _ _ _)

/-- The second central charge is `1 / 2`. -/
theorem lie_zero_C (v : IsingSpace) :
    ⁅((0, C) : VirasoroAlgebra × VirasoroAlgebra), v⁆ = (2⁻¹ : ℂ) • v :=
  congrArg (fun T : Module.End ℂ IsingSpace => T v) (twoSectorsRep_zero_C (virasoroRelations _)
    (virasoroRelations _) _ _ _ _)

end IsingSpace

/-- Tensors of even states are Ramond states of the Ising model. -/
theorem map_mem_ramondEvenStates {φ χ : SectorSpace neveuSchwarz →ₗ[ℂ] SectorSpace ramond}
    (hφ : ∀ v, φ v ∈ evenStates ramond) (hχ : ∀ v, χ v ∈ evenStates ramond)
    (t : SectorSpace neveuSchwarz ⊗[ℂ] SectorSpace neveuSchwarz) :
    TensorProduct.map φ χ t ∈ ramondEvenStates := by
  refine ⟨TensorProduct.map (φ.codRestrict _ hφ) (χ.codRestrict _ hχ) t, ?_⟩
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
  rfl

open Classical in
/-- The coefficients of the spin field on the Ramond sector. The exponents of the two chiralities
differ by an integer. -/
def dualPair (a b : ℝ) : SectorSpace ramond ⊗[ℂ] SectorSpace ramond →ₗ[ℂ]
    SectorSpace neveuSchwarz ⊗[ℂ] SectorSpace neveuSchwarz :=
  if ∃ n : ℤ, a = b + n then TensorProduct.map (dualCoeff a) (dualCoeff b) else 0

/-- The exponents differ by an integer. -/
theorem dualPair_add_intCast (b : ℝ) (n : ℤ) :
    dualPair (b + n) b = TensorProduct.map (dualCoeff (b + n)) (dualCoeff b) :=
  if_pos ⟨n, rfl⟩

/-- Other exponents do not occur. -/
theorem dualPair_eq_zero {a b : ℝ} (h : ¬∃ n : ℤ, a = b + n) : dualPair a b = 0 := if_neg h

/-- The values of the spin field on the Ramond sector are even under the total parity. -/
theorem dualPair_mem_neveuSchwarzStates (a b : ℝ)
    (t : SectorSpace ramond ⊗[ℂ] SectorSpace ramond) : dualPair a b t ∈ neveuSchwarzStates := by
  by_cases h : ∃ n : ℤ, a = b + n
  · obtain ⟨n, rfl⟩ := h
    have h1 : spinSign (-(b + n) - 1 / 8) = spinSign (-b - 1 / 8) := by
      rw [show -(b + n) - 1 / 8 = -b - 1 / 8 + (-n : ℤ) by push_cast; ring, spinSign_add_intCast]
    rw [dualPair_add_intCast, mem_neveuSchwarzStates]
    induction t with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v w =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, parity_dualCoeff, parity_dualCoeff, h1,
        TensorProduct.smul_tmul_smul, spinSign_mul_self, one_smul]
  · rw [dualPair_eq_zero h, LinearMap.zero_apply]
    exact zero_mem _

/-- The commutators of the spin field on the Ramond sector with the first chirality. -/
theorem rTensor_dualPair_sub (m : ℤ) (a b : ℝ) (t : SectorSpace ramond ⊗[ℂ] SectorSpace ramond) :
    (virasoroMode neveuSchwarz m).rTensor _ (dualPair a b t) -
        dualPair a b ((virasoroMode ramond m).rTensor _ t) =
      ((a - m + 1 / 16 * (m + 1) : ℝ) : ℂ) • dualPair (a - m) b t := by
  by_cases h : ∃ n : ℤ, a = b + n
  · obtain ⟨n, rfl⟩ := h
    have h1 := rTensor_map_sub (χ := dualCoeff b) (virasoroMode_dualCoeff m (b + n)) t
    rw [show b + n - m = b + (n - m : ℤ) by push_cast; ring] at h1 ⊢
    rw [dualPair_add_intCast, dualPair_add_intCast, h1]
  · rw [dualPair_eq_zero h, dualPair_eq_zero fun ⟨n, hn⟩ => h ⟨n + m, by push_cast; linarith⟩]
    simp only [LinearMap.zero_apply, map_zero, sub_zero, smul_zero]

/-- The commutators of the spin field on the Ramond sector with the second chirality. -/
theorem lTensor_dualPair_sub (m : ℤ) (a b : ℝ) (t : SectorSpace ramond ⊗[ℂ] SectorSpace ramond) :
    (virasoroMode neveuSchwarz m).lTensor _ (dualPair a b t) -
        dualPair a b ((virasoroMode ramond m).lTensor _ t) =
      ((b - m + 1 / 16 * (m + 1) : ℝ) : ℂ) • dualPair a (b - m) t := by
  by_cases h : ∃ n : ℤ, a = b + n
  · obtain ⟨n, rfl⟩ := h
    have h1 := lTensor_map_sub (φ := dualCoeff (b + n)) (virasoroMode_dualCoeff m b) t
    have h2 := dualPair_add_intCast (b - m) (n + m)
    rw [show b - m + (n + m : ℤ) = b + n by push_cast; ring] at h2
    rw [dualPair_add_intCast, h2, h1]
  · rw [dualPair_eq_zero h, dualPair_eq_zero fun ⟨n, hn⟩ => h ⟨n - m, by push_cast; linarith⟩]
    simp only [LinearMap.zero_apply, map_zero, sub_zero, smul_zero]

/-- The coefficients of the spin field on the states of the Ising model. -/
def isingField (a b : ℝ) : Module.End ℂ IsingSpace :=
  crossOp (TensorProduct.map (spinCoeff a) (spinCoeff b)) (dualPair a b)
    (fun t _ =>
      map_mem_ramondEvenStates (spinCoeff_mem_evenStates a) (spinCoeff_mem_evenStates b) t)
    fun t _ => dualPair_mem_neveuSchwarzStates a b t

/-- The commutators of the spin field with the first copy of the Virasoro algebra. -/
theorem leftMode_mul_isingField (m : ℤ) (a b : ℝ) :
    IsingSpace.leftMode m * isingField a b - isingField a b * IsingSpace.leftMode m =
      ((a - m + 1 / 16 * (m + 1) : ℝ) : ℂ) • isingField (a - m) b :=
  leftOp_mul_crossOp_sub _ _ _ _ _ _ (fun t _ => rTensor_map_sub (virasoroMode_spinCoeff m a) t)
    fun t _ => rTensor_dualPair_sub m a b t

/-- The commutators of the spin field with the second copy of the Virasoro algebra. -/
theorem rightMode_mul_isingField (m : ℤ) (a b : ℝ) :
    IsingSpace.rightMode m * isingField a b - isingField a b * IsingSpace.rightMode m =
      ((b - m + 1 / 16 * (m + 1) : ℝ) : ℂ) • isingField a (b - m) :=
  rightOp_mul_crossOp_sub _ _ _ _ _ _ (fun t _ => lTensor_map_sub (virasoroMode_spinCoeff m b) t)
    fun t _ => lTensor_dualPair_sub m a b t

/-- The spin field is primary of weight `(1 / 16, 1 / 16)`. -/
theorem isPrimaryField_isingField : IsPrimaryField isingField (1 / 16) (1 / 16) := by
  intro m a b
  dsimp only
  rw [IsingSpace.toEnd_L_zero, IsingSpace.toEnd_zero_L]
  exact ⟨leftMode_mul_isingField m a b, rightMode_mul_isingField m a b⟩

/-- The vacuum of the Ising model. -/
def isingVacuum : neveuSchwarzStates :=
  ⟨vacuum neveuSchwarz ⊗ₜ vacuum neveuSchwarz, mem_neveuSchwarzStates.2 <| by
    rw [TensorProduct.map_tmul, parity_vacuum]⟩

/-- The state that the spin field creates. -/
def spinState : ramondEvenStates :=
  ⟨vacuum ramond ⊗ₜ vacuum ramond, mem_ramondEvenStates.2 <| by
    rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, parity_vacuum]
    exact ⟨rfl, rfl⟩⟩

/-- A vector that is its own opposite is zero. -/
theorem eq_zero_of_eq_neg_one_smul {V : Type*} [AddCommGroup V] [Module ℂ V] {v : V}
    (h : v = (-1 : ℂ) • v) : v = 0 := by
  rw [neg_one_smul, eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- The spin field is regular at the origin on the vacuum. -/
theorem spinCoeff_vacuum_of_neg {a : ℝ} (ha : a < 0) : spinCoeff a (vacuum neveuSchwarz) = 0 := by
  by_cases h : ∃ n : ℤ, a = n
  · obtain ⟨n, rfl⟩ := h
    rw [spinCoeff_intCast]
    exact spinMode_vacuum_of_neg (by exact_mod_cast ha)
  · have h1 := spinCoeff_parity a (vacuum neveuSchwarz)
    rw [parity_vacuum, spinSign, if_neg h] at h1
    exact eq_zero_of_eq_neg_one_smul h1

/-- The spin field creates the spin state from the vacuum. -/
theorem isingField_vacuum :
    isingField 0 0 (inlSector _ _ isingVacuum) = inrSector _ _ spinState := by
  rw [isingField, crossOp_inlSector]
  refine congrArg _ (Subtype.ext ?_)
  change TensorProduct.map (spinCoeff 0) (spinCoeff 0) (_ ⊗ₜ _) = _ ⊗ₜ _
  rw [TensorProduct.map_tmul, ← Int.cast_zero, spinCoeff_intCast, spinMode_zero_vacuum]

/-- The energy state of the Ising model: one fermion of each chirality. -/
def energyState : neveuSchwarzStates :=
  ⟨(mode neveuSchwarz (-1) • vacuum neveuSchwarz) ⊗ₜ (mode neveuSchwarz (-1) • vacuum neveuSchwarz),
    mem_neveuSchwarzStates.2 <| by
      rw [TensorProduct.map_tmul, parity_mode_smul, parity_vacuum, TensorProduct.neg_tmul,
        TensorProduct.tmul_neg, neg_neg]⟩

/-- A product of two equal multiples. -/
theorem neg_sqrt_smul_tmul_self {V : Type*} [AddCommGroup V] [Module ℂ V] (v : V) :
    (-(((√2 : ℝ) : ℂ)⁻¹ • v)) ⊗ₜ[ℂ] (-(((√2 : ℝ) : ℂ)⁻¹ • v)) = (1 / 2 : ℂ) • v ⊗ₜ[ℂ] v := by
  rw [TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg, TensorProduct.smul_tmul_smul,
    ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat, one_div]

/-- **The spin field takes the spin state to the vacuum** in leading order. -/
theorem isingField_spinState :
    isingField (-(1 / 8)) (-(1 / 8)) (inrSector _ _ spinState) = inlSector _ _ isingVacuum := by
  rw [isingField, crossOp_inrSector]
  refine congrArg _ (Subtype.ext ?_)
  have h := dualPair_add_intCast (-(1 / 8)) 0
  rw [Int.cast_zero, add_zero] at h
  change dualPair (-(1 / 8)) (-(1 / 8)) (_ ⊗ₜ _) = _ ⊗ₜ _
  rw [h, TensorProduct.map_tmul, dualCoeff_vacuum]

/-- **The next order is half the energy state.** -/
theorem isingField_spinState_energy : isingField (3 / 8) (3 / 8) (inrSector _ _ spinState) =
    (1 / 2 : ℂ) • inlSector _ _ energyState := by
  rw [isingField, crossOp_inrSector, ← map_smul]
  refine congrArg _ (Subtype.ext ?_)
  have h := dualPair_add_intCast (3 / 8) 0
  rw [Int.cast_zero, add_zero] at h
  change dualPair (3 / 8) (3 / 8) (_ ⊗ₜ _) = (1 / 2 : ℂ) • (_ ⊗ₜ _)
  rw [h, TensorProduct.map_tmul, dualCoeff_vacuum_fermion, neg_sqrt_smul_tmul_self]

/-- **The spin field takes the energy state to half the spin state** in leading order. -/
theorem isingField_energyState : isingField (-(1 / 2)) (-(1 / 2)) (inlSector _ _ energyState) =
    (1 / 2 : ℂ) • inrSector _ _ spinState := by
  rw [isingField, crossOp_inlSector, ← map_smul]
  refine congrArg _ (Subtype.ext ?_)
  change TensorProduct.map (spinCoeff (-(1 / 2))) (spinCoeff (-(1 / 2))) (_ ⊗ₜ _) =
    (1 / 2 : ℂ) • (_ ⊗ₜ _)
  rw [TensorProduct.map_tmul, show (-(1 / 2) : ℝ) = (-1 : ℤ) + 1 / 2 by norm_num,
    spinCoeff_intCast_add_half, spinHalfMode_mode_smul_vacuum, neg_sqrt_smul_tmul_self]

/-- The Virasoro modes that kill the vacuum of the Neveu-Schwarz sector. -/
theorem virasoroMode_vacuum {n : ℤ} (hn : -1 ≤ n) :
    virasoroMode neveuSchwarz n (vacuum neveuSchwarz) = 0 := by
  rcases lt_trichotomy n 0 with h | rfl | h
  · obtain rfl : n = -1 := by omega
    exact virasoro_neg_one_vacuum (isFock neveuSchwarz) (isVirasoro neveuSchwarz) rfl
  · rw [(isFock neveuSchwarz).virasoro_zero_vacuum (isVirasoro neveuSchwarz), vacuumEnergy,
      if_neg (by decide)]
    exact zero_smul ℂ (vacuum neveuSchwarz)
  · exact (isFock neveuSchwarz).virasoro_vacuum (isVirasoro neveuSchwarz) h

/-- **The spin field of the Ising model.** -/
def isingSpinField : IsingSpinField IsingSpace where
  vacuum := inlSector _ _ isingVacuum
  field := isingField
  ramondSector := inrSector _ _
  centralCharge v := ⟨IsingSpace.lie_C_zero v, IsingSpace.lie_zero_C v⟩
  injective_ramondSector := inrSector_injective
  ramondSector_virasoroMode m t u h := by
    rw [IsingSpace.lie_L_zero, IsingSpace.leftMode, leftOp_inrSector]
    exact congrArg _ (Subtype.ext h)
  ramondSector_virasoroModeBar m t u h := by
    rw [IsingSpace.lie_zero_L, IsingSpace.rightMode, rightOp_inrSector]
    exact congrArg _ (Subtype.ext h)
  vacuum_invariant n hn := by
    rw [IsingSpace.lie_L_zero, IsingSpace.lie_zero_L, IsingSpace.leftMode, IsingSpace.rightMode,
      leftOp_inlSector, rightOp_inlSector]
    constructor
    · refine (congrArg _ (Subtype.ext ?_)).trans (map_zero _)
      change (virasoroMode neveuSchwarz n).rTensor _ (_ ⊗ₜ _) = 0
      rw [LinearMap.rTensor_tmul, virasoroMode_vacuum hn, TensorProduct.zero_tmul]
    · refine (congrArg _ (Subtype.ext ?_)).trans (map_zero _)
      change (virasoroMode neveuSchwarz n).lTensor _ (_ ⊗ₜ _) = 0
      rw [LinearMap.lTensor_tmul, virasoroMode_vacuum hn, TensorProduct.tmul_zero]
  isPrimaryField := isPrimaryField_isingField
  field_vacuum_of_neg a b h := by
    rw [isingField, crossOp_inlSector]
    refine (congrArg _ (Subtype.ext ?_)).trans (map_zero _)
    change TensorProduct.map (spinCoeff a) (spinCoeff b) (_ ⊗ₜ _) = 0
    rw [TensorProduct.map_tmul]
    rcases h with h | h
    · rw [spinCoeff_vacuum_of_neg h, TensorProduct.zero_tmul]
    · rw [spinCoeff_vacuum_of_neg h, TensorProduct.tmul_zero]
  field_vacuum_ne_zero := by
    rw [isingField_vacuum]
    refine (map_ne_zero_iff _ inrSector_injective).2 fun h => ?_
    exact tmul_ne_zero (vacuum_ne_zero ramond) (vacuum_ne_zero ramond) (congrArg Subtype.val h)
  field_vacuum_mem := by
    have h : vacuum ramond ∈ groundStates ramond := by
      simp only [groundStates, Submodule.mem_iInf]
      exact (isFock ramond).apply_vacuum
    exact ⟨spinState, ⟨⟨_, h⟩ ⊗ₜ ⟨_, h⟩, TensorProduct.map_tmul _ _ _ _⟩, isingField_vacuum⟩

end ComplementaryLemmas.SpinField

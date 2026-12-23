import Canon.Algebra.Vertex.FreeField.Basic
import Canon.Lemmas.ComplementaryLemmas.Majorana.EvenStates
import Canon.Lemmas.ComplementaryLemmas.Majorana.Weights
import Canon.Lemmas.ComplementaryLemmas.RationalCFT.Energy
import Canon.Lemmas.ComplementaryLemmas.SpinField.Model
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

open MvPolynomial TensorProduct VirasoroAlgebra CliffordAlgebra

noncomputable section

namespace MajoranaFermion

open FermionSector

/-- The residue pairing on basis vectors.
Catalogue: qt-def-free-majorana-fermion-cft. -/
private lemma modePairing_single (s : FermionSector) (k l : ℤ) :
    modePairing s (Finsupp.single k 1) (Finsupp.single l 1) =
      if l = -k - s.shift then 1 else 0 := by
  rw [modePairing, Finsupp.linearCombination_single, one_smul, Finsupp.lapply_apply,
    Finsupp.single_apply]

/-- The polar form of the mode form is the symmetrised residue pairing over two.
Catalogue: qt-def-free-majorana-fermion-cft. -/
private lemma polar_modeForm (s : FermionSector) (v w : ℤ →₀ ℂ) :
    QuadraticMap.polar (modeForm s) v w = 2⁻¹ * (modePairing s v w + modePairing s w v) := by
  rw [modeForm, FunLike.coe_smul, QuadraticMap.polar_smul,
    LinearMap.BilinMap.polar_toQuadraticMap, smul_eq_mul]

/-- The mode form is half the residue pairing on the diagonal.
Catalogue: qt-def-free-majorana-fermion-cft. -/
private lemma modeForm_apply (s : FermionSector) (v : ℤ →₀ ℂ) :
    modeForm s v = 2⁻¹ * modePairing s v v := by
  rw [modeForm, smul_apply, LinearMap.BilinMap.toQuadraticMap_apply, smul_eq_mul]

/-- `{ψ_r, ψ_s} = δ_{r+s,0}` at `r = 1/2 = -s` in the Neveu–Schwarz sector:
`ψ_{1/2} ψ_{-1/2} + ψ_{-1/2} ψ_{1/2} = 1`.
Catalogue: qt-def-free-majorana-fermion-cft. -/
theorem neveuSchwarz_anticomm_half :
    mode neveuSchwarz 0 * mode neveuSchwarz (-1) + mode neveuSchwarz (-1) * mode neveuSchwarz 0 =
      1 := by
  rw [mode, mode, ι_mul_ι_add_swap, polar_modeForm, modePairing_single, modePairing_single]
  norm_num [FermionSector.shift]

/-- The Ramond zero mode squares to one half: `ψ_0² = {ψ_0, ψ_0}/2 = 1/2`.
Catalogue: qt-def-free-majorana-fermion-cft. -/
theorem ramond_zeroMode_sq :
    mode ramond 0 * mode ramond 0 = algebraMap ℂ (ModeAlgebra ramond) 2⁻¹ := by
  rw [mode, ι_sq_scalar, modeForm_apply, modePairing_single]
  norm_num [FermionSector.shift]

/-- Non-instance of `δ_{r,s}`: in the Neveu–Schwarz sector `ψ_{1/2}² = 0`, since
`1/2 + 1/2 ≠ 0`.
Catalogue: qt-def-free-majorana-fermion-cft. -/
theorem neveuSchwarz_mode_half_sq : mode neveuSchwarz 0 * mode neveuSchwarz 0 = 0 := by
  rw [mode, ι_sq_scalar, modeForm_apply, modePairing_single]
  norm_num [FermionSector.shift]

/-- Weight `1/2`: the coefficient of `z^{-1}` in `ψ(z) = ∑ ψ_r z^{-r-1/2}` is `ψ_{1/2}` in the
Neveu–Schwarz sector, and that of `z^{-1/2}` is `ψ_0` in the Ramond sector.
Catalogue: qt-def-free-majorana-fermion-cft. -/
theorem field_coeff :
    field neveuSchwarz (-1) = mode neveuSchwarz 0 ∧ field ramond (-1 / 2) = mode ramond 0 := by
  have h1 : ∃ k : ℤ, (-1 : ℝ) = -(k : ℝ) - (((neveuSchwarz.shift : ℤ) : ℝ) + 1) / 2 :=
    ⟨0, by norm_num [FermionSector.shift]⟩
  have h2 : ∃ k : ℤ, (-1 / 2 : ℝ) = -(k : ℝ) - (((ramond.shift : ℤ) : ℝ) + 1) / 2 :=
    ⟨0, by norm_num [FermionSector.shift]⟩
  have e1 : h1.choose = 0 := by
    have := h1.choose_spec
    generalize h1.choose = c at this ⊢
    simp only [FermionSector.shift, Int.cast_one] at this
    exact_mod_cast (by linarith : (c : ℝ) = 0)
  have e2 : h2.choose = 0 := by
    have := h2.choose_spec
    generalize h2.choose = c at this ⊢
    simp only [FermionSector.shift, Int.cast_zero] at this
    exact_mod_cast (by linarith : (c : ℝ) = 0)
  unfold field
  rw [dif_pos h1, dif_pos h2, e1, e2]
  exact ⟨rfl, rfl⟩

/-- The creation (and zero mode) part of a mode vector, `2k + 2t ≤ 0`.
Catalogue: qt-def-neveu-schwarz-and-ramond-sectors. -/
private def lowerPart (s : FermionSector) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) where
  toFun v := v.filter fun k => 2 * k + s.shift ≤ 0
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

/-- The annihilation part of a mode vector, `2k + 2t > 0`.
Catalogue: qt-def-neveu-schwarz-and-ramond-sectors. -/
private def upperPart (s : FermionSector) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) where
  toFun v := v.filter fun k => ¬ 2 * k + s.shift ≤ 0
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

/-- `ψ(v)` on the Fock module: left multiplication by the creation part, plus contraction with
the residue pairing against the annihilation part.
Catalogue: qt-def-neveu-schwarz-and-ramond-sectors. -/
private def fockOp (s : FermionSector) : (ℤ →₀ ℂ) →ₗ[ℂ] Module.End ℂ (ModeAlgebra s) :=
  LinearMap.mul ℂ (ModeAlgebra s) ∘ₗ ι (modeForm s) ∘ₗ lowerPart s +
    contractLeft (Q := modeForm s) ∘ₗ modePairing s ∘ₗ upperPart s

/-- Catalogue: qt-def-neveu-schwarz-and-ramond-sectors. -/
private lemma fockOp_apply (s : FermionSector) (v : ℤ →₀ ℂ) (x : ModeAlgebra s) :
    fockOp s v x = ι _ (lowerPart s v) * x + contractLeft (modePairing s (upperPart s v)) x :=
  rfl

/-- The residue pairing is symmetric.
Catalogue: qt-def-neveu-schwarz-and-ramond-sectors. -/
private lemma modePairing_comm (s : FermionSector) (v w : ℤ →₀ ℂ) :
    modePairing s v w = modePairing s w v := by
  have : modePairing s = LinearMap.flip (modePairing s) := by
    refine LinearMap.BilinForm.ext_basis (Finsupp.basisSingleOne) fun k l => ?_
    simp only [Finsupp.coe_basisSingleOne, LinearMap.flip_apply, modePairing_single]
    split_ifs <;> first | rfl | (exfalso; omega)
  exact congrArg (fun B : LinearMap.BilinForm ℂ (ℤ →₀ ℂ) => B v w) this

/-- Two annihilation vectors pair to zero.
Catalogue: qt-def-neveu-schwarz-and-ramond-sectors. -/
private lemma modePairing_upperPart (s : FermionSector) (v w : ℤ →₀ ℂ) :
    modePairing s (upperPart s v) (upperPart s w) = 0 := by
  simp only [modePairing, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk' : ¬ 2 * k + s.shift ≤ 0 := by
    have := Finsupp.mem_support_iff.1 hk
    change (v.filter _) k ≠ 0 at this
    rw [Finsupp.filter_apply] at this
    by_contra hc
    exact this (if_neg (not_not.2 hc))
  have : (upperPart s w) (-k - s.shift) = 0 := by
    change (w.filter _) _ = 0
    rw [Finsupp.filter_apply, if_neg (by omega)]
  show (upperPart s v) k • (upperPart s w) (-k - s.shift) = 0
  rw [this, smul_zero]

/-- `Q(v) = Q(v⁻) + B(v⁺, v⁻)`.
Catalogue: qt-def-neveu-schwarz-and-ramond-sectors. -/
private lemma modeForm_split (s : FermionSector) (v : ℤ →₀ ℂ) :
    modeForm s v = modeForm s (lowerPart s v) + modePairing s (upperPart s v) (lowerPart s v) := by
  have hv : lowerPart s v + upperPart s v = v :=
    Finsupp.filter_add_filter_not v fun k : ℤ => 2 * k + s.shift ≤ 0
  have hp := polar_modeForm s (lowerPart s v) (upperPart s v)
  rw [QuadraticMap.polar, hv] at hp
  rw [modeForm_apply s (upperPart s v), modePairing_upperPart,
    modePairing_comm s (lowerPart s v)] at hp
  linear_combination hp

/-- Catalogue: qt-def-neveu-schwarz-and-ramond-sectors. -/
private lemma fockOp_sq (s : FermionSector) (v : ℤ →₀ ℂ) :
    fockOp s v * fockOp s v = algebraMap ℂ _ (modeForm s v) := by
  refine LinearMap.ext fun x => ?_
  rw [Module.End.mul_apply, fockOp_apply, fockOp_apply, map_add, contractLeft_ι_mul,
    contractLeft_contractLeft, mul_add, ← mul_assoc, ι_sq_scalar, ← Algebra.smul_def,
    Module.algebraMap_end_apply, modeForm_split s v, add_smul]
  abel

/-- The Fock representation of the mode algebra.
Catalogue: qt-def-neveu-schwarz-and-ramond-sectors. -/
private def fockRep (s : FermionSector) : ModeAlgebra s →ₐ[ℂ] Module.End ℂ (ModeAlgebra s) :=
  CliffordAlgebra.lift (modeForm s) ⟨fockOp s, fockOp_sq s⟩

/-- Catalogue: qt-def-neveu-schwarz-and-ramond-sectors. -/
private lemma fockRep_mode (s : FermionSector) (k : ℤ) :
    fockRep s (mode s k) = fockOp s (Finsupp.single k 1) :=
  CliffordAlgebra.lift_ι_apply _ _ _

/-- The annihilator ideal kills the Fock vacuum `1`.
Catalogue: qt-def-neveu-schwarz-and-ramond-sectors. -/
private lemma fockRep_annihilatorIdeal (s : FermionSector) {x : ModeAlgebra s}
    (hx : x ∈ annihilatorIdeal s) : fockRep s x 1 = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    rw [fockRep_mode, fockOp_apply, contractLeft_one, add_zero]
    change ι _ ((Finsupp.single k 1).filter _) * 1 = 0
    rw [Finsupp.filter_single_of_neg _ (by show ¬ (2 * k + s.shift ≤ 0); omega), map_zero,
      zero_mul]
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]

private local instance : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero

/-- A state `x|0⟩` vanishes only if `x` kills the Fock vacuum.
Catalogue: qt-def-neveu-schwarz-and-ramond-sectors. -/
private lemma fockRep_of_smul_vacuum_eq_zero (s : FermionSector) (x : ModeAlgebra s)
    (h : x • vacuum s = 0) : fockRep s x 1 = 0 := by
  rw [vacuum, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
    Submodule.Quotient.mk_eq_zero] at h
  exact fockRep_annihilatorIdeal s h

/-- The vacuum is killed by the positive modes: `ψ_{1/2}|0⟩ = 0` in `H_NS`, `ψ_1|0⟩ = 0` in `H_R`.
Catalogue: qt-def-neveu-schwarz-and-ramond-sectors. -/
theorem mode_smul_vacuum_eq_zero :
    mode neveuSchwarz 0 • vacuum neveuSchwarz = 0 ∧ mode ramond 1 • vacuum ramond = 0 := by
  refine ⟨?_, ?_⟩ <;>
  · rw [vacuum, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨_, by norm_num [FermionSector.shift], rfl⟩

/-- The sectors are not zero: the vacuum `|0⟩` of `H_NS` and of `H_R` is nonzero (no zero mode is
an annihilator).
Catalogue: qt-def-neveu-schwarz-and-ramond-sectors. -/
theorem vacuum_ne_zero (s : FermionSector) : vacuum s ≠ 0 := fun h => by
  have := fockRep_of_smul_vacuum_eq_zero s 1 (by rw [one_smul, h])
  rw [map_one (fockRep s), Module.End.one_apply] at this
  exact one_ne_zero this

/-- The Ramond zero mode does not kill the vacuum: `ψ_0|0⟩ ≠ 0` in `H_R`, the second ground state.
Catalogue: qt-def-neveu-schwarz-and-ramond-sectors. -/
theorem ramond_zeroMode_smul_vacuum_ne_zero : mode ramond 0 • vacuum ramond ≠ 0 := fun h => by
  have := fockRep_of_smul_vacuum_eq_zero _ _ h
  rw [fockRep_mode, fockOp_apply, contractLeft_one, add_zero, mul_one] at this
  change ι _ ((Finsupp.single 0 1).filter _) = 0 at this
  rw [Finsupp.filter_single_of_pos _
    (by show 2 * (0 : ℤ) + ramond.shift ≤ 0; norm_num [FermionSector.shift])] at this
  have h2 := ι_sq_scalar (modeForm ramond) (Finsupp.single 0 1)
  have hq : modeForm ramond (Finsupp.single 0 1) = 2⁻¹ := by
    rw [modeForm_apply, modePairing_single]; norm_num [FermionSector.shift]
  rw [this, zero_mul, hq] at h2
  have h1 : (1 : ModeAlgebra ramond) = 0 :=
    calc (1 : ModeAlgebra ramond) = algebraMap ℂ _ (2 * 2⁻¹) := by norm_num
      _ = algebraMap ℂ _ 2 * algebraMap ℂ _ 2⁻¹ := map_mul _ _ _
      _ = 0 := by rw [← h2, mul_zero]
  exact one_ne_zero h1

/-- The Neveu–Schwarz creation mode does not kill the vacuum: `ψ_{-1/2}|0⟩ ≠ 0` in `H_NS`.
Catalogue: qt-def-neveu-schwarz-and-ramond-sectors. -/
theorem neveuSchwarz_mode_neg_half_smul_vacuum_ne_zero :
    mode neveuSchwarz (-1) • vacuum neveuSchwarz ≠ 0 := fun h => by
  have := fockRep_of_smul_vacuum_eq_zero _ _ h
  rw [fockRep_mode, fockOp_apply, contractLeft_one, add_zero, mul_one] at this
  change ι _ ((Finsupp.single (-1) 1).filter _) = 0 at this
  rw [Finsupp.filter_single_of_pos _
    (by show 2 * (-1 : ℤ) + neveuSchwarz.shift ≤ 0; norm_num [FermionSector.shift])] at this
  have h2 := congrArg (contractLeft (Q := modeForm neveuSchwarz) (Finsupp.lapply (-1))) this
  rw [contractLeft_ι, map_zero, Finsupp.lapply_apply, Finsupp.single_eq_same, map_one] at h2
  exact one_ne_zero h2

/-- The Ramond ground states are doubly degenerate: `ψ_0|0⟩` is a ground state of `H_R`, killed
by every `ψ_r`, `r > 0`.
Catalogue: qt-def-ising-spin-operator. -/
theorem ramond_zeroMode_smul_vacuum_mem_groundStates :
    mode ramond 0 • vacuum ramond ∈ groundStates ramond := by
  simp only [groundStates, Submodule.mem_iInf, LinearMap.mem_ker, DistribSMul.toLinearMap_apply]
  intro k hk
  have hanti := ι_mul_ι_add_swap (Q := modeForm ramond) (Finsupp.single k 1) (Finsupp.single 0 1)
  rw [polar_modeForm, modePairing_single, modePairing_single] at hanti
  have hk0 : 0 < k := by simp only [FermionSector.shift] at hk; omega
  rw [if_neg (show ¬ (0 = -k - ramond.shift) by simp only [FermionSector.shift]; omega),
    if_neg (show ¬ (k = -0 - ramond.shift) by simp only [FermionSector.shift]; omega), add_zero,
    mul_zero, map_zero, add_eq_zero_iff_eq_neg] at hanti
  have hz : Submodule.Quotient.mk (ι (modeForm ramond) (Finsupp.single k 1)) =
      (0 : SectorSpace ramond) :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨k, hk, rfl⟩)
  rw [smul_smul, mode, mode, hanti, neg_smul, mul_smul, vacuum, ← Submodule.Quotient.mk_smul,
    smul_eq_mul, mul_one, hz]
  exact neg_eq_zero.2 (smul_zero _)

/-- Catalogue: qt-con-spin-projection. -/
private lemma parity_mk (s : FermionSector) (x : ModeAlgebra s) :
    parity s (Submodule.Quotient.mk x) = Submodule.Quotient.mk (involute x) :=
  rfl

/-- The vacuum is bosonic: `|0⟩` lies in the spin projection of every sector.
Catalogue: qt-con-spin-projection. -/
theorem vacuum_mem_evenStates (s : FermionSector) : vacuum s ∈ evenStates s := by
  rw [evenStates, LinearMap.mem_ker, LinearMap.sub_apply, vacuum, parity_mk,
    map_one (involute (Q := modeForm s)), Module.End.one_apply, sub_self]

/-- The fermion is odd: `(-1)^F ψ_r|0⟩ = -ψ_r|0⟩`.
Catalogue: qt-con-spin-projection. -/
theorem parity_mode_smul_vacuum (s : FermionSector) (k : ℤ) :
    parity s (mode s k • vacuum s) = -(mode s k • vacuum s) := by
  rw [vacuum, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, parity_mk, mode, involute_ι,
    Submodule.Quotient.mk_neg]

/-- Non-instance: the one-fermion state `ψ_{-1/2}|0⟩` of `H_NS` is projected out.
Catalogue: qt-con-spin-projection. -/
theorem mode_neg_half_smul_vacuum_not_mem_evenStates :
    mode neveuSchwarz (-1) • vacuum neveuSchwarz ∉ evenStates neveuSchwarz := fun h => by
  rw [evenStates, LinearMap.mem_ker, LinearMap.sub_apply, parity_mode_smul_vacuum,
    Module.End.one_apply, sub_eq_zero] at h
  have h2 : (mode neveuSchwarz (-1) + mode neveuSchwarz (-1)) • vacuum neveuSchwarz = 0 := by
    rw [add_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  have := fockRep_of_smul_vacuum_eq_zero _ _ h2
  rw [map_add, LinearMap.add_apply, fockRep_mode, fockOp_apply, contractLeft_one, add_zero,
    mul_one] at this
  change ι _ ((Finsupp.single (-1) 1).filter _) + ι _ ((Finsupp.single (-1) 1).filter _) = 0
    at this
  rw [Finsupp.filter_single_of_pos _
    (by show 2 * (-1 : ℤ) + neveuSchwarz.shift ≤ 0; norm_num [FermionSector.shift])] at this
  have h3 := congrArg (contractLeft (Q := modeForm neveuSchwarz) (Finsupp.lapply (-1))) this
  rw [map_add, contractLeft_ι, map_zero, Finsupp.lapply_apply, Finsupp.single_eq_same,
    map_one] at h3
  have h4 : algebraMap ℂ (ModeAlgebra neveuSchwarz) (1 + 1) = algebraMap ℂ _ 0 := by
    rw [map_add, map_one, map_zero]; exact h3
  exact absurd ((algebraMap ℂ (ModeAlgebra neveuSchwarz)).injective h4) (by norm_num)

/-- The anticommutator of two modes, `{ψ_{j+t}, ψ_{k+t}} = δ_{j+k+2t,0}`.
Catalogue: qt-def-free-majorana-fermion-cft. -/
theorem mode_mul_mode_add_swap (s : FermionSector) (j k : ℤ) :
    mode s j * mode s k + mode s k * mode s j =
      algebraMap ℂ (ModeAlgebra s) (if j + k + s.shift = 0 then 1 else 0) := by
  have hp : QuadraticMap.polar (modeForm s) (Finsupp.single j 1) (Finsupp.single k 1) =
      (2⁻¹ : ℂ) * (modePairing s (Finsupp.single j 1) (Finsupp.single k 1) +
        modePairing s (Finsupp.single k 1) (Finsupp.single j 1)) := by
    rw [modeForm, FunLike.coe_smul, QuadraticMap.polar_smul,
      LinearMap.BilinMap.polar_toQuadraticMap, smul_eq_mul]
  rw [mode, mode, CliffordAlgebra.ι_mul_ι_add_swap, hp]
  simp only [modePairing, Finsupp.linearCombination_single, one_smul, Finsupp.lapply_apply,
    Finsupp.single_apply]
  congr 1
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- Every element `x` of the mode algebra involves finitely many modes: past some `N`, every mode
graded-commutes with it, `ψ_{k+t} x = (-1)^{|x|} x ψ_{k+t}`.
Catalogue: qt-def-free-majorana-fermion-cft. -/
theorem exists_mode_mul_eq_involute_mul (s : FermionSector) (x : ModeAlgebra s) :
    ∃ N : ℕ, ∀ k : ℤ, N < k.natAbs → mode s k * x = CliffordAlgebra.involute x * mode s k := by
  have hs : 0 ≤ s.shift ∧ s.shift ≤ 1 := by cases s <;> exact ⟨by decide, by decide⟩
  induction x using CliffordAlgebra.induction with
  | algebraMap r => exact ⟨0, fun k _ => by rw [AlgHom.commutes, Algebra.commutes]⟩
  | ι v =>
    refine ⟨v.support.sup Int.natAbs + 1, fun k hk => ?_⟩
    have hB : modePairing s (Finsupp.single k 1) v + modePairing s v (Finsupp.single k 1) = 0 := by
      have hv : v (-k - s.shift) = 0 := by
        by_contra h
        have := Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.2 h)
        omega
      rw [modePairing, Finsupp.linearCombination_single, one_smul, Finsupp.lapply_apply, hv,
        zero_add, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [LinearMap.smul_apply, Finsupp.lapply_apply, Finsupp.single_apply, if_neg, smul_zero]
      rintro rfl
      exact Finsupp.mem_support_iff.1 hj (by rwa [show -(-j - s.shift) - s.shift = j by ring] at hv)
    have hp : QuadraticMap.polar (modeForm s) (Finsupp.single k 1) v = 0 := by
      rw [modeForm, FunLike.coe_smul, QuadraticMap.polar_smul,
        LinearMap.BilinMap.polar_toQuadraticMap, hB, smul_zero]
    have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := modeForm s) (Finsupp.single k 1) v
    rw [hp, map_zero] at h
    rw [CliffordAlgebra.involute_ι, neg_mul, mode]
    exact eq_neg_of_add_eq_zero_left h
  | mul x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    refine ⟨max N M, fun k hk => ?_⟩
    rw [← mul_assoc, hN k ((le_max_left N M).trans_lt hk), mul_assoc,
      hM k ((le_max_right N M).trans_lt hk), map_mul, mul_assoc]
  | add x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    refine ⟨max N M, fun k hk => ?_⟩
    rw [mul_add, hN k ((le_max_left N M).trans_lt hk), hM k ((le_max_right N M).trans_lt hk),
      map_add, add_mul]

/-- On each state only finitely many terms of `L_m` act: past some `R` they vanish.
Catalogue: qt-def-free-majorana-fermion-cft. -/
theorem exists_virasoroTerm_eq_zero (s : FermionSector) (m : ℤ) (v : SectorSpace s) :
    ∃ R : ℕ, ∀ k : ℤ, R < k.natAbs → virasoroTerm s m k v = 0 := by
  have hs : 0 ≤ s.shift ∧ s.shift ≤ 1 := by cases s <;> exact ⟨by decide, by decide⟩
  induction v using Submodule.Quotient.induction_on with
  | _ x =>
  obtain ⟨N, hN⟩ := exists_mode_mul_eq_involute_mul s x
  have kill : ∀ j : ℤ, N < j.natAbs → 0 < 2 * j + s.shift →
      mode s j • (Submodule.Quotient.mk x : SectorSpace s) = 0 := fun j hj hpos => by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, hN j hj, Submodule.Quotient.mk_eq_zero]
    exact (annihilatorIdeal s).smul_mem (CliffordAlgebra.involute x)
      (Submodule.subset_span ⟨j, hpos, rfl⟩)
  refine ⟨N + m.natAbs + 1, fun k hk => ?_⟩
  rw [virasoroTerm, LinearMap.smul_apply, DistribSMul.toLinearMap_apply, sub_smul]
  rcases lt_or_gt_of_ne (show k ≠ 0 by omega) with hneg | hpos
  · rw [eq_sub_of_add_eq (mode_mul_mode_add_swap s _ _), sub_smul, mul_smul,
      kill _ (by omega) (by omega), smul_zero, sub_zero, ← sub_smul, ← map_sub]
    have hc : ((if m - k - s.shift + k + s.shift = 0 then 1 else 0) : ℂ) -
        normalOrderingConstant s (m - k - s.shift) k = 0 := by
      unfold normalOrderingConstant
      split_ifs <;> first | (exfalso; omega) | norm_num
    rw [hc, map_zero, zero_smul, smul_zero]
  · have hc : normalOrderingConstant s (m - k - s.shift) k = 0 := by
      unfold normalOrderingConstant
      split_ifs <;> first | (exfalso; omega) | rfl
    rw [mul_smul, kill k (by omega) (by omega), smul_zero, hc, map_zero, zero_smul, sub_zero,
      smul_zero]

/-- Once the terms vanish on `v` past `R`, the truncations of `L_m` at `R' ≥ R` agree on `v`.
Catalogue: qt-def-free-majorana-fermion-cft. -/
theorem virasoroPartialSum_apply_of_le (s : FermionSector) (m : ℤ) {R R' : ℕ} (v : SectorSpace s)
    (hR : R ≤ R') (h : ∀ k : ℤ, R < k.natAbs → virasoroTerm s m k v = 0) :
    virasoroPartialSum s m R' v = virasoroPartialSum s m R v := by
  simp only [virasoroPartialSum, LinearMap.coe_sum, Finset.sum_apply]
  refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ hk => h k ?_).symm
  rw [Finset.mem_Icc] at hk
  omega

/-- `L_m v` is computed by any truncation past which the terms vanish on `v`.
Catalogue: qt-def-free-majorana-fermion-cft. -/
theorem virasoroMode_apply (s : FermionSector) (m : ℤ) {R : ℕ} (v : SectorSpace s)
    (h : ∀ k : ℤ, R < k.natAbs → virasoroTerm s m k v = 0) :
    virasoroMode s m v =
      virasoroPartialSum s m R v +
        ((if m = 0 ∧ s = .ramond then (16⁻¹ : ℂ) else 0) •
          (1 : Module.End ℂ (SectorSpace s))) v := by
  have H : ∀ w : SectorSpace s, ∃ R : ℕ, ∀ k : ℤ, R < k.natAbs → virasoroTerm s m k w = 0 :=
    exists_virasoroTerm_eq_zero s m
  simp only [virasoroMode, LinearMap.coe_mk, AddHom.coe_mk, dif_pos H]
  rw [← virasoroPartialSum_apply_of_le s m (R' := max R (H v).choose)
      _ (le_max_right _ _) (H v).choose_spec,
    virasoroPartialSum_apply_of_le s m _ (le_max_left _ _) h]

/-- The annihilation modes kill the vacuum.
Catalogue: qt-def-free-majorana-fermion-cft. -/
private lemma mode_smul_vacuum_of_pos (s : FermionSector) {k : ℤ} (hk : 0 < 2 * k + s.shift) :
    mode s k • vacuum s = 0 := by
  rw [vacuum, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨k, hk, rfl⟩

/-- `ψ_j ψ_l |0⟩ = δ_{j+l+2t,0} |0⟩` for an annihilation mode `ψ_j`.
Catalogue: qt-def-free-majorana-fermion-cft. -/
private lemma mode_smul_mode_smul_vacuum (s : FermionSector) (j l : ℤ)
    (hj : 0 < 2 * j + s.shift) :
    mode s j • mode s l • vacuum s =
      algebraMap ℂ (ModeAlgebra s) (if j + l + s.shift = 0 then 1 else 0) • vacuum s := by
  rw [← mul_smul, eq_sub_of_add_eq (mode_mul_mode_add_swap s j l), sub_smul, mul_smul,
    mode_smul_vacuum_of_pos s hj, smul_zero, sub_zero]

/-- Every term of `L_0` kills the vacuum.
Catalogue: qt-def-free-majorana-fermion-cft. -/
private lemma virasoroTerm_zero_vacuum (s : FermionSector) (k : ℤ) :
    virasoroTerm s 0 k (vacuum s) = 0 := by
  have hs : 0 ≤ s.shift ∧ s.shift ≤ 1 := by cases s <;> exact ⟨by decide, by decide⟩
  rw [virasoroTerm, LinearMap.smul_apply, DistribSMul.toLinearMap_apply, sub_smul]
  rcases lt_trichotomy (2 * k + s.shift) 0 with h | h | h
  · rw [mul_smul, mode_smul_mode_smul_vacuum s (0 - k - s.shift) k (by omega), ← sub_smul,
      ← map_sub]
    have hc : ((if 0 - k - s.shift + k + s.shift = 0 then 1 else 0) : ℂ) -
        normalOrderingConstant s (0 - k - s.shift) k = 0 := by
      unfold normalOrderingConstant
      split_ifs <;> first | (exfalso; omega) | norm_num
    rw [hc, map_zero, zero_smul, smul_zero]
  · have hk : 0 - k - s.shift = k := by omega
    have h2 := mode_mul_mode_add_swap s k k
    rw [if_pos (by omega)] at h2
    have hsq : mode s k * mode s k = algebraMap ℂ (ModeAlgebra s) 2⁻¹ := by
      have h2' : (2 : ℂ) • (mode s k * mode s k) = algebraMap ℂ _ 1 := by rw [two_smul, h2]
      rw [← inv_smul_smul₀ (two_ne_zero' ℂ) (mode s k * mode s k), h2', Algebra.smul_def,
        map_one, mul_one]
    have hc : normalOrderingConstant s k k = 2⁻¹ := by
      unfold normalOrderingConstant
      split_ifs <;> first | (exfalso; omega) | rfl
    rw [hk, hsq, hc, sub_self, smul_zero]
  · have hc : normalOrderingConstant s (0 - k - s.shift) k = 0 := by
      unfold normalOrderingConstant
      split_ifs <;> first | (exfalso; omega) | rfl
    rw [mul_smul, mode_smul_vacuum_of_pos s h, smul_zero, zero_sub, hc, map_zero, zero_smul,
      neg_zero, smul_zero]

/-- The Neveu–Schwarz vacuum has weight `0`: `L_0|0⟩_NS = 0`.
Catalogue: qt-def-free-majorana-fermion-cft. -/
theorem virasoroMode_zero_vacuum_neveuSchwarz :
    virasoroMode neveuSchwarz 0 (vacuum neveuSchwarz) = 0 := by
  rw [virasoroMode_apply neveuSchwarz 0 (R := 0) _ fun k _ => virasoroTerm_zero_vacuum _ k,
    virasoroPartialSum, LinearMap.sum_apply,
    Finset.sum_eq_zero fun k _ => virasoroTerm_zero_vacuum _ k, if_neg (by decide),
    LinearMap.smul_apply, Module.End.one_apply, zero_add]
  exact zero_smul ℂ (_ : SectorSpace neveuSchwarz)

/-- The Ramond ground state has weight `1/16`: `L_0|0⟩_R = 1/16 |0⟩_R`.
Catalogue: qt-def-free-majorana-fermion-cft. -/
theorem virasoroMode_zero_vacuum_ramond :
    virasoroMode ramond 0 (vacuum ramond) = (16⁻¹ : ℂ) • vacuum ramond := by
  rw [virasoroMode_apply ramond 0 (R := 0) _ fun k _ => virasoroTerm_zero_vacuum _ k,
    virasoroPartialSum, LinearMap.sum_apply,
    Finset.sum_eq_zero fun k _ => virasoroTerm_zero_vacuum _ k, if_pos ⟨rfl, rfl⟩,
    LinearMap.smul_apply, Module.End.one_apply, zero_add]

/-- Weight `1/2` of `ψ`: the relation `[L_m, ψ_r] = -(m/2 + r) ψ_{m+r}` at `m = 0`, `r = -1/2` on the
vacuum, `[L_0, ψ_{-1/2}]|0⟩ = ½ ψ_{-1/2}|0⟩` in `H_NS`.
Catalogue: qt-def-free-majorana-fermion-cft. -/
theorem virasoroMode_zero_commutator_mode_neg_half :
    virasoroMode neveuSchwarz 0 (mode neveuSchwarz (-1) • vacuum neveuSchwarz) -
        mode neveuSchwarz (-1) • virasoroMode neveuSchwarz 0 (vacuum neveuSchwarz) =
      (2⁻¹ : ℂ) • (mode neveuSchwarz (-1) • vacuum neveuSchwarz) := by
  have hs : neveuSchwarz.shift = 1 := rfl
  have hterm : ∀ k : ℤ, virasoroTerm neveuSchwarz 0 k
      (mode neveuSchwarz (-1) • vacuum neveuSchwarz) =
        if k = 0 then (2⁻¹ : ℂ) • (mode neveuSchwarz (-1) • vacuum neveuSchwarz) else 0 := by
    intro k
    rw [virasoroTerm, LinearMap.smul_apply, DistribSMul.toLinearMap_apply, sub_smul]
    rcases lt_trichotomy k 0 with h | rfl | h
    · rw [if_neg h.ne]
      rcases eq_or_lt_of_le (show k ≤ -1 by omega) with rfl | h'
      · rw [hs, show (((2 * -1 + 1 + 1 : ℤ) : ℂ) / 4) = 0 by norm_num]
        exact zero_smul ℂ (_ : SectorSpace neveuSchwarz)
      · have hc : normalOrderingConstant neveuSchwarz (0 - k - neveuSchwarz.shift) k = 1 := by
          unfold normalOrderingConstant
          split_ifs <;> first | (exfalso; omega) | rfl
        have e1 : mode neveuSchwarz (0 - k - neveuSchwarz.shift) •
            mode neveuSchwarz (-1) • vacuum neveuSchwarz = 0 := by
          rw [mode_smul_mode_smul_vacuum neveuSchwarz _ (-1) (by omega), if_neg (by omega),
            map_zero, zero_smul]
        have e2 : mode neveuSchwarz (0 - k - neveuSchwarz.shift) * mode neveuSchwarz k =
            algebraMap ℂ _ 1 -
              mode neveuSchwarz k * mode neveuSchwarz (0 - k - neveuSchwarz.shift) :=
          by rw [eq_sub_of_add_eq (mode_mul_mode_add_swap _ _ _), if_pos (by omega)]
        rw [e2, sub_smul, mul_smul, e1, smul_zero, sub_zero, hc, sub_self, smul_zero]
    · rw [if_pos rfl]
      have hc : normalOrderingConstant neveuSchwarz (0 - 0 - neveuSchwarz.shift) 0 = 0 := by
        unfold normalOrderingConstant
        split_ifs <;> first | (exfalso; omega) | rfl
      have e1 : mode neveuSchwarz 0 • mode neveuSchwarz (-1) • vacuum neveuSchwarz =
          vacuum neveuSchwarz := by
        rw [mode_smul_mode_smul_vacuum neveuSchwarz 0 (-1) (by omega), if_pos (by omega), map_one,
          one_smul]
      have e3 : (((2 * 0 + neveuSchwarz.shift + 1 : ℤ) : ℂ) / 4) = 2⁻¹ := by
        rw [hs]; norm_num
      rw [hc, map_zero, zero_smul, sub_zero, mul_smul, e1, e3,
        show 0 - 0 - neveuSchwarz.shift = -1 by omega]
    · rw [if_neg h.ne']
      have hc : normalOrderingConstant neveuSchwarz (0 - k - neveuSchwarz.shift) k = 0 := by
        unfold normalOrderingConstant
        split_ifs <;> first | (exfalso; omega) | rfl
      have e1 : mode neveuSchwarz k • mode neveuSchwarz (-1) • vacuum neveuSchwarz = 0 := by
        rw [mode_smul_mode_smul_vacuum neveuSchwarz k (-1) (by omega), if_neg (by omega),
          map_zero, zero_smul]
      rw [mul_smul, e1, smul_zero, hc, map_zero, zero_smul, sub_zero, smul_zero]
  rw [virasoroMode_zero_vacuum_neveuSchwarz, smul_zero, sub_zero,
    virasoroMode_apply neveuSchwarz 0 (R := 0) _ fun k hk => by rw [hterm, if_neg (by omega)],
    virasoroPartialSum, LinearMap.sum_apply, Nat.cast_zero, neg_zero,
    Finset.Icc_self, Finset.sum_singleton, hterm, if_pos rfl, if_neg (by decide),
    LinearMap.smul_apply, Module.End.one_apply]
  exact (congrArg _ (zero_smul ℂ (_ : SectorSpace neveuSchwarz))).trans
    (add_zero (_ : SectorSpace neveuSchwarz))

/-- `0 • v = 0` for the `ℂ`-action on a sector.
Catalogue: qt-def-free-majorana-fermion-cft. -/
private lemma zero_smul_sector {s : FermionSector} (v : SectorSpace s) : (0 : ℂ) • v = 0 :=
  zero_smul ℂ v

/-- `a • v + b • v = (a + b) • v` for the `ℂ`-action on a sector.
Catalogue: qt-def-free-majorana-fermion-cft. -/
private lemma add_smul_sector {s : FermionSector} (a b : ℂ) (v : SectorSpace s) :
    a • v + b • v = (a + b) • v :=
  (add_smul a b v).symm

/-- `1 • v = v` for the `ℂ`-action on a sector.
Catalogue: qt-def-free-majorana-fermion-cft. -/
private lemma one_smul_sector {s : FermionSector} (v : SectorSpace s) : (1 : ℂ) • v = v :=
  one_smul ℂ v

/-- `ψ_j ψ_a ψ_b |0⟩ = δ_{j+a+2t,0} ψ_b|0⟩ - δ_{j+b+2t,0} ψ_a|0⟩` for an annihilation
mode `ψ_j`.
Catalogue: qt-def-free-majorana-fermion-cft. -/
private lemma mode_smul_mode_smul_mode_smul_vacuum (s : FermionSector) (j a b : ℤ)
    (hj : 0 < 2 * j + s.shift) :
    mode s j • mode s a • mode s b • vacuum s =
      (if j + a + s.shift = 0 then (1 : ℂ) else 0) • mode s b • vacuum s -
        (if j + b + s.shift = 0 then (1 : ℂ) else 0) • mode s a • vacuum s := by
  rw [← mul_smul, eq_sub_of_add_eq (mode_mul_mode_add_swap s j a), sub_smul, mul_smul,
    mode_smul_mode_smul_vacuum s j b hj, algebraMap_smul, algebraMap_smul, smul_comm (mode s a)]

/-- `ψ_{-3/2} ψ_{-1/2}|0⟩ = -ψ_{-1/2} ψ_{-3/2}|0⟩` in `H_NS`.
Catalogue: qt-def-free-majorana-fermion-cft. -/
private lemma mode_neg_two_smul_mode_neg_one_smul_vacuum :
    mode neveuSchwarz (-2) • mode neveuSchwarz (-1) • vacuum neveuSchwarz =
      -(mode neveuSchwarz (-1) • mode neveuSchwarz (-2) • vacuum neveuSchwarz) := by
  rw [← mul_smul, ← mul_smul, eq_neg_iff_add_eq_zero, ← add_smul, mode_mul_mode_add_swap,
    if_neg (by norm_num [FermionSector.shift]), map_zero, zero_smul]

/-- The terms of `L_{-2}` on the Neveu–Schwarz vacuum; only `r = -3/2` survives.
Catalogue: qt-def-free-majorana-fermion-cft. -/
private lemma virasoroTerm_neg_two_vacuum (k : ℤ) :
    virasoroTerm neveuSchwarz (-2) k (vacuum neveuSchwarz) =
      if k = -2 then
        (-2⁻¹ : ℂ) • mode neveuSchwarz (-1) • mode neveuSchwarz (-2) • vacuum neveuSchwarz
      else 0 := by
  have hs : neveuSchwarz.shift = 1 := rfl
  have hc : normalOrderingConstant neveuSchwarz (-2 - k - neveuSchwarz.shift) k = 0 := by
    unfold normalOrderingConstant
    split_ifs <;> first | (exfalso; omega) | rfl
  rw [virasoroTerm, LinearMap.smul_apply, DistribSMul.toLinearMap_apply, sub_smul, hc, map_zero,
    zero_smul, sub_zero, mul_smul]
  rcases lt_trichotomy k (-2) with h | rfl | h
  · rw [if_neg h.ne, mode_smul_mode_smul_vacuum neveuSchwarz _ k (by omega), if_neg (by omega),
      map_zero, zero_smul, smul_zero]
  · rw [if_pos rfl, hs]
    norm_num
  · rw [if_neg h.ne']
    rcases eq_or_lt_of_le (show -1 ≤ k by omega) with rfl | h'
    · rw [hs, show (((2 * -1 + 1 + 1 : ℤ) : ℂ) / 4) = 0 by norm_num]
      exact zero_smul ℂ (_ : SectorSpace neveuSchwarz)
    · rw [mode_smul_vacuum_of_pos neveuSchwarz (by omega), smul_zero, smul_zero]

/-- The stress tensor state: `L_{-2}|0⟩_NS = ½ ψ_{-3/2} ψ_{-1/2}|0⟩`, the state of `T = ½ :ψ ∂ψ:`.
Catalogue: qt-def-free-majorana-fermion-cft. -/
theorem virasoroMode_neg_two_vacuum_neveuSchwarz :
    virasoroMode neveuSchwarz (-2) (vacuum neveuSchwarz) =
      (2⁻¹ : ℂ) • mode neveuSchwarz (-2) • mode neveuSchwarz (-1) • vacuum neveuSchwarz := by
  rw [virasoroMode_apply neveuSchwarz (-2) (R := 2) _ fun k hk => by
      rw [virasoroTerm_neg_two_vacuum, if_neg (by omega)],
    virasoroPartialSum, LinearMap.sum_apply,
    Finset.sum_eq_single (-2) (fun k _ hk => by rw [virasoroTerm_neg_two_vacuum, if_neg hk])
      (fun h => absurd (Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩) h),
    virasoroTerm_neg_two_vacuum, if_pos rfl, if_neg (by decide), LinearMap.smul_apply,
    Module.End.one_apply, zero_smul_sector, add_zero, mode_neg_two_smul_mode_neg_one_smul_vacuum]
  exact (neg_smul (2⁻¹ : ℂ) (mode neveuSchwarz (-1) • mode neveuSchwarz (-2) • vacuum neveuSchwarz :
    SectorSpace neveuSchwarz)).trans (smul_neg (2⁻¹ : ℂ) _).symm

/-- The terms of `L_2` on `ψ_{-1/2} ψ_{-3/2}|0⟩_NS`; only `r = 1/2, 3/2` survive.
Catalogue: qt-def-free-majorana-fermion-cft. -/
private lemma virasoroTerm_two_mode_mode_vacuum (k : ℤ) :
    virasoroTerm neveuSchwarz 2 k
        (mode neveuSchwarz (-1) • mode neveuSchwarz (-2) • vacuum neveuSchwarz) =
      (if k = 0 then (2⁻¹ : ℂ) else if k = 1 then -1 else 0) • vacuum neveuSchwarz := by
  have hs : neveuSchwarz.shift = 1 := rfl
  have hc : normalOrderingConstant neveuSchwarz (2 - k - neveuSchwarz.shift) k = 0 := by
    unfold normalOrderingConstant
    split_ifs <;> first | (exfalso; omega) | rfl
  have h3 := fun j (hj : 0 < 2 * j + neveuSchwarz.shift) =>
    mode_smul_mode_smul_mode_smul_vacuum neveuSchwarz j (-1) (-2) hj
  rw [virasoroTerm, LinearMap.smul_apply, DistribSMul.toLinearMap_apply, sub_smul, hc, map_zero,
    zero_smul, sub_zero, mul_smul]
  rcases lt_trichotomy k 0 with h | rfl | h
  · rw [if_neg h.ne, if_neg (by omega), zero_smul_sector, ← mul_smul,
      eq_sub_of_add_eq (mode_mul_mode_add_swap neveuSchwarz _ k), if_neg (by omega), map_zero,
      zero_sub, neg_smul, mul_smul, h3 _ (by omega), if_neg (by omega), if_neg (by omega),
      zero_smul_sector, zero_smul_sector, sub_zero, smul_zero, neg_zero, smul_zero]
  · rw [if_pos rfl, h3 0 (by omega), if_pos (by omega), if_neg (by omega), zero_smul_sector,
      sub_zero, sub_zero, one_smul_sector,
      mode_smul_mode_smul_vacuum neveuSchwarz _ (-2) (by omega), if_pos (by omega),
      map_one, one_smul, hs]
    norm_num
  · rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | h'
    · rw [if_neg (by decide), if_pos rfl, h3 1 (by omega), if_neg (by omega), if_pos (by omega),
        zero_smul_sector, zero_sub, one_smul_sector, smul_neg,
        mode_smul_mode_smul_vacuum neveuSchwarz _ (-1) (by omega), if_pos (by omega), map_one,
        one_smul, hs]
      norm_num
      exact (congrArg Neg.neg (one_smul ℂ (vacuum neveuSchwarz))).trans
        (neg_one_smul ℂ (vacuum neveuSchwarz)).symm
    · rw [if_neg (by omega), if_neg (by omega), zero_smul_sector, h3 k (by omega),
        if_neg (by omega),
        if_neg (by omega), zero_smul_sector, zero_smul_sector, sub_zero, smul_zero, smul_zero]

/-- Central charge `c = 1/2` at an instance, `L_2 L_{-2}|0⟩_NS = (c/2)|0⟩ = ¼|0⟩`.
Catalogue: qt-def-free-majorana-fermion-cft. -/
theorem virasoroMode_two_virasoroMode_neg_two_vacuum_neveuSchwarz :
    virasoroMode neveuSchwarz 2 (virasoroMode neveuSchwarz (-2) (vacuum neveuSchwarz)) =
      (4⁻¹ : ℂ) • vacuum neveuSchwarz := by
  have hL : virasoroMode neveuSchwarz 2
      (mode neveuSchwarz (-1) • mode neveuSchwarz (-2) • vacuum neveuSchwarz) =
        (-2⁻¹ : ℂ) • vacuum neveuSchwarz := by
    rw [virasoroMode_apply neveuSchwarz 2 (R := 1) _ fun k hk => by
        rw [virasoroTerm_two_mode_mode_vacuum, if_neg (by omega), if_neg (by omega),
          zero_smul_sector],
      virasoroPartialSum, LinearMap.sum_apply]
    simp only [virasoroTerm_two_mode_mode_vacuum]
    rw [if_neg (by decide), LinearMap.smul_apply, Module.End.one_apply, zero_smul_sector, add_zero,
      show Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} by decide]
    norm_num
    rw [zero_smul_sector, zero_add, add_smul_sector]
    norm_num
  have hX : ∀ X : SectorSpace neveuSchwarz, virasoroMode neveuSchwarz 2 ((2⁻¹ : ℂ) • -X) =
      (-2⁻¹ : ℂ) • virasoroMode neveuSchwarz 2 X := fun X =>
    (congrArg (virasoroMode neveuSchwarz 2)
      ((smul_neg (2⁻¹ : ℂ) X).trans (neg_smul (2⁻¹ : ℂ) X).symm)).trans
      (map_smul (virasoroMode neveuSchwarz 2) (-2⁻¹ : ℂ) X)
  rw [virasoroMode_neg_two_vacuum_neveuSchwarz, mode_neg_two_smul_mode_neg_one_smul_vacuum, hX, hL]
  exact (smul_smul (-2⁻¹ : ℂ) (-2⁻¹) (vacuum neveuSchwarz)).trans
    (congrArg (· • vacuum neveuSchwarz) (by norm_num : (-2⁻¹ : ℂ) * -2⁻¹ = 4⁻¹))

/-- The vacuum tensor `|0⟩_R ⊗ |0⟩_R` lies in the Ramond sector `(H_R ⊗ H̄_R)^even` of the Ising
model.
Catalogue: qt-def-ising-spin-operator. -/
theorem vacuum_tmul_vacuum_mem_ramondEvenStates :
    vacuum ramond ⊗ₜ[ℂ] vacuum ramond ∈ ramondEvenStates :=
  ⟨⟨_, vacuum_mem_evenStates ramond⟩ ⊗ₜ ⟨_, vacuum_mem_evenStates ramond⟩, rfl⟩

/-- Non-instance: the one-fermion state `ψ_{-1/2}|0⟩` is not a ground state of `H_NS`, since
`ψ_{1/2} ψ_{-1/2}|0⟩ = |0⟩ ≠ 0`.
Catalogue: qt-def-ising-spin-operator. -/
theorem mode_neg_half_smul_vacuum_not_mem_groundStates :
    mode neveuSchwarz (-1) • vacuum neveuSchwarz ∉ groundStates neveuSchwarz := by
  intro h
  simp only [groundStates, Submodule.mem_iInf, LinearMap.mem_ker,
    DistribSMul.toLinearMap_apply] at h
  have h0 := h 0 (by decide)
  have hv : mode neveuSchwarz 0 • vacuum neveuSchwarz = 0 := mode_smul_vacuum_eq_zero.1
  have ha := mode_mul_mode_add_swap neveuSchwarz 0 (-1)
  rw [if_pos (by decide), map_one] at ha
  have : vacuum neveuSchwarz = 0 := by
    calc vacuum neveuSchwarz = (1 : ModeAlgebra neveuSchwarz) • vacuum neveuSchwarz :=
          (one_smul _ _).symm
      _ = _ := by rw [← ha, add_smul, mul_smul, mul_smul, h0, hv, smul_zero, add_zero]
  exact vacuum_ne_zero _ this

/-- No tensor of `ψ_0|0⟩_R` and a nonzero state is a Ramond state of the Ising model. -/
private lemma ramond_zeroMode_smul_vacuum_tmul_not_mem {w : SectorSpace ramond} (hw : w ≠ 0) :
    (mode ramond 0 • vacuum ramond) ⊗ₜ[ℂ] w ∉ ramondEvenStates := fun h => by
  have h1 := (ComplementaryLemmas.IsingRamond.mem_ramondEvenStates.1 h).1
  have := IsAddTorsionFree.of_isTorsionFree ℂ (SectorSpace ramond ⊗[ℂ] SectorSpace ramond)
  rw [LinearMap.rTensor_tmul, parity_mode_smul_vacuum, TensorProduct.neg_tmul] at h1
  exact ComplementaryLemmas.RationalCFT.tmul_ne_zero ramond_zeroMode_smul_vacuum_ne_zero hw
    (neg_eq_self.1 h1)

/-- Non-instance: the odd tensor `ψ_0|0⟩_R ⊗ |0⟩_R` is not in `(H_R ⊗ H̄_R)^even`.
Catalogue: qt-def-ising-spin-operator. -/
theorem ramond_zeroMode_smul_vacuum_tmul_vacuum_not_mem_ramondEvenStates :
    (mode ramond 0 • vacuum ramond) ⊗ₜ[ℂ] vacuum ramond ∉ ramondEvenStates :=
  ramond_zeroMode_smul_vacuum_tmul_not_mem (vacuum_ne_zero ramond)

/-- Non-instance: `ψ_0|0⟩_R ⊗ ψ_0|0⟩_R` is even under the total parity, but it is not in
`(H_R ⊗ H̄_R)^even`, which would otherwise hold two ground states of weight `(1/16, 1/16)`.
Catalogue: qt-def-ising-spin-operator. -/
theorem ramond_zeroMode_tmul_zeroMode_not_mem_ramondEvenStates :
    (mode ramond 0 • vacuum ramond) ⊗ₜ[ℂ] (mode ramond 0 • vacuum ramond) ∉ ramondEvenStates :=
  ramond_zeroMode_smul_vacuum_tmul_not_mem ramond_zeroMode_smul_vacuum_ne_zero

end MajoranaFermion

namespace ComplementaryLemmas.IsingRamond

open MajoranaFermion FermionSector

/-- The Virasoro modes of both factors keep the Ramond states of the Ising model. -/
theorem virasoroMode_mem_ramondEvenStates {t : SectorSpace ramond ⊗[ℂ] SectorSpace ramond}
    (ht : t ∈ ramondEvenStates) (m : ℤ) :
    (virasoroMode ramond m).rTensor _ t ∈ ramondEvenStates ∧
      (virasoroMode ramond m).lTensor _ t ∈ ramondEvenStates := by
  have hc := Majorana.parity_mul_virasoroMode ramond m
  rw [mem_ramondEvenStates] at ht
  simp only [mem_ramondEvenStates]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← Module.End.mul_apply, ← LinearMap.rTensor_mul, hc, LinearMap.rTensor_mul,
      Module.End.mul_apply, ht.1]
  · rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
      LinearMap.comp_apply, ht.2]
  · rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
      LinearMap.comp_apply, ht.1]
  · rw [← Module.End.mul_apply, ← LinearMap.lTensor_mul, hc, LinearMap.lTensor_mul,
      Module.End.mul_apply, ht.2]

/-- **There is exactly one state of weight `(1/16, 1/16)`** among the Ramond states of the Ising
model, up to a factor: the tensor `|0⟩ ⊗ |0⟩`, which the spin field creates. -/
theorem exists_eq_smul_vacuum_tmul_vacuum {t : SectorSpace ramond ⊗[ℂ] SectorSpace ramond}
    (ht : t ∈ ramondEvenStates)
    (h₁ : (virasoroMode ramond 0).rTensor _ t = (16⁻¹ : ℂ) • t)
    (h₂ : (virasoroMode ramond 0).lTensor _ t = (16⁻¹ : ℂ) • t) :
    ∃ a : ℂ, t = a • vacuum ramond ⊗ₜ vacuum ramond := by
  let A : SectorSpace ramond →ₗ[ℂ] SectorSpace ramond × SectorSpace ramond :=
    (virasoroMode ramond 0 - (16⁻¹ : ℂ) • LinearMap.id).prod (parity ramond - LinearMap.id)
  have hA (x) (hx : A x = 0) : ∃ a : ℂ, x = a • vacuum ramond :=
    Majorana.exists_eq_smul_vacuum_ramond (sub_eq_zero.1 congr($(hx).1))
      (sub_eq_zero.1 congr($(hx).2))
  rw [mem_ramondEvenStates] at ht
  refine RationalCFT.eq_smul_tmul hA hA
    (RationalCFT.rTensor_prod_eq_zero ?_ ?_) (RationalCFT.lTensor_prod_eq_zero ?_ ?_)
  · rw [LinearMap.rTensor_sub, LinearMap.rTensor_smul, LinearMap.rTensor_id, LinearMap.sub_apply,
      h₁, LinearMap.smul_apply, LinearMap.id_apply, sub_self]
  · rw [LinearMap.rTensor_sub, LinearMap.rTensor_id, LinearMap.sub_apply, ht.1, LinearMap.id_apply,
      sub_self]
  · rw [LinearMap.lTensor_sub, LinearMap.lTensor_smul, LinearMap.lTensor_id, LinearMap.sub_apply,
      h₂, LinearMap.smul_apply, LinearMap.id_apply, sub_self]
  · rw [LinearMap.lTensor_sub, LinearMap.lTensor_id, LinearMap.sub_apply, ht.2, LinearMap.id_apply,
      sub_self]

end ComplementaryLemmas.IsingRamond

namespace IsingSpinField

variable {H : Type*} [AddCommGroup H] [Module ℂ H]
  [LieRingModule (VirasoroAlgebra × VirasoroAlgebra) H]
  [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H]

/-- Non-instance: a zero state space carries no spin field (`σ` creates a nonzero state).
Catalogue: qt-def-ising-spin-operator. -/
theorem isEmpty_of_subsingleton [Subsingleton H] : IsEmpty (IsingSpinField H) :=
  ⟨fun S => S.field_vacuum_ne_zero (Subsingleton.elim _ _)⟩

/-- The Ramond ground state `|a⟩ = σ(0)|0⟩` created by the spin field has `L_0`-weight `1/16`.
Catalogue: qt-def-ising-spin-operator. -/
theorem lie_L_zero_field_vacuum (S : IsingSpinField H) :
    ⁅((L 0, 0) : VirasoroAlgebra × VirasoroAlgebra), S.field 0 0 S.vacuum⁆ =
      (1 / 16 : ℂ) • S.field 0 0 S.vacuum := by
  have hp := S.isPrimaryField
  unfold VirasoroAlgebra.IsPrimaryField at hp
  have h := congrArg (fun T : Module.End ℂ H => T S.vacuum) (hp 0 0 0).1
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LieModule.toEnd_apply_apply,
    (S.vacuum_invariant 0 (by norm_num)).1, map_zero, sub_zero] at h
  rw [show ((0 : ℤ) : ℝ) = 0 from Int.cast_zero, sub_zero] at h
  rw [h]
  norm_num

/-- Non-instance: a trivial `Vir × Vir`-module carries no spin field, since `L_0` must act on
`σ(0)|0⟩ ≠ 0` with eigenvalue `1/16`; every inhabitant needs a nontrivial Virasoro module.
Catalogue: qt-def-ising-spin-operator. -/
theorem isEmpty_of_isTrivial [LieModule.IsTrivial (VirasoroAlgebra × VirasoroAlgebra) H] :
    IsEmpty (IsingSpinField H) :=
  ⟨fun S => by
    have h := S.lie_L_zero_field_vacuum
    rw [LieModule.IsTrivial.trivial, eq_comm, smul_eq_zero] at h
    exact h.elim (by norm_num) S.field_vacuum_ne_zero⟩

end IsingSpinField

namespace ComplementaryLemmas.SpinField

open MajoranaFermion FermionSector IsingRamond

/-- **The Ising model has a spin field.** Its states are the even states of two copies of a free
Majorana fermion. -/
theorem exists_isingSpinField :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Module ℂ H)
      (_ : LieRingModule (VirasoroAlgebra × VirasoroAlgebra) H)
      (_ : LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H), Nonempty (IsingSpinField H) :=
  ⟨IsingSpace, inferInstance, inferInstance, inferInstance, inferInstance, ⟨isingSpinField⟩⟩

/-- The Neveu-Schwarz sector has no states of weight `1/16`. -/
theorem eq_zero_of_neveuSchwarz {t : SectorSpace neveuSchwarz ⊗[ℂ] SectorSpace neveuSchwarz}
    (h : (virasoroMode neveuSchwarz 0).rTensor _ t = (16⁻¹ : ℂ) • t) : t = 0 := by
  let T : Module.End ℂ (SectorSpace neveuSchwarz) :=
    virasoroMode neveuSchwarz 0 - (16⁻¹ : ℂ) • LinearMap.id
  have hT : Function.Injective T := (injective_iff_map_eq_zero _).2 fun v hv => by
    by_contra h0
    obtain ⟨m, hm⟩ := Majorana.exists_eq_of_neveuSchwarz (sub_eq_zero.1 hv) h0
    have h8 : ((1 : ℕ) : ℂ) = (8 * m : ℕ) := by
      push_cast
      linear_combination (16 : ℂ) * hm
    have := Nat.cast_injective h8
    omega
  refine (map_eq_zero_iff _ (Module.Flat.rTensor_preserves_injective_linearMap
    (M := SectorSpace neveuSchwarz) _ hT)).1 ?_
  rw [LinearMap.rTensor_sub, LinearMap.rTensor_smul, LinearMap.rTensor_id, LinearMap.sub_apply, h,
    LinearMap.smul_apply, LinearMap.id_apply, sub_self]

/-- **The state that the spin field creates is the only state of the Ising model of weight
`(1/16, 1/16)`**, up to a factor. -/
theorem exists_eq_smul_field_vacuum {v : IsingSpace}
    (h₁ : ⁅((L 0, 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ = (16⁻¹ : ℂ) • v)
    (h₂ : ⁅((0, L 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ = (16⁻¹ : ℂ) • v) :
    ∃ a : ℂ, v = a • isingSpinField.field 0 0 isingSpinField.vacuum := by
  rw [IsingSpace.lie_L_zero] at h₁
  rw [IsingSpace.lie_zero_L] at h₂
  obtain ⟨a, ha⟩ := exists_eq_smul_vacuum_tmul_vacuum v.2.2
    (congrArg (fun x : IsingSpace => x.2.1) h₁) (congrArg (fun x : IsingSpace => x.2.1) h₂)
  refine ⟨a, ?_⟩
  rw [show isingSpinField.field 0 0 isingSpinField.vacuum = _ from isingField_vacuum, ← map_smul]
  exact Prod.ext (Subtype.ext (eq_zero_of_neveuSchwarz
    (congrArg (fun x : IsingSpace => x.1.1) h₁))) (Subtype.ext ha)

end ComplementaryLemmas.SpinField

namespace DiracFermion

open FermionSector MajoranaFermion

/-- The Dirac modes anticommute among themselves: `{ψ_r, ψ_s} = 0`, the `i` cancelling the two
Majorana anticommutators.
Catalogue: qt-def-complex-dirac-fermion. -/
theorem mode_mul_mode_add_swap (s : FermionSector) (k l : ℤ) :
    mode s k * mode s l + mode s l * mode s k = 0 := by
  rw [mode, mode, ι_mul_ι_add_swap, QuadraticMap.polar_prod, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel,
    map_zero]

/-- With its conjugate `ψ̄ = ψ₁ - i ψ₂`, `{ψ_{1/2}, ψ̄_{-1/2}} = 2` in the Neveu–Schwarz
sector.
Catalogue: qt-def-complex-dirac-fermion. -/
theorem mode_mul_conj_add_swap :
    mode neveuSchwarz 0 *
        ι _ (Finsupp.single (-1) 1, -Complex.I • Finsupp.single (-1) 1) +
      ι _ (Finsupp.single (-1) 1, -Complex.I • Finsupp.single (-1) 1) * mode neveuSchwarz 0 =
      2 := by
  rw [mode, ι_mul_ι_add_swap, QuadraticMap.polar_prod, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, smul_smul, polar_modeForm, modePairing_single,
    modePairing_single]
  norm_num [FermionSector.shift, Complex.I_mul_I]
  exact map_ofNat _ 2

end DiracFermion

namespace ToroidalModel

/-- The relation `[α^μ_m, α^μ_{-m}] = m` at `m = 2` on a momentum state.
Catalogue: qt-def-bosonic-oscillator-modes-alpha-mu-n. -/
theorem alpha_two_commutator {d : ℕ} (i : Fin d ⊕ Fin d) (p : Fin d ⊕ Fin d → ℝ) :
    (alpha i 2 * alpha i (-2) - alpha i (-2) * alpha i 2) (momentumState p) =
      (2 : ℂ) • momentumState p := by
  have h2 : alpha i 2 =
      ((1 + 1 : ℕ) : ℂ) • Finsupp.mapRange.linearMap (pderiv (i, 1)).toLinearMap := rfl
  have hm2 : alpha i (-2) = Finsupp.mapRange.linearMap (LinearMap.mulLeft ℂ (X (i, 1))) := rfl
  rw [h2, hm2]
  simp only [Nat.reduceAdd, Nat.cast_ofNat, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    momentumState, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
    Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, LinearMap.mulLeft_apply, mul_one,
    Derivation.coeFn_coe, pderiv_X, Pi.single_eq_same, Finsupp.smul_single,
    Derivation.map_one_eq_zero, Finsupp.single_zero, Finsupp.mapRange_zero, smul_zero, sub_zero]

/-- The zero modes measure the momenta, `a^μ_0 |p_L, p_R⟩ = p_L^μ |p_L, p_R⟩` and
`ā^μ_0 |p_L, p_R⟩ = p_R^μ |p_L, p_R⟩`.
Catalogue: qt-def-bosonic-oscillator-modes-alpha-mu-n. -/
theorem alpha_zero_momentumState {d : ℕ} (i : Fin d ⊕ Fin d) (p : Fin d ⊕ Fin d → ℝ) :
    alpha i 0 (momentumState p) = (p i : ℂ) • momentumState p := by
  change Finsupp.lsum ℂ (fun q => (q i : ℂ) • Finsupp.lsingle q) (Finsupp.single p 1) = _
  rw [Finsupp.lsum_single]
  rfl

/-- The Sugawara `L_0` measures the left momentum, `L_0|p⟩ = ½ |p_L|² |p⟩`.
Catalogue: qt-def-free-boson-cft. -/
theorem virasoroMode_zero_momentumState {d : ℕ} (p : Fin d ⊕ Fin d → ℝ) :
    virasoroMode 0 (momentumState p) =
      ((2⁻¹ : ℂ) * ∑ μ, (p (.inl μ) : ℂ) ^ 2) • momentumState p := by
  have h1 : (1 : Fock d) = basisMonomials _ ℂ 0 := by rw [coe_basisMonomials]; rfl
  rw [virasoroMode, sugawaraMode, momentumState, h1, Finsupp.lsum_single,
    Module.Basis.constr_basis, modeBound, Finsupp.support_zero, Finset.sup_empty, Nat.bot_eq_zero,
    Nat.cast_zero,
    sub_zero, Finset.Icc_self]
  simp only [Finset.sum_singleton, normalOrderedProduct, le_refl, if_true, sub_zero,
    Module.End.mul_apply, ← one_def, ← h1]
  change (2⁻¹ : ℂ) • ∑ μ, alpha _ 0 (alpha _ 0 (momentumState p)) = _ • momentumState p
  simp only [alpha_zero_momentumState, map_smul, smul_smul, ← Finset.sum_smul, Finset.mul_sum,
    pow_two]

/-- The antiholomorphic Sugawara `L̄_0` measures the right momentum,
`L̄_0|p⟩ = ½ |p_R|² |p⟩`.
Catalogue: qt-def-free-boson-cft. -/
theorem virasoroModeBar_zero_momentumState {d : ℕ} (p : Fin d ⊕ Fin d → ℝ) :
    virasoroModeBar 0 (momentumState p) =
      ((2⁻¹ : ℂ) * ∑ μ, (p (.inr μ) : ℂ) ^ 2) • momentumState p := by
  have h1 : (1 : Fock d) = basisMonomials _ ℂ 0 := by rw [coe_basisMonomials]; rfl
  rw [virasoroModeBar, sugawaraMode, momentumState, h1, Finsupp.lsum_single,
    Module.Basis.constr_basis, modeBound, Finsupp.support_zero, Finset.sup_empty, Nat.bot_eq_zero,
    Nat.cast_zero, sub_zero, Finset.Icc_self]
  simp only [Finset.sum_singleton, normalOrderedProduct, le_refl, if_true, sub_zero,
    Module.End.mul_apply, ← one_def, ← h1]
  change (2⁻¹ : ℂ) • ∑ μ, alpha _ 0 (alpha _ 0 (momentumState p)) = _ • momentumState p
  simp only [alpha_zero_momentumState, map_smul, smul_smul, ← Finset.sum_smul, Finset.mul_sum,
    pow_two]

/-- The first descendant of a momentum state: `L_{-1}|p⟩ = ∑_μ p_L^μ α^μ_{-1}|p⟩` (so
`L_{-1}|0⟩ = 0` at `p = 0`).
Catalogue: qt-def-free-boson-cft. -/
theorem virasoroMode_neg_one_momentumState {d : ℕ} (p : Fin d ⊕ Fin d → ℝ) :
    virasoroMode (-1) (momentumState p) =
      ∑ μ, (p (.inl μ) : ℂ) • alpha (.inl μ) (-1) (momentumState p) := by
  have h1 : (1 : Fock d) = basisMonomials _ ℂ 0 := by rw [coe_basisMonomials]; rfl
  rw [virasoroMode, sugawaraMode, momentumState, h1, Finsupp.lsum_single,
    Module.Basis.constr_basis, modeBound, Finsupp.support_zero, Finset.sup_empty, Nat.bot_eq_zero,
    Nat.cast_zero, sub_zero, show Finset.Icc (-1 : ℤ) 0 = {-1, 0} by decide,
    ← one_def, ← h1]
  simp only [Finset.sum_pair (show (-1 : ℤ) ≠ 0 by decide), normalOrderedProduct,
    Module.End.mul_apply, Int.reduceLE, if_true, if_false, le_refl,
    sub_zero, sub_self]
  have hp : (Finsupp.single p 1 : StateSpace d) = momentumState p := rfl
  simp only [hp, alpha_zero_momentumState, map_smul, ← two_smul ℂ, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]

/-- The coefficient of `z^k`, `k ∈ ℕ`.
Catalogue: qt-def-vertex-operator. -/
private lemma realCoeff_natCast {d : ℕ} (F : ℕ → Fock d) (k : ℕ) : realCoeff F k = F k := by
  have h : ∃ j : ℕ, (k : ℝ) = j := ⟨k, rfl⟩
  rw [realCoeff, dif_pos h]
  exact congrArg F (Nat.cast_injective h.choose_spec).symm

/-- No negative powers. Catalogue: qt-def-vertex-operator. -/
private lemma realCoeff_of_neg {d : ℕ} (F : ℕ → Fock d) {a : ℝ} (ha : a < 0) :
    realCoeff F a = 0 := by
  rw [realCoeff, dif_neg]
  rintro ⟨k, rfl⟩
  exact absurd ha (not_lt.2 (Nat.cast_nonneg k))

/-- Catalogue: qt-def-vertex-operator. -/
private lemma expCoeff_zero {d : ℕ} (x : ℕ → Fock d) : expCoeff x 0 = 1 := by
  rw [expCoeff]

/-- Catalogue: qt-def-vertex-operator. -/
private lemma expCoeff_one {d : ℕ} (x : ℕ → Fock d) : expCoeff x 1 = x 1 := by
  rw [expCoeff, Fin.sum_univ_one, Fin.val_zero, Nat.sub_zero, expCoeff_zero, mul_one, zero_add,
    Nat.cast_one, inv_one, one_smul]

/-- `V(z, z̄)|0⟩ = e^{ip·x} E⁻(z) E⁻(z̄)|0⟩`, the annihilation part acting trivially.
Catalogue: qt-def-vertex-operator. -/
private lemma vertexOperator_vacuum {d : ℕ} (p : Fin d ⊕ Fin d → ℝ) (a b : ℝ) :
    vertexOperator p a b (momentumState 0) = Finsupp.single p
      (realCoeff (expCoeff (creationSeries p Sum.inl)) a *
        realCoeff (expCoeff (creationSeries p Sum.inr)) b) := by
  have h1 : (1 : MvPolynomial Bool (Fock d)) = basisMonomials Bool (Fock d) 0 := by
    rw [coe_basisMonomials]; rfl
  rw [vertexOperator, momentumState, Finsupp.lsum_single, LinearMap.comp_apply,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, h1, LinearMap.restrictScalars_apply,
    Module.Basis.constr_basis, Finsupp.lsingle_apply, zero_add]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, Finsupp.coe_zero,
    Nat.cast_zero, add_zero]

/-- The vertex operator creates the momentum state: `V_{0,0}|0⟩ = |p, p̄⟩`.
Catalogue: qt-def-vertex-operator. -/
theorem vertexOperator_zero_zero_vacuum {d : ℕ} (p : Fin d ⊕ Fin d → ℝ) :
    vertexOperator p 0 0 (momentumState 0) = momentumState p := by
  have h0 := realCoeff_natCast (d := d) (expCoeff (creationSeries p Sum.inl)) 0
  have h0' := realCoeff_natCast (d := d) (expCoeff (creationSeries p Sum.inr)) 0
  rw [Nat.cast_zero] at h0 h0'
  rw [vertexOperator_vacuum, h0, h0', expCoeff_zero, expCoeff_zero, mul_one, momentumState]

/-- `V(z, z̄)|0⟩` is regular at `0`: `V_{a,b}|0⟩ = 0` if `a < 0` or `b < 0`.
Catalogue: qt-def-vertex-operator. -/
theorem vertexOperator_vacuum_of_neg {d : ℕ} (p : Fin d ⊕ Fin d → ℝ) {a b : ℝ}
    (h : a < 0 ∨ b < 0) : vertexOperator p a b (momentumState 0) = 0 := by
  rw [vertexOperator_vacuum]
  rcases h with h | h
  · rw [realCoeff_of_neg _ h, zero_mul, Finsupp.single_zero]
  · rw [realCoeff_of_neg _ h, mul_zero, Finsupp.single_zero]

/-- The first descendant, `V_{1,0}|0⟩ = ∑_μ p^μ α^μ_{-1}|p, p̄⟩` (the coefficient of `z` in
`exp(∑ p·α_{-n} z^n/n)|p⟩`).
Catalogue: qt-def-vertex-operator. -/
theorem vertexOperator_one_zero_vacuum {d : ℕ} (p : Fin d ⊕ Fin d → ℝ) :
    vertexOperator p 1 0 (momentumState 0) =
      ∑ μ, (p (.inl μ) : ℂ) • alpha (.inl μ) (-1) (momentumState p) := by
  have h1 := realCoeff_natCast (d := d) (expCoeff (creationSeries p Sum.inl)) 1
  have h0 := realCoeff_natCast (d := d) (expCoeff (creationSeries p Sum.inr)) 0
  rw [Nat.cast_one] at h1
  rw [Nat.cast_zero] at h0
  have hα : ∀ μ, alpha (.inl μ) (-1) (momentumState p) = Finsupp.single p (X (.inl μ, 0)) :=
    fun μ => by
    change Finsupp.mapRange.linearMap (LinearMap.mulLeft ℂ (X (Sum.inl μ, 0)))
      (Finsupp.single p 1) = _
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, LinearMap.mulLeft_apply,
      mul_one]
  rw [vertexOperator_vacuum, h1, h0, expCoeff_one, expCoeff_zero, mul_one, creationSeries,
    Finsupp.single_finsetSum]
  simp only [hα, Finsupp.smul_single, Nat.sub_self]

/-- Test for the annihilation part: `V_{-1,0} α^μ_{-1}|0⟩ = -p^μ |p, p̄⟩`, the `z^{-1}`
coefficient of `exp(-p·α_1 z^{-1}) α^μ_{-1}|0⟩ = (α^μ_{-1} - p^μ z^{-1})|0⟩`, shifted to `|p⟩`.
Catalogue: qt-def-vertex-operator. -/
theorem vertexOperator_neg_one_zero_alpha_vacuum {d : ℕ} (p : Fin d ⊕ Fin d → ℝ) (μ : Fin d) :
    vertexOperator p (-1) 0 (alpha (.inl μ) (-1) (momentumState 0)) =
      -(p (.inl μ) : ℂ) • momentumState p := by
  have hα : alpha (.inl μ) (-1) (momentumState 0) =
      Finsupp.single (0 : Fin d ⊕ Fin d → ℝ) (X (.inl μ, 0)) := by
    change Finsupp.mapRange.linearMap (LinearMap.mulLeft ℂ (X (Sum.inl μ, 0)))
      (Finsupp.single 0 1) = _
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, LinearMap.mulLeft_apply,
      mul_one]
  have hT : annihilationPart p (X (.inl μ, 0)) =
      (X (Sum.inl μ, 0) : Fock d) • basisMonomials Bool (Fock d) 0 -
        algebraMap ℂ (Fock d) (p (.inl μ)) •
          basisMonomials Bool (Fock d) (Finsupp.single false 1) := by
    rw [annihilationPart, aeval_X, coe_basisMonomials]
    simp only [Sum.isRight_inl, zero_add, pow_one, smul_monomial, smul_eq_mul, mul_one,
      MvPolynomial.C_mul_X_eq_monomial, ← MvPolynomial.C_apply]
    rw [MvPolynomial.smul_eq_C_mul, ← map_mul, mul_one]
  have h0 := realCoeff_natCast (d := d) (expCoeff (creationSeries p Sum.inl)) 0
  have h0' := realCoeff_natCast (d := d) (expCoeff (creationSeries p Sum.inr)) 0
  rw [Nat.cast_zero] at h0 h0'
  rw [hα, vertexOperator, Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, hT, LinearMap.restrictScalars_apply, map_sub, map_smul, map_smul,
    Module.Basis.constr_basis, Module.Basis.constr_basis, Finsupp.lsingle_apply, zero_add]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, Finsupp.coe_zero,
    Finsupp.single_eq_same, Nat.cast_zero, Nat.cast_one, add_zero, neg_add_cancel,
    Finsupp.single_eq_of_ne (show true ≠ false by decide), h0, h0', expCoeff_zero, mul_one,
    realCoeff_of_neg _ (show (-1 : ℝ) < 0 by norm_num), zero_sub, smul_eq_mul]
  rw [momentumState, Finsupp.smul_single, Algebra.smul_def, mul_one, map_neg]

/-- Non-instance of `V(z)(1 + z)`: at momentum `0` the vertex operator is the identity field, with
no `z`-coefficient on the vacuum, `V_{1,0}|0⟩ = 0`.
Catalogue: qt-def-vertex-operator. -/
theorem vertexOperator_zero_one_zero_vacuum (d : ℕ) :
    vertexOperator (0 : Fin d ⊕ Fin d → ℝ) 1 0 (momentumState 0) = 0 := by
  rw [vertexOperator_one_zero_vacuum]
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero]

end ToroidalModel

namespace FreeBoson

/-- Continuous spectrum: for every real momentum `q ∈ ℝ^d` the state `|q, q⟩` is a state of the
noncompact boson, with zero-mode eigenvalue `q`.
Catalogue: qt-def-free-boson-cft. -/
theorem momentumState_mem_noncompactStates {d : ℕ} (q : Fin d → ℝ) (μ : Fin d) :
    ToroidalModel.momentumState (Sum.elim q q) ∈ noncompactStates d ∧
      ToroidalModel.alpha (.inl μ) 0 (ToroidalModel.momentumState (Sum.elim q q)) =
        (q μ : ℂ) • ToroidalModel.momentumState (Sum.elim q q) := by
  refine ⟨?_, ?_⟩
  · rw [ToroidalModel.momentumState, noncompactStates]
    exact Finsupp.single_mem_supported ℂ _ fun _ => rfl
  rw [ToroidalModel.alpha_zero_momentumState]
  rfl

/-- Non-instance: a state with `p_L ≠ p_R` (a winding state of the compact boson) is not a state
of the noncompact boson.
Catalogue: qt-def-free-boson-cft. -/
theorem winding_not_mem_noncompactStates :
    ToroidalModel.momentumState (Sum.elim (fun _ => 1) (fun _ => 0) : Fin 1 ⊕ Fin 1 → ℝ) ∉
      noncompactStates 1 := fun h => by
  rw [noncompactStates, Finsupp.mem_supported, ToroidalModel.momentumState,
    Finsupp.support_single _ one_ne_zero, Finset.coe_singleton,
    Set.singleton_subset_iff] at h
  exact one_ne_zero (h 0)

end FreeBoson

import Canon.AlgebraicTopology.TQFT.SymmetryType.Stable
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.NumberTheory.Real.Irrational
import Canon.Lemmas.SymmetryType.RealForm
import Canon.Lemmas.CliffordAlgebra.Supercentre
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

open CliffordAlgebra Matrix Bundle SymmetryType

noncomputable section

namespace SymmetryType.Sanity

/-- `2` is invertible in `ℝ` (for `equivExterior`). -/
abbrev invTwo : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

attribute [local instance] invTwo

/-- The form `∑ xᵢ²` of `Cliff⁺ₙ`. -/
abbrev Qn (n : ℕ) := QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ)

/-- The unit vector `e₀ ∈ ℝ¹`. -/
def e0 : Fin 1 → ℝ := fun _ => 1

theorem Qn_e0 : Qn 1 e0 = 1 := by
  simp only [QuadraticMap.weightedSumSquares_apply, Finset.univ_unique, Fin.default_eq_zero,
    Fin.isValue, e0, mul_one, smul_eq_mul, Finset.sum_const, Finset.card_singleton, one_smul]

theorem ι_e0_sq : ι (Qn 1) e0 * ι (Qn 1) e0 = 1 := by rw [ι_sq_scalar, Qn_e0, map_one]

theorem ιInv_ι {n : ℕ} (w : Fin n → ℝ) :
    ExteriorAlgebra.ιInv (equivExterior (Qn n) (ι (Qn n) w)) = w := by
  show ExteriorAlgebra.ιInv (changeForm changeForm.associated_neg_proof (ι (Qn n) w)) = w
  rw [changeForm_ι]; exact ExteriorAlgebra.ι_leftInverse w

/-- `e₀` as a unit of `Cliff⁺₁`; it is its own inverse. -/
def gammaUnit : (CliffordAlgebra (Qn 1))ˣ := ⟨ι (Qn 1) e0, ι (Qn 1) e0, ι_e0_sq, ι_e0_sq⟩

/-- `e₀ ∈ Pin⁺₁`. -/
def gamma : pinPlus 1 := ⟨gammaUnit, Subgroup.subset_closure (Or.inr ⟨e0, rfl, Or.inl Qn_e0⟩)⟩

/-- `-1 ∈ Pin⁺₁`. -/
def minusOne : pinPlus 1 := ⟨-1, Subgroup.subset_closure (Or.inl rfl)⟩

/-- `-1 ∈ O₁`. -/
def m1 : orthogonalGroup (Fin 1) ℝ := ⟨-1, by
  rw [mem_orthogonalGroup_iff]; simp only [transpose_neg, transpose_one, mul_neg, mul_one, neg_neg]⟩

/-- The quarter turn in `SO₂ ⊂ O₂`. -/
def rot : orthogonalGroup (Fin 2) ℝ :=
  ⟨!![(0 : ℝ), -1; 1, 0], by
    rw [mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, of_apply, cons_val',
        cons_val_fin_one, cons_val_zero, cons_val_one, transpose_apply, Fin.sum_univ_two, mul_zero,
        mul_neg, mul_one, neg_neg, neg_zero, zero_add, add_zero, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true, one_apply_eq, one_apply_ne]⟩

/-- The twisted adjoint action sends the unit vector `e₀ ∈ Pin⁺₁` to the reflection `-1 ∈ O₁`
(the untwisted action `v ↦ x v x⁻¹` would give `+1`). -/
theorem pinPlusCover_gamma :
    ((pinPlusCover 1 gamma : orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) = -1 := by
  ext i j
  change ExteriorAlgebra.ιInv (equivExterior (Qn 1)
    (involute (ι (Qn 1) e0) * ι (Qn 1) (Pi.single j 1) * ι (Qn 1) e0)) i = _
  have hs : (Pi.single j 1 : Fin 1 → ℝ) = e0 := by
    funext k; fin_cases j; fin_cases k; simp only [Fin.zero_eta, Fin.isValue, Pi.single_eq_same, e0]
  rw [hs, involute_ι, neg_mul, neg_mul, ι_e0_sq, one_mul, ← map_neg, ιInv_ι]
  fin_cases i; fin_cases j
  simp only [Fin.zero_eta, Fin.isValue, Pi.neg_apply, e0, Matrix.neg_apply, one_apply_eq]

/-- `-1 ∈ Pin⁺₁` covers the identity of `O₁`. -/
theorem pinPlusCover_minusOne :
    ((pinPlusCover 1 minusOne : orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  ext i j
  change ExteriorAlgebra.ιInv (equivExterior (Qn 1)
    (involute (-1 : CliffordAlgebra (Qn 1)) * ι (Qn 1) (Pi.single j 1) * -1)) i = _
  rw [map_neg, map_one, neg_mul, one_mul, mul_neg, mul_one, neg_neg, ιInv_ι]
  fin_cases i; fin_cases j; simp only [Fin.zero_eta, Fin.isValue, Pi.single_eq_same, one_apply_eq]

/-- The unit vector `e₀` is odd: it does not lie in `Spin₁`. -/
theorem gamma_not_mem_spinOfPinPlus : gamma ∉ spinOfPinPlus 1 := by
  intro h
  have h1 : involute (ι (Qn 1) e0) = ι (Qn 1) e0 := congrArg Units.val h
  rw [involute_ι] at h1
  have h2 : (2 : ℝ) • ι (Qn 1) e0 = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h1]; exact neg_add_cancel _
  have h3 := ι_e0_sq
  rw [(smul_eq_zero.mp h2).resolve_left two_ne_zero, zero_mul] at h3
  exact zero_ne_one h3

theorem minusOne_mem_spinOfPinPlus : minusOne ∈ spinOfPinPlus 1 :=
  Units.ext (show involute (-1 : CliffordAlgebra (Qn 1)) = -1 by rw [map_neg, map_one])

/-- `(-1, e₀) ∈ H̃₁` for `ρ = id : O₁ → O₁`. -/
theorem m1_gamma_mem_pinPullback :
    (m1, gamma) ∈ pinPullback (MonoidHom.id (orthogonalGroup (Fin 1) ℝ)) :=
  show m1 = pinPlusCover 1 gamma from Subtype.ext pinPlusCover_gamma.symm

/-- `(1, e₀) ∉ H̃₁`: the pullback condition is not vacuous. -/
theorem one_gamma_not_mem_pinPullback :
    ((1 : orthogonalGroup (Fin 1) ℝ), gamma) ∉ pinPullback (MonoidHom.id _) := by
  intro h
  have h' : (1 : orthogonalGroup (Fin 1) ℝ) = pinPlusCover 1 gamma := h
  have := congrArg (fun A : orthogonalGroup (Fin 1) ℝ => (A : Matrix (Fin 1) (Fin 1) ℝ) 0 0) h'
  norm_num [pinPlusCover_gamma] at this

/-- `(-1, e₀) ∈ H̃₁` does not lie in `SH̃₁`: the restriction to `Spin₁` is proper. -/
theorem m1_gamma_not_mem_spinPullback :
    (m1, gamma) ∉ spinPullback (MonoidHom.id (orthogonalGroup (Fin 1) ℝ)) :=
  fun h => gamma_not_mem_spinOfPinPlus (Subgroup.mem_inf.mp h).2

/-- `(1, -1) ∈ SH̃₁`: the central `-1 ∈ Spin₁` lies over the identity. -/
theorem one_minusOne_mem_spinPullback :
    ((1 : orthogonalGroup (Fin 1) ℝ), minusOne) ∈ spinPullback (MonoidHom.id _) :=
  Subgroup.mem_inf.mpr ⟨show (1 : orthogonalGroup (Fin 1) ℝ) = pinPlusCover 1 minusOne from
    Subtype.ext pinPlusCover_minusOne.symm, minusOne_mem_spinOfPinPlus⟩

/-- A rotation lies in `SH₂` for `ρ = id` (although it is not in `ker ρ`). -/
theorem rot_mem_specialSubgroup :
    rot ∈ specialSubgroup (MonoidHom.id (orthogonalGroup (Fin 2) ℝ)) := by
  show Matrix.det !![(0 : ℝ), -1; 1, 0] = 1
  rw [det_fin_two_of]; norm_num

/-- The reflection `-1 ∈ O₁` is not in `SH₁` for `ρ = id`. -/
theorem m1_not_mem_specialSubgroup :
    m1 ∉ specialSubgroup (MonoidHom.id (orthogonalGroup (Fin 1) ℝ)) := by
  intro h
  have h' : Matrix.det (-1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := h
  rw [det_unique] at h'; norm_num at h'

/-- `(rot, 1) ∉ S̃H₂`: the spin cover is a pullback, not a product. -/
theorem rot_one_not_mem_specialSpinCover :
    ((⟨rot, rot_mem_specialSubgroup⟩, 1) : specialSubgroup (MonoidHom.id _) × spinOfPinPlus 2) ∉
      specialSpinCover (MonoidHom.id _) := by
  intro h
  have h' : rot = pinPlusCover 2 ((1 : spinOfPinPlus 2) : pinPlus 2) := h
  rw [OneMemClass.coe_one, map_one] at h'
  have := congrArg (fun A : orthogonalGroup (Fin 2) ℝ => (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h'
  simp only [rot, Fin.isValue, of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero,
    OneMemClass.coe_one, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne, neg_eq_zero,
    one_ne_zero] at this

/-- `(1, -1) ∈ S̃H₁`: the kernel `{±1}` of `Spin₁ → SO₁` lies over the identity. -/
theorem one_minusOne_mem_specialSpinCover :
    ((1, ⟨minusOne, minusOne_mem_spinOfPinPlus⟩) :
      specialSubgroup (MonoidHom.id _) × spinOfPinPlus 1) ∈ specialSpinCover (MonoidHom.id _) :=
  show (1 : orthogonalGroup (Fin 1) ℝ) = pinPlusCover 1 minusOne from
    Subtype.ext pinPlusCover_minusOne.symm

theorem sign_of_mem (x : (CliffordAlgebra (Qn 1))ˣ) (hx : x ∈ pinPlus 1) :
    involute (x : CliffordAlgebra (Qn 1)) = x ∨ involute (x : CliffordAlgebra (Qn 1)) = -x :=
  (Subgroup.closure_le (signedUnits (Qn 1))).mpr (by
    rintro u (rfl | ⟨v, hv, -⟩)
    · exact Or.inl (by rw [Units.val_neg, Units.val_one, map_neg, map_one])
    · exact Or.inr (by rw [hv, involute_ι])) hx

theorem neg_ne_self (u : (CliffordAlgebra (Qn 1))ˣ) : -(u : CliffordAlgebra (Qn 1)) ≠ u :=
  fun h => Units.ne_zero u (by
    have h2 : (2 : ℝ) • (u : CliffordAlgebra (Qn 1)) = 0 := by
      rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero)

open scoped Classical in
/-- The parity `Pin⁺₁ → {±1}`. -/
def parity : pinPlus 1 →* ℤˣ where
  toFun u := if involute ((u : (CliffordAlgebra (Qn 1))ˣ) : CliffordAlgebra (Qn 1)) =
    ((u : (CliffordAlgebra (Qn 1))ˣ) : CliffordAlgebra (Qn 1)) then 1 else -1
  map_one' := by simp only [OneMemClass.coe_one, Units.val_one, map_one, ↓reduceIte]
  map_mul' a b := by
    have hab := neg_ne_self ((a : (CliffordAlgebra (Qn 1))ˣ) * b)
    rw [Units.val_mul] at hab
    rcases sign_of_mem _ a.2 with ha | ha <;> rcases sign_of_mem _ b.2 with hb | hb <;>
      simp only [Subgroup.coe_mul, Units.val_mul, map_mul, ha, hb, mul_neg, neg_mul, neg_neg, hab,
        ↓reduceIte, neg_ne_self, mul_one]

theorem ι_e0_comm (x : CliffordAlgebra (Qn 1)) : ι (Qn 1) e0 * x = x * ι (Qn 1) e0 := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => exact (Algebra.commutes r _).symm
  | ι v =>
    have hv : v = v 0 • e0 := funext fun k => by
      fin_cases k; simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, e0, smul_eq_mul, mul_one]
    rw [hv, map_smul, mul_smul_comm, smul_mul_assoc]
  | mul a b ha hb => rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]

/-- `Cliff⁺₁` is commutative. -/
theorem cl1_comm (a b : CliffordAlgebra (Qn 1)) : a * b = b * a := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => exact Algebra.commutes r b
  | ι v =>
    have hv : v = v 0 • e0 := funext fun k => by
      fin_cases k; simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, e0, smul_eq_mul, mul_one]
    rw [hv, map_smul, smul_mul_assoc, mul_smul_comm, ι_e0_comm]
  | mul a c ha hc => rw [mul_assoc, hc, ← mul_assoc, ha, mul_assoc]
  | add a c ha hc => rw [add_mul, mul_add, ha, hc]

/-- `Spin₁` acts trivially on `ℝ¹`. -/
theorem pinPlusCover_spin (z : spinOfPinPlus 1) : pinPlusCover 1 z = 1 := by
  have hz : involute (((z : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ) : CliffordAlgebra (Qn 1)) =
      ((z : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ) := congrArg Units.val z.2
  refine Subtype.ext ?_
  ext i j
  change ExteriorAlgebra.ιInv (equivExterior (Qn 1)
    (involute (((z : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ) : CliffordAlgebra (Qn 1)) *
      ι (Qn 1) (Pi.single j 1) * ↑(((z : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ))⁻¹)) i = _
  rw [hz, cl1_comm _ (ι (Qn 1) _), mul_assoc, Units.mul_inv, mul_one, ιInv_ι]
  fin_cases i; fin_cases j
  simp only [Fin.zero_eta, Fin.isValue, Pi.single_eq_same, OneMemClass.coe_one, one_apply_eq]

/-- For `H₁ = Spin₁ → O₁`, `Pin⁺₁` with the parity and the cover is an extended symmetry
group, the involution being the unit vector `e₀` over the reflection `-1`. -/
theorem pinPlus_extendedSymmetryGroup :
    Nonempty (ExtendedSymmetryGroup ((pinPlusCover 1).comp (spinOfPinPlus 1).subtype)
      (pinPlus 1)) := by
  have hpar (x : pinPlus 1) : parity x = 1 ↔ x ∈ spinOfPinPlus 1 := by
    constructor
    · intro hx
      simp only [parity, MonoidHom.coe_mk, OneHom.coe_mk] at hx
      split_ifs at hx with hc
      · exact Units.ext hc
      · exact absurd hx (by decide)
    · intro hx
      have hc : involute ((x : (CliffordAlgebra (Qn 1))ˣ) : CliffordAlgebra (Qn 1)) =
          ((x : (CliffordAlgebra (Qn 1))ˣ) : CliffordAlgebra (Qn 1)) := congrArg Units.val hx
      simp only [parity, MonoidHom.coe_mk, OneHom.coe_mk, hc, ↓reduceIte]
  have hg2 : gamma * gamma = 1 := Subtype.ext (Units.ext ι_e0_sq)
  have hpg : parity gamma = -1 :=
    (Int.units_eq_one_or _).resolve_left (mt (hpar gamma).mp gamma_not_mem_spinOfPinPlus)
  have hval : Continuous fun b : pinPlus 1 =>
      ((b : (CliffordAlgebra (Qn 1))ˣ) : CliffordAlgebra (Qn 1)) :=
    Units.continuous_val.comp continuous_subtype_val
  have hinv : Continuous fun b : pinPlus 1 =>
      involute ((b : (CliffordAlgebra (Qn 1))ˣ) : CliffordAlgebra (Qn 1)) :=
    (IsModuleTopology.continuous_of_linearMap (involute (Q := Qn 1)).toLinearMap).comp hval
  have hE : IsClopen {b : pinPlus 1 | b ∈ spinOfPinPlus 1} := by
    have h1 : {b : pinPlus 1 | b ∈ spinOfPinPlus 1} =
        {b : pinPlus 1 | involute ((b : (CliffordAlgebra (Qn 1))ˣ) : CliffordAlgebra (Qn 1)) =
          ((b : (CliffordAlgebra (Qn 1))ˣ) : CliffordAlgebra (Qn 1))} :=
      Set.ext fun b => ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩
    have h2 : {b : pinPlus 1 | b ∈ spinOfPinPlus 1}ᶜ =
        {b : pinPlus 1 | involute ((b : (CliffordAlgebra (Qn 1))ˣ) : CliffordAlgebra (Qn 1)) =
          -((b : (CliffordAlgebra (Qn 1))ˣ) : CliffordAlgebra (Qn 1))} := by
      rw [h1]
      ext b
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      rcases sign_of_mem _ b.2 with hb | hb <;> rw [hb]
      · exact ⟨fun h => absurd rfl h, fun h => absurd h.symm (neg_ne_self _)⟩
      · exact ⟨fun _ => rfl, fun _ h => neg_ne_self _ h⟩
    refine ⟨?_, ?_⟩
    · rw [h1]; exact isClosed_eq hinv hval
    · rw [← isClosed_compl_iff, h2]; exact isClosed_eq hinv hval.neg
  have hcont : Continuous (parity.prod (pinPlusCover 1)) := by
    classical
    have heq : ⇑(parity.prod (pinPlusCover 1)) = fun x =>
        if x ∈ spinOfPinPlus 1 then 1 else parity.prod (pinPlusCover 1) gamma := by
      funext x
      split_ifs with hx
      · exact Prod.ext ((hpar x).mpr hx) (pinPlusCover_spin ⟨x, hx⟩)
      · have hpx : parity x = -1 := (Int.units_eq_one_or _).resolve_left (mt (hpar x).mp hx)
        have hgx : gamma * x ∈ spinOfPinPlus 1 :=
          (hpar _).mp (by rw [map_mul, hpx, hpg, Int.units_mul_self])
        have hx' : x = gamma * (gamma * x) := by rw [← mul_assoc, hg2, one_mul]
        refine Prod.ext (hpx.trans hpg.symm) ?_
        show pinPlusCover 1 x = pinPlusCover 1 gamma
        rw [hx', map_mul, show pinPlusCover 1 (gamma * x) = 1 from pinPlusCover_spin ⟨_, hgx⟩,
          mul_one]
    rw [heq]
    exact Continuous.if
      (fun a ha => by rw [hE.frontier_eq] at ha; exact (Set.notMem_empty a ha).elim)
      continuous_const continuous_const
  refine ⟨{ isTopologicalGroup := inferInstance
            j := (spinOfPinPlus 1).subtype
            isEmbedding_j := Topology.IsEmbedding.subtypeVal
            ρhat := parity.prod (pinPlusCover 1)
            continuous_ρhat := hcont
            ρhat_j := fun h => Prod.ext ((hpar h).mpr h.2) rfl
            mem_range_j_iff := fun x => ?_
            γ := gamma
            γ_mul_self := Subtype.ext (Units.ext ι_e0_sq)
            ρhat_γ := ⟨e0, by
              simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, e0,
                mul_one, Finset.sum_const, Finset.card_singleton, one_smul], ?_, ?_⟩
            conj_ker := fun k _ => Subtype.ext (Units.ext ?_)
            spinLift := 1
            ρ_spinLift := fun z => by
              rw [MonoidHom.one_apply, map_one, pinPlusCover_spin]
            conj_pinPullback := fun ξ _ h x _ => ?_ }⟩
  · rw [MonoidHom.prod_apply, hpar]
    exact ⟨fun ⟨h, hh⟩ => hh ▸ h.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  · rw [MonoidHom.prod_apply]
    have h := mt (hpar gamma).mp gamma_not_mem_spinOfPinPlus
    rcases Int.units_eq_one_or (parity gamma) with h' | h'
    · exact absurd h' h
    · exact h'
  · show ((pinPlusCover 1 gamma : orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) = _
    rw [pinPlusCover_gamma]; ext i j; fin_cases i; fin_cases j; norm_num [e0, vecMulVec_apply]
  · change ι (Qn 1) e0 * _ * ι (Qn 1) e0 = _
    rw [ι_e0_comm, mul_assoc, ι_e0_sq, mul_one]
  · have hc : (((ξ : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ) : CliffordAlgebra (Qn 1)) *
        involute (((x : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ) : CliffordAlgebra (Qn 1)) *
        (((ξ⁻¹ : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ) : CliffordAlgebra (Qn 1)) *
        (((x⁻¹ : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ) : CliffordAlgebra (Qn 1)) =
        involute (((x : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ) : CliffordAlgebra (Qn 1)) *
        (((x⁻¹ : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ) : CliffordAlgebra (Qn 1)) := by
      rw [cl1_comm _ (involute _), mul_assoc (involute _), ← Units.val_mul, ← Subgroup.coe_mul,
        mul_inv_cancel, OneMemClass.coe_one, Units.val_one, mul_one]
    have hj : gamma * (spinOfPinPlus 1).subtype h * gamma⁻¹ = (spinOfPinPlus 1).subtype h :=
      Subtype.ext (Units.ext (by
        change ι (Qn 1) e0 * _ * ι (Qn 1) e0 = _
        rw [ι_e0_comm, mul_assoc, ι_e0_sq, mul_one]))
    rcases sign_of_mem _ x.2 with hx | hx
    · refine ⟨1, ?_, by rw [MonoidHom.one_apply, one_mul, hj]⟩
      rw [hc, hx, ← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl
    · refine ⟨⟨minusOne, minusOne_mem_spinOfPinPlus⟩, ?_, by rw [MonoidHom.one_apply, one_mul, hj]⟩
      rw [hc, hx, neg_mul, ← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl

/-- Non-instance: the involution of an extended symmetry group never lies over `1 ∈ O₁`
(it covers a hyperplane reflection), e.g. `ℤˣ` with `ρ̂ = (id, 1)` is not one for `H = 1`. -/
theorem extended_reflection_ne_one
    (E : ExtendedSymmetryGroup (1 : PUnit →* orthogonalGroup (Fin 1) ℝ) ℤˣ) :
    (E.ρhat E.γ).2 ≠ 1 := by
  intro h
  obtain ⟨v, hv, -, hm⟩ := E.ρhat_γ
  rw [h, OneMemClass.coe_one] at hm
  have h00 := congrFun (congrFun hm 0) 0
  have hv0 : v 0 * v 0 = 1 := by
    simp only [Fin.isValue, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] at hv
    exact hv
  rw [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, hv0, one_apply_eq] at h00
  norm_num at h00

/-- `∑ xᵢ² ≥ 0`. -/
theorem Qn_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ Qn n v := by
  rw [QuadraticMap.weightedSumSquares_apply]
  exact Finset.sum_nonneg fun i _ => by rw [one_smul]; exact mul_self_nonneg (v i)

/-- Every `x ∈ Pin⁺ₙ` is homogeneous, and `reverse x` is its inverse. -/
theorem pinPlus_homogeneous {n : ℕ} (x : (CliffordAlgebra (Qn n))ˣ) (hx : x ∈ pinPlus n) :
    ((x : CliffordAlgebra (Qn n)) ∈ evenOdd (Qn n) 0 ∨
      (x : CliffordAlgebra (Qn n)) ∈ evenOdd (Qn n) 1) ∧
    reverse (x : CliffordAlgebra (Qn n)) * x = 1 ∧
      (x : CliffordAlgebra (Qn n)) * reverse (x : CliffordAlgebra (Qn n)) = 1 := by
  have h1 : (1 : CliffordAlgebra (Qn n)) ∈ evenOdd (Qn n) 0 :=
    Submodule.one_le.mp (one_le_evenOdd_zero _)
  have hm1 : ((-1 : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) ∈ evenOdd (Qn n) 0 ∨
      ((-1 : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) ∈ evenOdd (Qn n) 1 := by
    rw [Units.val_neg, Units.val_one]; exact Or.inl (neg_mem h1)
  have hvec (u : (CliffordAlgebra (Qn n))ˣ) (v : Fin n → ℝ) 
      (hv : (u : CliffordAlgebra (Qn n)) = ι _ v)
      (h : Qn n v = 1 ∨ Qn n v = -1) :
      ((u : CliffordAlgebra (Qn n)) ∈ evenOdd (Qn n) 0 ∨
        (u : CliffordAlgebra (Qn n)) ∈ evenOdd (Qn n) 1) ∧
      reverse (u : CliffordAlgebra (Qn n)) * u = 1 ∧
      (u : CliffordAlgebra (Qn n)) * reverse (u : CliffordAlgebra (Qn n)) = 1 := by
    have h' : Qn n v = 1 := h.resolve_right fun h' => by
      linarith [Qn_nonneg v]
    rw [hv, reverse_ι, ι_sq_scalar, h', map_one]
    exact ⟨Or.inr (ι_mem_evenOdd_one _ v), rfl, rfl⟩
  refine Subgroup.closure_induction'' (p := fun (x : (CliffordAlgebra (Qn n))ˣ) _ =>
    ((x : CliffordAlgebra (Qn n)) ∈ evenOdd (Qn n) 0 ∨
      (x : CliffordAlgebra (Qn n)) ∈ evenOdd (Qn n) 1) ∧
    reverse (x : CliffordAlgebra (Qn n)) * x = 1 ∧
      (x : CliffordAlgebra (Qn n)) * reverse (x : CliffordAlgebra (Qn n)) = 1)
    ?_ ?_ ?_ ?_ hx
  · rintro u (rfl | ⟨v, hv, h⟩)
    · refine ⟨hm1, ?_, ?_⟩ <;>
        simp only [Units.val_neg, Units.val_one, map_neg, reverse.map_one, mul_neg, mul_one,
          neg_neg]
    · exact hvec u v hv h
  · rintro u (rfl | ⟨v, hv, h⟩)
    · rw [inv_neg, inv_one]
      refine ⟨hm1, ?_, ?_⟩ <;>
        simp only [Units.val_neg, Units.val_one, map_neg, reverse.map_one, mul_neg, mul_one,
          neg_neg]
    · have h' : Qn n v = 1 := h.resolve_right fun h' => by linarith [Qn_nonneg v]
      refine hvec u⁻¹ v (Units.inv_eq_of_mul_eq_one_right ?_) h
      rw [hv, ι_sq_scalar, h', map_one]
  · refine ⟨Or.inl (by rw [Units.val_one]; exact h1), ?_, ?_⟩ <;>
      simp only [Units.val_one, reverse.map_one, mul_one]
  · rintro a b - - ⟨ha, ha', ha''⟩ ⟨hb, hb', hb''⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Units.val_mul]
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact Or.inl (evenOdd_mul_le _ 0 0 (Submodule.mul_mem_mul ha hb))
      · exact Or.inr (evenOdd_mul_le _ 0 1 (Submodule.mul_mem_mul ha hb))
      · exact Or.inr (evenOdd_mul_le _ 1 0 (Submodule.mul_mem_mul ha hb))
      · exact Or.inl (evenOdd_mul_le _ 1 1 (Submodule.mul_mem_mul ha hb))
    · rw [Units.val_mul, reverse.map_mul, mul_assoc, ← mul_assoc _ _ (b : CliffordAlgebra (Qn n)),
        ha', one_mul, hb']
    · rw [Units.val_mul, reverse.map_mul, mul_assoc, ← mul_assoc (b : CliffordAlgebra (Qn n)), hb'',
        one_mul, ha'']

/-- Agreement with Mathlib: for `n ≥ 1`, `Spinₙ ⊂ Pin⁺ₙ` is Mathlib's `spinGroup` of `∑ xᵢ²`
(at `n = 0`, `spinOfPinPlus 0 = {±1}` while `spinGroup = {1}`). -/
theorem mem_spinOfPinPlus_iff_mem_spinGroup {n : ℕ} (hn : 1 ≤ n) (x : pinPlus n) :
    x ∈ spinOfPinPlus n ↔
      ((x : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) ∈ spinGroup (Qn n) := by
  constructor
  · intro hx
    have hinv : involute ((x : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) =
        ((x : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) := congrArg Units.val hx
    obtain ⟨hhom, hrev, hrev'⟩ := pinPlus_homogeneous _ x.2
    have heven : ((x : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) ∈ evenOdd (Qn n) 0 := by
      refine hhom.resolve_right fun hodd => Units.ne_zero (x : (CliffordAlgebra (Qn n))ˣ) ?_
      have h2 := (involute_eq_of_mem_odd hodd).symm.trans hinv
      have h3 : (2 : ℝ) • ((x : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) = 0 := by
        rw [two_smul]; nth_rewrite 1 [← h2]; exact neg_add_cancel _
      exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
    refine ⟨pinGroup.units_mem_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · let e : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
      have he : Qn n e = 1 := by
        simp only [QuadraticMap.weightedSumSquares_apply, Pi.single_apply, mul_ite, mul_one,
          mul_zero, smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, e]
      have hsq (w : Fin n → ℝ) (hw : Qn n w = 1) : ι (Qn n) w * ι (Qn n) w = 1 := by
        rw [ι_sq_scalar, hw, map_one]
      have hne : Qn n (-e) = 1 := by rw [QuadraticMap.map_neg, he]
      refine (Subgroup.closure_le _).mpr ?_ x.2
      rintro u (rfl | ⟨v, hv, -⟩)
      · have : (-1 : (CliffordAlgebra (Qn n))ˣ) =
            ⟨ι _ e, ι _ e, hsq e he, hsq e he⟩ * ⟨ι _ (-e), ι _ (-e), hsq _ hne, hsq _ hne⟩ :=
          Units.ext (show -1 = ι (Qn n) e * ι (Qn n) (-e) by rw [map_neg, mul_neg, hsq e he])
        rw [this]
        exact mul_mem (Subgroup.subset_closure ⟨e, rfl⟩) (Subgroup.subset_closure ⟨-e, rfl⟩)
      · exact Subgroup.subset_closure ⟨v, hv.symm⟩
    · rw [Unitary.mem_iff, star_def, hinv]
      exact ⟨hrev, hrev'⟩
    · change _ ∈ CliffordAlgebra.even (Qn n)
      rw [← Subalgebra.mem_toSubmodule, even_toSubmodule]
      exact heven
  · intro hx
    exact Units.ext (spinGroup.involute_eq hx)

/-- `∑ xᵢ² (eᵢ) = 1`. -/
theorem Qn_single {n : ℕ} (i : Fin n) : Qn n (Pi.single i 1) = 1 := by
  simp only [QuadraticMap.weightedSumSquares_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- A unit vector `v ∈ Pin⁺ₙ` (`v² = 1`). -/
def unitVector {n : ℕ} (v : Fin n → ℝ) (hv : Qn n v = 1) : pinPlus n :=
  ⟨⟨ι (Qn n) v, ι (Qn n) v, by rw [ι_sq_scalar, hv, map_one], by rw [ι_sq_scalar, hv, map_one]⟩,
    Subgroup.subset_closure (Or.inr ⟨v, rfl, Or.inl hv⟩)⟩

/-- The polar form of `∑ xᵢ²` is twice the dot product. -/
theorem polar_Qn {n : ℕ} (x y : Fin n → ℝ) : QuadraticMap.polar (Qn n) x y = 2 * (x ⬝ᵥ y) := by
  simp only [QuadraticMap.polar, QuadraticMap.weightedSumSquares_apply, Pi.add_apply,
    one_smul, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A unit vector `v ∈ Pin⁺ₙ` covers the reflection `1 - 2vvᵀ`. -/
theorem pinPlusCover_unitVector {n : ℕ} (v : Fin n → ℝ) (hv : Qn n v = 1) :
    ((pinPlusCover n (unitVector v hv) : orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      1 - (2 : ℝ) • vecMulVec v v := by
  ext i j
  change ExteriorAlgebra.ιInv (equivExterior (Qn n)
    (involute (ι (Qn n) v) * ι (Qn n) (Pi.single j 1) * ι (Qn n) v)) i = _
  rw [involute_ι, neg_mul, neg_mul, ι_mul_ι_mul_ι, ← map_neg, ιInv_ι, polar_Qn, hv,
    dotProduct_single]
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, one_apply]
  split_ifs <;> ring

/-- A hyperplane reflection has determinant `-1`. -/
theorem det_reflection {n : ℕ} (v : Fin n → ℝ) (hv : v ⬝ᵥ v = 1) :
    (1 - (2 : ℝ) • vecMulVec v v).det = -1 := by
  rw [sub_eq_add_neg, ← neg_smul, Matrix.vecMulVec_eq (ι := Unit), ← Matrix.smul_mul,
    ← Matrix.replicateCol_smul, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp only [neg_smul, dotProduct_neg, dotProduct_smul, hv, smul_eq_mul, mul_one]
  norm_num

/-- The sign `det A ∈ {±1}` of `A ∈ Oₙ`, in `ℤˣ`. -/
def detSign {n : ℕ} (A : orthogonalGroup (Fin n) ℝ) : ℤˣ :=
  if (A : Matrix (Fin n) (Fin n) ℝ).det = 1 then 1 else -1

/-- The condition `conj_pinPullback` excludes it. -/
theorem detTwisted_not_extendedSymmetryGroup (n : ℕ) {Ĥ : Type*} [Group Ĥ] [TopologicalSpace Ĥ]
    (E : ExtendedSymmetryGroup (MonoidHom.fst (orthogonalGroup (Fin (n + 2)) ℝ) ℤˣ) Ĥ)
    (hσ : (E.ρhat E.γ).2 = pinPlusCover (n + 2) (unitVector (Pi.single 0 1) (Qn_single 0))) :
    ¬ ∀ h : orthogonalGroup (Fin (n + 2)) ℝ × ℤˣ, E.γ * E.j h * E.γ⁻¹ =
      E.j ((E.ρhat E.γ).2 * h.1 * (E.ρhat E.γ).2⁻¹, h.2 * detSign h.1) := by
  intro hall
  let x := unitVector (n := n + 2) (Pi.single 1 1) (Qn_single 1)
  obtain ⟨z, hz, hconj⟩ := E.conj_pinPullback _ hσ.symm (pinPlusCover _ x, 1) x rfl
  have hz1 : z = 1 := by
    refine Subtype.ext (Subtype.ext (Units.ext (hz.trans ?_)))
    change ι (Qn (n + 2)) (Pi.single 0 1) * involute (ι (Qn (n + 2)) (Pi.single 1 1)) *
      ι (Qn (n + 2)) (Pi.single 0 1) * ι (Qn (n + 2)) (Pi.single 1 1) = 1
    rw [involute_ι, mul_neg, neg_mul, ι_mul_ι_mul_ι, polar_Qn, dotProduct_single, Qn_single,
      Pi.single_apply, if_neg one_ne_zero, zero_mul, mul_zero, zero_smul, one_smul, zero_sub,
      map_neg]
    simp only [neg_neg, ι_sq_scalar, Qn_single, map_one]
  rw [hz1, map_one, one_mul, hall] at hconj
  have h2 := congrArg Prod.snd (E.isEmbedding_j.injective hconj)
  simp only [one_mul] at h2
  have hdet : ((pinPlusCover _ x : orthogonalGroup (Fin (n + 2)) ℝ) :
      Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ).det = -1 := by
    rw [pinPlusCover_unitVector]
    exact det_reflection _ (by rw [dotProduct_single, Pi.single_eq_same, mul_one])
  simp only [detSign, hdet] at h2
  norm_num at h2

/-- Degenerate case: there is no extended symmetry group at `n = 0` (no unit vector in `ℝ⁰`). -/
theorem isEmpty_extendedSymmetryGroup_zero {H : Type*} [Group H] [TopologicalSpace H]
    (ρ : H →* orthogonalGroup (Fin 0) ℝ) (Ĥ : Type*) [Group Ĥ] [TopologicalSpace Ĥ] :
    IsEmpty (ExtendedSymmetryGroup ρ Ĥ) := by
  refine ⟨fun E => ?_⟩
  obtain ⟨v, hv, -, -⟩ := E.ρhat_γ
  simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty, zero_ne_one] at hv

/-- `-1 ∈ Pin⁺ₙ`. -/
def minusOneN (n : ℕ) : pinPlus n := ⟨-1, Subgroup.subset_closure (Or.inl rfl)⟩

theorem minusOneN_mem_spinOfPinPlus (n : ℕ) : minusOneN n ∈ spinOfPinPlus n :=
  Units.ext (show involute (-1 : CliffordAlgebra (Qn n)) = -1 by rw [map_neg, map_one])

/-- `-1 ∈ Pin⁺ₙ` covers the identity of `Oₙ`. -/
theorem pinPlusCover_minusOneN (n : ℕ) : pinPlusCover n (minusOneN n) = 1 := by
  refine Subtype.ext ?_
  ext i j
  change ExteriorAlgebra.ιInv (equivExterior (Qn n)
    (involute (-1 : CliffordAlgebra (Qn n)) * ι (Qn n) (Pi.single j 1) * -1)) i = _
  rw [map_neg, map_one, neg_mul, one_mul, mul_neg, mul_one, neg_neg, ιInv_ι, Pi.single_apply,
    OneMemClass.coe_one, one_apply]

/-- Every `x ∈ Pin⁺ₙ` is even or odd: `α(x) = ±x`. -/
theorem involute_eq_or_of_mem_pinPlus {n : ℕ} (x : (CliffordAlgebra (Qn n))ˣ)
    (hx : x ∈ pinPlus n) :
    involute (x : CliffordAlgebra (Qn n)) = x ∨ involute (x : CliffordAlgebra (Qn n)) = -x :=
  (Subgroup.closure_le (signedUnits (Qn n))).mpr (by
    rintro u (rfl | ⟨v, hv, -⟩)
    · exact Or.inl (by rw [Units.val_neg, Units.val_one, map_neg, map_one])
    · exact Or.inr (by rw [hv, involute_ι])) hx

/-- Test (FH table (3.33), bosons with time reversal): for `Hₙ = Oₙ`, `ρ = id` and every
`n ≥ 1`, `Ĥₙ = {±1} × Oₙ` with `jₙ A = (1, A)`, `ρ̂ₙ = id`, `γ = (-1, σ)` for `σ` the reflection
in `e₀`, and `s = pinPlusCover` on `Spinₙ`, is an extended symmetry group. For a lift `ξ` of `σ`
and `(π x, x) ∈ H̃ₙ`, the element `z = ξ α(x) ξ⁻¹ x⁻¹` of `conj_pinPullback` is `±[ξ, x] ∈ Spinₙ`,
and `π z · π x = σ (π x) σ⁻¹` since `π(-1) = 1`. -/
theorem orthogonal_extendedSymmetryGroup (n : ℕ) :
    Nonempty (ExtendedSymmetryGroup (MonoidHom.id (orthogonalGroup (Fin (n + 1)) ℝ))
      (ℤˣ × orthogonalGroup (Fin (n + 1)) ℝ)) := by
  let f := Units.map (involute : CliffordAlgebra (Qn (n + 1)) →ₐ[ℝ] _).toMonoidHom
  have hs (u : pinPlus (n + 1)) : f u = u ∨ f u = -u :=
    (involute_eq_or_of_mem_pinPlus _ u.2).imp Units.ext
      (fun h => Units.ext (by rw [Units.val_neg]; exact h))
  let u := unitVector (n := n + 1) (Pi.single 0 1) (Qn_single 0)
  have hu : u * u = 1 := Subtype.ext (Units.ext (by
    change ι (Qn (n + 1)) (Pi.single 0 1) * ι (Qn (n + 1)) (Pi.single 0 1) = 1
    rw [ι_sq_scalar, Qn_single, map_one]))
  have : IsTopologicalGroup (orthogonalGroup (Fin (n + 1)) ℝ) :=
    { continuous_mul := continuous_induced_rng.2
        ((continuous_subtype_val.comp continuous_fst).matrix_mul
          (continuous_subtype_val.comp continuous_snd))
      continuous_inv := continuous_induced_rng.2 continuous_subtype_val.matrix_conjTranspose }
  refine ⟨{ isTopologicalGroup := inferInstance
            j := MonoidHom.inr ℤˣ _
            isEmbedding_j := isEmbedding_prodMkRight (1 : ℤˣ)
            ρhat := MonoidHom.id _
            continuous_ρhat := continuous_id
            ρhat_j := fun _ => rfl
            mem_range_j_iff := fun x =>
              ⟨by rintro ⟨h, rfl⟩; rfl, fun hx => ⟨x.2, Prod.ext hx.symm rfl⟩⟩
            γ := (-1, pinPlusCover (n + 1) u)
            γ_mul_self := Prod.ext (by rw [Prod.fst_mul, neg_one_mul, neg_neg, Prod.fst_one])
              (by rw [Prod.snd_mul, ← map_mul, hu, map_one, Prod.snd_one])
            ρhat_γ := ⟨Pi.single 0 1,
              by rw [dotProduct_single, Pi.single_eq_same, mul_one], rfl,
              pinPlusCover_unitVector _ _⟩
            conj_ker := fun k hk => by
              obtain rfl : k = 1 := hk
              rw [map_one, mul_one, mul_inv_cancel]
            spinLift := (pinPlusCover (n + 1)).comp (spinOfPinPlus (n + 1)).subtype
            ρ_spinLift := fun _ => rfl
            conj_pinPullback := fun ξ hξ h x hh => ?_ }⟩
  let c : pinPlus (n + 1) := ξ * x * ξ⁻¹ * x⁻¹
  have hc : c ∈ spinOfPinPlus (n + 1) := by
    change f ((ξ * x * ξ⁻¹ * x⁻¹ : pinPlus (n + 1)) : (CliffordAlgebra (Qn (n + 1)))ˣ) = _
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
    rcases hs ξ with h1 | h1 <;> rcases hs x with h2 | h2 <;>
      simp only [h1, h2, neg_mul, mul_neg, inv_neg, neg_neg, Subgroup.coe_subtype, c,
        Subgroup.coe_mul, Subgroup.coe_inv]
  have hπ (z : spinOfPinPlus (n + 1)) (hz : pinPlusCover (n + 1) z = pinPlusCover (n + 1) c) :
      (-1, pinPlusCover (n + 1) u) * MonoidHom.inr ℤˣ _ h * (-1, pinPlusCover (n + 1) u)⁻¹ =
        MonoidHom.inr ℤˣ _ ((pinPlusCover (n + 1)).comp (spinOfPinPlus (n + 1)).subtype z * h) := by
    refine Prod.ext ?_ ?_
    · simp only [MonoidHom.inr_apply, Prod.fst_mul, Prod.fst_inv, mul_one, mul_inv_cancel]
    · simp only [MonoidHom.inr_apply, Prod.snd_mul, Prod.snd_inv, MonoidHom.comp_apply,
        Subgroup.coe_subtype, hz, c, map_mul, map_inv]
      have hσ : pinPlusCover (n + 1) u = pinPlusCover (n + 1) ξ := hξ.symm
      have hh' : h = pinPlusCover (n + 1) x := hh
      rw [hσ, hh', inv_mul_cancel_right]
  rcases involute_eq_or_of_mem_pinPlus _ x.2 with hx | hx
  · refine ⟨⟨c, hc⟩, ?_, hπ _ rfl⟩
    simp only [c, Subgroup.coe_mul, Units.val_mul, hx]
  · refine ⟨⟨minusOneN (n + 1) * c, mul_mem (minusOneN_mem_spinOfPinPlus _) hc⟩, ?_, hπ _ ?_⟩
    · simp only [c, minusOneN, Subgroup.coe_mul, Units.val_mul, Units.val_neg, hx, neg_mul,
        mul_neg, one_mul]
    · rw [map_mul, pinPlusCover_minusOneN, one_mul]

/-- The affine action: `(e₀, -1) · e₀ = -e₀ + e₀ = 0` in `E¹`. -/
theorem euclideanSmul_apply :
    euclideanSmul (MonoidHom.id (orthogonalGroup (Fin 1) ℝ)) ⟨Multiplicative.ofAdd e0, m1⟩ e0 =
      0 := by
  funext i
  simp only [euclideanSmul, m1, MonoidHom.id_apply, neg_mulVec, one_mulVec, toAdd_ofAdd,
    Pi.add_apply, Pi.neg_apply, e0, neg_add_cancel, Pi.zero_apply]

/-- In `Euc₁`, `(0, -1) (v, 1) = (-v, -1)`: `O₁` acts on the translations. -/
theorem inr_mul_inl_left (v : Fin 1 → ℝ) :
    ((SemidirectProduct.inr m1 * SemidirectProduct.inl (Multiplicative.ofAdd v) :
      EuclideanExtension (MonoidHom.id (orthogonalGroup (Fin 1) ℝ))).left) =
      Multiplicative.ofAdd (-v) := by
  show (1 : Multiplicative (Fin 1 → ℝ)) *
    Multiplicative.ofAdd ((-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v) = _
  rw [one_mul, Matrix.neg_mulVec, one_mulVec]

/-- Exactness `1 → K → H̄ₙ → Eucₙ`: the kernel of `H̄ₙ → Eucₙ` is `K = ker ρ`. -/
theorem ker_toEuclideanGroup {n : ℕ} {H : Type*} [Group H] (ρ : H →* orthogonalGroup (Fin n) ℝ) :
    (toEuclideanGroup ρ).ker = ρ.ker.map SemidirectProduct.inr := by
  ext x
  constructor
  · intro hx
    have h1 : x.left = 1 := congrArg SemidirectProduct.left (MonoidHom.mem_ker.mp hx)
    have h2 : ρ x.right = 1 := congrArg SemidirectProduct.right (MonoidHom.mem_ker.mp hx)
    exact ⟨x.right, MonoidHom.mem_ker.mpr h2, SemidirectProduct.ext
      (by simp only [SemidirectProduct.left_inr, h1])
      (by simp only [SemidirectProduct.right_inr])⟩
  · rintro ⟨k, hk, rfl⟩
    have hk' := MonoidHom.mem_ker.mp hk
    exact MonoidHom.mem_ker.mpr (SemidirectProduct.ext
      (by simp only [toEuclideanGroup, SemidirectProduct.map_inr, SemidirectProduct.left_inr,
        SemidirectProduct.one_left])
      (by
        simp only [toEuclideanGroup, SemidirectProduct.map_inr, SemidirectProduct.right_inr,
          SemidirectProduct.one_right]
        exact hk'))

variable {n : ℕ} {H : Type*} [Group H] (ρ : H →* orthogonalGroup (Fin n) ℝ)

/-- `H̄ₙ` acting on the trivial line bundle over `Eⁿ` through the base only. -/
instance trivialAction :
    MulAction (EuclideanExtension ρ) (TotalSpace ℂ (Trivial (Fin n → ℝ) ℂ)) where
  smul g e := ⟨euclideanSmul ρ g e.proj, e.snd⟩
  one_smul e := by
    show (⟨euclideanSmul ρ 1 e.proj, e.snd⟩ : TotalSpace ℂ (Trivial (Fin n → ℝ) ℂ)) = e
    have h1 : euclideanSmul ρ 1 e.proj = e.proj := by
      rw [euclideanSmul, SemidirectProduct.one_right, SemidirectProduct.one_left, map_one,
        OneMemClass.coe_one, one_mulVec, toAdd_one, add_zero]
    rw [h1]
  mul_smul g h e := by
    show (⟨euclideanSmul ρ (g * h) e.proj, e.snd⟩ : TotalSpace ℂ (Trivial (Fin n → ℝ) ℂ)) =
      ⟨euclideanSmul ρ g (euclideanSmul ρ h e.proj), e.snd⟩
    congr 1
    simp only [euclideanSmul, SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul,
      Submonoid.coe_mul, toAdd_mul, EuclideanGroup.orthogonalAction, MonoidHom.comp_apply,
      MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd, mulVec_add,
      mulVec_mulVec]
    abel

/-- The trivial line bundle over `Eⁿ` with `H̄ₙ` acting on the base is a point-observable bundle,
for any continuous `ρ`. -/
theorem pointObservableBundle_nonempty [TopologicalSpace H]
    (hρ : Continuous fun h => ((ρ h : orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) :
    Nonempty (PointObservableBundle ρ) :=
  ⟨{ F := ℂ
     O := Trivial (Fin n → ℝ) ℂ
     continuous_smul := by
       have he : Continuous fun p : (Fin n → ℝ) × H × TotalSpace ℂ (Trivial (Fin n → ℝ) ℂ) =>
           Trivial.homeomorphProd (Fin n → ℝ) ℂ p.2.2 :=
         (Trivial.homeomorphProd (Fin n → ℝ) ℂ).continuous.comp continuous_snd.snd
       exact (Trivial.homeomorphProd (Fin n → ℝ) ℂ).symm.continuous.comp
         ((((hρ.comp continuous_snd.fst).matrix_mulVec he.fst).add continuous_fst).prodMk he.snd)
     proj_smul := fun _ _ => rfl
     linear_smul := fun _ _ => ⟨LinearMap.id, fun _ => rfl⟩ }⟩

/-- `Oₙ ≃* O(Eⁿ)`: an orthogonal matrix as a linear isometry of `EuclideanSpace ℝ (Fin n)`. -/
def orthogonalLinearIsometryEquiv (n : ℕ) :
    orthogonalGroup (Fin n) ℝ ≃* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :=
  (Unitary.mapEquiv { (toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toRingEquiv.toMulEquiv with
      map_star' := map_star (toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) }).toMulEquiv.trans
    Unitary.linearIsometryEquiv

/-- `(b, A) ↦ (x ↦ A x + b)`, `Eucₙ → Mathlib's group of affine isometries of `Eⁿ`. -/
def euclideanGroupHom (n : ℕ) :
    EuclideanGroup n →* (EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) where
  toFun g := (orthogonalLinearIsometryEquiv n g.right).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ _ (WithLp.toLp 2 g.left.toAdd))
  map_one' := AffineIsometryEquiv.ext fun x => by
    change WithLp.toLp 2 (0 : Fin n → ℝ) + WithLp.toLp 2 ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ
      WithLp.ofLp x) = x
    rw [one_mulVec, WithLp.toLp_ofLp, WithLp.toLp_zero, zero_add]
  map_mul' g h := AffineIsometryEquiv.ext fun x => by
    change WithLp.toLp 2 ((g * h).left.toAdd) + WithLp.toLp 2
        (((g * h).right : Matrix (Fin n) (Fin n) ℝ) *ᵥ WithLp.ofLp x) =
      WithLp.toLp 2 g.left.toAdd + WithLp.toLp 2 ((g.right : Matrix (Fin n) (Fin n) ℝ) *ᵥ
        (h.left.toAdd + (h.right : Matrix (Fin n) (Fin n) ℝ) *ᵥ WithLp.ofLp x))
    rw [← WithLp.toLp_add, ← WithLp.toLp_add]
    congr 1
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, toAdd_mul,
      EuclideanGroup.orthogonalAction, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk,
      Equiv.coe_fn_mk, toAdd_ofAdd, Submonoid.coe_mul, mulVec_add, mulVec_mulVec]
    abel

/-- The bridge acts by `x ↦ A x + b`. -/
theorem euclideanGroupHom_apply (n : ℕ) (g : EuclideanGroup n) (x : Fin n → ℝ) :
    euclideanGroupHom n g (WithLp.toLp 2 x) =
      WithLp.toLp 2 ((g.right : Matrix (Fin n) (Fin n) ℝ) *ᵥ x + g.left.toAdd) := by
  change WithLp.toLp 2 g.left.toAdd + WithLp.toLp 2 ((g.right : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) = _
  rw [← WithLp.toLp_add, add_comm]

/-- `Eucₙ → (Eⁿ ≃ᵃⁱ[ℝ] Eⁿ)` is bijective. -/
theorem euclideanGroupHom_bijective (n : ℕ) : Function.Bijective (euclideanGroupHom n) := by
  constructor
  · intro g h hgh
    have h0 := congrArg (fun f => WithLp.ofLp (f (WithLp.toLp 2 0))) hgh
    simp only [euclideanGroupHom_apply, mulVec_zero, zero_add] at h0
    refine SemidirectProduct.ext h0 (Subtype.ext ?_)
    ext i j
    have hj := congrArg (fun f => (WithLp.ofLp (f (WithLp.toLp 2 (Pi.single j 1)))) i) hgh
    simp only [euclideanGroupHom_apply, h0, Pi.add_apply, mulVec_single_one, add_left_inj] at hj
    exact hj
  · intro f
    refine ⟨⟨Multiplicative.ofAdd (WithLp.ofLp (f 0)),
      (orthogonalLinearIsometryEquiv n).symm f.linearIsometryEquiv⟩,
      AffineIsometryEquiv.ext fun x => ?_⟩
    change WithLp.toLp 2 (WithLp.ofLp (f 0)) +
      orthogonalLinearIsometryEquiv n ((orthogonalLinearIsometryEquiv n).symm
        f.linearIsometryEquiv) x = f x
    rw [MulEquiv.apply_symm_apply, WithLp.toLp_ofLp, add_comm]
    conv_rhs => rw [← add_zero x, ← vadd_eq_add, AffineIsometryEquiv.map_vadd]
    rfl

/-- Agreement with Mathlib: `Eucₙ = ℝⁿ ⋊ Oₙ` is the group `Eⁿ ≃ᵃⁱ[ℝ] Eⁿ` of affine isometries of
`EuclideanSpace ℝ (Fin n)`, `(b, A) ↦ (x ↦ A x + b)`. -/
def euclideanGroupEquiv (n : ℕ) :
    EuclideanGroup n ≃* (EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :=
  MulEquiv.ofBijective (euclideanGroupHom n) (euclideanGroupHom_bijective n)

/-- The equivalence `Eucₙ ≃* (Eⁿ ≃ᵃⁱ[ℝ] Eⁿ)` is compatible with the actions on `Eⁿ`: through
`toEuclideanGroup`, `g ∈ H̄ₙ` acts by `euclideanSmul`. -/
theorem euclideanGroupEquiv_toEuclideanGroup {n : ℕ} {H : Type*} [Group H]
    (ρ : H →* orthogonalGroup (Fin n) ℝ) (g : EuclideanExtension ρ) (x : Fin n → ℝ) :
    euclideanGroupEquiv n (toEuclideanGroup ρ g) (WithLp.toLp 2 x) =
      WithLp.toLp 2 (euclideanSmul ρ g x) :=
  euclideanGroupHom_apply n _ x

/-- Non-instance: for `n ≥ 1`, no point-observable bundle has `H̄ₙ` acting trivially on its
total space, since translations move the base. -/
theorem pointObservableBundle_not_trivial_action {n : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
    (ρ : H →* orthogonalGroup (Fin (n + 1)) ℝ) (P : PointObservableBundle ρ) :
    letI := P.mulAction
    ¬ ∀ (g : EuclideanExtension ρ) (e : TotalSpace P.F P.O), g • e = e := by
  let _ := P.mulAction
  let _ := P.addCommGroup
  intro h
  have h1 := congrArg TotalSpace.proj
    (h (SemidirectProduct.inl (Multiplicative.ofAdd (Pi.single 0 1))) ⟨0, 0⟩)
  rw [P.proj_smul] at h1
  have h2 := congrFun h1 0
  simp only [euclideanSmul, SemidirectProduct.right_inl, map_one, OneMemClass.coe_one,
    mulVec_zero, SemidirectProduct.left_inl, toAdd_ofAdd, Pi.add_apply, Pi.zero_apply,
    Pi.single_eq_same, zero_add, one_ne_zero] at h2

/-- A `ℚ`-linear left inverse `ℝ → ℚ` of `ℚ → ℝ` (a coordinate for a Hamel basis through `1`). -/
def ratRetraction : ℝ →ₗ[ℚ] ℚ :=
  Classical.choose (LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℝ).injective))

/-- A discontinuous additive map `ℝ → ℝ`: `ratRetraction` followed by `ℚ → ℝ`. -/
def hamelChar : ℝ →+ ℝ :=
  (Rat.castHom ℝ).toAddMonoidHom.comp ratRetraction.toAddMonoidHom

theorem hamelChar_ratCast (q : ℚ) : hamelChar q = q := by
  have h := LinearMap.congr_fun (Classical.choose_spec (LinearMap.exists_leftInverse_of_injective
    (Algebra.linearMap ℚ ℝ) (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℝ).injective))) q
  rw [LinearMap.comp_apply, Algebra.linearMap_apply, LinearMap.id_apply] at h
  change ((ratRetraction (algebraMap ℚ ℝ q) : ℚ) : ℝ) = q
  rw [ratRetraction, h]

/-- `hamelChar` is not continuous: a continuous additive map `ℝ → ℝ` fixing `1` is the identity,
and `hamelChar` takes rational values, so it would send `√2` to a rational. -/
theorem hamelChar_not_continuous : ¬ Continuous hamelChar := by
  intro hc
  have h := map_real_smul hamelChar hc √2 1
  rw [smul_eq_mul, smul_eq_mul, mul_one, ← Rat.cast_one, hamelChar_ratCast, Rat.cast_one,
    mul_one] at h
  exact irrational_sqrt_two ⟨ratRetraction √2, h⟩

/-- The trivial homomorphism `1 → O₁`. -/
local notation "ρ₁" => (1 : Unit →* orthogonalGroup (Fin 1) ℝ)

/-- `H̄₁` for `H = 1` acting on the trivial line bundle over `E¹` by
`(b, 1) · ⟨x, v⟩ = ⟨x + b, exp (f b) v⟩`, for an additive `f : ℝ → ℝ`. -/
@[instance_reducible]
def characterAction (f : ℝ →+ ℝ) :
    MulAction (EuclideanExtension (1 : Unit →* orthogonalGroup (Fin 1) ℝ))
      (TotalSpace ℂ (Trivial (Fin 1 → ℝ) ℂ)) where
  smul g e := ⟨euclideanSmul 1 g e.proj, (Real.exp (f (g.left.toAdd 0)) : ℂ) * e.snd⟩
  one_smul e := by
    show (⟨euclideanSmul ρ₁ 1 e.proj,
      (Real.exp (f ((1 : Multiplicative (Fin 1 → ℝ)).toAdd 0)) : ℂ) * e.snd⟩ :
        TotalSpace ℂ (Trivial (Fin 1 → ℝ) ℂ)) = e
    have h1 : euclideanSmul ρ₁ 1 e.proj = e.proj := by
      rw [euclideanSmul, SemidirectProduct.one_right, SemidirectProduct.one_left, map_one,
        OneMemClass.coe_one, one_mulVec, toAdd_one, add_zero]
    rw [h1, toAdd_one, Pi.zero_apply, map_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
  mul_smul g h e := by
    show (⟨euclideanSmul ρ₁ (g * h) e.proj,
        (Real.exp (f ((g * h).left.toAdd 0)) : ℂ) * e.snd⟩ : TotalSpace ℂ (Trivial (Fin 1 → ℝ) ℂ)) =
      ⟨euclideanSmul ρ₁ g (euclideanSmul ρ₁ h e.proj),
        (Real.exp (f (g.left.toAdd 0)) : ℂ) * ((Real.exp (f (h.left.toAdd 0)) : ℂ) * e.snd)⟩
    have hl : (g * h).left.toAdd = g.left.toAdd + h.left.toAdd := by
      simp only [SemidirectProduct.mul_left, MonoidHom.comp_apply, MonoidHom.one_apply, map_one,
        MulAut.one_apply, toAdd_mul]
    have h1 :
        euclideanSmul ρ₁ (g * h) e.proj = euclideanSmul ρ₁ g (euclideanSmul ρ₁ h e.proj) := by
      simp only [euclideanSmul, MonoidHom.one_apply, OneMemClass.coe_one, one_mulVec, hl]
      abel
    rw [h1, hl, Pi.add_apply, map_add, Real.exp_add, Complex.ofReal_mul, mul_assoc]

theorem characterAction_not_continuous_smul :
    letI := characterAction hamelChar
    (∀ g : EuclideanExtension (1 : Unit →* orthogonalGroup (Fin 1) ℝ),
      Continuous fun e : TotalSpace ℂ (Trivial (Fin 1 → ℝ) ℂ) => g • e) ∧
    (∀ (g : EuclideanExtension (1 : Unit →* orthogonalGroup (Fin 1) ℝ))
      (e : TotalSpace ℂ (Trivial (Fin 1 → ℝ) ℂ)), (g • e).proj = euclideanSmul 1 g e.proj) ∧
    (∀ (g : EuclideanExtension (1 : Unit →* orthogonalGroup (Fin 1) ℝ)) (x : Fin 1 → ℝ),
      ∃ L : Trivial (Fin 1 → ℝ) ℂ x →ₗ[ℂ] Trivial (Fin 1 → ℝ) ℂ (euclideanSmul 1 g x),
        ∀ v, g • (⟨x, v⟩ : TotalSpace ℂ (Trivial (Fin 1 → ℝ) ℂ)) = ⟨_, L v⟩) ∧
    ¬ Continuous fun p : (Fin 1 → ℝ) × Unit × TotalSpace ℂ (Trivial (Fin 1 → ℝ) ℂ) =>
      (⟨Multiplicative.ofAdd p.1, p.2.1⟩ :
        EuclideanExtension (1 : Unit →* orthogonalGroup (Fin 1) ℝ)) • p.2.2 := by
  let _ := characterAction hamelChar
  let T := Trivial.homeomorphProd (Fin 1 → ℝ) ℂ
  refine ⟨fun g => ?_, fun _ _ => rfl,
    fun g _ => ⟨(Real.exp (hamelChar (g.left.toAdd 0)) : ℂ) • LinearMap.id, fun _ => rfl⟩, ?_⟩
  · have hc : Continuous (euclideanSmul 1 g) :=
      (continuous_const.matrix_mulVec continuous_id).add continuous_const
    exact T.symm.continuous.comp ((hc.comp (continuous_fst.comp T.continuous)).prodMk
      (continuous_const.mul (continuous_snd.comp T.continuous)))
  · intro hc
    have h1 : Continuous fun t : ℝ => Real.exp (hamelChar t) := by
      let e₀ : TotalSpace ℂ (Trivial (Fin 1 → ℝ) ℂ) := ⟨0, 1⟩
      have hb : Continuous fun t : ℝ => ((fun _ => t : Fin 1 → ℝ), (), e₀) :=
        (continuous_pi fun _ => continuous_id).prodMk continuous_const
      have h2 := Complex.continuous_re.comp (continuous_snd.comp (T.continuous.comp (hc.comp hb)))
      refine h2.congr fun t => ?_
      change ((Real.exp (hamelChar t) : ℂ) * 1).re = _
      rw [mul_one, Complex.ofReal_re]
    exact hamelChar_not_continuous ((h1.log fun t => (Real.exp_pos _).ne').congr
      fun t => Real.log_exp _)

/-- The inclusion `SOₘ → Oₘ`. -/
def soIncl (m : ℕ) : specialOrthogonalGroup (Fin m) ℝ →* orthogonalGroup (Fin m) ℝ :=
  (specialOrthogonalGroup (Fin m) ℝ).subtype.codRestrict _ fun A =>
    (mem_specialUnitaryGroup_iff.mp A.2).1

theorem stabilize_injective (m : ℕ) : Function.Injective (orthogonalGroup.stabilize m) := by
  intro A B h
  ext i j
  have := congrArg (fun M : orthogonalGroup (Fin (m + 1)) ℝ =>
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Fin.castAdd 1 i) (Fin.castAdd 1 j)) h
  simp only [orthogonalGroup.stabilize, Matrix.stabilize, reindex_apply,
    MonoidHom.codRestrict_apply, MonoidHom.coe_comp, MonoidHom.coe_mk, OneHom.coe_mk,
    Submonoid.coe_subtype, Function.comp_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    fromBlocks_apply₁₁] at this
  exact this

/-- `v ⬝ᵥ v = ∑ xᵢ²(v)`. -/
theorem dotProduct_self_eq_Qn {n : ℕ} (v : Fin n → ℝ) : v ⬝ᵥ v = Qn n v := by
  simp only [dotProduct, QuadraticMap.weightedSumSquares_apply, one_smul]

/-- `det ∘ pinPlusCover` is the parity of `Pin⁺ₙ`: `det (π x) • x = α(x)`, so `det (π x) = 1` for
even `x` and `-1` for odd `x`. -/
theorem det_pinPlusCover_smul {n : ℕ} (x : pinPlus n) :
    ((pinPlusCover n x : orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det •
        ((x : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) =
      involute ((x : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) := by
  obtain ⟨x, hx⟩ := x
  have hm1 : ((pinPlusCover n (minusOneN n) : orthogonalGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ).det • ((-1 : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) =
      involute ((-1 : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) := by
    rw [pinPlusCover_minusOneN, OneMemClass.coe_one, det_one, one_smul, Units.val_neg,
      Units.val_one, map_neg, map_one]
  have hvec (u : (CliffordAlgebra (Qn n))ˣ) (hu : u ∈ pinPlus n) (v : Fin n → ℝ)
      (hv : (u : CliffordAlgebra (Qn n)) = ι (Qn n) v) (h : Qn n v = 1) :
      ((pinPlusCover n ⟨u, hu⟩ : orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det •
        (u : CliffordAlgebra (Qn n)) = involute (u : CliffordAlgebra (Qn n)) := by
    rw [show (⟨u, hu⟩ : pinPlus n) = unitVector v h from Subtype.ext (Units.ext hv),
      pinPlusCover_unitVector, det_reflection _ (by rw [dotProduct_self_eq_Qn, h]), hv,
      involute_ι, neg_one_smul]
  refine Subgroup.closure_induction'' (p := fun (x : (CliffordAlgebra (Qn n))ˣ) hx =>
    ((pinPlusCover n ⟨x, hx⟩ : orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det •
        (x : CliffordAlgebra (Qn n)) = involute (x : CliffordAlgebra (Qn n))) ?_ ?_ ?_ ?_ hx
  · rintro u (rfl | ⟨v, hv, h⟩)
    · exact hm1
    · exact hvec u _ v hv (h.resolve_right fun h' => by linarith [Qn_nonneg v])
  · rintro u (rfl | ⟨v, hv, h⟩)
    · simp only [inv_neg, inv_one]
      exact hm1
    · have h' : Qn n v = 1 := h.resolve_right fun h' => by linarith [Qn_nonneg v]
      refine hvec u⁻¹ _ v (Units.inv_eq_of_mul_eq_one_right ?_) h'
      rw [hv, ι_sq_scalar, h', map_one]
  · rw [show (⟨1, _⟩ : pinPlus n) = 1 from rfl, map_one, OneMemClass.coe_one, det_one, one_smul,
      Units.val_one, map_one]
  · intro a b ha hb iha ihb
    rw [show (⟨a * b, _⟩ : pinPlus n) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, map_mul, Submonoid.coe_mul,
      det_mul, Units.val_mul, map_mul, ← iha, ← ihb, smul_mul_smul_comm]

/-- `Spinₙ` covers `SOₙ`: `det (π z) = 1` for `z ∈ Spinₙ`. -/
theorem det_pinPlusCover_spin {n : ℕ} (z : spinOfPinPlus n) :
    ((pinPlusCover n z : orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
  have h := det_pinPlusCover_smul (z : pinPlus n)
  rw [show involute (((z : pinPlus n) : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) =
    ((z : pinPlus n) : (CliffordAlgebra (Qn n))ˣ) from congrArg Units.val z.2] at h
  have h2 : (((pinPlusCover n z : orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det - 1) •
      (((z : pinPlus n) : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) = 0 := by
    rw [sub_smul, one_smul, h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (Units.ne_zero _))

/-- The determinant of an orthogonal matrix is `±1`. -/
theorem det_orthogonal {n : ℕ} (A : orthogonalGroup (Fin n) ℝ) :
    (A : Matrix (Fin n) (Fin n) ℝ).det = 1 ∨ (A : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  have h := (Unitary.mem_iff.mp (det_of_mem_unitary A.2)).2
  rw [star_trivial] at h
  exact mul_self_eq_one_iff.mp h

/-- The determinant `Oₙ → {±1}`, as a homomorphism to `ℤˣ`. -/
def detHom (n : ℕ) : orthogonalGroup (Fin n) ℝ →* ℤˣ where
  toFun := detSign
  map_one' := by simp only [detSign, OneMemClass.coe_one, det_one, ↓reduceIte]
  map_mul' A B := by
    have hne : ¬ (-1 : ℝ) = 1 := by norm_num
    rcases det_orthogonal A with hA | hA <;> rcases det_orthogonal B with hB | hB <;>
      simp only [detSign, Submonoid.coe_mul, det_mul, hA, hB, mul_one, mul_neg, neg_neg, hne,
        ↓reduceIte]

theorem detHom_eq_one_iff {n : ℕ} (A : orthogonalGroup (Fin n) ℝ) :
    detHom n A = 1 ↔ (A : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
  change detSign A = 1 ↔ _
  rw [detSign]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- Test (FH table (3.33), bosons): for `Hₙ = SOₙ` with `ρ` the inclusion and every `n ≥ 1`,
`Ĥₙ = Oₙ` with `jₙ` the inclusion, `ρ̂ₙ = (det, id)`, `γ = σ` the reflection in `e₀`, and
`s = pinPlusCover` on `Spinₙ` (which lands in `SOₙ` by `det_pinPlusCover_spin`), is an extended
symmetry group. The sign of `ρ̂ₙ` is `det`, so `mem_range_j_iff` carves `SOₙ` out of `Oₙ`. -/
theorem specialOrthogonal_extendedSymmetryGroup (n : ℕ) :
    Nonempty (ExtendedSymmetryGroup (soIncl (n + 1)) (orthogonalGroup (Fin (n + 1)) ℝ)) := by
  let f := Units.map (involute : CliffordAlgebra (Qn (n + 1)) →ₐ[ℝ] _).toMonoidHom
  have hs (u : pinPlus (n + 1)) : f u = u ∨ f u = -u :=
    (involute_eq_or_of_mem_pinPlus _ u.2).imp Units.ext
      (fun h => Units.ext (by rw [Units.val_neg]; exact h))
  let u := unitVector (n := n + 1) (Pi.single 0 1) (Qn_single 0)
  have hu : u * u = 1 := Subtype.ext (Units.ext (by
    change ι (Qn (n + 1)) (Pi.single 0 1) * ι (Qn (n + 1)) (Pi.single 0 1) = 1
    rw [ι_sq_scalar, Qn_single, map_one]))
  have hv : (Pi.single 0 1 : Fin (n + 1) → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by
    rw [dotProduct_single, Pi.single_eq_same, mul_one]
  let s : spinOfPinPlus (n + 1) →* specialOrthogonalGroup (Fin (n + 1)) ℝ :=
    ((orthogonalGroup (Fin (n + 1)) ℝ).subtype.comp
      ((pinPlusCover (n + 1)).comp (spinOfPinPlus (n + 1)).subtype)).codRestrict _ fun z =>
        mem_specialOrthogonalGroup_iff.mpr ⟨(pinPlusCover (n + 1) z).2, det_pinPlusCover_spin z⟩
  have hd : Continuous fun A : orthogonalGroup (Fin (n + 1)) ℝ =>
      (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det := continuous_subtype_val.matrix_det
  have hE : IsClopen {A : orthogonalGroup (Fin (n + 1)) ℝ |
      (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = 1} := by
    have hc : {A : orthogonalGroup (Fin (n + 1)) ℝ |
        (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = 1}ᶜ =
        {A : orthogonalGroup (Fin (n + 1)) ℝ |
          (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = -1} := by
      ext A
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      rcases det_orthogonal A with h | h <;> rw [h] <;> norm_num
    refine ⟨isClosed_eq hd continuous_const, ?_⟩
    rw [← isClosed_compl_iff, hc]
    exact isClosed_eq hd continuous_const
  have hcont : Continuous ((detHom (n + 1)).prod (MonoidHom.id _)) := by
    show Continuous fun A : orthogonalGroup (Fin (n + 1)) ℝ => (detSign A, A)
    refine Continuous.prodMk ?_ continuous_id
    unfold detSign
    exact Continuous.if
      (fun a ha => by rw [hE.frontier_eq] at ha; exact (Set.notMem_empty a ha).elim)
      continuous_const continuous_const
  refine ⟨{ isTopologicalGroup :=
              { continuous_mul := continuous_induced_rng.2
                  ((continuous_subtype_val.comp continuous_fst).matrix_mul
                    (continuous_subtype_val.comp continuous_snd))
                continuous_inv :=
                  continuous_induced_rng.2 continuous_subtype_val.matrix_conjTranspose }
            j := soIncl (n + 1)
            isEmbedding_j := (Topology.IsEmbedding.of_comp_iff Topology.IsEmbedding.subtypeVal).mp
              Topology.IsEmbedding.subtypeVal
            ρhat := (detHom (n + 1)).prod (MonoidHom.id _)
            continuous_ρhat := hcont
            ρhat_j := fun h => Prod.ext ((detHom_eq_one_iff _).mpr
              (mem_specialOrthogonalGroup_iff.mp h.2).2) rfl
            mem_range_j_iff := fun x => ?_
            γ := pinPlusCover (n + 1) u
            γ_mul_self := by rw [← map_mul, hu, map_one]
            ρhat_γ := ⟨Pi.single 0 1, hv, ?_, pinPlusCover_unitVector _ _⟩
            conj_ker := fun k hk => by
              have hk' : (k : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 := congrArg Subtype.val hk
              obtain rfl : k = 1 := Subtype.ext hk'
              rw [map_one, mul_one, mul_inv_cancel]
            spinLift := s
            ρ_spinLift := fun _ => rfl
            conj_pinPullback := fun ξ hξ h x hh => ?_ }⟩
  · constructor
    · rintro ⟨h, rfl⟩
      exact (detHom_eq_one_iff _).mpr (mem_specialOrthogonalGroup_iff.mp h.2).2
    · intro hx
      exact ⟨⟨x, mem_specialOrthogonalGroup_iff.mpr ⟨x.2, (detHom_eq_one_iff _).mp hx⟩⟩, rfl⟩
  · change detHom (n + 1) (pinPlusCover (n + 1) u) = -1
    have hd := det_reflection _ hv
    rw [← pinPlusCover_unitVector _ (Qn_single 0)] at hd
    change detSign _ = -1
    rw [detSign, hd, if_neg (by norm_num)]
  let c : pinPlus (n + 1) := ξ * x * ξ⁻¹ * x⁻¹
  have hc : c ∈ spinOfPinPlus (n + 1) := by
    change f ((ξ * x * ξ⁻¹ * x⁻¹ : pinPlus (n + 1)) : (CliffordAlgebra (Qn (n + 1)))ˣ) = _
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
    rcases hs ξ with h1 | h1 <;> rcases hs x with h2 | h2 <;>
      simp only [h1, h2, neg_mul, mul_neg, inv_neg, neg_neg, Subgroup.coe_subtype, c,
        Subgroup.coe_mul, Subgroup.coe_inv]
  have hπ (z : spinOfPinPlus (n + 1)) (hz : pinPlusCover (n + 1) z = pinPlusCover (n + 1) c) :
      pinPlusCover (n + 1) u * soIncl (n + 1) h * (pinPlusCover (n + 1) u)⁻¹ =
        soIncl (n + 1) (s z * h) := by
    have hσ : pinPlusCover (n + 1) u = pinPlusCover (n + 1) ξ := hξ.symm
    have hh' : soIncl (n + 1) h = pinPlusCover (n + 1) x := hh
    rw [map_mul, hh', show soIncl (n + 1) (s z) = pinPlusCover (n + 1) z from rfl, hz, hσ]
    simp only [c, map_mul, map_inv, inv_mul_cancel_right]
  rcases involute_eq_or_of_mem_pinPlus _ x.2 with hx | hx
  · refine ⟨⟨c, hc⟩, ?_, hπ _ rfl⟩
    simp only [c, Subgroup.coe_mul, Units.val_mul, hx]
  · refine ⟨⟨minusOneN (n + 1) * c, mul_mem (minusOneN_mem_spinOfPinPlus _) hc⟩, ?_, hπ _ ?_⟩
    · simp only [c, minusOneN, Subgroup.coe_mul, Units.val_mul, Units.val_neg, hx, neg_mul,
        mul_neg, one_mul]
    · rw [map_mul, pinPlusCover_minusOneN, one_mul]

/-- `Ĥ₃ = O₃` for `H₃ = SO₃` (FH table (3.33), ⸤bosons only⸥): the closed instance of
`specialOrthogonal_extendedSymmetryGroup` at `n = 3`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §3.3, table (3.33), p. 25. -/
theorem so3_extendedSymmetryGroup :
    Nonempty (ExtendedSymmetryGroup (soIncl 3) (orthogonalGroup (Fin 3) ℝ)) :=
  specialOrthogonal_extendedSymmetryGroup 2

/-- `Ĥ₃ = {±1} × O₃` for `H₃ = O₃` (FH table (3.33), ⸤bosons, time-reversal⸥): the closed
instance of `orthogonal_extendedSymmetryGroup` at `n = 3`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §3.3, table (3.33), p. 25. -/
theorem o3_extendedSymmetryGroup :
    Nonempty (ExtendedSymmetryGroup (MonoidHom.id (orthogonalGroup (Fin 3) ℝ))
      (ℤˣ × orthogonalGroup (Fin 3) ℝ)) :=
  orthogonal_extendedSymmetryGroup 2

/-- `det ρ(h)` as a complex scalar, for `(b, h) ∈ H̄ₙ`: the sign character of `H̄ₙ`. -/
def detScalar (g : EuclideanExtension ρ) : ℂ :=
  (((ρ g.right : orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det : ℂ)

theorem detScalar_one : detScalar ρ 1 = 1 := by
  simp only [detScalar, SemidirectProduct.one_right, map_one, OneMemClass.coe_one, det_one,
    Complex.ofReal_one]

theorem detScalar_mul (g h : EuclideanExtension ρ) :
    detScalar ρ (g * h) = detScalar ρ g * detScalar ρ h := by
  simp only [detScalar, SemidirectProduct.mul_right, map_mul, Submonoid.coe_mul, det_mul,
    Complex.ofReal_mul]

/-- `H̄ₙ` acting on the trivial line bundle `Eⁿ × ℂ` by
`(b, h) · (x, v) = (ρ(h) x + b, det ρ(h) v)`: affinely on the base, by the sign character on
the fibre. -/
def detAction : MulAction (EuclideanExtension ρ) (TotalSpace ℂ (Trivial (Fin n → ℝ) ℂ)) where
  smul g e := ⟨euclideanSmul ρ g e.proj, (detScalar ρ g • (e.snd : ℂ) : ℂ)⟩
  one_smul e := by
    show (⟨euclideanSmul ρ 1 e.proj, (detScalar ρ 1 • (e.snd : ℂ) : ℂ)⟩ :
      TotalSpace ℂ (Trivial (Fin n → ℝ) ℂ)) = e
    have h1 : euclideanSmul ρ 1 e.proj = e.proj := by
      rw [euclideanSmul, SemidirectProduct.one_right, SemidirectProduct.one_left, map_one,
        OneMemClass.coe_one, one_mulVec, toAdd_one, add_zero]
    rw [h1, detScalar_one, one_smul]
  mul_smul g h e := by
    show (⟨euclideanSmul ρ (g * h) e.proj, (detScalar ρ (g * h) • (e.snd : ℂ) : ℂ)⟩ :
        TotalSpace ℂ (Trivial (Fin n → ℝ) ℂ)) =
      ⟨euclideanSmul ρ g (euclideanSmul ρ h e.proj),
        (detScalar ρ g • (detScalar ρ h • (e.snd : ℂ) : ℂ) : ℂ)⟩
    have h1 : euclideanSmul ρ (g * h) e.proj = euclideanSmul ρ g (euclideanSmul ρ h e.proj) := by
      simp only [euclideanSmul, SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul,
        Submonoid.coe_mul, toAdd_mul, EuclideanGroup.orthogonalAction, MonoidHom.comp_apply,
        MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd, mulVec_add,
        mulVec_mulVec]
      abel
    rw [h1, detScalar_mul, mul_smul]

/-- The trivial line bundle `Eⁿ × ℂ` with `H̄ₙ` acting affinely on the base and by the sign
character `det ∘ ρ` on the fibre is a point-observable bundle, for any continuous `ρ`.
See more: freed-hopkins-reflection-positivity-invertible-phases, Remark 3.28, p. 24. -/
def detPointObservableBundle [TopologicalSpace H]
    (hρ : Continuous fun h => ((ρ h : orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) :
    PointObservableBundle ρ where
  F := ℂ
  O := Trivial (Fin n → ℝ) ℂ
  mulAction := detAction ρ
  continuous_smul := by
    have he : Continuous fun p : (Fin n → ℝ) × H × TotalSpace ℂ (Trivial (Fin n → ℝ) ℂ) =>
        Trivial.homeomorphProd (Fin n → ℝ) ℂ p.2.2 :=
      (Trivial.homeomorphProd (Fin n → ℝ) ℂ).continuous.comp continuous_snd.snd
    have hd : Continuous fun p : (Fin n → ℝ) × H × TotalSpace ℂ (Trivial (Fin n → ℝ) ℂ) =>
        detScalar ρ (⟨Multiplicative.ofAdd p.1, p.2.1⟩ : EuclideanExtension ρ) :=
      Complex.continuous_ofReal.comp (hρ.comp continuous_snd.fst).matrix_det
    exact (Trivial.homeomorphProd (Fin n → ℝ) ℂ).symm.continuous.comp
      ((((hρ.comp continuous_snd.fst).matrix_mulVec he.fst).add continuous_fst).prodMk
        (hd.smul he.snd))
  proj_smul _ _ := rfl
  linear_smul g _ := ⟨detScalar ρ g • LinearMap.id, fun _ => rfl⟩

/-- The point-observable bundle `E³ × ℂ` for `H₃ = O₃`, `ρ = id`: `H̄₃ = ℝ³ ⋊ O₃` acts by
`(b, A) · (x, v) = (A x + b, det A · v)`, the model fibre `ℂ` carrying the sign representation.
See more: freed-hopkins-reflection-positivity-invertible-phases, Remark 3.28, p. 24. -/
def o3PointObservableBundle : PointObservableBundle (MonoidHom.id (orthogonalGroup (Fin 3) ℝ)) :=
  detPointObservableBundle (MonoidHom.id _) (continuous_subtype_val.congr fun _ => rfl)

/-- Test for the model: the sign character of `H̄₃` takes the value `-1` on `(0, -1)`, so
`(0, -1)` acts on every fibre of `o3PointObservableBundle` by `v ↦ -v` (the action is not
through the base alone). -/
theorem o3_detScalar_neg_one :
    detScalar (MonoidHom.id (orthogonalGroup (Fin 3) ℝ))
      (SemidirectProduct.inr (-1 : orthogonalGroup (Fin 3) ℝ)) = -1 := by
  rw [detScalar, SemidirectProduct.right_inr, MonoidHom.id_apply]
  show ((-(1 : Matrix (Fin 3) (Fin 3) ℝ)).det : ℂ) = -1
  rw [det_neg, det_one, Fintype.card_fin]
  norm_num

/-- `diag(-1, -1, 1, …, 1) ∈ SOₖ₊₂`. Membership only; that it is not the identity is shown in
`not_tower_trivialSystem`. -/
theorem diagNegTwo_mem (k : ℕ) :
    diagonal (fun i : Fin (k + 2) => if (i : ℕ) < 2 then (-1 : ℝ) else 1) ∈
      specialOrthogonalGroup (Fin (k + 2)) ℝ := by
  refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    split_ifs <;> norm_num <;> omega
  · rw [det_diagonal, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Fin.succ_zero_eq_one, Fin.val_one]
    norm_num

/-- A compact group with a faithful continuous complex representation is not countably infinite:
it embeds as a closed set of matrices, so it is a Baire space, and a countable one has an isolated
point; then every point is isolated, and a compact discrete group is finite. -/
theorem not_finite_of_faithful {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [Countable G] [Infinite G] {N : ℕ} (f : G →* GL (Fin N) ℂ)
    (hfc : Continuous f) (hfi : Function.Injective f) : False := by
  have hc : Continuous fun x => ((f x : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) :=
    Units.continuous_val.comp hfc
  have hi : Function.Injective fun x => ((f x : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) :=
    fun x y h => hfi (Units.ext h)
  have : T2Space G := T2Space.of_injective_continuous hi hc
  have : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Fin N → Fin N → ℂ))
  have : TopologicalSpace.IsCompletelyPseudoMetrizableSpace G :=
    (Continuous.isClosedEmbedding hc hi).IsCompletelyPseudoMetrizableSpace
  obtain ⟨x, hx⟩ := nonempty_interior_of_iUnion_of_closed (f := fun x : G => ({x} : Set G))
    (fun _ => isClosed_singleton) (Set.iUnion_singleton_eq_range id ▸ Set.range_id)
  have hxo : IsOpen ({x} : Set G) := by
    obtain ⟨y, hy⟩ := hx
    rw [Set.mem_singleton_iff.mp (interior_subset hy)] at hy
    exact interior_eq_iff_isOpen.mp (Set.Subset.antisymm interior_subset
      (Set.singleton_subset_iff.mpr hy))
  have : DiscreteTopology G := discreteTopology_of_isOpen_singleton_one (by
    have := isOpenMap_mul_left x⁻¹ _ hxo
    rwa [Set.image_singleton, inv_mul_cancel] at this)
  have : Finite G := finite_of_compact_of_discrete
  exact not_finite G

/-- In an extended symmetry group `Ĥₙ` the image of `jₙ`, the kernel of the sign of `ρ̂ₙ`, is
open and closed, since `ρ̂ₙ` is continuous; so the topology of `Ĥₙ` is not free off `jₙ(Hₙ)`.
Catalogue: qt-def-extended-symmetry-group-n. -/
theorem extendedSymmetryGroup_isClopen_range_j [TopologicalSpace H] {Ĥ : Type*} [Group Ĥ]
    [TopologicalSpace Ĥ] (E : ExtendedSymmetryGroup ρ Ĥ) : IsClopen (Set.range E.j) := by
  have h : Set.range E.j = (fun x => (E.ρhat x).1) ⁻¹' {1} := Set.ext E.mem_range_j_iff
  rw [h]
  exact (isClopen_discrete {1}).preimage (continuous_fst.comp E.continuous_ρhat)

/-- In an extended symmetry group `Ĥₙ`, a topological group, multiplication by the involution
`γ` is continuous: it carries `jₙ(Hₙ)` continuously onto the other sheet of `Ĥₙ`.
Catalogue: qt-def-extended-symmetry-group-n. -/
theorem extendedSymmetryGroup_continuous_γ_mul [TopologicalSpace H] {Ĥ : Type*} [Group Ĥ]
    [TopologicalSpace Ĥ] (E : ExtendedSymmetryGroup ρ Ĥ) : Continuous fun x : Ĥ => E.γ * x := by
  have := E.isTopologicalGroup
  exact continuous_const.mul continuous_id

/-- Dictionary between the two corners: read in the reversed coordinates, `diag(A, 1)` has `A`
(reversed) in the lower-right block, the printed corner `diag(1, A)`: for all `i j : Fin m`,
`(stabilize A) (rev (i + 1)) (rev (j + 1)) = A (rev i) (rev j)`. -/
theorem stabilize_apply_succ_rev (m : ℕ) (A : orthogonalGroup (Fin m) ℝ) :
    ∀ i j : Fin m, (orthogonalGroup.stabilize m A).1 i.succ.rev j.succ.rev = A.1 i.rev j.rev := by
  intro i j
  rw [Fin.rev_succ, Fin.rev_succ]
  change (orthogonalGroup.stabilize m A).1 (Fin.castAdd 1 i.rev) (Fin.castAdd 1 j.rev) = _
  simp only [orthogonalGroup.stabilize, Matrix.stabilize, reindex_apply,
    MonoidHom.codRestrict_apply, MonoidHom.coe_comp, MonoidHom.coe_mk, OneHom.coe_mk,
    Submonoid.coe_subtype, Function.comp_apply, submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd, fromBlocks_apply₁₁]

/-- Transport of the squares: a matrix `B = diag(1, A)` in the printed corner of (2.18),
conjugated by the reversal permutation, is `diag(A', 1)`, the module's stabilisation of the
reversed `A' = (A (rev i) (rev j))`. So a tower printed over `diag(I, A)` becomes, after
conjugating every `ρₘ` by the reversal, a tower over `A ↦ diag(A, 1)`. -/
theorem submatrix_rev_eq_stabilize (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (h00 : B 0 0 = 1)
    (h0s : ∀ j : Fin m, B 0 j.succ = 0) (hs0 : ∀ i : Fin m, B i.succ 0 = 0)
    (hss : ∀ i j : Fin m, B i.succ j.succ = A i j) :
    B.submatrix Fin.rev Fin.rev = Matrix.stabilize 1 (A.submatrix Fin.rev Fin.rev) := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      simp only [Matrix.stabilize, MonoidHom.coe_mk, OneHom.coe_mk, reindex_apply,
        submatrix_apply, Fin.rev_last, finSumFinEquiv_symm_last, fromBlocks_apply₂₂,
        one_apply_eq, h00]
    | cast j =>
      simp only [Matrix.stabilize, MonoidHom.coe_mk, OneHom.coe_mk, reindex_apply,
        submatrix_apply, Fin.rev_last, Fin.rev_castSucc, finSumFinEquiv_symm_last,
        finSumFinEquiv_symm_apply_castSucc, fromBlocks_apply₂₁, Matrix.zero_apply, h0s]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp only [Matrix.stabilize, MonoidHom.coe_mk, OneHom.coe_mk, reindex_apply,
        submatrix_apply, Fin.rev_last, Fin.rev_castSucc, finSumFinEquiv_symm_last,
        finSumFinEquiv_symm_apply_castSucc, fromBlocks_apply₁₂, Matrix.zero_apply, hs0]
    | cast j =>
      simp only [Matrix.stabilize, MonoidHom.coe_mk, OneHom.coe_mk, reindex_apply,
        submatrix_apply, Fin.rev_castSucc, finSumFinEquiv_symm_apply_castSucc,
        fromBlocks_apply₁₁, hss]

/-- The corner convention on an object: with `ρ = id` on `O₁`, the module's stabilisation of
`-1 ∈ O₁` is `diag(-1, 1)`, not the printed `diag(1, -1)` of (2.18); the two differ by the
reversal, as `submatrix_rev_eq_stabilize` says. -/
theorem stabilize_m1 :
    ((orthogonalGroup.stabilize 1 m1 : orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![-1, 0; 0, 1] ∧
    ((orthogonalGroup.stabilize 1 m1 : orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) ≠
      !![1, 0; 0, -1] := by
  have h : ((orthogonalGroup.stabilize 1 m1 : orthogonalGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![-1, 0; 0, 1] := by
    have e0 : (finSumFinEquiv.symm (0 : Fin (1 + 1)) : Fin 1 ⊕ Fin 1) = Sum.inl 0 := rfl
    have e1 : (finSumFinEquiv.symm (1 : Fin (1 + 1)) : Fin 1 ⊕ Fin 1) = Sum.inr 0 := rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [orthogonalGroup.stabilize, Matrix.stabilize, m1, e0, e1]
  refine ⟨h, fun h' => ?_⟩
  have h00 := congrFun (congrFun (h.symm.trans h') 0) 0
  norm_num at h00

end SymmetryType.Sanity

namespace SymmetryType.Sanity

/-! ### `SH̃ₙ = SHₙ ×_{SOₙ} Spinₙ` and its two projections -/

/-- `SH̃₁` is a proper subgroup of `H̃₁` for `ρ = id : O₁ → O₁`: the restriction to `Spin₁` is
not vacuous. -/
theorem spinPullback_id_lt_pinPullback_id :
    spinPullback (MonoidHom.id (orthogonalGroup (Fin 1) ℝ)) <
      pinPullback (MonoidHom.id (orthogonalGroup (Fin 1) ℝ)) :=
  lt_of_le_of_ne inf_le_left fun h =>
    m1_gamma_not_mem_spinPullback (h ▸ m1_gamma_mem_pinPullback)

/-- The projection `(h, s) ↦ h` of `SH̃ₙ` lands in `SHₙ = ρ⁻¹(SOₙ)`, since `Spinₙ` covers
`SOₙ`. -/
theorem fst_mem_specialSubgroup_of_mem_spinPullback {n : ℕ} {H : Type*} [Group H]
    (ρ : H →* orthogonalGroup (Fin n) ℝ) {p : H × pinPlus n} (hp : p ∈ spinPullback ρ) :
    p.1 ∈ specialSubgroup ρ := by
  have h1 : ρ p.1 = pinPlusCover n p.2 := (Subgroup.mem_inf.mp hp).1
  have h2 : p.2 ∈ spinOfPinPlus n := (Subgroup.mem_inf.mp hp).2
  show ((ρ p.1 : orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det = 1
  rw [h1]
  exact det_pinPlusCover_spin ⟨p.2, h2⟩

/-- The kernel of the projection `(h, s) ↦ s` of `SH̃ₙ` is `{(k, 1) : k ∈ K}`, `K = ker ρ`. -/
theorem prod_one_mem_spinPullback_iff {n : ℕ} {H : Type*} [Group H]
    (ρ : H →* orthogonalGroup (Fin n) ℝ) (h : H) :
    (h, (1 : pinPlus n)) ∈ spinPullback ρ ↔ ρ h = 1 := by
  constructor
  · intro hp
    have h1 : ρ h = pinPlusCover n 1 := (Subgroup.mem_inf.mp hp).1
    rw [h1, map_one]
  · intro hh
    exact Subgroup.mem_inf.mpr ⟨(hh.trans (map_one (pinPlusCover n)).symm : ρ h = pinPlusCover n 1),
      (spinOfPinPlus n).one_mem⟩

/-- The projection `(h, s) ↦ h` of `SH̃ₙ` is not injective: `(1, -1)` lies over `1`, as does
`(1, 1)`, and `-1 ≠ 1` in `Spinₙ`. -/
theorem one_prod_minusOneN_mem_spinPullback {n : ℕ} {H : Type*} [Group H]
    (ρ : H →* orthogonalGroup (Fin n) ℝ) :
    ((1 : H), minusOneN n) ∈ spinPullback ρ ∧ minusOneN n ≠ 1 := by
  refine ⟨Subgroup.mem_inf.mpr ⟨?_, minusOneN_mem_spinOfPinPlus n⟩, fun h => ?_⟩
  · show ρ 1 = pinPlusCover n (minusOneN n)
    rw [map_one, pinPlusCover_minusOneN]
  · have h1 : (-1 : CliffordAlgebra (Qn n)) = 1 := congrArg (fun x : pinPlus n =>
      ((x : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n))) h
    have h2 : (2 : ℝ) • (1 : CliffordAlgebra (Qn n)) = 0 := by
      rw [two_smul]; nth_rewrite 1 [← h1]; exact neg_add_cancel _
    exact one_ne_zero ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

end SymmetryType.Sanity

namespace SymmetryType.Sanity

/-! ### The fibre product `H̃ₙ = Hₙ ×_{Oₙ} Pin⁺ₙ`: projections, kernel, pullback square -/

section PinPullback

variable {n : ℕ} {H : Type*} [Group H] (ρ : H →* orthogonalGroup (Fin n) ℝ)

/-- The projection `H̃ₙ → Hₙ`. -/
def pinPullbackFst : pinPullback ρ →* H :=
  (MonoidHom.fst H (pinPlus n)).comp (pinPullback ρ).subtype

/-- The projection `ρ̃ₙ : H̃ₙ → Pin⁺ₙ`. -/
def pinPullbackSnd : pinPullback ρ →* pinPlus n :=
  (MonoidHom.snd H (pinPlus n)).comp (pinPullback ρ).subtype

/-- `H̃ₙ = {(h, p) : ρₙ h = π p}`. -/
theorem mem_pinPullback_iff (h : H) (p : pinPlus n) :
    (h, p) ∈ pinPullback ρ ↔ ρ h = pinPlusCover n p :=
  Iff.rfl

/-- The square of `H̃ₙ → Hₙ`, `ρ̃ₙ`, `ρₙ` and `π` commutes. -/
theorem pinPullback_square :
    ρ.comp (pinPullbackFst ρ) = (pinPlusCover n).comp (pinPullbackSnd ρ) :=
  MonoidHom.ext fun x => x.2

/-- `ρ̃ₙ` is onto when `ρₙ` is. -/
theorem pinPullbackSnd_surjective (hρ : Function.Surjective ρ) :
    Function.Surjective (pinPullbackSnd ρ) := fun p => by
  obtain ⟨h, hh⟩ := hρ (pinPlusCover n p)
  exact ⟨⟨(h, p), hh⟩, rfl⟩

/-- Surjectivity of `ρₙ` is needed: over the trivial group mapping to `O₁`, the unit vector
`e₀ ∈ Pin⁺₁`, which covers the reflection, is not hit by `ρ̃₁`. -/
theorem pinPullbackSnd_not_surjective :
    ¬ Function.Surjective (pinPullbackSnd (1 : Unit →* orthogonalGroup (Fin 1) ℝ)) := fun h => by
  obtain ⟨⟨⟨u, p⟩, hp⟩, rfl⟩ := h gamma
  have h' : (1 : orthogonalGroup (Fin 1) ℝ) = pinPlusCover 1 gamma := hp
  have := congrArg (fun A : orthogonalGroup (Fin 1) ℝ => (A : Matrix (Fin 1) (Fin 1) ℝ) 0 0) h'
  norm_num [pinPlusCover_gamma] at this

/-- The kernel of `ρ̃ₙ` is `K = ker ρₙ`, embedded by `k ↦ (k, 1)`. -/
def kerEquivKerPinPullbackSnd : ρ.ker ≃* (pinPullbackSnd ρ).ker where
  toFun k := ⟨⟨(k, 1), show ρ k = pinPlusCover n 1 by rw [map_one]; exact k.2⟩, rfl⟩
  invFun x := ⟨x.1.1.1, show ρ x.1.1.1 = 1 by
    have h1 : ρ x.1.1.1 = pinPlusCover n x.1.1.2 := x.1.2
    have h2 : x.1.1.2 = 1 := x.2
    rw [h1, h2, map_one]⟩
  left_inv k := rfl
  right_inv x := by
    have h2 : x.1.1.2 = 1 := x.2
    exact Subtype.ext (Subtype.ext (Prod.ext rfl h2.symm))
  map_mul' k l := Subtype.ext (Subtype.ext (Prod.ext rfl (one_mul 1).symm))

theorem kerEquivKerPinPullbackSnd_apply (k : ρ.ker) :
    ((kerEquivKerPinPullbackSnd ρ k : pinPullback ρ) : H × pinPlus n) = ((k : H), 1) :=
  rfl

/-- `1 → K → H̃ₙ → Pin⁺ₙ` is exact at `H̃ₙ`: the pairs of `H̃ₙ` over `1 ∈ Pin⁺ₙ` are the `(k, 1)`
with `k ∈ K = ker ρₙ`. -/
theorem prod_one_mem_pinPullback_iff (h : H) :
    (h, (1 : pinPlus n)) ∈ pinPullback ρ ↔ ρ h = 1 := by
  rw [mem_pinPullback_iff, map_one]

/-- The two rows are compatible with the identity of `K`: `H̃ₙ → Hₙ` sends `(k, 1)` to `k`. -/
theorem pinPullbackFst_kerEquiv (k : ρ.ker) :
    pinPullbackFst ρ (kerEquivKerPinPullbackSnd ρ k) = k :=
  rfl

/-- The square is a pullback: a pair of homomorphisms `f : G → Hₙ`, `g : G → Pin⁺ₙ` with
`ρₙ ∘ f = π ∘ g` factors through `H̃ₙ` in exactly one way. -/
theorem pinPullback_existsUnique_lift {G : Type*} [Group G] (f : G →* H) (g : G →* pinPlus n)
    (hfg : ρ.comp f = (pinPlusCover n).comp g) :
    ∃! u : G →* pinPullback ρ, (pinPullbackFst ρ).comp u = f ∧ (pinPullbackSnd ρ).comp u = g := by
  refine ⟨(f.prod g).codRestrict (pinPullback ρ) fun x => DFunLike.congr_fun hfg x,
    ⟨rfl, rfl⟩, ?_⟩
  rintro u ⟨rfl, rfl⟩
  rfl

/-- The projection `H̃ₙ → Hₙ` has kernel `{(1, p) : π p = 1}`, a copy of `ker π`. -/
theorem pinPullbackFst_eq_one_iff (x : pinPullback ρ) :
    pinPullbackFst ρ x = 1 ↔ ∃ p ∈ (pinPlusCover n).ker, (x : H × pinPlus n) = (1, p) := by
  constructor
  · intro hx
    have h1 : ρ x.1.1 = pinPlusCover n x.1.2 := x.2
    have h2 : x.1.1 = 1 := hx
    exact ⟨x.1.2, by rw [MonoidHom.mem_ker, ← h1, h2, map_one], Prod.ext hx rfl⟩
  · rintro ⟨p, -, hp⟩
    exact congrArg Prod.fst hp

/-- `H̃ₙ → Hₙ` is two-to-one at least: `(h, p)` and `(h, -p)` both lie in `H̃ₙ`. -/
theorem mul_minusOneN_mem_pinPullback (h : H) (p : pinPlus n) (hp : (h, p) ∈ pinPullback ρ) :
    (h, p * minusOneN n) ∈ pinPullback ρ :=
  show ρ h = pinPlusCover n (p * minusOneN n) by
    rw [map_mul, pinPlusCover_minusOneN, mul_one]; exact hp

/-- The part of `H̃ₙ` over `Spinₙ`, as a subgroup of `Hₙ × Pin⁺ₙ`, is `SH̃ₙ`. -/
theorem map_comap_pinPullbackSnd :
    ((spinOfPinPlus n).comap (pinPullbackSnd ρ)).map (pinPullback ρ).subtype = spinPullback ρ := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact Subgroup.mem_inf.mpr ⟨y.2, hy⟩
  · intro hx
    exact ⟨⟨x, (Subgroup.mem_inf.mp hx).1⟩, (Subgroup.mem_inf.mp hx).2, rfl⟩

/-- `ρ̃ₙ⁻¹(Spinₙ) = S̃Hₙ`: the part of `H̃ₙ` over `Spinₙ` is the fibre product
`SHₙ ×_{SOₙ} Spinₙ`; both coordinates are kept. -/
def comapSpinEquivSpecialSpinCover :
    (spinOfPinPlus n).comap (pinPullbackSnd ρ) ≃* specialSpinCover ρ where
  toFun x := ⟨(⟨x.1.1.1, by
      have h1 : ρ x.1.1.1 = pinPlusCover n x.1.1.2 := x.1.2
      show ((ρ x.1.1.1 : orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det = 1
      rw [h1]
      exact det_pinPlusCover_spin ⟨x.1.1.2, x.2⟩⟩, ⟨x.1.1.2, x.2⟩), x.1.2⟩
  invFun y := ⟨⟨(y.1.1.1, y.1.2.1), y.2⟩, y.1.2.2⟩
  left_inv x := rfl
  right_inv y := rfl
  map_mul' x y := rfl

theorem comapSpinEquivSpecialSpinCover_apply
    (x : (spinOfPinPlus n).comap (pinPullbackSnd ρ)) :
    (((comapSpinEquivSpecialSpinCover ρ x).1.1 : H),
      ((comapSpinEquivSpecialSpinCover ρ x).1.2 : pinPlus n)) = ((x : pinPullback ρ) : H × _) :=
  rfl

/-- For `Hₙ = Oₙ` with `ρₙ = id`, the projection `ρ̃ₙ` is an isomorphism `H̃ₙ ≅ Pin⁺ₙ`: the
fibre product over the identity returns the cover. -/
theorem pinPullbackSnd_id_bijective (n : ℕ) :
    Function.Bijective (pinPullbackSnd (MonoidHom.id (orthogonalGroup (Fin n) ℝ))) := by
  refine ⟨fun x y hxy => Subtype.ext (Prod.ext ?_ hxy),
    pinPullbackSnd_surjective _ fun A => ⟨A, rfl⟩⟩
  have hx : x.1.1 = pinPlusCover n x.1.2 := x.2
  have hy : y.1.1 = pinPlusCover n y.1.2 := y.2
  have h2 : x.1.2 = y.1.2 := hxy
  rw [hx, hy, h2]

/-- The fibre product is taken over `O₂`, not merely over the determinant: the quarter turn and
`1 ∈ Pin⁺₂` both have determinant one, but `(rot, 1) ∉ H̃₂` for `ρ = id`. -/
theorem rot_one_not_mem_pinPullback :
    ((rot, 1) : orthogonalGroup (Fin 2) ℝ × pinPlus 2) ∉ pinPullback (MonoidHom.id _) := by
  intro h
  have h' : rot = pinPlusCover 2 (1 : pinPlus 2) := h
  rw [map_one] at h'
  have := congrArg (fun A : orthogonalGroup (Fin 2) ℝ => (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h'
  simp only [rot, Fin.isValue, of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero,
    OneMemClass.coe_one, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne, neg_eq_zero,
    one_ne_zero] at this

/-- Every element of `Pin⁺₁` squares to `1`: the group is `{±1, ±e₀}` with `e₀² = 1`. -/
theorem pinPlus_one_mul_self (p : pinPlus 1) : p * p = 1 := by
  obtain ⟨x, hx⟩ := p
  refine Subtype.ext ?_
  show x * x = 1
  induction hx using Subgroup.closure_induction with
  | mem u hu =>
    rcases hu with rfl | ⟨v, hv, h⟩
    · exact neg_mul_neg 1 1 |>.trans (mul_one 1)
    · refine Units.ext ?_
      rw [Units.val_mul, hv, ι_sq_scalar,
        h.resolve_right fun h' => by linarith [Qn_nonneg v], map_one, Units.val_one]
  | one => exact mul_one 1
  | mul a b _ _ iha ihb =>
    have hc : b * a = a * b := Units.ext (cl1_comm _ _)
    rw [mul_assoc, ← mul_assoc b, hc, mul_assoc, ihb, mul_one, iha]
  | inv a _ iha => rw [← _root_.mul_inv_rev, iha, inv_one]

/-- The sign convention of `Pin⁺`: for `ρ = id : O₁ → O₁` every element of `H̃₁ ≅ Pin⁺₁` squares to
the identity, in particular the two lifts `(-1, ±e₀)` of the reflection `-1 ∈ O₁` (over `Pin⁻₁`,
which is cyclic of order four, these lifts would square to `(1, -1)`). -/
theorem pinPullback_id_one_mul_self
    (x : pinPullback (MonoidHom.id (orthogonalGroup (Fin 1) ℝ))) : x * x = 1 := by
  have hx : x.1.1 = pinPlusCover 1 x.1.2 := x.2
  refine Subtype.ext (Prod.ext ?_ (pinPlus_one_mul_self x.1.2))
  show x.1.1 * x.1.1 = 1
  rw [hx, ← map_mul, pinPlus_one_mul_self, map_one]

/-- The two lifts of the reflection `-1 ∈ O₁` are distinct elements of `H̃₁`. -/
theorem m1_gamma_mul_minusOne_mem_pinPullback :
    (m1, gamma * minusOne) ∈ pinPullback (MonoidHom.id (orthogonalGroup (Fin 1) ℝ)) ∧
      gamma * minusOne ≠ gamma := by
  refine ⟨?_, fun h => ?_⟩
  · show m1 = pinPlusCover 1 (gamma * minusOne)
    rw [map_mul, show pinPlusCover 1 minusOne = 1 from Subtype.ext pinPlusCover_minusOne, mul_one]
    exact Subtype.ext pinPlusCover_gamma.symm
  · have h1 : (minusOne : pinPlus 1) = 1 := mul_left_cancel (h.trans (mul_one gamma).symm)
    have h2 : (-1 : CliffordAlgebra (Qn 1)) = 1 := congrArg (fun x : pinPlus 1 =>
      ((x : (CliffordAlgebra (Qn 1))ˣ) : CliffordAlgebra (Qn 1))) h1
    have h3 : (2 : ℝ) • (1 : CliffordAlgebra (Qn 1)) = 0 := by
      rw [two_smul]; nth_rewrite 1 [← h2]; exact neg_add_cancel _
    exact one_ne_zero ((smul_eq_zero.mp h3).resolve_left two_ne_zero)

end PinPullback

end SymmetryType.Sanity

namespace SymmetryType.Sanity

/-! ### Cartan–Dieudonné for `π : Pin⁺ₙ → Oₙ` and its kernel `{±1}` -/

/-- The isometry of `Eⁿ` of an orthogonal matrix `A` is `x ↦ A x`. -/
theorem orthogonalLinearIsometryEquiv_apply (n : ℕ) (A : orthogonalGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    orthogonalLinearIsometryEquiv n A x =
      WithLp.toLp 2 ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ WithLp.ofLp x) :=
  rfl

/-- The reflection of `Eⁿ` in the hyperplane orthogonal to `v ≠ 0` is covered by the unit vector
`v / ‖v‖ ∈ Pin⁺ₙ`. -/
theorem exists_pinPlusCover_eq_reflection (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    ∃ p : pinPlus n, orthogonalLinearIsometryEquiv n (pinPlusCover n p) =
      Submodule.reflection (ℝ ∙ v)ᗮ := by
  by_cases hv : v = 0
  · refine ⟨1, LinearIsometryEquiv.ext fun x => ?_⟩
    rw [map_one, map_one, hv, Submodule.reflection_orthogonal_apply,
      Submodule.reflection_singleton_apply]
    simp
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hu : Qn n (‖v‖⁻¹ • WithLp.ofLp v) = 1 := by
      rw [← dotProduct_self_eq_Qn, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← sq, inv_pow]
      have h1 : WithLp.ofLp v ⬝ᵥ WithLp.ofLp v = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [h1, inv_mul_cancel₀ (pow_ne_zero 2 hn)]
    refine ⟨unitVector _ hu, LinearIsometryEquiv.ext fun x => ?_⟩
    rw [orthogonalLinearIsometryEquiv_apply, pinPlusCover_unitVector,
      Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    have h2 : inner ℝ v x = WithLp.ofLp v ⬝ᵥ WithLp.ofLp x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [h2]
    ext i
    simp only [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, smul_dotProduct,
      PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, RCLike.ofReal_real_eq_id, id_eq, op_smul_eq_mul]
    field_simp
    ring

/-- Cartan–Dieudonné: `π : Pin⁺ₙ → Oₙ` is onto, since `Oₙ` is generated by hyperplane reflections
(Mathlib's `LinearIsometryEquiv.reflections_generate`) and each of them is covered by a unit
vector. -/
theorem pinPlusCover_surjective (n : ℕ) : Function.Surjective (pinPlusCover n) := by
  intro A
  have h : orthogonalLinearIsometryEquiv n A ∈
      ((pinPlusCover n).range.map (orthogonalLinearIsometryEquiv n).toMonoidHom) := by
    have hle : Subgroup.closure (Set.range fun v : EuclideanSpace ℝ (Fin n) =>
        Submodule.reflection (ℝ ∙ v)ᗮ) ≤
        (pinPlusCover n).range.map (orthogonalLinearIsometryEquiv n).toMonoidHom := by
      rw [Subgroup.closure_le]
      rintro _ ⟨v, rfl⟩
      obtain ⟨p, hp⟩ := exists_pinPlusCover_eq_reflection n v
      exact ⟨pinPlusCover n p, ⟨p, rfl⟩, hp⟩
    exact hle ((LinearIsometryEquiv.reflections_generate (F := EuclideanSpace ℝ (Fin n))) ▸
      Subgroup.mem_top _)
  obtain ⟨B, ⟨p, rfl⟩, hB⟩ := h
  exact ⟨p, (orthogonalLinearIsometryEquiv n).injective hB⟩

/-- `Spinₙ → SOₙ` is onto: a lift in `Pin⁺ₙ` of a matrix of determinant `1` is even. -/
theorem exists_mem_spinOfPinPlus_pinPlusCover_eq {n : ℕ} (A : orthogonalGroup (Fin n) ℝ)
    (hA : (A : Matrix (Fin n) (Fin n) ℝ).det = 1) :
    ∃ z ∈ spinOfPinPlus n, pinPlusCover n z = A := by
  obtain ⟨p, rfl⟩ := pinPlusCover_surjective n A
  refine ⟨p, Units.ext ?_, rfl⟩
  have h := det_pinPlusCover_smul p
  rw [hA, one_smul] at h
  exact h.symm

/-- The twisted adjoint action in `Cliff⁺ₙ`: `α(x) v = (π x · v) x` for `x ∈ Pin⁺ₙ` and `v ∈ ℝⁿ`. -/
theorem involute_mul_ι_eq {n : ℕ} (p : pinPlus n) (v : Fin n → ℝ) :
    involute ((p : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) * ι (Qn n) v =
      ι (Qn n) (((pinPlusCover n p : orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) *
        ((p : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) := by
  obtain ⟨x, hx⟩ := p
  have hm1 (v : Fin n → ℝ) :
      involute ((-1 : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) * ι (Qn n) v =
        ι (Qn n) (((pinPlusCover n (minusOneN n) : orthogonalGroup (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ) *ᵥ v) *
          ((-1 : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) := by
    rw [pinPlusCover_minusOneN, OneMemClass.coe_one, one_mulVec, Units.val_neg, Units.val_one,
      map_neg, map_one, neg_mul, one_mul, mul_neg, mul_one]
  have hvec (u : (CliffordAlgebra (Qn n))ˣ) (hu : u ∈ pinPlus n) (w : Fin n → ℝ)
      (hw : (u : CliffordAlgebra (Qn n)) = ι (Qn n) w) (h : Qn n w = 1) (v : Fin n → ℝ) :
      involute (u : CliffordAlgebra (Qn n)) * ι (Qn n) v =
        ι (Qn n) (((pinPlusCover n ⟨u, hu⟩ : orthogonalGroup (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ) *ᵥ v) * (u : CliffordAlgebra (Qn n)) := by
    rw [show (⟨u, hu⟩ : pinPlus n) = unitVector w h from Subtype.ext (Units.ext hw),
      pinPlusCover_unitVector, hw, involute_ι, sub_mulVec, one_mulVec, smul_mulVec,
      vecMulVec_mulVec, op_smul_eq_smul, map_sub, map_smul, map_smul, sub_mul, smul_mul_assoc,
      smul_mul_assoc, ι_sq_scalar, h, map_one, neg_mul, ι_mul_ι_comm, polar_Qn, neg_sub,
      Algebra.algebraMap_eq_smul_one, mul_smul]
  refine Subgroup.closure_induction'' (p := fun (x : (CliffordAlgebra (Qn n))ˣ) hx =>
    ∀ v : Fin n → ℝ, involute (x : CliffordAlgebra (Qn n)) * ι (Qn n) v =
      ι (Qn n) (((pinPlusCover n ⟨x, hx⟩ : orthogonalGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) *ᵥ v) * (x : CliffordAlgebra (Qn n))) ?_ ?_ ?_ ?_ hx v
  · rintro u (rfl | ⟨w, hw, h⟩)
    · exact hm1
    · exact hvec u _ w hw (h.resolve_right fun h' => by linarith [Qn_nonneg w])
  · rintro u (rfl | ⟨w, hw, h⟩)
    · simp only [inv_neg, inv_one]
      exact hm1
    · have h' : Qn n w = 1 := h.resolve_right fun h' => by linarith [Qn_nonneg w]
      refine hvec u⁻¹ _ w (Units.inv_eq_of_mul_eq_one_right ?_) h'
      rw [hw, ι_sq_scalar, h', map_one]
  · intro v
    rw [show (⟨1, _⟩ : pinPlus n) = 1 from rfl, map_one, OneMemClass.coe_one, one_mulVec,
      Units.val_one, map_one, one_mul, mul_one]
  · intro a b ha hb iha ihb v
    rw [show (⟨a * b, _⟩ : pinPlus n) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, map_mul, Submonoid.coe_mul,
      ← mulVec_mulVec, Units.val_mul, map_mul, mul_assoc, ihb, ← mul_assoc, iha, mul_assoc]

/-- Every `x ∈ Pin⁺ₙ` has norm one: `xᵗ x = 1` for the reversal `x ↦ xᵗ`. -/
theorem reverse_mul_self_of_mem_pinPlus {n : ℕ} (p : pinPlus n) :
    reverse ((p : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) *
      ((p : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) = 1 := by
  obtain ⟨x, hx⟩ := p
  have hm1 : reverse ((-1 : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) *
      ((-1 : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) = 1 := by
    rw [Units.val_neg, Units.val_one, map_neg, reverse.map_one, neg_mul_neg, one_mul]
  have hvec (u : (CliffordAlgebra (Qn n))ˣ) (w : Fin n → ℝ)
      (hw : (u : CliffordAlgebra (Qn n)) = ι (Qn n) w) (h : Qn n w = 1) :
      reverse (u : CliffordAlgebra (Qn n)) * (u : CliffordAlgebra (Qn n)) = 1 := by
    rw [hw, reverse_ι, ι_sq_scalar, h, map_one]
  refine Subgroup.closure_induction'' (p := fun (x : (CliffordAlgebra (Qn n))ˣ) _ =>
    reverse (x : CliffordAlgebra (Qn n)) * (x : CliffordAlgebra (Qn n)) = 1) ?_ ?_ ?_ ?_ hx
  · rintro u (rfl | ⟨w, hw, h⟩)
    · exact hm1
    · exact hvec u w hw (h.resolve_right fun h' => by linarith [Qn_nonneg w])
  · rintro u (rfl | ⟨w, hw, h⟩)
    · simp only [inv_neg, inv_one]
      exact hm1
    · have h' : Qn n w = 1 := h.resolve_right fun h' => by linarith [Qn_nonneg w]
      refine hvec u⁻¹ w (Units.inv_eq_of_mul_eq_one_right ?_) h'
      rw [hw, ι_sq_scalar, h', map_one]
  · rw [Units.val_one, reverse.map_one, one_mul]
  · intro a b _ _ iha ihb
    rw [Units.val_mul, reverse.map_mul, mul_assoc, ← mul_assoc _ (a : CliffordAlgebra (Qn n)),
      iha, one_mul, ihb]

/-- The kernel of `π : Pin⁺ₙ → Oₙ` is `{1, -1}`: an element over the identity supercommutes with
all vectors, so it is a scalar, and a scalar of norm one is `±1`. -/
theorem pinPlusCover_eq_one_iff {n : ℕ} (p : pinPlus n) :
    pinPlusCover n p = 1 ↔ p = 1 ∨ p = minusOneN n := by
  constructor
  · intro hp
    have hcomm (v : Fin n → ℝ) :
        involute ((p : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) * ι (Qn n) v =
          ι (Qn n) v * ((p : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) := by
      rw [involute_mul_ι_eq, hp, OneMemClass.coe_one, one_mulVec]
    have hcontr (j : Fin n) : contractLeft (LinearMap.proj j : Module.Dual ℝ (Fin n → ℝ))
        ((p : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) = 0 := by
      have h1 := ι_mul_sub_involute_mul_ι (Qn n) (Pi.single j 1)
        ((p : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n))
      have hd : QuadraticMap.polarBilin (Qn n) (Pi.single j 1) =
          (2 : ℝ) • (LinearMap.proj j : Module.Dual ℝ (Fin n → ℝ)) := by
        refine LinearMap.ext fun w => ?_
        rw [QuadraticMap.polarBilin_apply_apply, polar_Qn, single_dotProduct, one_mul,
          LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
      rw [hcomm, sub_self, hd, map_smul, LinearMap.smul_apply] at h1
      exact (smul_eq_zero.mp h1.symm).resolve_left two_ne_zero
    obtain ⟨r, hr⟩ := CliffordAlgebra.mem_range_algebraMap_of_contractLeft_eq_zero (Qn n) _ hcontr
    have hnorm := reverse_mul_self_of_mem_pinPlus p
    rw [← hr, reverse.commutes, ← map_mul, ← map_one (algebraMap ℝ (CliffordAlgebra (Qn n)))]
      at hnorm
    rcases mul_self_eq_one_iff.mp ((algebraMap ℝ (CliffordAlgebra (Qn n))).injective hnorm)
      with h1 | h1
    · exact Or.inl (Subtype.ext (Units.ext (by rw [← hr, h1, map_one]; rfl)))
    · exact Or.inr (Subtype.ext (Units.ext (by rw [← hr, h1, map_neg, map_one]; rfl)))
  · rintro (rfl | rfl)
    · exact map_one _
    · exact pinPlusCover_minusOneN n

/-- Two elements of `Pin⁺ₙ` cover the same orthogonal matrix exactly when they are equal or
opposite. -/
theorem pinPlusCover_eq_iff {n : ℕ} (p s : pinPlus n) :
    pinPlusCover n p = pinPlusCover n s ↔ p = s ∨ p = s * minusOneN n := by
  have h : pinPlusCover n p = pinPlusCover n s ↔ pinPlusCover n (s⁻¹ * p) = 1 := by
    rw [map_mul, map_inv, inv_mul_eq_one, eq_comm]
  rw [h, pinPlusCover_eq_one_iff, inv_mul_eq_one, inv_mul_eq_iff_eq_mul, eq_comm]

/-- `-1 ≠ 1` in `Pin⁺ₙ`, so `-s ≠ s`. -/
theorem mul_minusOneN_ne_self {n : ℕ} (s : pinPlus n) : s * minusOneN n ≠ s := fun h =>
  (one_prod_minusOneN_mem_spinPullback (1 : Unit →* orthogonalGroup (Fin n) ℝ)).2
    (mul_eq_left.mp h)

/-- `H̃ₙ → Hₙ` is exactly two-to-one, for every `ρₙ`: the elements of `H̃ₙ` over `h` are `(h, s)`
and `(h, -s)` for one `s ∈ Pin⁺ₙ`, and `-s ≠ s`. -/
theorem exists_forall_mem_pinPullback_iff {n : ℕ} {H : Type*} [Group H]
    (ρ : H →* orthogonalGroup (Fin n) ℝ) (h : H) :
    ∃ s : pinPlus n, s * minusOneN n ≠ s ∧
      ∀ p : pinPlus n, (h, p) ∈ pinPullback ρ ↔ p = s ∨ p = s * minusOneN n := by
  obtain ⟨s, hs⟩ := pinPlusCover_surjective n (ρ h)
  refine ⟨s, mul_minusOneN_ne_self s, fun p => ?_⟩
  rw [mem_pinPullback_iff, ← hs, eq_comm, pinPlusCover_eq_iff]

/-! ### `SH̃ₙ → SHₙ` is onto with kernel `{±1}`; the image of `SH̃ₙ → Spinₙ` -/

/-- `SH̃ₙ → SHₙ` is onto, whatever `ρₙ`: every `h` with `det ρₙ h = 1` has a lift `(h, s)` with
`s ∈ Spinₙ`. -/
theorem exists_mem_spinPullback_of_mem_specialSubgroup {n : ℕ} {H : Type*} [Group H]
    (ρ : H →* orthogonalGroup (Fin n) ℝ) {h : H} (hh : h ∈ specialSubgroup ρ) :
    ∃ s : pinPlus n, (h, s) ∈ spinPullback ρ := by
  obtain ⟨z, hz, hzA⟩ := exists_mem_spinOfPinPlus_pinPlusCover_eq (ρ h) hh
  exact ⟨z, Subgroup.mem_inf.mpr ⟨hzA.symm, hz⟩⟩

/-- The kernel of `SH̃ₙ → SHₙ` is `{(1, 1), (1, -1)}`, of order two. -/
theorem one_prod_mem_spinPullback_iff {n : ℕ} {H : Type*} [Group H]
    (ρ : H →* orthogonalGroup (Fin n) ℝ) (p : pinPlus n) :
    ((1 : H), p) ∈ spinPullback ρ ↔ p = 1 ∨ p = minusOneN n := by
  constructor
  · intro hp
    have h1 : ρ 1 = pinPlusCover n p := (Subgroup.mem_inf.mp hp).1
    rw [map_one] at h1
    exact (pinPlusCover_eq_one_iff p).mp h1.symm
  · rintro (rfl | rfl)
    · exact (spinPullback ρ).one_mem
    · exact (one_prod_minusOneN_mem_spinPullback ρ).1

/-- `SH̃ₙ → SHₙ` is two-to-one: the elements of `SH̃ₙ` over `h ∈ SHₙ` are `(h, s)` and `(h, -s)`
for one `s ∈ Spinₙ`, and `-s ≠ s`. -/
theorem exists_forall_mem_spinPullback_iff {n : ℕ} {H : Type*} [Group H]
    (ρ : H →* orthogonalGroup (Fin n) ℝ) {h : H} (hh : h ∈ specialSubgroup ρ) :
    ∃ s : pinPlus n, s * minusOneN n ≠ s ∧
      ∀ p : pinPlus n, (h, p) ∈ spinPullback ρ ↔ p = s ∨ p = s * minusOneN n := by
  obtain ⟨s, hs⟩ := exists_mem_spinPullback_of_mem_specialSubgroup ρ hh
  have hs1 : ρ h = pinPlusCover n s := (Subgroup.mem_inf.mp hs).1
  have hs2 : s ∈ spinOfPinPlus n := (Subgroup.mem_inf.mp hs).2
  refine ⟨s, mul_minusOneN_ne_self s, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · have hp1 : ρ h = pinPlusCover n p := (Subgroup.mem_inf.mp hp).1
    exact (pinPlusCover_eq_iff p s).mp (hp1.symm.trans hs1)
  · rintro (rfl | rfl)
    · exact hs
    · refine Subgroup.mem_inf.mpr ⟨?_, (spinOfPinPlus n).mul_mem hs2 (minusOneN_mem_spinOfPinPlus n)⟩
      show ρ h = pinPlusCover n (s * minusOneN n)
      rw [map_mul, pinPlusCover_minusOneN, mul_one, hs1]

/-- `SH̃ₙ → Spinₙ` is onto as soon as `SOₙ ⊆ im ρₙ` (`ρₙ` need not be onto `Oₙ`). -/
theorem exists_mem_spinPullback_of_special_le_range {n : ℕ} {H : Type*} [Group H]
    (ρ : H →* orthogonalGroup (Fin n) ℝ)
    (hρ : ∀ A : orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = 1 → A ∈ ρ.range)
    {s : pinPlus n} (hs : s ∈ spinOfPinPlus n) : ∃ h : H, (h, s) ∈ spinPullback ρ := by
  obtain ⟨h, hh⟩ := hρ (pinPlusCover n s) (det_pinPlusCover_spin ⟨s, hs⟩)
  exact ⟨h, Subgroup.mem_inf.mpr ⟨hh, hs⟩⟩

/-- The hypothesis `SOₙ ⊆ im ρₙ` is needed: for the trivial group mapping to `O₂`, the element
`e₀ e₁ ∈ Spin₂`, which covers the half turn `-1 ∈ SO₂`, is not in the image of `SH̃₂ → Spin₂`. -/
theorem exists_spin_forall_not_mem_spinPullback :
    ∃ s ∈ spinOfPinPlus 2, ∀ h : Unit,
      (h, s) ∉ spinPullback (1 : Unit →* orthogonalGroup (Fin 2) ℝ) := by
  refine ⟨unitVector (Pi.single 0 1) (Qn_single 0) * unitVector (Pi.single 1 1) (Qn_single 1),
    Units.ext ?_, fun h hmem => ?_⟩
  · show involute (ι (Qn 2) (Pi.single 0 1) * ι (Qn 2) (Pi.single 1 1)) =
      ι (Qn 2) (Pi.single 0 1) * ι (Qn 2) (Pi.single 1 1)
    rw [map_mul, involute_ι, involute_ι, neg_mul_neg]
  · have h1 : (1 : orthogonalGroup (Fin 2) ℝ) = pinPlusCover 2 (unitVector (Pi.single 0 1)
        (Qn_single 0) * unitVector (Pi.single 1 1) (Qn_single 1)) := (Subgroup.mem_inf.mp hmem).1
    have h2 := congrArg (fun A : orthogonalGroup (Fin 2) ℝ =>
      (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h1
    simp only [map_mul, Submonoid.coe_mul, pinPlusCover_unitVector, OneMemClass.coe_one,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
      Matrix.one_apply, Pi.single_apply] at h2
    norm_num at h2

end SymmetryType.Sanity

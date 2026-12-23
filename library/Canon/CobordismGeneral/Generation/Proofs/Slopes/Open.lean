import Canon.CobordismGeneral.Generation.Proofs.Slopes.Conditions

/-!
# The slope conditions are open

The witnesses against a slope condition are a negative projection, a unit vector and at a birth a
unit kernel vector: they run over a compact set and form a closed condition in jet and witness.
So the conditions are open in the jets.

## Main results

* `CobordismGeneral.Generation.isOpen_isMorseSlope`, `isOpen_isBirthSlope`.
* `CobordismGeneral.Generation.continuous_hessianMatrix_ofJet`.
-/

open Matrix Set Filter
open scoped Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

open CriticalData

variable {n j k : ℕ}

/-- The matrix of the Hessian of a jet is continuous in the jet. -/
theorem continuous_hessianMatrix_ofJet :
    Continuous fun z : CriticalJet n ↦ (ofJet z).hessianMatrix :=
  continuous_matrix fun _ _ ↦ by
    simp only [hessianMatrix, ofJet, Matrix.of_apply]
    fun_prop

/-- The vectors of unit length. -/
def unitVectors (n : ℕ) : Set (Coord n) := {u | u ⬝ᵥ u = 1}

/-- The vectors of unit length form a compact set. -/
theorem isCompact_unitVectors : IsCompact (unitVectors n) := by
  refine (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const) fun u hu i _ ↦ ?_
  have h : u i * u i ≤ 1 := hu ▸ Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (u j))
    (Finset.mem_univ i)
  exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 h)

/-- The matrices with entries of absolute value at most one, among which are all negative
projections. -/
def smallMatrices (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  univ.pi fun _ ↦ univ.pi fun _ ↦ Icc (-1) 1

/-- The matrices with small entries form a compact set. -/
theorem isCompact_smallMatrices : IsCompact (smallMatrices n) :=
  isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- A negative projection has small entries. -/
theorem mem_smallMatrices {H P : Matrix (Fin n) (Fin n) ℝ} (h : IsNegativeProjection H k P) :
    P ∈ smallMatrices n :=
  fun i _ j _ ↦ abs_le.1 (h.abs_apply_le_one i j)

/-- The length of a nonzero vector can be scaled to one. -/
theorem exists_smul_mem_unitVectors {u : Coord n} (hu : u ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ c • u ∈ unitVectors n := by
  have h : 0 < u ⬝ᵥ u := dotProduct_self_pos hu
  refine ⟨(Real.sqrt (u ⬝ᵥ u))⁻¹, by positivity, ?_⟩
  simp only [unitVectors, mem_ofPred_eq, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    ← mul_assoc, ← mul_inv, Real.mul_self_sqrt h.le]
  exact inv_mul_cancel₀ h.ne'

/-- A closed set of jets and witnesses from a compact set leaves an open set of jets without
witness. -/
theorem isOpen_setOf_forall_notMem {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) {C : Set (X × Y)} (hC : IsClosed C) :
    IsOpen {x | ∀ y ∈ K, (x, y) ∉ C} :=
  isOpen_iff_eventually.2 fun _ hx ↦ hK.eventually_forall_of_forall_eventually fun y hy ↦
    hC.isOpen_compl.mem_nhds (hx y hy)

variable (z : CriticalJet (n + 1))

/-- The Morse pairing is quadratic in the vector. -/
theorem morsePairing_ofJet_smul (hk : k ≤ n + 1) (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (c : ℝ) (u : Coord (n + 1)) :
    (ofJet z).morsePairing hk P (c • u) = c * c * (ofJet z).morsePairing hk P u := by
  simp only [morsePairing, ofJet, map_smul, Pi.smul_apply, smul_eq_mul, dotProduct_smul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The birth pairing is quadratic in the vector. -/
theorem birthPairing_ofJet_smul (hj : j ≤ n) (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (v : Coord (n + 1)) (c : ℝ) (u : Coord (n + 1)) :
    (ofJet z).birthPairing hj P v (c • u) = c * c * (ofJet z).birthPairing hj P v u := by
  simp only [birthPairing, ofJet, map_smul, Pi.smul_apply, smul_eq_mul, dotProduct_smul, mul_add,
    Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_ <;> ring

/-- The Hessian of a jet is quadratic in the vector. -/
theorem hessian_ofJet_smul_nonpos {c : ℝ} (hc : 0 < c) (u : Coord (n + 1))
    (h : (ofJet z).hessian u u ≤ 0) : (ofJet z).hessian (c • u) (c • u) ≤ 0 := by
  simp only [ofJet, map_smul, _root_.smul_apply, smul_eq_mul, ← mul_assoc] at h ⊢
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h

/-- **The slope condition of the step of Morse points is open.** -/
theorem isOpen_isMorseSlope (k : ℕ) :
    IsOpen {z : CriticalJet (n + 1) | (ofJet z).IsMorseSlope k} := by
  by_cases h : k ≤ n
  swap
  · convert isOpen_univ (X := CriticalJet (n + 1))
    exact eq_univ_of_forall fun z h' ↦ absurd h' h
  let C : Set (CriticalJet (n + 1) × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ × Coord (n + 1)) :=
    {p | IsNegativeProjection (ofJet p.1).hessianMatrix k p.2.1} ∩
      ({p | (ofJet p.1).hessian p.2.2 p.2.2 ≤ 0} ∩
        {p | (ofJet p.1).morsePairing (h.trans n.le_succ) p.2.1 p.2.2 ≤ 0})
  have hC : IsClosed C := by
    refine ((isClosed_isNegativeProjection k).preimage ((continuous_hessianMatrix_ofJet.comp
      continuous_fst).prodMk continuous_snd.fst)).inter ((isClosed_le ?_ continuous_const).inter
        (isClosed_le ?_ continuous_const))
    · simp only [ofJet]
      fun_prop
    · simp only [morsePairing, ofJet]
      fun_prop
  convert isOpen_setOf_forall_notMem (isCompact_smallMatrices.prod isCompact_unitVectors) hC
    using 1
  refine Set.ext fun z ↦ ⟨fun hz q hq ⟨hP, hneg, hle⟩ ↦ ?_, fun hz _ P hP u hu hneg ↦ ?_⟩
  · exact (hz h q.1 hP q.2 (fun e ↦ by simpa [unitVectors, e] using hq.2) hneg).not_ge hle
  · obtain ⟨c, hc, hcu⟩ := exists_smul_mem_unitVectors hu
    by_contra hle
    refine hz (P, c • u) ⟨mem_smallMatrices hP, hcu⟩
      ⟨hP, hessian_ofJet_smul_nonpos z hc u hneg, ?_⟩
    simp only [mem_ofPred_eq, morsePairing_ofJet_smul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hle)

/-- **The slope condition of the step of births is open.** -/
theorem isOpen_isBirthSlope (j : ℕ) :
    IsOpen {z : CriticalJet (n + 1) | (ofJet z).IsBirthSlope j} := by
  by_cases h : j ≤ n ∧ 0 < n
  swap
  · convert isOpen_univ (X := CriticalJet (n + 1))
    exact eq_univ_of_forall fun z h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ h
  obtain ⟨h, hn⟩ := h
  let C : Set (CriticalJet (n + 1) ×
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ × Coord (n + 1) × Coord (n + 1)) :=
    ({p | IsNegativeProjection (ofJet p.1).hessianMatrix (j + 1) p.2.1} ∩
        {p | p.2.1 *ᵥ p.2.2.1 = p.2.2.1} ∩ ⋂ w, {p | (ofJet p.1).hessian p.2.2.1 w = 0}) ∩
      (({p | (ofJet p.1).hessian p.2.2.2 p.2.2.2 ≤ 0} ∩
          (⋂ (i : Fin (j + 1)) (_ : n + i < j + 1),
            {p | p.2.1 *ᵥ p.1.2.2.2 (i.castLE (Nat.succ_le_succ h)) ⬝ᵥ p.2.2.2 = 0}) ∩
          {p | (ofJet p.1).birthPairing h p.2.1 p.2.2.1 p.2.2.2 ≤ 0}) ∪
        {p | (ofJet p.1).slope p.2.2.1 (rowDir (Fin.last j)) * (ofJet p.1).cubic p.2.2.1 ≤ 0})
  have hC : IsClosed C := by
    refine ((((isClosed_isNegativeProjection (j + 1)).preimage
        ((continuous_hessianMatrix_ofJet.comp continuous_fst).prodMk continuous_snd.fst)).inter
      (isClosed_eq (continuous_snd.fst.matrix_mulVec continuous_snd.snd.fst)
        continuous_snd.snd.fst)).inter
          (isClosed_iInter fun w ↦ isClosed_eq ?_ continuous_const)).inter
      ((((isClosed_le ?_ continuous_const).inter (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_eq ?_ continuous_const)).inter (isClosed_le ?_ continuous_const)).union
          (isClosed_le ?_ continuous_const))
    all_goals (try simp only [birthPairing, ofJet]); fun_prop
  convert isOpen_setOf_forall_notMem
    (isCompact_smallMatrices.prod (isCompact_unitVectors.prod isCompact_unitVectors)) hC using 1
  refine Set.ext fun z ↦ ⟨fun hz q hq ⟨⟨⟨hP, hv⟩, hker⟩, hbad⟩ ↦ ?_,
    fun hz _ _ P v hP hv h₁ hker ↦ ⟨fun u hu hneg ht ↦ ?_, ?_⟩⟩
  · obtain ⟨hz₁, hz₂⟩ := hz h hn q.1 q.2.1 hP hv hq.2.1 fun w ↦ mem_iInter.1 hker w
    rcases hbad with ⟨⟨hneg, ht⟩, hle⟩ | hle
    · exact (hz₁ q.2.2 (fun e ↦ by simpa [unitVectors, e] using hq.2.2) hneg
        fun i hi ↦ mem_iInter₂.1 ht i hi).not_ge hle
    · exact hz₂.not_ge hle
  · obtain ⟨c, hc, hcu⟩ := exists_smul_mem_unitVectors hu
    by_contra hle
    refine hz (P, v, c • u) ⟨mem_smallMatrices hP, h₁, hcu⟩
      ⟨⟨⟨hP, hv⟩, mem_iInter.2 hker⟩, Or.inl ⟨⟨hessian_ofJet_smul_nonpos z hc u hneg,
        mem_iInter₂.2 fun i hi ↦ ?_⟩, ?_⟩⟩
    · have := ht i hi
      simp only [ofJet] at this
      simp [dotProduct_smul, this]
    · simp only [mem_ofPred_eq, birthPairing_ofJet_smul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hle)
  · by_contra hle
    exact hz (P, v, v) ⟨mem_smallMatrices hP, h₁, h₁⟩
      ⟨⟨⟨hP, hv⟩, mem_iInter.2 hker⟩, Or.inr (not_lt.1 hle)⟩

end CobordismGeneral.Generation

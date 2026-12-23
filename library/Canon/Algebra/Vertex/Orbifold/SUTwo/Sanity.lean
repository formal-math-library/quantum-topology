import Canon.Algebra.Vertex.Orbifold.SUTwo
import Canon.Lemmas.ComplementaryLemmas.FreeBoson.OscillatorSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

open Complex Metric Quaternion Orbifold
open scoped Real

noncomputable section

/-- `arccos (Re (-h)) = π - arccos (Re h)` on the unit quaternions.
Catalogue: qt-def-characters-of-untwisted-su-2-g-orbifold-operators. -/
lemma arccos_re_neg (h : sphere (0 : ℍ[ℝ]) 1) :
    Real.arccos ((-h : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]).re = π - Real.arccos (h : ℍ[ℝ]).re := by
  have : ((-h : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]).re = -(h : ℍ[ℝ]).re := rfl
  rw [this, Real.arccos_neg]

/-- `-e^x = e^{x + πi}`.
Catalogue: qt-def-characters-of-untwisted-su-2-g-orbifold-operators. -/
lemma neg_cexp (x : ℂ) : -cexp x = cexp (x + π * I) := by
  rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

/-- A sum over a finite group that changes sign under `h ↦ h z` vanishes.
Catalogue: qt-def-characters-of-twisted-su-2-g-orbifold-operators. -/
lemma sum_eq_zero_of_mulRight {H K : Type*} [Group H] {_ : Fintype H} [Field K] [CharZero K]
    (z : H) (f : H → K) (hf : ∀ h, f (h * z) = -f h) : ∑ h, f h = 0 := by
  have hS : ∑ h, f h = -∑ h, f h := by
    rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (Equiv.mulRight z) f]
    exact Finset.sum_congr rfl fun h _ => hf h
  have h2 : (2 : K) * ∑ h, f h = 0 := by linear_combination hS
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- For an involution `z`, `Tr ρ((h z)⁻¹) = Tr (ρ(z) ρ(h⁻¹))`.
Catalogue: qt-def-characters-of-twisted-su-2-g-orbifold-operators. -/
lemma trace_mul_inv_of_mul_self {K H V : Type*} [Field K] [Group H] [AddCommGroup V]
    [Module K V] (ρ : Representation K H V) (z h : H) (hz : z * z = 1) :
    LinearMap.trace K V (ρ (h * z)⁻¹) = LinearMap.trace K V (ρ z * ρ h⁻¹) := by
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hz, map_mul]

/-- For an involution `z`, `h z z = h`.
Catalogue: qt-def-characters-of-twisted-su-2-g-orbifold-operators. -/
lemma mul_mul_of_mul_self {H : Type*} [Group H] (h z : H) (hz : z * z = 1) : h * z * z = h := by
  rw [mul_assoc, hz, mul_one]

/-- The lift `G̃ = {±1} ⊂ SU(2)` of the trivial subgroup of `SO(3)`.
Catalogue: qt-def-characters-of-untwisted-su-2-g-orbifold-operators. -/
def centreSubgroup : Subgroup (sphere (0 : ℍ[ℝ]) 1) where
  carrier := {1, -1}
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (mul_one 1)
    · exact Or.inr (one_mul (-1))
    · exact Or.inr (mul_one (-1))
    · exact Or.inl (by rw [neg_one_mul, neg_neg])
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right (by rw [neg_one_mul, neg_neg]))

instance : Finite centreSubgroup := by
  change Finite ({1, -1} : Set (sphere (0 : ℍ[ℝ]) 1)); infer_instance

instance : Fintype centreSubgroup := Fintype.ofFinite _

/-- `1 ≠ -1` in `SU(2)`.
Catalogue: qt-def-characters-of-untwisted-su-2-g-orbifold-operators. -/
lemma one_ne_neg_one_sphere : (1 : sphere (0 : ℍ[ℝ]) 1) ≠ -1 := fun h => by
  have := congrArg (fun x : sphere (0 : ℍ[ℝ]) 1 => (x : ℍ[ℝ]).re) h
  change (1 : ℍ[ℝ]).re = (-(1 : ℍ[ℝ])).re at this
  norm_num at this

/-- The `ℤ₂` fusion rules `φ × φ = 1` on the labels `0 = [1]`, `1 = [φ]`.
Catalogue: qt-def-fusion-compatible-cocycle-condition-for-projective-orbifold. -/
def zTwoFusion (i j l : Fin 2) : ℕ := if i + j = l then 1 else 0

/-- The centre `z = -1` acts by `+1` on the level-1 vacuum block `[1]`.
Catalogue: qt-def-characters-of-untwisted-su-2-g-orbifold-operators. -/
theorem suTwoTwinedBlock_zero_neg (h : sphere (0 : ℍ[ℝ]) 1) (τ : UpperHalfPlane) :
    suTwoTwinedBlock 0 (-h) τ = suTwoTwinedBlock 0 h τ := by
  unfold suTwoTwinedBlock
  rw [arccos_re_neg, ← (Equiv.neg ℤ).tsum_eq]
  congr 1
  refine tsum_congr fun m => ?_
  simp only [Equiv.neg_apply, Fin.val_zero, Nat.cast_zero, add_zero]
  rw [← Complex.exp_add, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-m, by push_cast; ring⟩

/-- The centre `z = -1` acts by `-1` on the spinor block `[φ]` (half-integer `J³`).
Catalogue: qt-def-characters-of-untwisted-su-2-g-orbifold-operators. -/
theorem suTwoTwinedBlock_one_neg (h : sphere (0 : ℍ[ℝ]) 1) (τ : UpperHalfPlane) :
    suTwoTwinedBlock 1 (-h) τ = -suTwoTwinedBlock 1 h τ := by
  unfold suTwoTwinedBlock
  rw [arccos_re_neg, ← mul_neg, ← tsum_neg, ← ((Equiv.neg ℤ).trans (Equiv.subRight 1)).tsum_eq]
  congr 1
  refine tsum_congr fun m => ?_
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply, Fin.val_one,
    Nat.cast_one]
  rw [← Complex.exp_add, ← Complex.exp_add, neg_cexp, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-m - 1, by push_cast; ring⟩

/-- At `h = 1` the twined block of `[1]` is the level-1 vacuum character `η⁻¹ Σ_m q^{m²}`.
Catalogue: qt-def-characters-of-untwisted-su-2-g-orbifold-operators. -/
theorem suTwoTwinedBlock_zero_one (τ : UpperHalfPlane) :
    suTwoTwinedBlock 0 1 τ = (ModularForm.eta τ)⁻¹ * ∑' m : ℤ, cexp (π * I * τ * m ^ 2 * 2) := by
  unfold suTwoTwinedBlock
  have : ((1 : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]).re = 1 := rfl
  rw [this, Real.arccos_one]
  congr 1
  refine tsum_congr fun m => ?_
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one]
  ring_nf

/-- `[φ]` contains no operator in a linear representation (`ρ(z) = 1`): `χ^-_ρ = 0`.
Catalogue: qt-def-characters-of-untwisted-su-2-g-orbifold-operators. -/
theorem suTwoUntwistedCharacter_one_eq_zero (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) [Fintype G]
    (hz : (-1 : sphere (0 : ℍ[ℝ]) 1) ∈ G) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hρ : ρ ⟨-1, hz⟩ = 1)
    (τ : UpperHalfPlane) : suTwoUntwistedCharacter G 1 ρ τ = 0 := by
  unfold suTwoUntwistedCharacter
  refine mul_eq_zero_of_right _ (sum_eq_zero_of_mulRight (⟨-1, hz⟩ : G) _ fun h => ?_)
  have hzi : (⟨-1, hz⟩ : G)⁻¹ = ⟨-1, hz⟩ :=
    inv_eq_of_mul_eq_one_right (Subtype.ext (by
      show (-1 : sphere (0 : ℍ[ℝ]) 1) * -1 = 1; rw [neg_one_mul, neg_neg]))
  have hc : ρ.character (h * ⟨-1, hz⟩)⁻¹ = ρ.character h⁻¹ := by
    unfold Representation.character
    rw [mul_inv_rev, hzi, map_mul, hρ, one_mul]
  have hb : ((h * ⟨-1, hz⟩ : G) : sphere (0 : ℍ[ℝ]) 1) = -(h : sphere (0 : ℍ[ℝ]) 1) :=
    mul_neg_one _
  rw [hc, hb, suTwoTwinedBlock_one_neg, mul_neg]

/-- `[1]` contains no operator in a projective representation (`ρ(z) = -1`): `χ^+_ρ = 0`.
Catalogue: qt-def-characters-of-untwisted-su-2-g-orbifold-operators. -/
theorem suTwoUntwistedCharacter_zero_eq_zero (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) [Fintype G]
    (hz : (-1 : sphere (0 : ℍ[ℝ]) 1) ∈ G) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hρ : ρ ⟨-1, hz⟩ = -1)
    (τ : UpperHalfPlane) : suTwoUntwistedCharacter G 0 ρ τ = 0 := by
  unfold suTwoUntwistedCharacter
  refine mul_eq_zero_of_right _ (sum_eq_zero_of_mulRight (⟨-1, hz⟩ : G) _ fun h => ?_)
  have hzi : (⟨-1, hz⟩ : G)⁻¹ = ⟨-1, hz⟩ :=
    inv_eq_of_mul_eq_one_right (Subtype.ext (by
      show (-1 : sphere (0 : ℍ[ℝ]) 1) * -1 = 1; rw [neg_one_mul, neg_neg]))
  have hc : ρ.character (h * ⟨-1, hz⟩)⁻¹ = -ρ.character h⁻¹ := by
    unfold Representation.character
    rw [mul_inv_rev, hzi, map_mul, hρ, neg_one_mul, map_neg]
  have hb : ((h * ⟨-1, hz⟩ : G) : sphere (0 : ℍ[ℝ]) 1) = -(h : sphere (0 : ℍ[ℝ]) 1) :=
    mul_neg_one _
  rw [hc, hb, suTwoTwinedBlock_zero_neg, neg_mul]

/-- For the trivial orbifold `SU(2)/{1}` (`G̃ = {±1}`), the vacuum label's character `χ^+` is the
level-1 vacuum block itself: the average is normalised by `1/|G̃|`.
Catalogue: qt-def-characters-of-untwisted-su-2-g-orbifold-operators. -/
theorem suTwoUntwistedCharacter_centre_trivial (τ : UpperHalfPlane) :
    suTwoUntwistedCharacter centreSubgroup 0 (Representation.trivial ℂ centreSubgroup ℂ) τ =
      suTwoTwinedBlock 0 1 τ := by
  classical
  have hmem : ∀ x, x ∈ ({1, -1} : Finset (sphere (0 : ℍ[ℝ]) 1)) ↔ x ∈ centreSubgroup :=
    fun x => by simp only [Finset.mem_insert, Finset.mem_singleton]; rfl
  have hcard : Fintype.card centreSubgroup = 2 := by
    rw [Fintype.card_of_subtype _ hmem, Finset.card_pair_eq_two_iff.2 one_ne_neg_one_sphere]
  unfold suTwoUntwistedCharacter
  simp only [Representation.character, Representation.trivial, MonoidHom.one_apply,
    LinearMap.trace_one, Module.finrank_self, Nat.cast_one, one_mul]
  rw [← Finset.sum_subtype _ hmem (fun x => suTwoTwinedBlock 0 x τ),
    Finset.sum_pair one_ne_neg_one_sphere, suTwoTwinedBlock_zero_neg, hcard]
  push_cast; ring

/-- Test (6.69): for the `ℤ₂` fusion algebra `φ × φ = 1`, the cocycle of `[φ]` is a sign.
Catalogue: qt-def-fusion-compatible-cocycle-condition-for-projective-orbifold. -/
theorem isFusionCompatibleCocycle_zTwo {G : Type*} [Mul G] {c : Fin 2 → G → G → ℂˣ}
    (hc : IsFusionCompatibleCocycle zTwoFusion 0 c) (g h : G) : c 1 g h = 1 ∨ c 1 g h = -1 := by
  have h1 := hc.2.2 1 1 0 (by unfold zTwoFusion; decide) g h
  rw [hc.2.1 g h] at h1
  have h2 := congrArg Units.val h1
  rw [Units.val_mul, Units.val_one] at h2
  rcases mul_self_eq_one_iff.1 h2 with h3 | h3
  · exact Or.inl (Units.ext h3)
  · exact Or.inr (Units.ext (by rw [h3, Units.val_neg, Units.val_one]))

/-- The sign cocycle `c_φ = -1` (`c_1 = 1`) is admissible for the `ℤ₂` fusion algebra.
Catalogue: qt-def-fusion-compatible-cocycle-condition-for-projective-orbifold. -/
theorem isFusionCompatibleCocycle_sign (G : Type*) [Mul G] :
    IsFusionCompatibleCocycle zTwoFusion 0
      (fun i (_ _ : G) => if i = 0 then (1 : ℂˣ) else -1) := by
  refine ⟨fun i g h l => rfl, fun g h => by simp, fun i j l hN g h => ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp_all only [zTwoFusion, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceAdd, add_zero,
      zero_add, zero_ne_one, one_ne_zero, ↓reduceIte, ne_eq, not_false_eq_true, not_true_eq_false,
      mul_one, mul_neg, neg_neg]

/-- Non-instance: `c_φ = i` violates `c_φ c_φ = c_1` although `i` is a `U(1)` phase.
Catalogue: qt-def-fusion-compatible-cocycle-condition-for-projective-orbifold. -/
theorem not_isFusionCompatibleCocycle_I :
    ¬ IsFusionCompatibleCocycle zTwoFusion 0
      (fun i (_ _ : Unit) => if i = 0 then (1 : ℂˣ) else Units.mk0 I I_ne_zero) := by
  intro hc
  have h1 := congrArg Units.val (hc.2.2 1 1 0 (by unfold zTwoFusion; decide) () ())
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Units.val_mul, Units.val_mk0, I_mul_I,
    Units.val_one] at h1
  norm_num at h1

/-- Non-instance: the vacuum must carry a true action, even with no fusion rules (`c_0 = -1`).
Catalogue: qt-def-fusion-compatible-cocycle-condition-for-projective-orbifold. -/
theorem not_isFusionCompatibleCocycle_vacuum :
    ¬ IsFusionCompatibleCocycle (fun _ _ _ : Fin 2 => 0) 0 (fun _ (_ _ : Unit) => (-1 : ℂˣ)) := by
  intro hc
  have h1 := congrArg Units.val (hc.2.1 () ())
  rw [Units.val_neg, Units.val_one] at h1
  norm_num at h1

namespace ComplementaryLemmas

/-- Only the state without oscillators has level `0`. -/
lemma oscillatorLevel_eq_zero {n : ℕ →₀ ℕ} : oscillatorLevel n = 0 ↔ n = 0 := by
  refine ⟨fun h => Finsupp.ext fun k => ?_, fun h => by rw [h]; rfl⟩
  by_contra hk
  have := (Finset.sum_eq_zero_iff.1 h) k (Finsupp.mem_support_iff.2 hk)
  exact hk ((Nat.mul_eq_zero.1 this).resolve_left k.succ_ne_zero)

/-- Only the state with one oscillator `a_{-1}` has level `1`. -/
lemma oscillatorLevel_eq_one {n : ℕ →₀ ℕ} :
    oscillatorLevel n = 1 ↔ n = Finsupp.single 0 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, oscillatorLevel, Finsupp.sum_single_index (by simp)]⟩
  have hle : n.sum (fun _ j => j) ≤ 1 := by
    rw [← h]
    exact Finset.sum_le_sum fun k _ => Nat.le_mul_of_pos_left _ k.succ_pos
  have h0 : n.sum (fun _ j => j) ≠ 0 := fun h0 => by
    have : n = 0 := Finsupp.ext fun k => by
      by_contra hk
      exact hk ((Finset.sum_eq_zero_iff.1 h0) k (Finsupp.mem_support_iff.2 hk))
    rw [this] at h
    exact zero_ne_one h
  obtain ⟨a, rfl⟩ := (Finsupp.sum_eq_one_iff n).1 (by omega)
  rw [oscillatorLevel, Finsupp.sum_single_index (by simp)] at h
  have : a = 0 := by omega
  rw [this]

/-- On the states of weight `1/4` every `h ∈ SU(2)` has the trace `2 Re h` of the doublet. -/
theorem suTwoLevelOneTrace_quarter (h : sphere (0 : ℍ[ℝ]) 1) :
    suTwoLevelOneTrace h (1 / 4) = 2 * (h : ℍ[ℝ]).re := by
  classical
  have hi (i : ℤ × (ℕ →₀ ℕ)) : ((i.1 : ℂ) / 2) ^ 2 + oscillatorLevel i.2 = 1 / 4 ↔
      i ∈ ({(1, 0), (-1, 0)} : Finset (ℤ × (ℕ →₀ ℕ))) := by
    obtain ⟨m, n⟩ := i
    have hc : ((m : ℂ) / 2) ^ 2 + oscillatorLevel n = 1 / 4 ↔
        m ^ 2 + 4 * (oscillatorLevel n : ℤ) = 1 := by
      rw [← @Int.cast_inj ℂ]
      push_cast
      exact ⟨fun h => by linear_combination 4 * h, fun h => by linear_combination h / 4⟩
    rw [hc, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq, ← or_and_right,
      ← oscillatorLevel_eq_zero, ← sq_eq_one_iff]
    constructor
    · intro h
      have : oscillatorLevel n = 0 := by nlinarith [sq_nonneg m]
      exact ⟨by rw [this] at h; simpa using h, this⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      rfl
  have hre : cexp (I * (Real.arccos (h : ℍ[ℝ]).re : ℂ)) +
      cexp (-(I * (Real.arccos (h : ℍ[ℝ]).re : ℂ))) = 2 * (h : ℍ[ℝ]).re := by
    have h1 : |(h : ℍ[ℝ]).re| ≤ 1 := by
      obtain ⟨q, hq⟩ := h
      have := Quaternion.normSq_def' q
      rw [Quaternion.normSq_eq_norm_mul_self, mem_sphere_zero_iff_norm.1 hq] at this
      refine abs_le_one_iff_mul_self_le_one.2 ?_
      nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    rw [mul_comm I, ← neg_mul, ← Complex.two_cos, ← Complex.ofReal_cos,
      Real.cos_arccos (abs_le.1 h1).1 (abs_le.1 h1).2]
  rw [suTwoLevelOneTrace, finsum_eq_sum_of_support_subset (s := {(1, 0), (-1, 0)})]
  · rw [Finset.sum_pair (by simp), if_pos ((hi _).2 (by simp)), if_pos ((hi _).2 (by simp)), ← hre]
    push_cast
    ring_nf
  · intro i h
    rw [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
    exact (hi i).1 h.1

variable {G : Subgroup (sphere (0 : ℍ[ℝ]) 1)} [DecidableEq G] {W : Type*} [AddCommGroup W]
  [Module ℂ W] (S : SUTwoDoubledModel G W)

/-- The vacuum is the only state of `[1]` of weight `0`. -/
theorem finrank_suTwoVacuum :
    Module.finrank ℂ ↥(S.survivingSector 1 ⊓ S.L₀.eigenspace 0) = 1 := by
  refine (S.finrank_surviving 1 0).trans ?_
  have h0 : Real.arccos (((1 : G) : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]).re = 0 := Real.arccos_one
  refine Nat.card_eq_one_iff_exists.2 ⟨⟨(0, 0), by simp [oscillatorLevel]⟩, ?_⟩
  rintro ⟨⟨m, n⟩, h⟩
  rw [h0] at h
  have h' : m ^ 2 + (oscillatorLevel n : ℤ) = 0 := by
    have : (m : ℂ) ^ 2 + oscillatorLevel n = 0 := by simpa using h
    exact_mod_cast this
  have hn : n = 0 := oscillatorLevel_eq_zero.1 (by nlinarith [sq_nonneg m])
  have hm : m = 0 := by
    rw [hn] at h'
    simpa [oscillatorLevel] using h'
  subst hn hm
  rfl

/-- `[1]` has three states of weight `1`, the currents `J³` and `J^±` of `SU(2)`. -/
theorem finrank_suTwoCurrents :
    Module.finrank ℂ ↥(S.survivingSector 1 ⊓ S.L₀.eigenspace 1) = 3 := by
  classical
  refine (S.finrank_surviving 1 1).trans ?_
  have h0 : Real.arccos (((1 : G) : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]).re = 0 := Real.arccos_one
  have hi (i : ℤ × (ℕ →₀ ℕ)) : ((i.1 : ℂ) + (0 : ℝ) / (2 * π)) ^ 2 + oscillatorLevel i.2 = 1 ↔
      i ∈ ({(1, 0), (-1, 0), (0, Finsupp.single 0 1)} : Finset (ℤ × (ℕ →₀ ℕ))) := by
    obtain ⟨m, n⟩ := i
    have hc : ((m : ℂ) + (0 : ℝ) / (2 * π)) ^ 2 + oscillatorLevel n = 1 ↔
        m ^ 2 + (oscillatorLevel n : ℤ) = 1 := by
      rw [ofReal_zero, zero_div, add_zero]
      norm_cast
    simp only [hc, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      ← oscillatorLevel_eq_one, ← oscillatorLevel_eq_zero (n := n)]
    constructor
    · intro h
      have h1 : oscillatorLevel n ≤ 1 := by nlinarith [sq_nonneg m]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h1 | h1 <;> simp_all
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> simp [h]
  rw [h0]
  simp only [hi]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩

/-- The sector twisted by the centre `z = -1` has two states of weight `1/4`, the doublet `φ`. -/
theorem finrank_suTwoDoublet :
    Module.finrank ℂ ↥(S.survivingSector ⟨-1, S.neg_one_mem⟩ ⊓ S.L₀.eigenspace (1 / 4)) = 2 := by
  classical
  refine (S.finrank_surviving ⟨-1, S.neg_one_mem⟩ (1 / 4)).trans ?_
  have h0 : Real.arccos (((⟨-1, S.neg_one_mem⟩ : G) : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]).re = π :=
    Real.arccos_neg_one
  have hi (i : ℤ × (ℕ →₀ ℕ)) : ((i.1 : ℂ) + π / (2 * π)) ^ 2 + oscillatorLevel i.2 = 1 / 4 ↔
      i ∈ ({(0, 0), (-1, 0)} : Finset (ℤ × (ℕ →₀ ℕ))) := by
    obtain ⟨m, n⟩ := i
    have hc : ((m : ℂ) + π / (2 * π)) ^ 2 + oscillatorLevel n = 1 / 4 ↔
        m * (m + 1) + (oscillatorLevel n : ℤ) = 0 := by
      rw [div_mul_cancel_right₀ (ofReal_ne_zero.2 Real.pi_ne_zero), ← @Int.cast_inj ℂ]
      push_cast
      exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    have hm : 0 ≤ m * (m + 1) := by
      rcases lt_or_ge m 0 with h | h <;> nlinarith
    rw [hc, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq, ← or_and_right,
      ← oscillatorLevel_eq_zero, eq_neg_iff_add_eq_zero, ← mul_eq_zero]
    omega
  rw [h0]
  simp only [hi]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact Finset.card_pair (by simp)

end ComplementaryLemmas

section Doubled

variable {G : Subgroup (sphere (0 : ℍ[ℝ]) 1)} [DecidableEq G] {W : Type*} [AddCommGroup W]
  [Module ℂ W] (S : SUTwoDoubledModel G W)

/-- The untwisted sector kept by the projection is `[1]`: the `z`-invariant states of `H_1`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
theorem SUTwoDoubledModel.mem_survivingSector_one (v : W) :
    v ∈ S.survivingSector 1 ↔ v ∈ S.sector 1 ∧ S.ρ (S.center 1 : G) v = v := by
  simp only [SUTwoDoubledModel.survivingSector, Submodule.mem_inf,
    Module.End.mem_eigenspace_iff, S.zSign_one, one_smul]

/-- Where `ζ_g = -1` (as for the sector twisted by `z`, playing `[φ]`), no surviving state is
`z`-invariant: the projection is not ⸢`z`-even⸣ in every sector.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
theorem SUTwoDoubledModel.eq_zero_of_mem_survivingSector (g : G)
    (hg : S.zSign g = -1) (v : W) (hv : v ∈ S.survivingSector g)
    (hfix : S.ρ (S.center 1 : G) v = v) : v = 0 := by
  have hneg : S.ρ (S.center 1 : G) v = -v := by
    have := Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 hv).2
    rwa [hg, neg_one_smul] at this
  have h2 : (2 : ℂ) • v = 0 := by
    rw [two_smul]; nth_rw 1 [← hfix]; rw [hneg, neg_add_cancel]
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Surviving sectors are labelled by conjugacy classes: `h · H'_g = H'_{hgh⁻¹}`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
theorem SUTwoDoubledModel.map_survivingSector (g h : G) :
    (S.survivingSector g).map (S.ρ h) = S.survivingSector (h * g * h⁻¹) := by
  have hinj : Function.Injective (S.ρ h) := fun a b hab => by
    simpa only [Representation.inv_self_apply] using congrArg (S.ρ h⁻¹) hab
  have hcomm : ∀ x : G, (S.center 1 : G) * x = x * S.center 1 := fun x =>
    Subtype.ext (by
      show (-1 : sphere (0 : ℍ[ℝ]) 1) * x = x * -1; rw [neg_one_mul, mul_neg_one])
  unfold SUTwoDoubledModel.survivingSector
  rw [Submodule.map_inf _ hinj, S.map_sector, S.zSign_conj]
  congr 1
  ext v
  simp only [Submodule.mem_map, Module.End.mem_eigenspace_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [← Module.End.mul_apply, ← map_mul, hcomm, map_mul, Module.End.mul_apply, hw, map_smul]
  · intro hv
    refine ⟨S.ρ h⁻¹ v, ?_, Representation.self_inv_apply _ _ _⟩
    rw [← Module.End.mul_apply, ← map_mul, hcomm, map_mul, Module.End.mul_apply, hv, map_smul]

/-- A label with `ρ(z) = -ζ_g` does not survive the projection: its character is `0`.
Catalogue: qt-def-characters-of-twisted-su-2-g-orbifold-operators. -/
theorem SUTwoDoubledModel.twistedCharacter_eq_zero [Fintype G] (g : G)
    {R : Type*} [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ R]
    (ρ : Representation ℂ (Subgroup.centralizer ({g} : Set G)) R)
    (hρ : ρ (S.center g) = (-S.zSign g) • (1 : Module.End ℂ R)) (e : ℂ) :
    S.twistedCharacter g ρ e = 0 := by
  unfold SUTwoDoubledModel.twistedCharacter
  refine mul_eq_zero_of_right _ (sum_eq_zero_of_mulRight (S.center g) _ fun h => ?_)
  have hzz : S.center g * S.center g = 1 := Subtype.ext (Subtype.ext (by
    show (-1 : sphere (0 : ℍ[ℝ]) 1) * -1 = 1; rw [neg_one_mul, neg_neg]))
  have hc : ρ.character (h * S.center g)⁻¹ = -S.zSign g * ρ.character h⁻¹ := by
    unfold Representation.character
    rw [trace_mul_inv_of_mul_self ρ _ _ hzz, hρ, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
  rw [hc, mul_mul_of_mul_self h _ hzz]
  linear_combination (-(ρ.character h⁻¹) * S.holomorphicBlock g h e / 2) * S.zSign_mul_self g

open Classical in
/-- A surviving label (`ρ(z) = ζ_g`) gets the source's unprojected average (6.76)
`(1/|Ñ_g|) Σ_h χ_ρ(h⁻¹) {}_h□_g`.
Catalogue: qt-def-characters-of-twisted-su-2-g-orbifold-operators. -/
theorem SUTwoDoubledModel.twistedCharacter_eq [Fintype G] (g : G)
    {R : Type*} [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ R]
    (ρ : Representation ℂ (Subgroup.centralizer ({g} : Set G)) R)
    (hρ : ρ (S.center g) = S.zSign g • (1 : Module.End ℂ R)) (e : ℂ) :
    S.twistedCharacter g ρ e = (Fintype.card (Subgroup.centralizer ({g} : Set G)) : ℂ)⁻¹ *
      ∑ h, ρ.character h⁻¹ * S.holomorphicBlock g h e := by
  unfold SUTwoDoubledModel.twistedCharacter
  congr 1
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine sum_eq_zero_of_mulRight (S.center g) _ fun h => ?_
  have hzz : S.center g * S.center g = 1 := Subtype.ext (Subtype.ext (by
    show (-1 : sphere (0 : ℍ[ℝ]) 1) * -1 = 1; rw [neg_one_mul, neg_neg]))
  have hc : ρ.character (h * S.center g)⁻¹ = S.zSign g * ρ.character h⁻¹ := by
    unfold Representation.character
    rw [trace_mul_inv_of_mul_self ρ _ _ hzz, hρ, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
  rw [hc, mul_mul_of_mul_self h _ hzz]
  linear_combination (ρ.character h⁻¹ * S.holomorphicBlock g h e / 2) * S.zSign_mul_self g

end Doubled

namespace SUTwoWitness

open ComplementaryLemmas

/-- Equality on `G̃ = {±1}`, classically (a local instance only).
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
abbrev decEqCentre : DecidableEq centreSubgroup := Classical.decEq _

attribute [local instance] decEqCentre

/-- The centre `z = -1` as an element of `G̃ = {±1}`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
def cz : centreSubgroup := ⟨-1, Or.inr rfl⟩

/-- Every element of `G̃ = {±1}` is `1` or `z`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma centre_cases (h : centreSubgroup) : h = 1 ∨ h = cz := by
  rcases h with ⟨x, hx | hx⟩
  · exact Or.inl (Subtype.ext hx)
  · exact Or.inr (Subtype.ext hx)

/-- `z ≠ 1`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma cz_ne_one : cz ≠ 1 := fun h =>
  one_ne_neg_one_sphere (congrArg Subtype.val h).symm

/-- `z² = 1`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma cz_mul_cz : cz * cz = 1 :=
  Subtype.ext (by show (-1 : sphere (0 : ℍ[ℝ]) 1) * -1 = 1; rw [neg_one_mul, neg_neg])

/-- `G̃ = {±1}` is commutative.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma centre_comm (a b : centreSubgroup) : a * b = b * a := by
  rcases centre_cases a with rfl | rfl <;> rcases centre_cases b with rfl | rfl <;>
    simp only [one_mul, mul_one]

/-- The sign of `h ∈ {±1}`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
def sgn (h : centreSubgroup) : ℂ := if h = 1 then 1 else -1

/-- See `sgn`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma sgn_one : sgn 1 = 1 := if_pos rfl

/-- See `sgn`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma sgn_cz : sgn cz = -1 := if_neg cz_ne_one

/-- `sgn` is multiplicative.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma sgn_mul (a b : centreSubgroup) : sgn (a * b) = sgn a * sgn b := by
  rcases centre_cases a with rfl | rfl <;> rcases centre_cases b with rfl | rfl <;>
    norm_num [cz_mul_cz, sgn_one, sgn_cz]

/-- `sgn² = 1`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma sgn_mul_self (a : centreSubgroup) : sgn a * sgn a = 1 := by
  rw [← sgn_mul]
  rcases centre_cases a with rfl | rfl
  · rw [mul_one, sgn_one]
  · rw [cz_mul_cz, sgn_one]

/-- Basis labels `(t, m, n)`: `t = false` is `H_1` with `2J³ = m`, `t = true` is `H_z` with
`2J³ = 2m + 1`; `n(k)` is the number of oscillators `a_{-(k+1)}`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
abbrev Label : Type := Bool × ℤ × (ℕ →₀ ℕ)

/-- The total space `W = H_1 ⊕ H_z`, with basis `Label`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
abbrev Space : Type := Label →₀ ℂ

/-- The group element labelling a sector: `1` or `z`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
def sectorOf (t : Bool) : centreSubgroup := if t then cz else 1

/-- The charge `2J³` of a basis state.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
def twoJ (i : Label) : ℤ := if i.1 then 2 * i.2.1 + 1 else i.2.1

/-- The conformal weight `(J³)² + N` of a basis state (bosonization (6.73)).
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
def weight (i : Label) : ℝ := (twoJ i : ℝ) ^ 2 / 4 + oscillatorLevel i.2.2

/-- Pointwise scaling of coefficients.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma pointwise_apply (f : Label → ℂ) (v : Space) (i : Label) : (f • v) i = f i * v i := by
  rw [Finsupp.coe_pointwise_smul]; rfl

/-- The operator acting diagonally by `f` on the basis.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
def diag (f : Label → ℂ) : Module.End ℂ Space where
  toFun v := f • v
  map_add' x y := Finsupp.ext fun i => by
    simp only [pointwise_apply, Finsupp.add_apply, mul_add]
  map_smul' c v := Finsupp.ext fun i => by
    simp only [pointwise_apply, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- See `diag`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma diag_apply (f : Label → ℂ) (v : Space) (i : Label) : diag f v i = f i * v i :=
  pointwise_apply f v i

/-- Diagonal operators commute.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma diag_commute (f f' : Label → ℂ) : Commute (diag f) (diag f') :=
  LinearMap.ext fun v => Finsupp.ext fun i => by
    simp only [Module.End.mul_apply, diag_apply]
    ring

/-- Diagonal operators preserve supports.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma diag_mem_supported (f : Label → ℂ) {s : Set Label} {v : Space}
    (hv : v ∈ Finsupp.supported ℂ ℂ s) : diag f v ∈ Finsupp.supported ℂ ℂ s :=
  (Finsupp.mem_supported' ℂ _).2 fun i hi => by
    rw [diag_apply, (Finsupp.mem_supported' ℂ _).1 hv i hi, mul_zero]

/-- An involutive diagonal operator maps `supported s` onto itself.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma map_diag_supported (f : Label → ℂ) (hf : ∀ i, f i * f i = 1) (s : Set Label) :
    (Finsupp.supported ℂ ℂ s).map (diag f) = Finsupp.supported ℂ ℂ s := by
  refine le_antisymm ?_ fun v hv => ⟨diag f v, diag_mem_supported f hv, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact diag_mem_supported f hv
  · ext i
    rw [diag_apply, diag_apply, ← mul_assoc, hf, one_mul]

/-- The eigenspaces of a diagonal operator.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma eigenspace_diag (f : Label → ℂ) (μ : ℂ) :
    (diag f).eigenspace μ = Finsupp.supported ℂ ℂ {i | f i = μ} := by
  ext v
  rw [Module.End.mem_eigenspace_iff, Finsupp.mem_supported']
  refine ⟨fun h i hi => ?_, fun h => Finsupp.ext fun i => ?_⟩
  · have hi' := congrArg (· i) h
    simp only [diag_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi'
    exact (mul_eq_mul_right_iff.1 hi').resolve_left hi
  · rw [diag_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hi : f i = μ
    · rw [hi]
    · rw [h i hi, mul_zero, mul_zero]

/-- The phase `h^{2J³}` of `h ∈ {±1}` on a basis state.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
def phase (h : centreSubgroup) (i : Label) : ℂ := sgn h ^ (twoJ i).natAbs

/-- See `phase`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma phase_mul_self (h : centreSubgroup) (i : Label) : phase h i * phase h i = 1 := by
  rw [phase, ← mul_pow, sgn_mul_self, one_pow]

/-- The action of `G̃ = {±1}` on `W`: the centre acts by `(-1)^{2J³}`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
def rep : Representation ℂ centreSubgroup Space where
  toFun h := diag (phase h)
  map_one' := LinearMap.ext fun v => Finsupp.ext fun i => by
    show diag (phase 1) v i = v i
    rw [diag_apply, phase, sgn_one, one_pow, one_mul]
  map_mul' a b := LinearMap.ext fun v => Finsupp.ext fun i => by
    show diag (phase (a * b)) v i = diag (phase a) (diag (phase b) v) i
    rw [diag_apply, diag_apply, diag_apply, phase, phase, phase, sgn_mul, mul_pow, mul_assoc]

/-- The sector `H_g`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
def sector (g : centreSubgroup) : Submodule ℂ Space :=
  Finsupp.supported ℂ ℂ {i : Label | sectorOf i.1 = g}

/-- Finitely many oscillator states of bounded oscillatorLevel.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma finite_level_le (K : ℕ) : {n : ℕ →₀ ℕ | oscillatorLevel n ≤ K}.Finite := by
  classical
  let g : ℕ →₀ ℕ := ∑ x ∈ Finset.range K, Finsupp.single x K
  refine (Set.finite_Icc 0 g).subset fun n hn => ⟨fun _ => Nat.zero_le _, fun x => ?_⟩
  by_cases hx : n x = 0
  · rw [hx]; exact Nat.zero_le _
  have hle : (x + 1) * n x ≤ K := by
    refine le_trans ?_ hn
    exact Finset.single_le_sum (f := fun y => (y + 1) * n y) (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.2 hx)
  have hlt : x < K := by
    have := Nat.pos_of_ne_zero hx
    nlinarith
  have hg : g x = K := by
    simp only [g, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 hlt)]
  rw [hg]
  nlinarith

/-- `|m| ≤ |2J³|`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma natAbs_le_twoJ (i : Label) : i.2.1.natAbs ≤ (twoJ i).natAbs := by
  unfold twoJ
  split_ifs <;> omega

/-- Finitely many basis states of each weight.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma finite_weight_eq (μ : ℂ) : {i : Label | (weight i : ℂ) = μ}.Finite := by
  refine ((Set.finite_univ (α := Bool)).prod ((Set.finite_Icc (-⌈4 * μ.re⌉) ⌈4 * μ.re⌉).prod
    (finite_level_le ⌊μ.re⌋₊))).subset fun i hi => ?_
  have hr : weight i = μ.re := by rw [← hi, Complex.ofReal_re]
  have hN : (oscillatorLevel i.2.2 : ℝ) ≤ μ.re := by
    rw [← hr, weight]; nlinarith [sq_nonneg (twoJ i : ℝ)]
  have hq : (twoJ i : ℝ) ^ 2 ≤ 4 * μ.re := by
    rw [← hr, weight]; nlinarith [(oscillatorLevel i.2.2).cast_nonneg (α := ℝ)]
  have hm : ((i.2.1.natAbs : ℤ) : ℝ) ≤ 4 * μ.re := by
    refine le_trans ?_ hq
    have h1 : (i.2.1.natAbs : ℤ) ≤ twoJ i ^ 2 :=
      le_trans (by exact_mod_cast natAbs_le_twoJ i) (Int.natAbs_le_self_sq (twoJ i))
    exact_mod_cast h1
  have hc : (i.2.1.natAbs : ℤ) ≤ ⌈4 * μ.re⌉ := by
    have := hm.trans (Int.le_ceil _)
    exact_mod_cast this
  refine ⟨Set.mem_univ _, ⟨by omega, by omega⟩, Nat.le_floor hN⟩

/-- The twisted sectors of the single-block model `[1] ⊕ [φ]` for `G̃ = {±1}`: `H_1` spanned by
the Fock states of charge `J³ ∈ ½ℤ`, `H_z = [φ]` by those of charge `J³ ∈ ½ + ℤ`, with
`L₀ = (J³)² + N`, `c = 1`, and `z` acting by `(-1)^{2J³}` (bosonization (6.73)).
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
def singleBlockSectors : GradedTwistedSectors ℂ centreSubgroup Space where
  ρ := rep
  sector := sector
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun g => Finsupp.disjoint_supported_supported
      (s := {i : Label | sectorOf i.1 = g}) (t := {i : Label | sectorOf i.1 ≠ g})
      (Set.disjoint_left.2 fun _ h1 h2 => h2 h1) |>.mono_right
        (iSup₂_le fun j hj => Finsupp.supported_mono fun i (hi : sectorOf i.1 = j) => by
          rw [Set.mem_ofPred_eq, hi]; exact hj))
    (by
      refine eq_top_iff.2 ?_
      rw [← Finsupp.supported_univ, ← (Set.iUnion_eq_univ_iff (f := fun g :
        centreSubgroup => {i : Label | sectorOf i.1 = g})).2 fun i => ⟨sectorOf i.1, rfl⟩,
        Finsupp.supported_iUnion]
      exact le_rfl)
  map_sector g h := by
    rw [centre_comm h g, mul_inv_cancel_right]
    exact map_diag_supported (phase h) (phase_mul_self h) _
  L₀ := diag fun i => (weight i : ℂ)
  c := 1
  commute_L₀ h := diag_commute _ _
  le_comap_L₀ g _ hv := diag_mem_supported _ hv
  finiteDimensional g μ := by
    change FiniteDimensional ℂ ↥(sector g ⊓ (diag fun i => (weight i : ℂ)).eigenspace μ)
    rw [eigenspace_diag, sector, ← Finsupp.supported_inter]
    have : Finite ↥({i : Label | sectorOf i.1 = g} ∩ {i | (weight i : ℂ) = μ}) :=
      ((finite_weight_eq μ).subset Set.inter_subset_right).to_subtype
    exact LinearEquiv.finiteDimensional (Finsupp.supportedEquivFinsupp _).symm
  iSup_eigenspace g := by
    refine le_antisymm (iSup_le fun _ => inf_le_left) fun v hv => ?_
    rw [← Finsupp.sum_single v, Finsupp.sum]
    refine Submodule.sum_mem _ fun i hi => Submodule.mem_iSup_of_mem (weight i : ℂ)
      (Submodule.mem_inf.2 ⟨Finsupp.single_mem_supported ℂ _
        ((Finsupp.mem_supported ℂ v).1 hv hi), ?_⟩)
    change _ ∈ (diag fun i => (weight i : ℂ)).eigenspace _
    rw [eigenspace_diag]
    exact Finsupp.single_mem_supported ℂ _ rfl

/-- The trace of an operator that is diagonal on the span of finitely many basis states.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma trace_eq_finsum_diag {s : Set Label} (hs : s.Finite) (f : Label → ℂ)
    {p : Submodule ℂ Space} (hp : p = Finsupp.supported ℂ ℂ s) (T : Module.End ℂ p)
    (hT : ∀ v : p, (T v : Space) = diag f v) : LinearMap.trace ℂ p T = ∑ᶠ i ∈ s, f i := by
  classical
  subst hp
  have := hs.fintype
  let b := Module.Basis.ofRepr (Finsupp.supportedEquivFinsupp (M := ℂ) (R := ℂ) s)
  have hb (i : s) : ((b i : Finsupp.supported ℂ ℂ s) : Space) = Finsupp.single (i : Label) 1 :=
    Finsupp.supportedEquivFinsupp_symm_single s i 1
  have hr (v : Finsupp.supported ℂ ℂ s) (i : s) : b.repr v i = (v : Space) i := rfl
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, ← finsum_subtype_eq_finsum_cond,
    finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hr, hT, diag_apply, hb, Finsupp.single_eq_same,
    mul_one]

/-- The rotation angle of `h ∈ {±1}` is `0` or `π`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma arccos_one_re : Real.arccos (((1 : centreSubgroup) : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]).re = 0 :=
  Real.arccos_one

/-- See `arccos_one_re`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma arccos_cz_re : Real.arccos ((cz : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]).re = π :=
  Real.arccos_neg_one

/-- `h ∈ {±1}` acts on a state of charge `m/2` as the rotation by its angle.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma phase_false (h : centreSubgroup) (x : ℤ × (ℕ →₀ ℕ)) : phase h (false, x) =
    cexp (I * x.1 * (Real.arccos ((h : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]).re : ℂ)) := by
  change sgn h ^ x.1.natAbs = _
  rcases centre_cases h with rfl | rfl
  · rw [sgn_one, one_pow, arccos_one_re, ofReal_zero, mul_zero, Complex.exp_zero]
  · rw [sgn_cz, arccos_cz_re, mul_comm I, mul_assoc, mul_comm I, Complex.exp_int_mul,
      Complex.exp_pi_mul_I]
    rcases Int.even_or_odd x.1 with h | h
    · rw [h.neg_one_zpow, (Int.natAbs_even.2 h).neg_one_pow]
    · rw [h.neg_one_zpow, (Int.natAbs_odd.2 h).neg_one_pow]

/-- The basis labels of `H_1` are the pairs of a charge `2J³ ∈ ℤ` and oscillators.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma setOf_weight_one (μ : ℂ) :
    {i : Label | sectorOf i.1 = 1} ∩ {i | (weight i : ℂ) = μ} =
      (fun x : ℤ × (ℕ →₀ ℕ) => ((false, x) : Label)) ''
        {x | ((x.1 : ℂ) / 2) ^ 2 + oscillatorLevel x.2 = μ} := by
  ext ⟨t, m, n⟩
  have hw : ((weight (false, m, n) : ℝ) : ℂ) = ((m : ℂ) / 2) ^ 2 + oscillatorLevel n := by
    simp only [weight, twoJ]
    push_cast
    ring
  cases t
  · simp [sectorOf, hw]
  · simp [sectorOf, cz_ne_one]

/-- The labels of the states of `H_g` kept by the projection, as charges in `ℤ` or `½ + ℤ` with
oscillators.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
lemma card_surviving (g : centreSubgroup) (μ : ℂ) :
    Nat.card ↥({i : Label | sectorOf i.1 = g} ∩ {i | phase cz i = sgn g} ∩
      {i | (weight i : ℂ) = μ}) = Nat.card {i : ℤ × (ℕ →₀ ℕ) // ((i.1 : ℂ) +
        Real.arccos ((g : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]).re / (2 * π)) ^ 2 +
          oscillatorLevel i.2 = μ} := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  let F : ℤ × (ℕ →₀ ℕ) → Label := fun x => if g = 1 then (false, 2 * x.1, x.2) else (true, x)
  have hF : F.Injective := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    by_cases hg : g = 1 <;> simp_all [F]
  refine Eq.trans (congrArg (fun s : Set Label => Nat.card s) ?_)
    (Nat.card_image_of_injective hF _)
  have hw (m : ℤ) (n : ℕ →₀ ℕ) : ((weight (false, 2 * m, n) : ℝ) : ℂ) =
      (m : ℂ) ^ 2 + oscillatorLevel n := by
    simp only [weight, twoJ]
    push_cast
    ring
  have hw' (m : ℤ) (n : ℕ →₀ ℕ) : ((weight (true, m, n) : ℝ) : ℂ) =
      ((m : ℂ) + π / (2 * π)) ^ 2 + oscillatorLevel n := by
    rw [div_mul_cancel_right₀ hπ]
    simp only [weight, twoJ]
    push_cast
    ring
  rcases centre_cases g with rfl | rfl
  · ext ⟨t, m, n⟩
    simp only [F, if_true, arccos_one_re, ofReal_zero, zero_div, add_zero]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      cases t
      · obtain ⟨j, rfl⟩ : Even m := by
          by_contra hm
          have h : phase cz (false, m, n) = -1 := by
            change sgn cz ^ m.natAbs = -1
            rw [sgn_cz, (Int.natAbs_odd.2 (Int.not_even_iff_odd.1 hm)).neg_one_pow]
          rw [Set.mem_ofPred_eq, h, sgn_one] at h2
          norm_num at h2
        rw [← two_mul] at h3 ⊢
        exact ⟨(j, n), (hw j n).symm.trans h3, rfl⟩
      · exact absurd h1 cz_ne_one
    · rintro ⟨⟨j, n⟩, h, h'⟩
      obtain ⟨rfl, rfl, rfl⟩ : false = t ∧ 2 * j = m ∧ n = _ := by simpa using h'
      refine ⟨⟨rfl, ?_⟩, (hw j n).trans h⟩
      change sgn cz ^ (2 * j).natAbs = sgn 1
      rw [sgn_cz, sgn_one, (Int.natAbs_even.2 (even_two_mul j)).neg_one_pow]
  · ext ⟨t, m, n⟩
    simp only [F, cz_ne_one, if_false, arccos_cz_re]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      cases t
      · exact absurd h1.symm cz_ne_one
      · exact ⟨(m, n), (hw' m n).symm.trans h3, rfl⟩
    · rintro ⟨⟨j, n⟩, h, h'⟩
      obtain ⟨rfl, rfl, rfl⟩ : true = t ∧ j = m ∧ n = _ := by simpa using h'
      refine ⟨⟨rfl, ?_⟩, (hw' j n).trans h⟩
      change sgn cz ^ (2 * j + 1).natAbs = sgn cz
      rw [sgn_cz, (Int.natAbs_odd.2 (odd_two_mul_add_one j)).neg_one_pow]

/-- Inhabitant: the trivial orbifold `SU(2)/{1}` in Dijkgraaf's doubling picture (§6.4.2, p.110):
the `G̃ = {±1}`-twisted sectors `singleBlockSectors` of the single-block model `[1] ⊕ [φ]` (an
infinite-dimensional Fock space, every `L₀`-eigenspace finite-dimensional), with residual signs
`ζ_1 = 1`, `ζ_z = -1`, so that the surviving sectors are `[1] ⊂ H_1` and `[φ] = H_z`.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
def su2Model_prepWitness : SUTwoDoubledModel centreSubgroup Space where
  toGradedTwistedSectors := singleBlockSectors
  neg_one_mem := Or.inr rfl
  c_eq_one := rfl
  trace_weightRep_one h μ := by
    have hp : singleBlockSectors.sector 1 ⊓ singleBlockSectors.L₀.eigenspace μ =
        Finsupp.supported ℂ ℂ ({i : Label | sectorOf i.1 = 1} ∩ {i | (weight i : ℂ) = μ}) := by
      rw [Finsupp.supported_inter, ← eigenspace_diag]
      rfl
    rw [trace_eq_finsum_diag ((finite_weight_eq μ).subset Set.inter_subset_right)
      (phase h) hp _ fun v => rfl, setOf_weight_one, finsum_mem_image (by
        exact fun x _ y _ h => (Prod.ext_iff.1 h).2), suTwoLevelOneTrace]
    simp only [phase_false, finsum_eq_if, Set.mem_ofPred_eq]
  finrank_surviving g μ := by
    have hp : singleBlockSectors.sector g ⊓
        Module.End.eigenspace (singleBlockSectors.ρ cz) (sgn g) ⊓
          singleBlockSectors.L₀.eigenspace μ = Finsupp.supported ℂ ℂ
            ({i : Label | sectorOf i.1 = g} ∩ {i | phase cz i = sgn g} ∩
              {i | (weight i : ℂ) = μ}) := by
      rw [Finsupp.supported_inter, Finsupp.supported_inter, ← eigenspace_diag, ← eigenspace_diag]
      rfl
    refine (congrArg (fun p : Submodule ℂ Space => Module.finrank ℂ p) hp).trans ?_
    rw [← card_surviving, (Finsupp.supportedEquivFinsupp _).finrank_eq]
    exact Module.finrank_eq_nat_card_basis Finsupp.basisSingleOne
  zSign := sgn
  zSign_mul_self := sgn_mul_self
  zSign_one := sgn_one
  zSign_conj g h := by rw [centre_comm h g, mul_inv_cancel_right]

/-- Characterisation: in `su2Model_prepWitness` the sector twisted by `z` carries `ζ_z = -1` and
its ground state `|J³ = ½⟩` (the highest weight of `[φ]`, `L₀ = 1/4`) survives the projection.
Catalogue: qt-con-twisted-sector-of-the-su-2-g-orbifold-via-a-doubled-single-b. -/
theorem su2Model_prepWitness_phi_survives :
    su2Model_prepWitness.zSign cz = -1 ∧
      Finsupp.single (true, 0, 0) 1 ∈ su2Model_prepWitness.survivingSector cz := by
  refine ⟨sgn_cz, Submodule.mem_inf.2 ⟨?_, ?_⟩⟩
  · exact Finsupp.single_mem_supported ℂ _ (show sectorOf true = cz from rfl)
  rw [Module.End.mem_eigenspace_iff]
  change diag (phase cz) (Finsupp.single (true, 0, 0) 1) =
    sgn cz • Finsupp.single (true, 0, 0) (1 : ℂ)
  ext i
  rw [diag_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases hi : i = (true, 0, 0)
  · subst hi
    simp [phase, twoJ]
  · simp only [Finsupp.single_apply, Ne.symm hi, if_false, mul_zero]

end SUTwoWitness

namespace ComplementaryLemmas.SUTwo

open OscillatorSum

/-- A sum over the integers, by parity. -/
theorem tsum_int_even_odd {F : ℤ → ℂ} (hF : Summable F) :
    ∑' m, F m = ∑' m, F (2 * m) + ∑' m, F (2 * m + 1) := by
  have h0 : Summable fun m : ℤ => F (2 * m) := hF.comp_injective fun a b h => by simpa using h
  have h1 : Summable fun m : ℤ => F (2 * m + 1) := hF.comp_injective fun a b h => by simpa using h
  rw [← h0.tsum_add h1, ← (Int.divModEquiv 2).symm.tsum_eq F]
  refine ((Int.divModEquiv 2).symm.summable_iff.2 hF).tsum_prod.trans (tsum_congr fun m => ?_)
  rw [tsum_fintype, Fin.sum_univ_two]
  simp [Int.divModEquiv, mul_comm]

/-- The theta series of the charges converges absolutely. -/
theorem summable_norm_charge (τ : UpperHalfPlane) :
    Summable fun m : ℤ => ‖cexp (2 * π * I * τ * ((m : ℂ) / 2) ^ 2)‖ := by
  have him : 0 < ((τ : ℂ) / 2).im := by
    rw [div_ofNat_im, UpperHalfPlane.coe_im]
    exact half_pos τ.im_pos
  refine ((summable_jacobiTheta₂_term_iff 0 (τ / 2)).2 him).norm.congr fun m => ?_
  rw [jacobiTheta₂_term]
  ring_nf

/-- A sum by the values of a function with finite fibres. -/
theorem hasSum_finsum_fibre {ι : Type*} {w f : ι → ℂ} (hw : ∀ μ, {i | w i = μ}.Finite)
    {E : ℂ → ℂ} {s : ℂ} (h : HasSum (fun i => f i * E (w i)) s) :
    HasSum (fun μ => (∑ᶠ i, if w i = μ then f i else 0) * E μ) s := by
  refine ((Equiv.sigmaFiberEquiv w).hasSum_iff.2 h).sigma fun μ => ?_
  have : Finite {i // w i = μ} := (hw μ).to_subtype
  have : Fintype {i // w i = μ} := .ofFinite _
  have h1 : (∑ᶠ i, if w i = μ then f i else 0) = ∑ i : {i // w i = μ}, f i := by
    rw [← finsum_eq_sum_of_fintype, finsum_subtype_eq_finsum_cond]
    exact finsum_congr fun i => finsum_eq_if.symm
  rw [h1, Finset.sum_mul]
  refine (hasSum_fintype _).congr_fun fun i => ?_
  exact congrArg (f i.1 * E ·) i.2

/-- Finitely many states have a given weight. -/
theorem finite_weight (μ : ℂ) :
    {i : ℤ × (ℕ →₀ ℕ) | ((i.1 : ℂ) / 2) ^ 2 + oscillatorLevel i.2 = μ}.Finite := by
  refine Set.Finite.of_finite_image (f := fun x => ((false, x) : Bool × ℤ × (ℕ →₀ ℕ)))
    (((SUTwoWitness.finite_weight_eq μ).subset Set.inter_subset_right).subset
      (SUTwoWitness.setOf_weight_one μ).ge) fun x _ y _ h => (Prod.ext_iff.1 h).2

/-- The traces of `h` on the states of each weight are the coefficients of the twined blocks. -/
theorem hasSum_suTwoLevelOneTrace (h : sphere (0 : ℍ[ℝ]) 1) (τ : UpperHalfPlane) :
    HasSum (fun μ => suTwoLevelOneTrace h μ * cexp (2 * π * I * τ * (μ - 1 / 24)))
      (suTwoTwinedBlock 0 h τ + suTwoTwinedBlock 1 h τ) := by
  refine hasSum_finsum_fibre finite_weight (E := fun μ => cexp (2 * π * I * τ * (μ - 1 / 24))) ?_
  let θ := Real.arccos (h : ℍ[ℝ]).re
  obtain ⟨h1, h2⟩ := hasSum_level τ
  set F : ℤ → ℂ := fun m => cexp (I * m * θ) * cexp (2 * π * I * τ * ((m : ℂ) / 2) ^ 2) with hF
  set G : (ℕ →₀ ℕ) → ℂ := fun n => cexp (2 * π * I * τ * level n) with hG
  have hs : Summable fun m => ‖F m‖ := (summable_norm_charge τ).congr fun m => by
    rw [hF, norm_mul, show I * m * θ = ((m * θ : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, one_mul]
  have h3 : Summable fun p : ℤ × (ℕ →₀ ℕ) => F p.1 * G p.2 :=
    summable_mul_of_summable_norm (f := F) (g := G) hs h1
  have h4 : HasSum F (∑' m, F m) := hs.of_norm.hasSum
  have h5 : HasSum (fun p : ℤ × (ℕ →₀ ℕ) => F p.1 * G p.2)
    ((∑' m, F m) * (cexp (2 * π * I * τ / 24) * (ModularForm.eta τ)⁻¹)) := h4.mul h2 h3
  have h6 := h5.mul_left (cexp (-(2 * π * I * τ / 24)))
  have h7 : cexp (-(2 * π * I * τ / 24)) * ((∑' m, F m) * (cexp (2 * π * I * τ / 24) *
      (ModularForm.eta τ)⁻¹)) = suTwoTwinedBlock 0 h τ + suTwoTwinedBlock 1 h τ := by
    rw [suTwoTwinedBlock, suTwoTwinedBlock, ← mul_add, tsum_int_even_odd hs.of_norm, exp_neg]
    field_simp
    congr 2
    all_goals
      refine tsum_congr fun m => ?_
      simp only [hF, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
      push_cast
      rw [mul_comm]
      ring_nf
      rfl
  rw [h7] at h6
  refine h6.congr_fun fun p => ?_
  have h8 : 2 * π * I * τ * (((p.1 : ℂ) / 2) ^ 2 + oscillatorLevel p.2 - 1 / 24) =
      -(2 * π * I * τ / 24) +
        (2 * π * I * τ * ((p.1 : ℂ) / 2) ^ 2 + 2 * π * I * τ * level p.2) := by
    rw [show oscillatorLevel p.2 = level p.2 from rfl]
    ring
  rw [h8, exp_add, exp_add]
  ring

end ComplementaryLemmas.SUTwo

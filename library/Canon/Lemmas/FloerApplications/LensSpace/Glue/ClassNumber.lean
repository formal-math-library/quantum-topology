/-
Surgery shifts of a linear lattice from the least squares by class number.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Glue.Shifts
import Canon.Lemmas.FloerApplications.LensSpace.LeastSquare

/-!
# Shifts by class number

The classes of covectors of a linear lattice are read by the pairing with the tail numerators:
a covector is in the image of the chain matrix when the numerator divides this pairing.  So the
values of `FarFloer.LensSpace.leastSquare` along an affine labelling of the classes are surgery
shifts along a line of covectors.

## Main results

* `FarFloer.LensSpace.exists_mulVec_eq_of_dvd_firstPairing`: the image of the chain matrix.
* `FarFloer.LensSpace.exists_hasShifts_of_leastSquare`.
-/

open Matrix Finset Greene

namespace FarFloer.LensSpace

/-- The pairing of the tail numerators with a vector of the image. -/
theorem dvd_firstPairing_mulVec (l : List ℤ) (z : Fin l.length → ℤ) :
    num l ∣ firstPairing l (chainMatrix l *ᵥ z) := by
  rw [firstPairing, dotProduct_mulVec]
  refine dvd_sum fun j _ => Dvd.dvd.mul_right ?_ _
  rw [tailNums_vecMul_chainMatrix]
  split_ifs <;> simp

/-- Every covector is, modulo the image of the chain matrix, a multiple of the last one. -/
theorem exists_eq_mulVec_add_smul_last {l : List ℤ} (e : Fin l.length)
    (he : (e : ℕ) + 1 = l.length) (η : Fin l.length → ℤ) :
    ∃ (z : Fin l.length → ℤ) (c : ℤ), η = chainMatrix l *ᵥ z + c • Pi.single e 1 := by
  set S : Submodule ℤ (Fin l.length → ℤ) :=
    LinearMap.range (chainMatrix l).mulVecLin ⊔ Submodule.span ℤ {Pi.single e 1} with hS
  have key : ∀ (d : ℕ) (j : Fin l.length), (j : ℕ) + 1 + d = l.length →
      (Pi.single j 1 : Fin l.length → ℤ) ∈ S := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro j hj
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [show j = e from Fin.ext (by omega)]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      let j' : Fin l.length := ⟨j + 1, by omega⟩
      have hcol : (chainMatrix l).col j' ∈ S :=
        Submodule.mem_sup_left ⟨Pi.single j' 1, by rw [mulVecLin_apply, mulVec_single_one]⟩
      have hrest : ∀ i, j ≠ i → chainMatrix l i j' • (Pi.single i 1 : Fin l.length → ℤ) ∈ S :=
        fun i hi => by
          rcases eq_or_ne (chainMatrix l i j') 0 with h0 | h0
          · simp [h0]
          refine Submodule.smul_mem _ _ (ih (l.length - ((i : ℕ) + 1)) ?_ i (by omega))
          have hne : (j : ℕ) ≠ i := fun e => hi (Fin.ext e)
          simp only [chainMatrix, of_apply, Fin.ext_iff, j'] at h0
          by_contra hlt
          rw [if_neg (by omega), if_neg (by omega)] at h0
          exact h0 rfl
      have hsum : (chainMatrix l).col j' =
          ∑ i, chainMatrix l i j' • (Pi.single i 1 : Fin l.length → ℤ) := by
        funext i
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hsum, ← add_sum_erase _ _ (mem_univ j)] at hcol
      have hcol' := (S.add_mem_iff_left (Submodule.sum_mem _ fun i hi =>
        hrest i (Finset.ne_of_mem_erase hi).symm)).1 hcol
      have hj' : chainMatrix l j j' = -1 := by
        simp only [chainMatrix, of_apply, Fin.ext_iff, j']
        rw [if_neg (by omega), if_pos (Or.inl trivial)]
      rw [hj'] at hcol'
      simpa using S.neg_mem hcol'
  have hη : η ∈ S := by
    rw [pi_eq_sum_univ' η]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (key (l.length - ((j : ℕ) + 1)) j (by omega))
  obtain ⟨_, ⟨z, rfl⟩, _, hc, h⟩ := Submodule.mem_sup.1 hη
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hc
  exact ⟨z, c, h.symm⟩

/-- The pairing of the last unit covector is one. -/
theorem firstPairing_single_last {l : List ℤ} (e : Fin l.length) (he : (e : ℕ) + 1 = l.length) :
    firstPairing l (Pi.single e 1) = 1 := by
  simp [firstPairing, tailNums, he]

/-- A covector whose pairing the numerator divides is in the image of the chain matrix. -/
theorem exists_mulVec_eq_of_dvd_firstPairing {l : List ℤ} (η : Fin l.length → ℤ)
    (h : num l ∣ firstPairing l η) : ∃ z, η = chainMatrix l *ᵥ z := by
  rcases Nat.eq_zero_or_pos l.length with h0 | h0
  · exact ⟨0, funext fun i => absurd i.isLt (by omega)⟩
  let e : Fin l.length := ⟨l.length - 1, by omega⟩
  have he : (e : ℕ) + 1 = l.length := by change l.length - 1 + 1 = l.length; omega
  obtain ⟨z, c, hη⟩ := exists_eq_mulVec_add_smul_last e he η
  rw [hη] at h ⊢
  have hc : num l ∣ c := by
    have := dvd_sub h (dvd_firstPairing_mulVec l z)
    simp only [firstPairing, dotProduct_add, add_sub_cancel_left, dotProduct_smul] at this
    rwa [show tailNums l ⬝ᵥ Pi.single e 1 = 1 from firstPairing_single_last e he, smul_eq_mul,
      mul_one] at this
  obtain ⟨k, rfl⟩ := hc
  refine ⟨z + k • ((chainMatrix l).adjugate *ᵥ Pi.single e 1), ?_⟩
  rw [mulVec_add, mulVec_smul, mulVec_mulVec, mul_adjugate, det_chainMatrix, smul_mulVec,
    one_mulVec, smul_smul, mul_comm]

/-- **Shifts from the least squares by class number.**  If the least squares along the classes
`N₀ + 2 a i` are those of a surgery, the lattice has surgery shifts along a covector of pairing
`a`. -/
theorem exists_hasShifts_of_leastSquare {l : List ℤ} (hl : ∀ b ∈ l, (2 : ℤ) ≤ b) {p : ℕ}
    (hnum : num l = (p : ℤ)) (hp : 2 ≤ p) {N₀ a : ℤ} (hN : Even (N₀ + num l + den l + 1))
    {V : ℕ → ℕ} (h : ∀ i : ℕ, i ≤ p → leastSquare l (N₀ + 2 * a * i) =
      l.length + 1 - (2 * (i : ℚ) - p) ^ 2 / p + 8 * V (min i (p - i))) :
    ∃ ν ξ₀ : Fin l.length → ℤ, HasShifts (chainMatrix l) p ν ξ₀ V ∧ firstPairing l ν = a := by
  have hne : 0 < l.length := List.length_pos_of_ne_nil fun e => by subst e; simp at hnum; omega
  let e : Fin l.length := ⟨l.length - 1, by omega⟩
  have he : (e : ℕ) + 1 = l.length := by change l.length - 1 + 1 = l.length; omega
  obtain ⟨ξ₀, hξ₀, hdvd, -⟩ := exists_covectorSquare_eq l hl N₀ hN
  obtain ⟨k₀, hk₀⟩ := hdvd
  set ν : Fin l.length → ℤ := a • Pi.single e 1 with hν
  have hfp : ∀ η ζ : Fin l.length → ℤ,
      firstPairing l (η + ζ) = firstPairing l η + firstPairing l ζ :=
    fun η ζ => dotProduct_add _ _ _
  have hfs : ∀ (c : ℤ) (η : Fin l.length → ℤ),
      firstPairing l (c • η) = c * firstPairing l η := fun c η => by
    rw [firstPairing, firstPairing, dotProduct_smul, smul_eq_mul]
  have hνa : firstPairing l ν = a := by rw [hν, hfs, firstPairing_single_last e he, mul_one]
  have hdiag : ∀ j, chainMatrix l j j = l.get j := fun j => by simp [chainMatrix]
  refine ⟨ν, ξ₀, ⟨fun j => by rw [hdiag]; exact hξ₀ j, fun i hi => ?_⟩, hνa⟩
  have hchar : IsCharCovector l (ξ₀ + (2 * (i : ℤ)) • ν) := fun j => by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_comm, mul_assoc]
    exact (hξ₀ j).add (even_two_mul _)
  have hpar : Even (N₀ + 2 * a * i + num l + den l + 1) := by
    have := hN.add (even_two_mul (a * i))
    rwa [show N₀ + num l + den l + 1 + 2 * (a * i) =
      N₀ + 2 * a * i + num l + den l + 1 by ring] at this
  have hcls : 2 * num l ∣
      firstPairing l (ξ₀ + (2 * (i : ℤ)) • ν) - (N₀ + 2 * a * i) :=
    ⟨k₀, by rw [hfp, hfs, hνa]; linear_combination hk₀⟩
  have hleast := isLeast_covectorSquare hl hpar
  rw [show ((2 * (i : ℚ) - p) ^ 2 / p - 1) / 4 - 2 * V (min i (p - i)) =
    ((l.length : ℚ) - leastSquare l (N₀ + 2 * a * i)) / 4 by rw [h i hi]; ring]
  constructor
  · obtain ⟨η, hη, hηc, hηs⟩ := hleast.1
    have hy : ∀ j, ∃ y : ℤ, η j - (ξ₀ + (2 * (i : ℤ)) • ν) j = y + y := fun j => by
      have := (hη j).sub (hchar j)
      rwa [add_sub_add_right_eq_sub] at this
    choose y hy using hy
    have hηy : η = ξ₀ + (2 * (i : ℤ)) • ν + (2 : ℤ) • y := funext fun j => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy ⊢; linarith [hy j]
    have hd : num l ∣ firstPairing l y := by
      have := dvd_sub hηc hcls
      rw [hηy, hfp, hfs 2 y, sub_sub_sub_cancel_right, add_sub_cancel_left] at this
      exact Int.dvd_of_mul_dvd_mul_left two_ne_zero this
    obtain ⟨z, rfl⟩ := exists_mulVec_eq_of_dvd_firstPairing y hd
    exact ⟨z, by rw [← hηy, ← hηs]; rfl⟩
  · rintro r ⟨z, rfl⟩
    have hle : leastSquare l (N₀ + 2 * a * i) ≤
        covectorSquare l (ξ₀ + (2 * (i : ℤ)) • ν + (2 : ℤ) • (chainMatrix l *ᵥ z)) := by
      refine hleast.2 ⟨_, fun j => ?_, ?_, rfl⟩
      · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_comm]
        exact (hchar j).add (even_two_mul _)
      · rw [hfp, hfs 2, add_sub_right_comm]
        exact dvd_add hcls (mul_dvd_mul_left 2 (dvd_firstPairing_mulVec l z))
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    exact sub_le_sub_left hle _

end FarFloer.LensSpace

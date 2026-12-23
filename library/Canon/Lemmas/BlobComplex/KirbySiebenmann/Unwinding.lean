/-
A circle direction is cut open to a disc direction.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Winding

/-!
# Cutting a circle direction open

A piecewise-linear homeomorphism of `[0, 1]^j × T^q` that is the identity near a point of one of the
circles is wound up from a homeomorphism of `[0, 1]^(j+1) × T^(q-1)`.

## Main results

* `KirbySiebenmann.exists_wind_eq`
-/

open Function Set

namespace KirbySiebenmann

variable {ι : Type*} [Finite ι] [DecidableEq ι] {S : Set ι} {i : ι}

/-- A homeomorphism that is the identity near the hyperplanes `x i = n` and moves no point far is
wound up from one with the direction `i` in the disc. -/
theorem exists_wind_eq (hi : i ∈ S) {d : (ι → ℝ) ≃ₜ (ι → ℝ)} (hd : d ∈ torusGroup S)
    (h : ∀ (x : ι → ℝ) (n : ℤ), |x i - n| ≤ 1 / 10 → d x = x)
    (h' : ∀ x : ι → ℝ, |d x i - x i| < 1 / 10) :
    ∃ (e : (ι → ℝ) ≃ₜ (ι → ℝ)) (he : e ∈ torusGroup (S \ {i})),
      wind i e (fun y => he.2.2 y i fun h => h.2 rfl) = d := by
  classical
  let A : Set (ι → ℝ) := (fun x => x i) ⁻¹' Ioo (0 : ℝ) 1
  have h0 {x : ι → ℝ} (hx : |x i| ≤ 1 / 10) : d x = x := h x 0 (by simpa using hx)
  have h1 {x : ι → ℝ} (hx : |x i - 1| ≤ 1 / 10) : d x = x := h x 1 (by simpa using hx)
  have hA (x : ι → ℝ) : d x ∈ A ↔ x ∈ A := by
    by_cases h2 : |x i| ≤ 1 / 10
    · rw [h0 h2]
    · by_cases h3 : |x i - 1| ≤ 1 / 10
      · rw [h1 h3]
      · have h4 := abs_lt.1 (h' x)
        rw [abs_le, not_and_or, not_le, not_le] at h2 h3
        show 0 < d x i ∧ d x i < 1 ↔ 0 < x i ∧ x i < 1
        constructor <;> rintro ⟨h5, h6⟩ <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
          constructor <;> linarith
  have hfr {x : ι → ℝ} (hx : x ∈ frontier A) : d x = x := by
    have := frontier_Ioo (zero_lt_one' ℝ) ▸
      (continuous_apply (A := fun _ => ℝ) i).frontier_preimage_subset (Ioo 0 1) hx
    rcases this with h2 | h2
    · exact h0 (by simp [show x i = 0 from h2])
    · exact h1 (by simp [show x i = 1 from h2])
  let e : (ι → ℝ) ≃ₜ (ι → ℝ) :=
    { toFun := A.piecewise d id
      invFun := A.piecewise d.symm id
      left_inv x := by
        by_cases hx : x ∈ A
        · simp [hx, hA]
        · simp [hx]
      right_inv x := by
        have := hA (d.symm x)
        rw [d.apply_symm_apply] at this
        by_cases hx : x ∈ A
        · simp [hx, this.1 hx]
        · simp [hx]
      continuous_toFun := d.continuous.piecewise (fun x => hfr) continuous_id
      continuous_invFun := d.symm.continuous.piecewise
        (fun x hx => d.symm_apply_eq.2 (hfr hx).symm) continuous_id }
  have heA {x : ι → ℝ} (hx : x ∈ A) : e x = d x := piecewise_eq_of_mem _ _ _ hx
  have he' {x : ι → ℝ} (hx : x ∉ A) : e x = x := piecewise_eq_of_notMem _ _ _ hx
  have he : e ∈ torusGroup (S \ {i}) := by
    refine ⟨fun x => ?_, fun v x hv => ?_, fun x j hj hx => ?_⟩
    · refine isAffineSelectionAt_of_eventually_exists (κ := Bool)
        (g := fun b => if b then d else (1 : (ι → ℝ) ≃ₜ (ι → ℝ))) ?_ (.of_forall fun y => ?_)
      · rintro (_ | _)
        · exact (one_mem (torusGroup S)).1 x
        · exact hd.1 x
      · by_cases hy : y ∈ A
        · exact ⟨true, heA hy⟩
        · exact ⟨false, he' hy⟩
    · have hvi : v i = 0 := hv i fun h => h.2 rfl
      have hx : x + (fun i => (v i : ℝ)) ∈ A ↔ x ∈ A := by simp [A, hvi]
      by_cases h2 : x ∈ A
      · rw [heA h2, heA (hx.2 h2), hd.2.1 v x fun j hj => hv j fun h => hj h.1]
      · rw [he' h2, he' (mt hx.1 h2)]
    · by_cases h2 : x ∈ A
      · rw [heA h2, hd.2.2 x j (fun h3 => hj ⟨h3, fun h4 => hx (h4 ▸ h2)⟩) hx]
      · exact he' h2
  refine ⟨e, he, Homeomorph.ext fun x => ?_⟩
  obtain ⟨y, hy, n, rfl⟩ := exists_eq_add_single i x
  have h2 : (Pi.single i (n : ℝ) : ι → ℝ) = fun j => ((Pi.single i n : ι → ℤ) j : ℝ) :=
    funext fun j => by by_cases hj : j = i <;> simp [hj]
  refine (windMap_add_single (fun y => he.2.2 y i fun h => h.2 rfl) hy n).trans ?_
  rw [h2, hd.2.1 _ _ fun j hj => by simp [(ne_of_mem_of_not_mem hi hj).symm]]
  congr 1
  by_cases h3 : y ∈ A
  · exact heA h3
  · rw [he' h3]
    rcases hy.1.eq_or_lt with h4 | h4
    · exact (h0 (by simp [← h4])).symm
    · exact (h1 (by simp [hy.2.eq_of_not_lt fun h5 => h3 ⟨h4, h5⟩])).symm

end KirbySiebenmann

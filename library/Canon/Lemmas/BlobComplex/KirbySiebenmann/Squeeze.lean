/-
Squeezing a homeomorphism of a disc times a torus.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Isotopic
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Winding
import Canon.Lemmas.PL.SelectionAlgebra

/-!
# Squeezing

A piecewise-linear homeomorphism of a disc times a torus is isotopic to the same homeomorphism on a
smaller disc.  The isotopy stretches a half-line farther and farther.

## Main definitions

* `KirbySiebenmann.dilate`, `KirbySiebenmann.contract`: the stretching of a half-line up to a
  distance, and its inverse.

## Main results

* `KirbySiebenmann.isIsotopic_squeeze`: a homeomorphism is isotopic to the squeezed one.
-/

open Function Set Topology Filter PL

namespace KirbySiebenmann

/-- The stretching of the half-line by the factor `c`, stopped when a point has moved by `s`. -/
noncomputable def dilate (c s r : ℝ) : ℝ := max r (min (c * r) (r + s))

/-- The inverse of `dilate`. -/
noncomputable def contract (c s r : ℝ) : ℝ := min r (max (r / c) (r - s))

/-- The squeezing undoes the stretching. -/
theorem contract_dilate {c s : ℝ} (hc : 1 ≤ c) (hs : 0 ≤ s) (r : ℝ) :
    contract c s (dilate c s r) = r := by
  have hc0 : 0 < c := by linarith
  rcases le_total r 0 with hr | hr
  · have h1 : c * r ≤ r := by nlinarith
    have h2 : r ≤ r / c := by rw [le_div_iff₀ hc0]; linarith
    rw [dilate, max_eq_left (min_le_of_left_le h1), contract, min_eq_left (le_max_of_le_left h2)]
  · have h1 : r ≤ c * r := by nlinarith
    rw [dilate, max_eq_right (le_min h1 (by linarith)), contract]
    rcases le_total (c * r) (r + s) with h | h
    · rw [min_eq_left h, mul_div_cancel_left₀ _ hc0.ne', max_eq_left (by linarith), min_eq_right h1]
    · rw [min_eq_right h, add_sub_cancel_right, max_eq_right (by rwa [div_le_iff₀' hc0]),
        min_eq_right (by linarith)]

/-- The stretching undoes the squeezing. -/
theorem dilate_contract {c s : ℝ} (hc : 1 ≤ c) (hs : 0 ≤ s) (r : ℝ) :
    dilate c s (contract c s r) = r := by
  have hc0 : 0 < c := by linarith
  rcases le_total r 0 with hr | hr
  · have h1 : c * r ≤ r := by nlinarith
    have h2 : r ≤ r / c := by rw [le_div_iff₀ hc0]; linarith
    rw [contract, min_eq_left (le_max_of_le_left h2), dilate, max_eq_left (min_le_of_left_le h1)]
  · have h1 : r / c ≤ r := by rw [div_le_iff₀ hc0]; nlinarith
    rw [contract, min_eq_right (max_le h1 (by linarith)), dilate]
    rcases le_total (r / c) (r - s) with h | h
    · rw [max_eq_right h, sub_add_cancel, min_eq_right (by rwa [← div_le_iff₀' hc0]),
        max_eq_right (by linarith)]
    · rw [max_eq_left h, mul_div_cancel₀ _ hc0.ne', min_eq_left (by linarith), max_eq_right h1]

variable {ι : Type*} [DecidableEq ι]

/-- The direction `i` is stretched. -/
noncomputable def dilateHomeo (i : ι) {c s : ℝ} (hc : 1 ≤ c) (hs : 0 ≤ s) : (ι → ℝ) ≃ₜ (ι → ℝ) where
  toFun x := update x i (dilate c s (x i))
  invFun x := update x i (contract c s (x i))
  left_inv x := by simp [contract_dilate hc hs]
  right_inv x := by simp [dilate_contract hc hs]
  continuous_toFun := continuous_id.update i (by unfold dilate; fun_prop)
  continuous_invFun := continuous_id.update i (by unfold contract; fun_prop)

variable [Finite ι] {T : Set ι} {i : ι}

/-- A piecewise-linear map stays so if one coordinate is replaced. -/
theorem isAffineSelectionAt_update {X V : Type*} [TopologicalSpace X] [AddCommGroup V] [Module ℝ V]
    {κ : X → V} {f : X → ι → ℝ} {g : X → ℝ} {x : X} (hf : IsAffineSelectionAt κ f x)
    (hg : IsAffineSelectionAt κ g x) : IsAffineSelectionAt κ (fun y => update (f y) i (g y)) x :=
  .pi fun j => by
    by_cases hj : j = i
    · subst hj
      simpa using hg
    · simpa [hj] using hf.apply j

/-- **Squeezing.**  A homeomorphism of a disc times a torus is isotopic to the same homeomorphism
on a smaller disc. -/
theorem isIsotopic_squeeze (hi : i ∉ T) {f : (ι → ℝ) ≃ₜ (ι → ℝ)} (hf : f ∈ torusGroup T) {c : ℝˣ}
    (hc : 1 ≤ (c : ℝ)) : IsIsotopic T f (toCover (Pi.mulSingle i c) f) := by
  let σ (t : ℝ) : ℝ := max 0 (min t 1) * (c - 1)
  have hσ (t : ℝ) : 0 ≤ σ t := mul_nonneg (le_max_left _ _) (by linarith)
  let k (t : ℝ) := dilateHomeo i hc (hσ t)
  have hσc : Continuous fun p : ℝ × (ι → ℝ) => σ p.1 := by fun_prop
  have hσa (p : ℝ × (ι → ℝ)) : IsAffineSelectionAt id (fun p : ℝ × (ι → ℝ) => σ p.1) p :=
    ((isAffineSelectionAt_const 0).max ((isAffineSelectionAt_affine (ι := id)
      (AffineMap.fst : ℝ × (ι → ℝ) →ᵃ[ℝ] ℝ)).min (isAffineSelectionAt_const 1))).mul_const _
  let F (p : ℝ × (ι → ℝ)) : ι → ℝ := (k p.1).symm (f (k p.1 p.2))
  have hk : Continuous fun p : ℝ × (ι → ℝ) => k p.1 p.2 :=
    continuous_snd.update i (by unfold dilate; fun_prop)
  have hk' : Continuous fun p : ℝ × (ι → ℝ) => (k p.1).symm p.2 :=
    continuous_snd.update i (by unfold contract; fun_prop)
  have hF (p : ℝ × (ι → ℝ)) : IsAffineSelectionAt id F p := by
    have h1 : IsAffineSelectionAt id (fun p : ℝ × (ι → ℝ) => p.2) p :=
      isAffineSelectionAt_affine (ι := id) (AffineMap.snd : ℝ × (ι → ℝ) →ᵃ[ℝ] ι → ℝ)
    have h2 : IsAffineSelectionAt id (fun p : ℝ × (ι → ℝ) => k p.1 p.2) p :=
      isAffineSelectionAt_update h1 ((h1.apply i).max (((h1.apply i).const_mul _).min
        ((h1.apply i).add (hσa p))))
    have h3 : IsAffineSelectionAt id (fun p : ℝ × (ι → ℝ) => f (k p.1 p.2)) p :=
      (hf.1 _).comp h2 hk.continuousAt
    refine isAffineSelectionAt_update h3 ?_
    simp only [contract, div_eq_mul_inv]
    exact (h3.apply i).min (((h3.apply i).mul_const _).max ((h3.apply i).sub (hσa p)))
  have hmem (t : ℝ) : (k t)⁻¹ * f * k t ∈ torusGroup T := by
    refine ⟨fun x => ?_, fun v x hv => ?_, fun x j hj hx => ?_⟩
    · exact (hF (t, x)).comp (f' := fun x => (t, x)) ((isAffineSelectionAt_const t).prodMk
        (isAffineSelectionAt_affine (.id ℝ _))) (by fun_prop)
    · have h (φ : ℝ → ℝ) (x : ι → ℝ) : update (x + fun j => (v j : ℝ)) i
          (φ ((x + fun j => (v j : ℝ)) i)) = update x i (φ (x i)) + fun j => (v j : ℝ) := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp [hv j hi]
        · simp [hj]
      change (k t).symm (f (k t _)) = (k t).symm (f (k t x)) + _
      rw [show k t _ = k t x + _ from h (dilate c (σ t)) x, hf.2.1 v _ hv]
      exact h (contract c (σ t)) _
    · refine (k t).symm_apply_eq.2 (hf.2.2 _ j hj ?_)
      by_cases hji : j = i
      · subst hji
        intro h
        have h1 : k t x j = dilate c (σ t) (x j) := by simp [k, dilateHomeo]
        replace h : dilate c (σ t) (x j) ∈ Ioo (0 : ℝ) 1 := h1 ▸ h
        refine hx ⟨lt_of_not_ge fun h0 => h.1.not_ge ?_, (le_max_left _ _).trans_lt h.2⟩
        exact max_le h0 ((min_le_left _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) h0))
      · simpa [k, dilateHomeo, hji] using hx
  refine isIsotopic_iff.2 ⟨F, hk'.comp (continuous_fst.prodMk (f.continuous.comp hk)), hF,
    fun t => ⟨_, hmem t, fun _ => rfl⟩, fun x => ?_, fun x => ?_⟩
  · have h0 : σ 0 = 0 := by simp [σ]
    have h1 (x : ι → ℝ) : k 0 x = x := by
      change update x i (dilate c (σ 0) (x i)) = x
      rw [h0, dilate, add_zero, max_eq_left (min_le_right _ _), update_eq_self]
    change (k 0).symm (f (k 0 x)) = f x
    rw [(k 0).symm_apply_eq, h1, h1]
  · have h1 : σ 1 = c - 1 := by simp [σ]
    have hT : toCover (Pi.mulSingle i c) f ∈ torusGroup T := toCover_mem ⟨fun j hj => ⟨1, by
      simp [Pi.mulSingle_eq_of_ne (ne_of_mem_of_not_mem hj hi)]⟩, fun j _ => by
        by_cases hj : j = i
        · subst hj
          simpa using hc
        · simp [hj]⟩ hf
    by_cases hx : x i ∈ Ioo (0 : ℝ) 1
    · have h2 : k 1 x = stretch (Pi.mulSingle i c) x := by
        change update x i (dilate c (σ 1) (x i)) = _
        have : dilate c (σ 1) (x i) = c * x i := by
          rw [h1, dilate, min_eq_left (by nlinarith [hx.2]), max_eq_right (by nlinarith [hx.1])]
        ext j
        by_cases hj : j = i
        · subst hj
          simp [this]
        · simp [hj]
      have h3 : f (k 1 x) i ∈ Icc (0 : ℝ) c := by
        by_cases h : k 1 x i ∈ Ioo (0 : ℝ) 1
        · exact Icc_subset_Icc_right hc
            (apply_mem_Icc (fun y => hf.2.2 y i hi) (Ioo_subset_Icc_self h))
        · rw [hf.2.2 _ i hi h, h2]
          simp only [stretch_apply, Pi.mulSingle_eq_same]
          exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
      have hc0 : (0 : ℝ) < c := by linarith
      have h4 : contract c (σ 1) (f (k 1 x) i) = (c : ℝ)⁻¹ * f (k 1 x) i := by
        rw [h1, contract, max_eq_left, min_eq_right, div_eq_inv_mul]
        · rw [div_le_iff₀ hc0]
          nlinarith [h3.1]
        · rw [le_div_iff₀ hc0]
          nlinarith [h3.2]
      change update (f (k 1 x)) i (contract c (σ 1) (f (k 1 x) i)) = _
      rw [h4, toCover_apply, h2]
      ext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    · exact ((hmem 1).2.2 x i hi hx).trans (hT.2.2 x i hi hx).symm

end KirbySiebenmann

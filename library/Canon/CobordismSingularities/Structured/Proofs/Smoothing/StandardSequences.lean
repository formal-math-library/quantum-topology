import Canon.CobordismSingularities.Structured.Proofs.Smoothing.StandardCoords

/-!
# The coordinates of strata on sequences

In `ℝ^N`, read among the sequences, the moves of a radial coordinate of the standard coordinates
of strata change one entry, the projections keep the entries of a stratum, and the doubles of the
strata of the fibres are symmetric in the radial entries.

## Main results

* `extendZero_slide`, `extendZero_flip`, `extendZero_proj`: the operations on sequences.
* `update_neg_mem_doublePoints`: the doubles are symmetric.
-/

open Set Filter HigherBord
open scoped Classical

namespace CobordismSingularities.StrataSmoothing

variable {N k : ℕ} {T : Set ℕ} (hk : k ≤ N) (hT : ∀ p ∈ T, k ≤ p)

/-- A radial coordinate is an entry. -/
theorem extendZero_radialCoord (i : Fin k) (v : Fin N → ℝ) :
    extendZero N v (radialCoord k i) = v (radialIndex hk i) :=
  dif_pos (radialIndex hk i).isLt

/-- The radial coordinates of the standard coordinates. -/
theorem standardCoords_radial (i : Fin k) (v : Fin N → ℝ) :
    (standardCoords hk T hT).radial i v = v (radialIndex hk i) := by
  show dotForm N (Pi.single (radialIndex hk i) 1) v = _
  rw [dotForm_apply, Finset.sum_eq_single (radialIndex hk i) (fun p _ hp ↦ by simp [hp])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- A move of a radial coordinate changes one entry. -/
theorem extendZero_slide (i : Fin k) (a : ℝ) (v : Fin N → ℝ) :
    extendZero N ((standardCoords hk T hT).slide i a v) =
      Function.update (extendZero N v) (radialCoord k i) a := by
  have hdir : (standardCoords hk T hT).dir i = Pi.single (radialIndex hk i) 1 := rfl
  funext p
  rw [StrataCoords.slide, hdir, standardCoords_radial]
  by_cases hp : p = radialCoord k i
  · subst hp
    rw [extendZero_radialCoord hk, Function.update_self]
    simp
  · rw [Function.update_of_ne hp]
    unfold extendZero
    split_ifs with h
    · have : (⟨p, h⟩ : Fin N) ≠ radialIndex hk i := fun he ↦ hp (congrArg Fin.val he)
      simp [this]
    · rfl

/-- A reflection changes the sign of one entry. -/
theorem extendZero_flip (i : Fin k) (v : Fin N → ℝ) :
    extendZero N ((standardCoords hk T hT).flip i v) =
      Function.update (extendZero N v) (radialCoord k i)
        (-(extendZero N v (radialCoord k i))) := by
  rw [← extendZero_slide hk hT, extendZero_radialCoord hk, StrataCoords.flip_apply,
    StrataCoords.slide, standardCoords_radial]
  congr 1
  module

/-- The projection to a stratum keeps its entries. -/
theorem extendZero_proj (j : Fin (k + 1)) {v : Fin N → ℝ}
    (hv : ∀ p ∈ T, extendZero N v p = 0) :
    extendZero N ((standardCoords hk T hT).proj j v) =
      (stratumCoords k (j : ℕ)).indicator (extendZero N v) := by
  have hproj : (standardCoords hk T hT).proj = coordinateProjections N k T := rfl
  funext p
  rw [hproj]
  by_cases hpN : p < N
  · have h1 : ∀ w : Fin N → ℝ, extendZero N w p = w ⟨p, hpN⟩ := fun w ↦ dif_pos hpN
    rw [h1, coordinateProjections_apply, indicator_apply, h1]
    by_cases hp : p ∈ stratumCoords k (j : ℕ)
    · by_cases hpT : p ∈ T
      · have h0 := hv p hpT
        rw [h1] at h0
        simp [hp, hpT, h0]
      · simp [hp, hpT]
    · simp [hp]
  · have h1 : ∀ w : Fin N → ℝ, extendZero N w p = 0 := fun w ↦ dif_neg hpN
    rw [h1, indicator_apply, h1, ite_self]

/-- A vector in the coordinates of a stratum is fixed by its projection. -/
theorem proj_eq_self (j : Fin (k + 1)) {v : Fin N → ℝ}
    (hv : ∀ p, p ∉ stratumCoords k (j : ℕ) \ T → extendZero N v p = 0) :
    (standardCoords hk T hT).proj j v = v := by
  funext p
  show coordinateProjections N k T j v p = v p
  rw [coordinateProjections_apply]
  split_ifs with h
  · rfl
  · have := hv p h
    unfold extendZero at this
    rw [dif_pos p.isLt] at this
    exact this.symm

/-- A vector fixed by the projection of a stratum vanishes off its coordinates. -/
theorem extendZero_eq_zero_of_proj_eq_self (j : Fin (k + 1)) {v : Fin N → ℝ}
    (hv : (standardCoords hk T hT).proj j v = v) {p : ℕ}
    (hp : p ∉ stratumCoords k (j : ℕ) \ T) : extendZero N v p = 0 := by
  unfold extendZero
  split_ifs with h
  · rw [← hv]
    show coordinateProjections N k T j v ⟨p, h⟩ = 0
    rw [coordinateProjections_apply, if_neg hp]
  · rfl

omit hk in
/-- The radial entries of a stratum. -/
theorem exists_radialCoord_eq {j : Fin (k + 1)} {p : ℕ} (hp : p < k - (j : ℕ)) :
    ∃ i : Fin k, j ≤ i.castSucc ∧ radialCoord k i = p := by
  refine ⟨⟨k - 1 - p, by omega⟩, ?_, ?_⟩
  · rw [Fin.le_def, Fin.val_castSucc]
    show (j : ℕ) ≤ k - 1 - p
    omega
  · unfold radialCoord
    show k - (k - 1 - p + 1) = p
    omega

omit hk in
/-- A radial coordinate of a stratum is below the length of its corners. -/
theorem radialCoord_lt {j : Fin (k + 1)} {i : Fin k} (hji : j ≤ i.castSucc) :
    radialCoord k i < k - (j : ℕ) := by
  rw [Fin.le_def, Fin.val_castSucc] at hji
  unfold radialCoord
  have := i.isLt
  omega

variable {n : ℕ} (X : StructuredSingularityDatum n (k + 1))

omit hk in
/-- The doubles are symmetric in the radial entries. -/
theorem update_neg_mem_doublePoints {j : Fin (k + 1)} {x : X.topBundle.Base} {e : ℕ → ℝ}
    {p : ℕ} (hp : p < k - (j : ℕ)) (he : e ∈ doublePoints X j x) :
    Function.update e p (-(e p)) ∈ doublePoints X j x := by
  have hf : foldSeq (k - (j : ℕ)) (Function.update e p (-(e p))) = foldSeq (k - (j : ℕ)) e := by
    funext q
    by_cases hq : q = p
    · subst hq
      simp [foldSeq, hp]
    · simp [foldSeq, hq]
  show (x, (foldSeq (k - (j : ℕ)) (Function.update e p (-(e p))), (0 : ℕ → ℝ))) ∈
    X.toStructuredShape.linkVectors (Fin.last k) j
  rw [hf]
  exact he

end CobordismSingularities.StrataSmoothing

import Canon.CobordismSingularities.Structured.Proofs.Extend.LinkFamily.Coords
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.Move

/-!
# The coordinates of strata in `ℝ^N`

In length `k` the radial coordinates and the body coordinates outside a set `T`, with the standard
scalar product, are coordinates of strata.

## Main definitions

* `CobordismSingularities.StrataSmoothing.standardCoords`
-/

open Set Finset

namespace CobordismSingularities.StrataSmoothing

variable {N k : ℕ} {T : Set ℕ}

open scoped Classical in
/-- The projection to the coordinates of a stratum, coordinate by coordinate. -/
theorem coordinateProjections_apply (j : Fin (k + 1)) (v : Fin N → ℝ) (p : Fin N) :
    coordinateProjections N k T j v p =
      if (p : ℕ) ∈ stratumCoords k (j : ℕ) \ T then v p else 0 := by
  simp only [coordinateProjections, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

/-- The standard scalar product of `ℝ^N`. -/
noncomputable def dotForm (N : ℕ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ p : Fin N, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) p).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) p)

/-- The standard scalar product is the sum of the products of the coordinates. -/
theorem dotForm_apply (u v : Fin N → ℝ) : dotForm N u v = ∑ p, u p * v p := by
  simp [dotForm]

/-- The radial coordinate of codimension `i + 1` is one of the strata of codimension at most
`i`. -/
theorem radialCoord_mem_stratumCoords_iff {i j : ℕ} (hi : i < k) (hj : j ≤ k) :
    radialCoord k i ∈ stratumCoords k j ↔ j ≤ i := by
  unfold radialCoord
  constructor
  · rintro (hp | ⟨hp, -⟩) <;> omega
  · exact fun h ↦ Or.inl (by omega)

/-- The position of a radial coordinate in `ℝ^N`. -/
def radialIndex (hk : k ≤ N) (i : Fin k) : Fin N :=
  ⟨radialCoord k (i : ℕ), by unfold radialCoord; omega⟩

open scoped Classical in
/-- The coordinates of strata in `ℝ^N`, leaving out the body coordinates in `T`. -/
noncomputable def standardCoords (hk : k ≤ N) (T : Set ℕ) (hT : ∀ p ∈ T, k ≤ p) :
    StrataCoords (Fin N → ℝ) k where
  form := dotForm N
  form_pos v hv := by
    rw [dotForm_apply]
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hv
    exact Finset.sum_pos' (fun q _ ↦ mul_self_nonneg _)
      ⟨p, Finset.mem_univ _, mul_self_pos.2 hp⟩
  form_symm u v := by
    simp only [dotForm_apply, mul_comm]
  proj := coordinateProjections N k T
  dir i := Pi.single (radialIndex hk i) 1
  proj_comp {j i} hji := by
    have h := Extend.stratumCoords_anti (k := k) (show (j : ℕ) ≤ i from hji)
    constructor <;> ext v p <;>
      simp only [ContinuousLinearMap.comp_apply, coordinateProjections_apply]
    · by_cases h1 : (p : ℕ) ∈ stratumCoords k (i : ℕ) \ T
      · simp [h h1.1, h1.2]
      · simp only [if_neg h1]
    · by_cases h1 : (p : ℕ) ∈ stratumCoords k (i : ℕ) \ T
      · simp [h h1.1, h1.2]
      · simp only [if_neg h1, ite_self]
  proj_symm j u v := by
    simp only [dotForm_apply, coordinateProjections_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp
  form_dir i i' := by
    have hinj : radialIndex hk i = radialIndex hk i' ↔ i = i' := by
      refine ⟨fun h ↦ ?_, congrArg _⟩
      have h' : k - ((i : ℕ) + 1) = k - ((i' : ℕ) + 1) := congrArg Fin.val h
      exact Fin.ext (by omega)
    rw [dotForm_apply]
    simp [Pi.single_apply, hinj, eq_comm]
  proj_dir j i := by
    have hr := radialCoord_mem_stratumCoords_iff (k := k) i.isLt j.is_le
    have hT' : radialCoord k (i : ℕ) ∉ T := fun h ↦ by
      have := hT _ h
      unfold radialCoord at this
      omega
    ext p
    rw [coordinateProjections_apply]
    by_cases hp : p = radialIndex hk i
    · subst hp
      by_cases hji : j ≤ i.castSucc
      · rw [if_pos hji, if_pos ⟨hr.2 hji, hT'⟩]
      · rw [if_neg hji, if_neg fun h ↦ hji (hr.1 h.1)]
        rfl
    · split_ifs <;> simp [hp]

end CobordismSingularities.StrataSmoothing

/-
The rotation of Euclidean space about a coordinate plane of codimension two, and the homology of
an infinite cyclic covering of the complement of a locally flat set of codimension two near
that set.
-/
import Canon.Lemmas.CyclicCover.GermRotation
import Canon.TopManifold.Submanifold
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The homology germ of a cyclic covering along a locally flat set of codimension two

`CyclicCovering.coordRotation i j` is the rotation of `ℝⁿ` by the angle `2πt` in the plane of
the coordinates `i` and `j`, as a homotopy from the identity to itself.  It fixes the points
whose coordinates `i` and `j` vanish, preserves the complement of the set of these points and
preserves the distance to each of them, so that the metric neighbourhoods of a set of such
points are invariant.

Let `Z` be a compact set of a Hausdorff space `M` with a chart at each of its points that
carries `Z` to the coordinate plane on which the last two coordinates vanish, and let
`p : E → Zᶜ` be a quotient covering map by the integers such that the rotation loops of these
charts near `Z` lift to paths from `a` to `1 +ᵥ a` or to `-1 +ᵥ a` (the meridians of `Z` have
monodromy a generator of the deck group).  Then a power of `t - 1`, `t` the deck
transformation, kills the homology of `E` near `Z`
(`CyclicCovering.exists_isShiftNilpotentNear_of_flat`).
-/

open unitInterval

namespace CyclicCovering

section Rotation

variable {n : ℕ}

/-- The rotation of `ℝⁿ` in the plane of the coordinates `i` and `j`, as a homotopy: at time
`t` the coordinates `(vᵢ, vⱼ)` of a vector are turned by the angle `2πt`, and its other
coordinates are kept. -/
noncomputable def coordRotation (i j : Fin n) :
    C(I × EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)) where
  toFun tv := WithLp.toLp 2 fun l =>
    if l = i then
      Real.cos (2 * Real.pi * tv.1) * tv.2 i - Real.sin (2 * Real.pi * tv.1) * tv.2 j
    else if l = j then
      Real.sin (2 * Real.pi * tv.1) * tv.2 i + Real.cos (2 * Real.pi * tv.1) * tv.2 j
    else tv.2 l
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_)
    split_ifs <;> fun_prop

variable {i j : Fin n}

/-- The coordinate `i` of a rotated vector. -/
theorem coordRotation_apply_left (i j : Fin n) (t : I) (v : EuclideanSpace ℝ (Fin n)) :
    coordRotation i j (t, v) i =
      Real.cos (2 * Real.pi * t) * v i - Real.sin (2 * Real.pi * t) * v j :=
  if_pos rfl

/-- The coordinate `j` of a rotated vector. -/
theorem coordRotation_apply_right (hij : i ≠ j) (t : I) (v : EuclideanSpace ℝ (Fin n)) :
    coordRotation i j (t, v) j =
      Real.sin (2 * Real.pi * t) * v i + Real.cos (2 * Real.pi * t) * v j :=
  (if_neg hij.symm).trans (if_pos rfl)

/-- The rotation keeps the coordinates other than `i` and `j`. -/
theorem coordRotation_apply_of_ne {l : Fin n} (hi : l ≠ i) (hj : l ≠ j) (t : I)
    (v : EuclideanSpace ℝ (Fin n)) : coordRotation i j (t, v) l = v l :=
  (if_neg hi).trans (if_neg hj)

/-- The rotation starts at the identity. -/
theorem coordRotation_zero (hij : i ≠ j) (v : EuclideanSpace ℝ (Fin n)) :
    coordRotation i j (0, v) = v := by
  ext l
  by_cases hi : l = i
  · subst hi
    simp [coordRotation_apply_left]
  · by_cases hj : l = j
    · subst hj
      simp [coordRotation_apply_right hij]
    · exact coordRotation_apply_of_ne hi hj 0 v

/-- The rotation preserves the square of the distance to the plane on which the coordinates `i`
and `j` vanish. -/
theorem coordRotation_sq_add_sq (hij : i ≠ j) (t : I) (v : EuclideanSpace ℝ (Fin n)) :
    coordRotation i j (t, v) i ^ 2 + coordRotation i j (t, v) j ^ 2 = v i ^ 2 + v j ^ 2 := by
  rw [coordRotation_apply_left, coordRotation_apply_right hij]
  have h := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  linear_combination (v i ^ 2 + v j ^ 2) * h

/-- The rotation preserves the complement of the plane on which the coordinates `i` and `j`
vanish. -/
theorem coordRotation_apply_eq_zero_iff (hij : i ≠ j) (t : I) (v : EuclideanSpace ℝ (Fin n)) :
    coordRotation i j (t, v) i = 0 ∧ coordRotation i j (t, v) j = 0 ↔ v i = 0 ∧ v j = 0 := by
  have h := coordRotation_sq_add_sq hij t v
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂] at h
    constructor <;> nlinarith [sq_nonneg (v i), sq_nonneg (v j)]
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂] at h
    constructor <;>
      nlinarith [sq_nonneg (coordRotation i j (t, v) i), sq_nonneg (coordRotation i j (t, v) j)]

/-- The rotation preserves the distance to each point whose coordinates `i` and `j` vanish. -/
theorem dist_coordRotation (hij : i ≠ j) (t : I) (v : EuclideanSpace ℝ (Fin n))
    {c : EuclideanSpace ℝ (Fin n)} (hci : c i = 0) (hcj : c j = 0) :
    dist (coordRotation i j (t, v)) c = dist v c := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj,
    ← Finset.add_sum_erase (a := i) _ _ (Finset.mem_univ i), ← Finset.add_sum_erase (a := j) _ _ hj,
    ← add_assoc, ← add_assoc, hci, hcj]
  simp only [dist_zero_right, Real.norm_eq_abs, sq_abs]
  rw [coordRotation_sq_add_sq hij]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [coordRotation_apply_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl))
    (Finset.ne_of_mem_erase hl)]

/-- The metric neighbourhoods of a set of points whose coordinates `i` and `j` vanish are
invariant under the rotation. -/
theorem coordRotation_mem_thickening (hij : i ≠ j) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : ∀ c ∈ C, c i = 0 ∧ c j = 0) (r : ℝ) (t : I) {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ Metric.thickening r C) : coordRotation i j (t, v) ∈ Metric.thickening r C := by
  rw [Metric.mem_thickening_iff] at hv ⊢
  obtain ⟨c, hc, hvc⟩ := hv
  exact ⟨c, hc, by rwa [dist_coordRotation hij t v (hC c hc).1 (hC c hc).2]⟩

end Rotation

section Flat

variable {E : Type} [TopologicalSpace E] [AddAction ℤ E] {M : Type} [TopologicalSpace M]
  {Z : Set M} {p : E → ↥Zᶜ} {n : ℕ}

/-- For `2 ≤ n` the coordinate plane of codimension two of `ℝⁿ` consists of the vectors whose
last two coordinates vanish. -/
theorem mem_coordPlane_sub_two_iff (hn : 2 ≤ n) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ TopManifold.coordPlane n (n - 2) ↔
      y ⟨n - 2, by omega⟩ = 0 ∧ y ⟨n - 1, by omega⟩ = 0 := by
  constructor
  · intro h
    exact ⟨h _ le_rfl, h _ (Nat.sub_le_sub_left (by norm_num) n)⟩
  · rintro ⟨h₁, h₂⟩ l hl
    have hl' : (l : ℕ) = n - 2 ∨ (l : ℕ) = n - 1 := by
      have := l.2
      omega
    rcases hl' with h | h
    · rwa [show l = ⟨n - 2, by omega⟩ from Fin.ext h]
    · rwa [show l = ⟨n - 1, by omega⟩ from Fin.ext h]

/-- **The homology of an infinite cyclic covering near a locally flat set of codimension two is
killed by a power of `t - 1`.**  Let `Z` be a compact set of a Hausdorff space `M` and let
`p : E → Zᶜ` be a quotient covering map by the integers, with deck transformation
`t : y ↦ 1 +ᵥ y`.  Suppose that every point `x` of `Z` has a chart `Φ` with values in `ℝⁿ`,
`2 ≤ n`, that carries `Z` onto the plane on which the last two coordinates vanish, and an open
set `T` containing `Φ x` such that the meridians of the chart in `T` have monodromy a generator:
for a point `a` of `E` over the chart whose image lies in `T`, every lift starting at `a` of the
loop obtained by rotating `Φ (p a)` in the last two coordinates ends at `1 +ᵥ a` or at
`-1 +ᵥ a`.

Then there is `m` such that every open neighbourhood `N` of `Z` contains an open neighbourhood
`N'` of `Z` for which `(t - 1) ^ m` kills the image of the homology of the part of `E` over
`N' \ Z` in the homology of the part over `N \ Z`, in every degree. -/
theorem exists_isShiftNilpotentNear_of_flat [T2Space M] (hp : IsAddQuotientCoveringMap p ℤ)
    (hn : 2 ≤ n) (hZ : IsCompact Z)
    (hflat : ∀ x ∈ Z, ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ Φ.source ∧
      Φ '' (Φ.source ∩ Z) = Φ.target ∩ TopManifold.coordPlane n (n - 2) ∧
      ∃ T : Set (EuclideanSpace ℝ (Fin n)), IsOpen T ∧ Φ x ∈ T ∧
        ∀ a : E, ((p a : ↥Zᶜ) : M) ∈ Φ.source → Φ (p a) ∈ T → ∀ γ : C(I, E), γ 0 = a →
          (∀ t, ((p (γ t) : ↥Zᶜ) : M) =
            Φ.symm (coordRotation ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ (t, Φ (p a)))) →
          γ 1 = (1 : ℤ) +ᵥ a ∨ γ 1 = (-1 : ℤ) +ᵥ a) :
    ∃ m : ℕ, IsShiftNilpotentNear hp (Subtype.val : ↥Zᶜ → M) Z m := by
  refine exists_isShiftNilpotentNear_of_forall_exists_isOpen hp continuous_subtype_val hZ
    fun x hx => ?_
  obtain ⟨Φ, hxs, hΦZ, T, hT, hxT, hmono⟩ := hflat x hx
  refine ⟨Φ.source ∩ Φ ⁻¹' T, Φ.isOpen_inter_preimage hT, ⟨hxs, hxT⟩, fun L hLP hLZ hLc => ?_⟩
  have hij : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h => by
    have := congrArg Fin.val h
    simp only at this
    omega
  refine isShiftNilpotentNear_one_of_rotation hp Φ (TopManifold.coordPlane n (n - 2)) ?_
    (coordRotation _ _) (coordRotation_zero hij) ?_ hT ?_ hmono hLc hLZ (fun y hy => (hLP hy).1) ?_
  · -- the chart carries `Z` to the coordinate plane
    intro y hy
    constructor
    · intro hyZ
      have h : Φ y ∈ Φ '' (Φ.source ∩ Z) := ⟨y, ⟨hy, hyZ⟩, rfl⟩
      rw [hΦZ] at h
      exact h.2
    · intro hyP
      have h : Φ y ∈ Φ.target ∩ TopManifold.coordPlane n (n - 2) := ⟨Φ.map_source hy, hyP⟩
      rw [← hΦZ] at h
      obtain ⟨y', ⟨hy's, hy'Z⟩, he⟩ := h
      rwa [← Φ.injOn hy's hy he]
  · -- the rotation preserves the complement of the plane
    intro t v hv h
    rw [mem_coordPlane_sub_two_iff hn] at hv h
    exact hv ((coordRotation_apply_eq_zero_iff hij t v).1 h)
  · -- the metric neighbourhoods of a compact subset of the plane are invariant and cofinal
    intro C hC hCP _ G hG hCG
    obtain ⟨δ, hδ, hsub⟩ := hC.exists_thickening_subset_open hG hCG
    exact ⟨Metric.thickening δ C, Metric.isOpen_thickening, Metric.self_subset_thickening hδ C,
      hsub, fun t v hv => coordRotation_mem_thickening hij
        (fun c hc => (mem_coordPlane_sub_two_iff hn c).1 (hCP hc)) δ t hv⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hLP hy).2

end Flat

end CyclicCovering

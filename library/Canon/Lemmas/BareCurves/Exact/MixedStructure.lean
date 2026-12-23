/-
Almost complex structures between a given one and the conjugate of another one.
-/
import Canon.Lemmas.BareCurves.Coefficient

/-!
# Mixed structures

A complex structure near a given one is its conjugate by the sum of the identity and a small map.
Such conjugates can be mixed with other structures.

## Main definitions

* `BareCurves.correction`: what is added to a small map so that the conjugate is a given structure.
* `BareCurves.mixedStructure`: the mixed structures.

## Main result

* `BareCurves.isWithin_mixedStructure`: they are near the given structure.
-/

open Manifold SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The map for which `B` is the conjugate of the structure `A` by `1 + C + correction A C B`. -/
def correction (A C B : E →L[ℝ] E) : E →L[ℝ] E :=
  coefficient (conjugateStructure A C) B * (1 + C)

/-- The structure `B` for `s = 0` and `Y = 0`, and the conjugate of `A` by `1 + C + Y` for
`s = 1`. -/
def mixedStructure (A C B Y : E →L[ℝ] E) (s : ℝ) : E →L[ℝ] E :=
  conjugateStructure A (C + (1 - s) • correction A C B + Y)

variable {A B C D J Y : E →L[ℝ] E}

/-- Conjugation by two maps. -/
theorem conjugateStructure_conjugateStructure (hB : IsUnit (1 + B)) (hC : IsUnit (1 + C)) :
    conjugateStructure (conjugateStructure A C) B = conjugateStructure A (C + B * (1 + C)) := by
  obtain ⟨u, hu⟩ := hB
  obtain ⟨v, hv⟩ := hC
  have h : 1 + (C + B * (1 + C)) = ↑(u * v) := by
    rw [Units.val_mul, hu, hv]
    noncomm_ring
  rw [conjugateStructure, conjugateStructure, conjugateStructure, h, ← hu, ← hv, Ring.inverse_unit,
    Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev, Units.val_mul, Units.val_mul]
  simp only [mul_assoc]

/-- A structure is the conjugate by the corrected map. -/
theorem conjugateStructure_add_correction (hA : A * A = -1) (hB : B * B = -1)
    (hC : IsUnit (1 + C)) (h : IsUnit (conjugateStructure A C + B))
    (h' : IsUnit (1 + coefficient (conjugateStructure A C) B)) :
    conjugateStructure A (C + correction A C B) = B := by
  rw [correction, ← conjugateStructure_conjugateStructure h' hC]
  exact conjugateStructure_coefficient (conjugateStructure_mul_self hC hA) hB h

/-- Corrections depend smoothly on the three maps. -/
theorem contDiffAt_correction [CompleteSpace E] (hC : IsUnit (1 + C))
    (h : IsUnit (conjugateStructure A C + B)) :
    ContDiffAt ℝ ∞ (fun a : (E →L[ℝ] E) × (E →L[ℝ] E) × (E →L[ℝ] E) =>
      correction a.1 a.2.1 a.2.2) (A, C, B) := by
  obtain ⟨u, hu⟩ := h
  have h1 : ContDiffAt ℝ ∞ (fun a : (E →L[ℝ] E) × (E →L[ℝ] E) × (E →L[ℝ] E) =>
      conjugateStructure a.1 a.2.1) (A, C, B) :=
    (contDiffAt_conjugateStructure hC).comp (A, C, B)
      (f := fun a : (E →L[ℝ] E) × (E →L[ℝ] E) × (E →L[ℝ] E) => (a.1, a.2.1)) (by fun_prop)
  have h2 : ContDiffAt ℝ ∞ (fun a : (E →L[ℝ] E) × (E →L[ℝ] E) × (E →L[ℝ] E) => a.2.2)
      (A, C, B) := by fun_prop
  exact ((ContDiffAt.comp (A, C, B) (g := Ring.inverse) (hu ▸ contDiffAt_ringInverse ℝ u)
    (h1.add h2)).mul (h1.sub h2)).mul (by fun_prop)

/-- A structure, mixed with itself. -/
theorem mixedStructure_self (A : E →L[ℝ] E) (s : ℝ) : mixedStructure A 0 A 0 s = A := by
  simp [mixedStructure, correction, coefficient, conjugateStructure_zero]

section Norm

variable {p : Seminorm ℝ E} {δ η g s : ℝ}

/-- Conjugation by a map near the identity moves a structure near `J` little. -/
theorem apply_conjugateStructure_sub_le (hJ : ∀ v, p (J v) = p v) (hC : IsUnit (1 + C))
    (hδ : δ ≤ 1 / 20) (hA : ∀ v, p ((A - J) v) ≤ δ * p v) (h0 : 0 ≤ η) (hη : η ≤ 1 / 10)
    (hC' : ∀ v, p (C v) ≤ η * p v) (v : E) :
    p ((conjugateStructure A C - A) v) ≤ 3 * η * p v := by
  have hA' (v : E) : p (A v) ≤ 21 / 20 * p v := by
    have h1 := map_add_le_add p ((A - J) v) (J v)
    rw [show (A - J) v + J v = A v from sub_add_cancel _ _, hJ] at h1
    nlinarith [hA v, apply_nonneg p v]
  have h1 := mul_conjugateStructure_sub_le hC (by norm_num) h0 (by linarith) hA' hC' v
  have h2 := apply_nonneg p ((conjugateStructure A C - A) v)
  nlinarith [mul_nonneg h0 (apply_nonneg p v)]

variable [FiniteDimensional ℝ E] (hJ : ∀ v, p (J v) = p v) (hp : ∀ v, p v = 0 → v = 0)
include hJ hp

/-- The corrections of structures near `J` are small. -/
theorem apply_correction_le (h0 : 0 ≤ δ) (hδ : δ ≤ 1 / 100) (hA : ∀ v, p ((A - J) v) ≤ δ * p v)
    (hB : ∀ v, p ((B - J) v) ≤ δ * p v) (hC : ∀ v, p (C v) ≤ δ * p v) :
    (∀ v, p ((conjugateStructure A C - J) v) ≤ 4 * δ * p v) ∧
      (∀ v, p (coefficient (conjugateStructure A C) B v) ≤ 3 * δ * p v) ∧
        ∀ v, p (correction A C B v) ≤ 16 / 5 * δ * p v := by
  have hC1 : IsUnit (1 + C) := isUnit_one_add_of_le hp (by linarith) hC
  have h1 (v : E) : p ((conjugateStructure A C - J) v) ≤ 4 * δ * p v := by
    have h2 := map_add_le_add p ((conjugateStructure A C - A) v) ((A - J) v)
    rw [show (conjugateStructure A C - A) v + (A - J) v = (conjugateStructure A C - J) v from
      sub_add_sub_cancel _ _ _] at h2
    linarith [apply_conjugateStructure_sub_le hJ hC1 (by linarith) hA h0 (by linarith) hC v, hA v]
  have h2 (v : E) : p (coefficient (conjugateStructure A C) B v) ≤ 3 * δ * p v := by
    have h3 : (conjugateStructure A C + B) (coefficient (conjugateStructure A C) B v) =
        (conjugateStructure A C - B) v := congrArg (· v) (Ring.mul_inverse_cancel_left _ _
      (isUnit_add hJ hp (by linarith) h1 hB))
    have h4 := mul_le_add_apply hJ h1 hB (coefficient (conjugateStructure A C) B v)
    have h5 := map_sub_le_add p ((conjugateStructure A C - J) v) ((B - J) v)
    rw [show (conjugateStructure A C - J) v - (B - J) v = (conjugateStructure A C - B) v from
      sub_sub_sub_cancel_right _ _ _, ← h3] at h5
    have h6 := apply_nonneg p (coefficient (conjugateStructure A C) B v)
    have h7 := mul_nonneg h0 (apply_nonneg p v)
    nlinarith [h1 v, hB v]
  refine ⟨h1, h2, fun v => ?_⟩
  have h3 := map_add_le_add p v (C v)
  have h4 := h2 (v + C v)
  have h5 := hC v
  have h6 := mul_nonneg h0 (apply_nonneg p v)
  show p (coefficient (conjugateStructure A C) B (v + C v)) ≤ _
  nlinarith

variable (h0 : 0 ≤ δ) (hδ : δ ≤ 1 / 100) (hA : ∀ v, p ((A - J) v) ≤ δ * p v)
  (hB : ∀ v, p ((B - J) v) ≤ δ * p v) (hC : ∀ v, p (C v) ≤ δ * p v)
include h0 hδ hA hB hC

/-- Mixed structures are near `J`. -/
theorem apply_mixedStructure_sub_le (hY : ∀ v, p (Y v) ≤ δ * p v) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsUnit (1 + (C + (1 - s) • correction A C B + Y)) ∧
      ∀ v, p ((mixedStructure A C B Y s - J) v) ≤ 17 * δ * p v := by
  have h1 (v : E) : p ((C + (1 - s) • correction A C B + Y) v) ≤ 26 / 5 * δ * p v := by
    have h2 := map_add_le_add p (C v + (1 - s) • correction A C B v) (Y v)
    have h3 := map_add_le_add p (C v) ((1 - s) • correction A C B v)
    rw [map_smul_eq_mul, Real.norm_of_nonneg (sub_nonneg.2 hs.2)] at h3
    have h4 := (apply_correction_le hJ hp h0 hδ hA hB hC).2.2 v
    have h5 := mul_nonneg hs.1 (apply_nonneg p (correction A C B v))
    show p (C v + (1 - s) • correction A C B v + Y v) ≤ _
    linarith [hC v, hY v]
  have h2 := isUnit_one_add_of_le hp (by linarith) h1
  refine ⟨h2, fun v => ?_⟩
  have h3 := map_add_le_add p ((mixedStructure A C B Y s - A) v) ((A - J) v)
  rw [show (mixedStructure A C B Y s - A) v + (A - J) v = (mixedStructure A C B Y s - J) v from
    sub_add_sub_cancel _ _ _] at h3
  have h4 := apply_conjugateStructure_sub_le hJ h2 (by linarith) hA (by positivity) (by linarith)
    h1 v
  have h5 := mul_nonneg h0 (apply_nonneg p v)
  linarith [hA v, show p ((mixedStructure A C B Y s - A) v) ≤ 3 * (26 / 5 * δ) * p v from h4]

/-- Mixed structures are near `B` if `Y` is near its value for `B`. -/
theorem apply_mixedStructure_sub_le' (hA' : A * A = -1) (hB' : B * B = -1)
    (hY : ∀ v, p (Y v) ≤ δ * p v) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hg : 0 ≤ g)
    (h : ∀ v, p ((Y - s • correction A C B) v) ≤ g * p v) (v : E) :
    p ((mixedStructure A C B Y s - B) v) ≤ 10 * g * p v := by
  obtain ⟨h1, h2, h3⟩ := apply_correction_le hJ hp h0 hδ hA hB hC
  rcases le_or_gt g (1 / 20) with hg' | hg'
  swap
  · have h4 := map_sub_le_add p ((mixedStructure A C B Y s - J) v) ((B - J) v)
    rw [show (mixedStructure A C B Y s - J) v - (B - J) v = (mixedStructure A C B Y s - B) v from
      sub_sub_sub_cancel_right _ _ _] at h4
    have h5 := (apply_mixedStructure_sub_le hJ hp h0 hδ hA hB hC hY hs).2 v
    nlinarith [hB v, apply_nonneg p v]
  -- the inverse of `1 + D` for the corrected map `D`
  have hD (v : E) : p ((C + correction A C B) v) ≤ 1 / 20 * p v := by
    have h4 := map_add_le_add p (C v) (correction A C B v)
    show p (C v + correction A C B v) ≤ _
    nlinarith [hC v, h3 v, apply_nonneg p v]
  have hD1 := isUnit_one_add_of_le hp (by norm_num) hD
  let Z : E →L[ℝ] E := (Y - s • correction A C B) * Ring.inverse (1 + (C + correction A C B))
  have hZ (v : E) : p (Z v) ≤ 2 * g * p v := by
    obtain ⟨w, rfl⟩ : ∃ w, w + (C + correction A C B) w = v :=
      ⟨Ring.inverse (1 + (C + correction A C B)) v, congrArg (· v) (Ring.mul_inverse_cancel _ hD1)⟩
    have h4 : Z (w + (C + correction A C B) w) = (Y - s • correction A C B) w :=
      congrArg (Y - s • correction A C B) (congrArg (· w) (Ring.inverse_mul_cancel _ hD1))
    have h5 := map_sub_le_add p (w + (C + correction A C B) w) ((C + correction A C B) w)
    rw [add_sub_cancel_right] at h5
    rw [h4]
    nlinarith [h w, hD w, apply_nonneg p w]
  have hZ1 := isUnit_one_add_of_le hp (by linarith) hZ
  have h4 : conjugateStructure A (C + correction A C B) = B :=
    conjugateStructure_add_correction hA' hB' (isUnit_one_add_of_le hp (by linarith) hC)
      (isUnit_add hJ hp (by linarith) h1 hB) (isUnit_one_add_of_le hp (by linarith) h2)
  have h5 : mixedStructure A C B Y s = conjugateStructure B Z := by
    refine .trans ?_ ((conjugateStructure_conjugateStructure hZ1 hD1).symm.trans
      (congrArg (conjugateStructure · Z) h4))
    rw [mixedStructure, show Z * (1 + (C + correction A C B)) = Y - s • correction A C B by
      rw [mul_assoc, Ring.inverse_mul_cancel _ hD1, mul_one]]
    congr 1
    module
  have h6 := apply_conjugateStructure_sub_le hJ hZ1 (by linarith) hB (by positivity) (by linarith)
    hZ v
  rw [h5]
  nlinarith [mul_nonneg hg (apply_nonneg p v)]

end Norm

end Pointwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
  {x : X}

/-- Small maps in terms of the norm. -/
theorem isWithin_zero_iff_structureNorm (hσ : σ.IsTamed J) {ε : ℝ} (hε : 0 ≤ ε) {A : E →L[ℝ] E} :
    IsWithin σ J ε x A 0 ↔ ∀ v, structureNorm hσ x (A v) ≤ ε * structureNorm hσ x v :=
  (isWithin_iff_structureNorm hσ hε).trans (forall_congr' fun v =>
    iff_of_eq (congrArg (structureNorm hσ x · ≤ _) (sub_zero (A v))))

/-- **Mixed structures** are near `J`, and near `B` if `Y` is near its value for `B`. -/
theorem isWithin_mixedStructure [FiniteDimensional ℝ E] (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) {A B C Y : E →L[ℝ] E} (hA : A * A = -1) (hB : B * B = -1) {δ s : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 100) (hAJ : IsWithin σ J δ x A (J x))
    (hBJ : IsWithin σ J δ x B (J x)) (hC : IsWithin σ J δ x C 0) (hY : IsWithin σ J δ x Y 0)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsUnit (1 + (C + (1 - s) • correction A C B + Y)) ∧
      IsWithin σ J (20 * δ) x (mixedStructure (E := E) A C B Y s) (J x) ∧
      IsWithin σ J (10 * δ) x (correction (E := E) A C B) 0 ∧ mixedStructure A C B 0 0 = B ∧
      (B = conjugateStructure A C → correction A C B = 0) ∧
      ∀ g, IsWithin σ J g x Y (s • correction (E := E) A C B) →
        IsWithin σ J (10 * g) x (mixedStructure (E := E) A C B Y s) B := by
  have hJ' := structureNorm_apply hσ hJ (x := x)
  have hp (v : E) : structureNorm hσ x v = 0 → v = 0 := eq_zero_of_structureNorm_eq_zero hσ
  have hAJ := (isWithin_iff_structureNorm hσ hδ).1 hAJ
  have hBJ := (isWithin_iff_structureNorm hσ hδ).1 hBJ
  have hC := (isWithin_zero_iff_structureNorm hσ hδ).1 hC
  have hY := (isWithin_zero_iff_structureNorm hσ hδ).1 hY
  obtain ⟨h1, h2, h3⟩ := apply_correction_le hJ' hp hδ hδ' hAJ hBJ hC
  obtain ⟨h4, h5⟩ := apply_mixedStructure_sub_le hJ' hp hδ hδ' hAJ hBJ hC hY hs
  have hle {a b : ℝ} (h : a ≤ b) (v : E) :
      a * δ * structureNorm hσ x v ≤ b * δ * structureNorm hσ x v := by
    have := apply_nonneg (structureNorm hσ x) v
    gcongr
  refine ⟨h4, (isWithin_iff_structureNorm hσ (by positivity)).2 fun v => (h5 v).trans
    (hle (by norm_num) v), (isWithin_zero_iff_structureNorm hσ (by positivity)).2 fun v =>
      (h3 v).trans (hle (by norm_num) v), ?_, fun h => ?_, fun g hg => ?_⟩
  · rw [mixedStructure, sub_zero, one_smul, add_zero]
    exact conjugateStructure_add_correction hA hB (isUnit_one_add_of_le hp (by linarith) hC)
      (isUnit_add hJ' hp (by linarith) h1 hBJ) (isUnit_one_add_of_le hp (by linarith) h2)
  · rw [correction, ← h, coefficient, sub_self, mul_zero, zero_mul]
  · have hg : IsWithin σ J |g| x Y (s • correction (E := E) A C B) := by
      simpa only [IsWithin, sq_abs] using hg
    suffices h6 : IsWithin σ J (10 * |g|) x (mixedStructure (E := E) A C B Y s) B by
      simpa only [IsWithin, mul_pow, sq_abs] using h6
    exact (isWithin_iff_structureNorm hσ (by positivity)).2 (apply_mixedStructure_sub_le' hJ' hp hδ
      hδ' hAJ hBJ hC hA hB hY hs (abs_nonneg g)
      ((isWithin_iff_structureNorm hσ (abs_nonneg g)).1 hg))

end BareCurves

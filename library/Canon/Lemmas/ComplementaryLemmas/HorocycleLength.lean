/-
The length of a horocycle on a hyperbolic surface is positive.
-/
import Canon.Lemmas.ComplementaryLemmas.Horocycles

/-!
# The length of a horocycle on a hyperbolic surface is positive

The isometries which fix a null vector translate its horocycle, and the matrix of a translation
depends continuously on its length. So the translations in a discrete group have a least length.
-/

noncomputable section

open Set Hyperboloid Matrix Topology

namespace ComplementaryLemmas

/-- The null vector in the direction opposite to `x` whose form with `x` is one. -/
def opposite (x : Fin 3 → ℝ) : Fin 3 → ℝ := (2 * x 0 ^ 2)⁻¹ • ![x 0, -x 1, -x 2]

/-- The unit vector along the horocycle of `x`. -/
def horoUnit (x : Fin 3 → ℝ) : Fin 3 → ℝ := (x 0)⁻¹ • ![0, -x 2, x 1]

/-- The values of the form on `x`, the opposite null vector and the unit vector. -/
theorem pairing_basis {x : Fin 3 → ℝ} (hx : x ∈ futureNullCone) :
    mostlyMinusPairing (opposite x) x = 1 ∧ mostlyMinusPairing (opposite x) (opposite x) = 0 ∧
      mostlyMinusPairing (horoUnit x) x = 0 ∧ mostlyMinusPairing (horoUnit x) (opposite x) = 0 ∧
      mostlyMinusPairing (horoUnit x) (horoUnit x) = -1 := by
  have h0 := hx.2
  have h1 : x 0 ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by
    have := hx.1
    rw [mostlyMinusPairing_apply] at this
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [opposite, horoUnit] <;> field_simp <;> linarith

theorem det_basis {x : Fin 3 → ℝ} (hx : x ∈ futureNullCone) :
    (Matrix.of ![x, opposite x, horoUnit x]).det = -1 := by
  have h0 := hx.2
  have h1 : x 0 ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by
    have := hx.1
    rw [mostlyMinusPairing_apply] at this
    linarith
  rw [det_fin_three]
  simp [opposite, horoUnit]
  field_simp
  linarith

/-- Every vector is a combination of `x`, the opposite null vector and the unit vector. -/
theorem eq_combination {x : Fin 3 → ℝ} (hx : x ∈ futureNullCone) (v : Fin 3 → ℝ) :
    v = mostlyMinusPairing v (opposite x) • x + mostlyMinusPairing v x • opposite x -
      mostlyMinusPairing v (horoUnit x) • horoUnit x := by
  have h0 := hx.2
  have h1 : x 0 ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by
    have := hx.1
    rw [mostlyMinusPairing_apply] at this
    linarith
  ext i
  simp only [opposite, horoUnit, mostlyMinusPairing_apply, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · simp
    field_simp
    ring
  · simp
    field_simp
    linear_combination 2 * v 1 * h1
  · simp
    field_simp
    linear_combination 2 * v 2 * h1

/-- The isometries which fix the null vector `x` are the translations of its horocycle. -/
theorem exists_translation {x : Fin 3 → ℝ} (hx : x ∈ futureNullCone) {g : GL (Fin 3) ℝ}
    (hg : g ∈ isometryGroup 2) (hgx : (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = x) :
    (g : Matrix (Fin 3) (Fin 3) ℝ).det = 1 ∧ ∃ c : ℝ, ∀ v,
      (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v = v + (c ^ 2 / 2 * mostlyMinusPairing v x -
        c * mostlyMinusPairing v (horoUnit x)) • x + (c * mostlyMinusPairing v x) • horoUnit x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := pairing_basis hx
  have hB := det_basis hx
  have hc := eq_combination hx
  have hiso : ∀ v w, mostlyMinusPairing ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v)
      ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ w) = mostlyMinusPairing v w := fun v w => by
    rw [← neg_inj, ← minkowskiForm_eq, minkowskiForm_mulVec hg, minkowskiForm_eq]
  have hxx : mostlyMinusPairing x x = 0 := hx.1
  generalize opposite x = y at *
  generalize horoUnit x = e at *
  have hge := hc ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ e)
  have hgy := hc ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ y)
  have e1 : mostlyMinusPairing ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ e) x = 0 := by
    rw [← h3, ← hiso e x, hgx]
  have e2 : mostlyMinusPairing ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ y) x = 1 := by
    rw [← h1, ← hiso y x, hgx]
  rw [e1, zero_smul, add_zero] at hge
  rw [e2, one_smul] at hgy
  generalize mostlyMinusPairing ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ e) y = a at *
  generalize mostlyMinusPairing ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ e) e = b at *
  generalize mostlyMinusPairing ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ y) y = a' at *
  generalize mostlyMinusPairing ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ y) e = b' at *
  have f1 := hiso e e
  have f2 := hiso e y
  have f3 := hiso y y
  rw [hge] at f1 f2
  rw [hgy] at f2 f3
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hxx, h1, h2, h3, h4, h5, pairing_comm x y,
    pairing_comm x e, pairing_comm y e] at f1 f2 f3
  have hdet : (g : Matrix (Fin 3) (Fin 3) ℝ).det = -b := by
    have hm : Matrix.of ![x, y, e] * (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ =
        !![1, 0, 0; a', 1, -b'; a, 0, -b] * Matrix.of ![x, y, e] := by
      have hr : ∀ v j, ∑ k, v k * (g : Matrix (Fin 3) (Fin 3) ℝ) j k =
          ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) j := fun v j => by
        simp only [mulVec, dotProduct, mul_comm]
      ext i j
      rw [mul_apply, mul_apply, Fin.sum_univ_three (f := fun k => !![_, _, _; _, _, _; _, _, _] i k * _)]
      fin_cases i
      · refine (hr x j).trans ?_
        rw [hgx]
        simp
      · refine (hr y j).trans ?_
        rw [hgy]
        simp [sub_eq_add_neg]
      · refine (hr e j).trans ?_
        rw [hge]
        simp [sub_eq_add_neg]
    have := congrArg Matrix.det hm
    rw [det_mul, det_mul, det_transpose, hB, det_fin_three !![_, _, _; _, _, _; _, _, _]] at this
    simp at this
    linarith
  have hb : b = -1 := by
    have h6 : 0 < (g : Matrix (Fin 3) (Fin 3) ℝ).det := hg.2
    rw [hdet] at h6
    nlinarith
  refine ⟨by rw [hdet, hb, neg_neg], a, fun v => ?_⟩
  rw [hb] at f2 hge
  have h7 : b' = -a := by linarith
  have h8 : a' = a ^ 2 / 2 := by
    rw [h7] at f3
    linarith
  conv_lhs => rw [hc v]
  rw [mulVec_sub, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, hgx, hge, hgy, h7, h8]
  nth_rewrite 4 [hc v]
  module

/-- In a discrete group the translations of a horocycle have a least length. -/
theorem exists_pos_le_horocycleSteps (Γ : Subgroup (isometryGroup 2)) [DiscreteTopology Γ]
    {x : Fin 3 → ℝ} (hx : x ∈ futureNullCone) : ∃ δ > 0, ∀ s ∈ horocycleSteps Γ x, δ ≤ s := by
  obtain ⟨O, hO, h1, hg⟩ : ∃ O : Set (Matrix (Fin 3) (Fin 3) ℝ), IsOpen O ∧ 1 ∈ O ∧ ∀ g : Γ,
      (g.1.1 : Matrix (Fin 3) (Fin 3) ℝ).det = 1 → (g.1.1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ O →
        g = 1 := by
    have hi : IsInducing fun g : Γ => g.1.1 := IsInducing.subtypeVal.comp IsInducing.subtypeVal
    obtain ⟨W, hW, hW1⟩ := hi.isOpen_iff.1 (isOpen_discrete ({1} : Set Γ))
    obtain ⟨O, hO, hO1⟩ := IsInducing.subtypeVal.isOpen_iff.1
      (hW.preimage SpecialLinearGroup.continuous_toGL)
    have h2 : ∀ A : SpecialLinearGroup (Fin 3) ℝ, (A : Matrix (Fin 3) (Fin 3) ℝ) ∈ O ↔
        SpecialLinearGroup.toGL A ∈ W := Set.ext_iff.1 hO1
    refine ⟨O, hO, (h2 1).2 ?_, fun g hdet hgO => hW1.subset (?_ : g.1.1 ∈ W)⟩
    · rw [map_one]
      exact hW1.symm.subset (mem_singleton 1)
    · have := (h2 ⟨_, hdet⟩).1 hgO
      rwa [(Units.ext rfl : SpecialLinearGroup.toGL ⟨_, hdet⟩ = g.1.1)] at this
  let M : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun c => Matrix.of fun i j =>
    (Pi.single j 1 + (c ^ 2 / 2 * mostlyMinusPairing (Pi.single j 1) x -
        c * mostlyMinusPairing (Pi.single j 1) (horoUnit x)) • x +
        (c * mostlyMinusPairing (Pi.single j 1) x) • horoUnit x : Fin 3 → ℝ) i
  have hM : Continuous M := by
    refine continuous_matrix fun i j => ?_
    simp only [M, of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hM0 : M 0 = 1 := by
    ext i j
    simp [M, one_apply, Pi.single_apply]
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hO.preimage hM) 0 (by rwa [mem_preimage, hM0])
  refine ⟨δ, hδ, ?_⟩
  rintro _ ⟨g, hg1, hgx, ξ, hξ, rfl⟩
  obtain ⟨hdet, c, hc⟩ := exists_translation hx g.1.2 hgx
  have hcδ : δ ≤ |c| := by
    by_contra! h
    refine hg1 (hg g hdet ?_)
    have : (g.1.1 : Matrix (Fin 3) (Fin 3) ℝ) = M c := by
      ext i j
      have := congrFun (hc (Pi.single j 1)) i
      rwa [mulVec_single_one] at this
    rw [this]
    exact hb (by simpa using h)
  obtain ⟨-, -, h3, -, h5⟩ := pairing_basis hx
  rw [hc ξ, hξ.2, add_assoc, add_sub_cancel_left, minkowskiForm_eq]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hx.1, h3, h5, pairing_comm x (horoUnit x)]
  refine hcδ.trans_eq ?_
  rw [← Real.sqrt_sq_eq_abs]
  congr 1
  ring

theorem horocycle_nonempty {x : Fin 3 → ℝ} (hx : x ∈ futureNullCone) : (horocycle x).Nonempty := by
  have h := pairing_basis hx
  have hy : opposite x ∈ futureNullCone :=
    ⟨h.2.1, mul_pos (inv_pos.2 (mul_pos two_pos (pow_pos hx.2 2))) hx.2⟩
  have h1 : 0 < mostlyMinusPairing x (opposite x) := by
    rw [pairing_comm, h.1]
    exact one_pos
  exact ⟨_, ((horocycle_inter_idealGeodesic hx hy h1).symm.subset (mem_singleton _)).1⟩

/-- The horocycle of a cusp of a discrete group has positive length in the quotient. -/
theorem sInf_horocycleSteps_pos {Γ : Subgroup (isometryGroup 2)} [DiscreteTopology Γ]
    {x : Fin 3 → ℝ} (hx : x ∈ futureNullCone)
    (h : ∃ g : Γ, g ≠ 1 ∧ (g.1.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = x) :
    0 < sInf (horocycleSteps Γ x) := by
  obtain ⟨δ, hδ, hs⟩ := exists_pos_le_horocycleSteps Γ hx
  obtain ⟨g, hg, hgx⟩ := h
  obtain ⟨ξ, hξ⟩ := horocycle_nonempty hx
  exact hδ.trans_le (le_csInf ⟨_, g, hg, hgx, ξ, hξ, rfl⟩ hs)

/-- Two null vectors with form zero are proportional. -/
theorem exists_smul_eq_of_pairing_eq_zero {x y : Fin 3 → ℝ} (hx : x ∈ futureNullCone)
    (hy : y ∈ futureNullCone) (h : mostlyMinusPairing x y = 0) : ∃ c : ℝ, 0 < c ∧ c • x = y := by
  obtain ⟨-, -, h3, -, h5⟩ := pairing_basis hx
  have hc := eq_combination hx y
  rw [pairing_comm y x, h, zero_smul, add_zero] at hc
  generalize mostlyMinusPairing y (opposite x) = a at hc
  generalize mostlyMinusPairing y (horoUnit x) = b at hc
  subst hc
  have h6 := hy.1
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hx.1, h3,
    h5, pairing_comm x (horoUnit x)] at h6
  have hb : b = 0 := by
    have : b ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have h7 := hy.2
  rw [hb, zero_smul, sub_zero] at h7 ⊢
  exact ⟨a, pos_of_mul_pos_left h7 hx.2.le, rfl⟩

end ComplementaryLemmas

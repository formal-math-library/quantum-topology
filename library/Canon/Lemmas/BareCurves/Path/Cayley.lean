/-
Cayley's path between two compatible complex structures.
-/
import Canon.Lemmas.BareCurves.ConifoldPath
import Canon.Lemmas.BareCurves.TameCurves

/-!
# Cayley's path

Let `A` and `B` be complex structures of a vector space that are compatible with the same two-form.
The transform `S = (A + B)⁻¹ (B - A)` of Cayley anticommutes with `A` and is shorter than one in
the metric of `A`. So `1 - t S` is invertible for `0 ≤ t ≤ 1`, and conjugation with it leads from
`A` to `B`, through compatible complex structures.

## Main results

* `BareCurves.cayleyPath_zero`, `BareCurves.cayleyPath_one`: the ends of the path.
* `BareCurves.cayleyPath_map`: the path is natural.
* `BareCurves.cayleyPath_pos`: between tamed structures it is tamed.
* `BareCurves.cayleyPath_spec`: the structures on the path.
* `BareCurves.sq_norm_le_cayleyPath`: energy bounds along the path.
-/

open Set

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cayley's path begins at `A`. -/
theorem cayleyPath_zero (A B : E →L[ℝ] E) : cayleyPath A B 0 = A := by
  simp [cayleyPath]

/-- Ring isomorphisms keep inverses. -/
theorem map_ringInverse {R S F : Type*} [Ring R] [Ring S] [EquivLike F R S]
    [RingEquivClass F R S] (e : F) (a : R) : e (Ring.inverse a) = Ring.inverse (e a) := by
  by_cases h : IsUnit a
  · obtain ⟨u, rfl⟩ := h
    rw [Ring.inverse_unit]
    exact (Ring.inverse_unit (Units.map (e : R →* S) u)).symm
  · rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ (mt (isUnit_map_iff e a).1 h), map_zero]

/-- Cayley's path is natural. -/
theorem cayleyPath_map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (φ : E ≃L[ℝ] E')
    (A B : E →L[ℝ] E) (t : ℝ) (v : E) :
    cayleyPath (φ.conjContinuousAlgEquiv A) (φ.conjContinuousAlgEquiv B) t (φ v) =
      φ (cayleyPath A B t v) := by
  have h : cayleyPath (φ.conjContinuousAlgEquiv A) (φ.conjContinuousAlgEquiv B) t =
      φ.conjContinuousAlgEquiv (cayleyPath A B t) := by
    simp only [cayleyPath, map_mul, map_sub, map_one, map_smul, map_ringInverse, map_add]
  rw [h, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, φ.symm_apply_apply]

/-! ### The transform -/

section Transform

variable {β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {A B S : E →L[ℝ] E}
  (hA : ∀ v, A (A v) = -v) (hAf : ∀ v w, β (A v) (A w) = β v w) (hB : ∀ v, B (B v) = -v)
  (hBf : ∀ v w, β (B v) (B w) = β v w) (hS : ∀ v, A (S v) + B (S v) = B v - A v)
  (hP : Function.Bijective (A + B))

/-- An invariant form is skew for the complex structure. -/
private theorem form_apply_left (hA : ∀ v, A (A v) = -v) (hAf : ∀ v w, β (A v) (A w) = β v w)
    (v w : E) : β (A v) w = -β v (A w) := by
  rw [← hAf (A v), hA, map_neg, LinearMap.neg_apply]

include hS in
/-- The second structure on the difference of a vector and its transform. -/
private theorem apply_sub_transform (v : E) : B (v - S v) = A (v + S v) := by
  rw [map_sub, map_add, sub_eq_iff_eq_add, add_assoc, hS, add_sub_cancel]

include hA hB hS hP

/-- The transform anticommutes with the first structure. -/
private theorem transform_apply (v : E) : A (S v) = -S (A v) := by
  have h := congrArg B (hS v)
  have h' := hS (A v)
  simp only [map_add, map_sub, hA, hB] at h h'
  refine hP.1 ?_
  simp only [add_apply, map_neg, hA]
  linear_combination (norm := module) h + h'

include hAf hBf

/-- The form is skew for the transform. -/
private theorem form_transform (v w : E) : β (S v) w = -β v (S w) := by
  obtain ⟨w, rfl⟩ := hP.2 w
  have h : S ((A + B) w) = A w - B w := by
    refine hP.1 ?_
    have h1 := hS (A w)
    have h2 := hS (B w)
    simp only [add_apply, map_add, map_sub, hA, hB] at h1 h2 ⊢
    linear_combination (norm := module) h1 + h2
  have h1 := congrArg (β · w) (hS v)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    form_apply_left hA hAf, form_apply_left hB hBf] at h1
  rw [h, add_apply, map_add, map_sub]
  linarith

/-- The second structure has a smaller norm on the difference of a vector and its transform. -/
private theorem form_sub_transform (w : E) :
    β (w - S w) (B (w - S w)) = β w (A w) - β (S w) (A (S w)) := by
  have h := form_transform hA hAf hB hBf hS hP w (A w)
  rw [apply_sub_transform hS, map_add, transform_apply hA hB hS hP]
  simp only [map_add, map_sub, map_neg, LinearMap.sub_apply]
  linarith

/-- The form on two vectors moved by a multiple of the transform. -/
private theorem form_sub_smul_transform (t : ℝ) (v w : E) :
    β (v - t • S v) (w - t • S w) = β v w + t ^ 2 * β (S v) (S w) := by
  have h := form_transform hA hAf hB hBf hS hP v w
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [h]
  ring

end Transform

/-- A two-form as a bilinear map. -/
private def bilin (f : E [⋀^Fin 2]→L[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => f ![v, w]) (add_apply_two f) (smul_apply_two f) (apply_two_add f)
    fun t v w => by rw [apply_two_swap, smul_apply_two, apply_two_swap f w, mul_neg, neg_neg,
      smul_eq_mul]

/-- An injective endomorphism is invertible. -/
private theorem isUnit_of_ne [FiniteDimensional ℝ E] {P : E →L[ℝ] E} (h : ∀ v, v ≠ 0 → P v ≠ 0) :
    IsUnit P := by
  have := FiniteDimensional.complete ℝ E
  have hi : Function.Injective (P : E →ₗ[ℝ] E) :=
    (injective_iff_map_eq_zero _).2 fun v hv => by_contra fun h' => h v h' hv
  exact ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hi, LinearMap.surjective_of_injective hi⟩

/-- Cayley's path on a vector moved by a multiple of the transform. -/
private theorem cayleyPath_apply {A B S : E →L[ℝ] E} {t : ℝ}
    (hS : S = Ring.inverse (A + B) * (B - A)) (h : IsUnit (1 - t • S)) (w : E) :
    cayleyPath A B t (w - t • S w) = A w - t • S (A w) := by
  subst hS
  exact congrArg (fun v => A v - t • (Ring.inverse (A + B) * (B - A)) (A v))
    (congrArg (· w) (Ring.inverse_mul_cancel _ h))

/-- **Cayley's path between tamed complex structures** is tamed. -/
theorem cayleyPath_pos [FiniteDimensional ℝ E] {f : E [⋀^Fin 2]→L[ℝ] ℝ} {A B : E →L[ℝ] E}
    (hA : ∀ v, A (A v) = -v) (hA0 : ∀ v, v ≠ 0 → 0 < f ![v, A v]) (hB : ∀ v, B (B v) = -v)
    (hB0 : ∀ v, v ≠ 0 → 0 < f ![v, B v]) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v : E} (hv : v ≠ 0) :
    0 < f ![v, cayleyPath A B t v] := by
  have hu : IsUnit (A + B) := isUnit_of_ne fun v hv h => by
    have h1 : f ![v, (A + B) v] = 0 := by rw [h, f.map_coord_zero (m := ![v, 0]) 1 rfl]
    rw [add_apply, apply_two_add] at h1
    linarith [hA0 v hv, hB0 v hv]
  set S := Ring.inverse (A + B) * (B - A) with hSdef
  have hS (v : E) : A (S v) + B (S v) = B v - A v :=
    congrArg (· v) (Ring.mul_inverse_cancel_left _ (B - A) hu)
  have hP := ContinuousLinearMap.isUnit_iff_bijective.1 hu
  have h0 (w : E) : 0 ≤ f ![w, A w] := by
    rcases eq_or_ne w 0 with rfl | hw
    · exact (f.map_coord_zero (m := ![0, A 0]) 0 rfl).ge
    · exact (hA0 w hw).le
  have h1 (t : ℝ) (w : E) : f ![w - t • S w, A w + t • A (S w)] = f ![w, A w] +
      t * (f ![w, A (S w)] - f ![S w, A w]) - t ^ 2 * f ![S w, A (S w)] := by
    show bilin f (w - t • S w) (A w + t • A (S w)) = bilin f w (A w) +
      t * (bilin f w (A (S w)) - bilin f (S w) (A w)) - t ^ 2 * bilin f (S w) (A (S w))
    simp only [map_add, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have h2 (w : E) (hw : w ≠ 0) : 0 < f ![w - t • S w, A w + t • A (S w)] := by
    have h3 : w - S w ≠ 0 := fun h0 => hw <| by
      have h2 := congrArg A (apply_sub_transform hS w)
      rw [h0, map_zero, map_zero, hA, ← sub_eq_zero.1 h0, ← two_smul ℝ, zero_eq_neg] at h2
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have h4 := hB0 _ h3
    have h5 := h1 1 w
    rw [one_smul, one_smul, ← map_add, ← apply_sub_transform hS] at h5
    rw [h5] at h4
    rw [h1]
    nlinarith [hA0 w hw, mul_nonneg ht.1 h4.le, mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2))
      (h0 (S w)), mul_nonneg (sub_nonneg.2 ht.2) (hA0 w hw).le]
  have hC : IsUnit (1 - t • S) := isUnit_of_ne fun w hw h => by
    have h3 : w - t • S w = 0 := h
    have h4 := h2 w hw
    rw [h3] at h4
    exact h4.ne' (f.map_coord_zero 0 rfl)
  obtain ⟨w, rfl⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 hC).2 v
  have h3 : cayleyPath A B t (w - t • S w) = A w + t • A (S w) := by
    rw [cayleyPath_apply hSdef hC w, transform_apply hA hB hS hP, smul_neg, sub_eq_add_neg]
  have h4 : w ≠ 0 := by
    rintro rfl
    simp at hv
  exact (h2 w h4).trans_eq (congrArg (fun x => f ![w - t • S w, x]) h3.symm)

variable [FiniteDimensional ℝ E] {f : E [⋀^Fin 2]→L[ℝ] ℝ} {A B : E →L[ℝ] E}
  (hA : ∀ v, A (A v) = -v) (hAf : ∀ v w, f ![A v, A w] = f ![v, w])
  (hA0 : ∀ v, v ≠ 0 → 0 < f ![v, A v]) (hB : ∀ v, B (B v) = -v)
  (hBf : ∀ v w, f ![B v, B w] = f ![v, w]) (hB0 : ∀ v, v ≠ 0 → 0 < f ![v, B v])

include hA hAf hA0 hB hBf hB0

/-- **Cayley's path runs through compatible complex structures**, and a vector splits into two parts
that are not longer. -/
theorem cayleyPath_spec {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsUnit (A + B) ∧ IsUnit (1 - t • (Ring.inverse (A + B) * (B - A))) ∧
      (∀ v, cayleyPath A B t (cayleyPath A B t v) = -v) ∧
      (∀ v w, f ![cayleyPath A B t v, cayleyPath A B t w] = f ![v, w]) ∧
      (∀ v, v ≠ 0 → 0 < f ![v, cayleyPath A B t v]) ∧
      ∀ v, ∃ v₁ v₂, v₁ + v₂ = v ∧ f ![v₁, A v₁] + f ![v₂, B v₂] ≤ f ![v, cayleyPath A B t v] := by
  have := FiniteDimensional.complete ℝ E
  have hu : IsUnit (A + B) := isUnit_of_ne fun v hv h => by
    have h1 : f ![v, (A + B) v] = 0 := by rw [h, f.map_coord_zero (m := ![v, 0]) 1 rfl]
    rw [add_apply, apply_two_add] at h1
    linarith [hA0 v hv, hB0 v hv]
  set S := Ring.inverse (A + B) * (B - A) with hSdef
  have hS (v : E) : A (S v) + B (S v) = B v - A v :=
    congrArg (· v) (Ring.mul_inverse_cancel_left _ (B - A) hu)
  have hP := ContinuousLinearMap.isUnit_iff_bijective.1 hu
  have hB1 (w : E) : f ![w - S w, B (w - S w)] = f ![w, A w] - f ![S w, A (S w)] :=
    form_sub_transform (β := bilin f) hA hAf hB hBf hS hP w
  have hlt (w : E) (hw : w ≠ 0) : f ![S w, A (S w)] < f ![w, A w] := by
    have h1 : w - S w ≠ 0 := fun h0 => hw <| by
      have h2 := congrArg A (apply_sub_transform hS w)
      rw [h0, map_zero, map_zero, hA, ← sub_eq_zero.1 h0, ← two_smul ℝ, zero_eq_neg] at h2
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    linarith [hB0 _ h1, hB1 w]
  have hsq (P : E →L[ℝ] E) (t : ℝ) (w : E) : f ![t • w, P (t • w)] = t ^ 2 * f ![w, P w] := by
    show bilin f (t • w) (P (t • w)) = t ^ 2 * bilin f w (P w)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have h0 (w : E) : 0 ≤ f ![w, A w] := by
    rcases eq_or_ne w 0 with rfl | hw
    · exact (by simpa using hsq A 0 0 : f ![(0 : E), A 0] = 0).ge
    · exact (hA0 w hw).le
  have ht1 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1 ht.2
  have hC : IsUnit (1 - t • S) := isUnit_of_ne fun w hw h => by
    have h1 : w = t • S w := sub_eq_zero.1 h
    have h2 := hsq A t (S w)
    rw [← h1] at h2
    nlinarith [hlt w hw, h0 (S w)]
  have hw (v : E) : ∃ w, w - t • S w = v := (ContinuousLinearMap.isUnit_iff_bijective.1 hC).2 v
  have hJ (w : E) : cayleyPath A B t (w - t • S w) = A w - t • S (A w) :=
    cayleyPath_apply hSdef hC w
  have hf (v w : E) : f ![v - t • S v, w - t • S w] = f ![v, w] + t ^ 2 * f ![S v, S w] :=
    form_sub_smul_transform (β := bilin f) hA hAf hB hBf hS hP t v w
  have hSA (v : E) : S (A v) = -A (S v) := by rw [transform_apply hA hB hS hP, neg_neg]
  have hfJ (w : E) : f ![w - t • S w, cayleyPath A B t (w - t • S w)] =
      f ![w, A w] - t ^ 2 * f ![S w, A (S w)] := by
    rw [hJ, hf, hSA, apply_two_neg]
    ring
  refine ⟨hu, hC, fun v => ?_, fun v v' => ?_, fun v hv => ?_, fun v => ?_⟩
  · obtain ⟨w, rfl⟩ := hw v
    rw [hJ, hJ, hA, map_neg]
    module
  · obtain ⟨w, rfl⟩ := hw v
    obtain ⟨w', rfl⟩ := hw v'
    have h1 (v w : E) : f ![-v, -w] = f ![v, w] := by
      rw [apply_two_neg, apply_two_swap, apply_two_neg, neg_neg, ← apply_two_swap]
    rw [hJ, hJ, hf, hf, hSA, hSA, h1, hAf, hAf]
  · obtain ⟨w, rfl⟩ := hw v
    have h1 : w ≠ 0 := by
      rintro rfl
      simp at hv
    rw [hfJ]
    nlinarith [hlt w h1, h0 (S w)]
  · obtain ⟨w, rfl⟩ := hw v
    refine ⟨(1 - t) • w, t • (w - S w), by module, ?_⟩
    rw [hfJ, hsq, hsq, hB1]
    nlinarith [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (h0 w)]

/-- Cayley's path ends at `B`. -/
theorem cayleyPath_one : cayleyPath A B 1 = B := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨hu, hC, -⟩ := cayleyPath_spec hA hAf hA0 hB hBf hB0 (t := 1) (by simp)
  set S := Ring.inverse (A + B) * (B - A) with hSdef
  have hS (v : E) : A (S v) + B (S v) = B v - A v :=
    congrArg (· v) (Ring.mul_inverse_cancel_left _ (B - A) hu)
  ext v
  obtain ⟨w, rfl⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 hC).2 v
  have h := transform_apply hA hB hS (ContinuousLinearMap.isUnit_iff_bijective.1 hu) w
  refine (cayleyPath_apply hSdef hC w).trans ?_
  show _ = B (w - (1 : ℝ) • S w)
  rw [one_smul, one_smul, apply_sub_transform hS, map_add, h, sub_eq_add_neg]

/-- **Energy bounds for both ends** of Cayley's path give energy bounds for all of it. -/
theorem sq_norm_le_cayleyPath {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {D : E →L[ℝ] V}
    {C C' : ℝ} (hC : 0 ≤ C) (hDA : ∀ v, ‖D v‖ ^ 2 ≤ C * f ![v, A v]) (hC' : 0 ≤ C')
    (hDB : ∀ v, ‖D v‖ ^ 2 ≤ C' * f ![v, B v]) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (v : E) :
    ‖D v‖ ^ 2 ≤ 2 * (C + C') * f ![v, cayleyPath A B t v] := by
  have h0 {A : E →L[ℝ] E} (hA : ∀ v, v ≠ 0 → 0 < f ![v, A v]) (v : E) : 0 ≤ f ![v, A v] := by
    rcases eq_or_ne v 0 with rfl | hv
    · exact (f.map_coord_zero 0 rfl).ge
    · exact (hA v hv).le
  obtain ⟨v₁, v₂, rfl, h⟩ := (cayleyPath_spec hA hAf hA0 hB hBf hB0 ht).2.2.2.2.2 v
  calc ‖D (v₁ + v₂)‖ ^ 2 ≤ (‖D v₁‖ + ‖D v₂‖) ^ 2 := by
        rw [map_add]
        gcongr
        exact norm_add_le _ _
    _ ≤ 2 * (‖D v₁‖ ^ 2 + ‖D v₂‖ ^ 2) := add_sq_le
    _ ≤ 2 * (C * f ![v₁, A v₁] + C' * f ![v₂, B v₂]) := by
        gcongr
        exacts [hDA v₁, hDB v₂]
    _ ≤ 2 * (C + C') * (f ![v₁, A v₁] + f ![v₂, B v₂]) := by
        nlinarith [mul_nonneg hC (h0 hB0 v₂), mul_nonneg hC' (h0 hA0 v₁)]
    _ ≤ _ := by gcongr

end BareCurves

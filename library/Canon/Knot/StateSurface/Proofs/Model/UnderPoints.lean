/-
The drawn surface in frame coordinates over the boxes' second axes.
-/
import Canon.Knot.StateSurface.Proofs.Model.FrameSections
import Canon.Knot.StateSurface.Proofs.Model.UnderSection

/-!
# Single points in a frame along an undercrossing arc

Along an undercrossing arc a frame `(A₀, B₀)` in box coordinates is the frame
`(A₀, sgn B₀ / unit)` in lateral coordinates, and its level is `(A² + B²) r` at the frame
coordinates `(r, s)`. So a frame whose level grows along the surface gives single points.

## Main result

* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.hasSinglePoints_under`
-/

open Set Filter Topology Metric
open scoped Manifold

noncomputable section

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

variable {n : ℕ} {D : PlaneDiagram n}

namespace BoxSystem.StateDiscs

variable {X : BoxSystem D}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {A B : Fin n → ℝ → ℝ} (S : X.StateDiscs) {δ : ℝ}

/-- Where the frame comes from an under frame the drawn surface has single points along the
undercrossing arcs. -/
theorem hasSinglePoints_under (hδ : X.IsLow δ)
    (hax : ∀ x : D.crossings, ∀ v : ℝ, |v| ≤ 2 →
      L (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v)) =
        lift (X.box x (0, v)) (-(δ * profile v)))
    (hA : ∀ i, Continuous (A i)) (hB : ∀ i, Continuous (B i))
    (hAB : ∀ i t, A i t ^ 2 + B i t ^ 2 ≠ 0)
    (x : D.crossings) {A₀ B₀ : ℝ → ℝ} (hF : S.IsUnderFrame x δ A₀ B₀) {t₀ v₀ : ℝ} {k : ℤ}
    (hv₀ : |v₀| < 3 / 2)
    (ht₀ : t₀ = X.underParam x + X.sgn x * (X.unit * v₀) + k * (2 * Real.pi))
    (hfr : ∀ v, |v| ≤ 3 / 2 →
      A (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v) + k * (2 * Real.pi)) = A₀ v ∧
      B (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v) + k * (2 * Real.pi)) =
        X.sgn x * B₀ v / X.unit) :
    X.HasSinglePoints L A B (S.surface δ) (X.underComp x) t₀ := by
  set i := X.underComp x with hi
  have hu := X.unit_pos.ne'
  have hsg := X.sgn_mul_sgn x
  have hA' := hA i
  have hB' := hB i
  set φ : ℝ → ℝ := fun t => X.sgn x * (t - X.underParam x - k * (2 * Real.pi)) / X.unit with hφ
  have hφc : Continuous φ := by fun_prop
  have hφ0 : φ t₀ = v₀ := by
    rw [hφ, ht₀]
    field_simp
    linear_combination (X.unit * v₀) * hsg
  have hprof : Continuous profile := contDiff_profile.continuous
  -- box coordinates of a point in frame coordinates
  set uc : ℝ → ℝ → ℝ → ℝ := fun t r s => -X.sgn x * (B i t * r + A i t * s) / X.unit with huc
  set zc : ℝ → ℝ → ℝ → ℝ := fun t r s => -(δ * profile (φ t)) + (A i t * r - B i t * s) with hzc
  have hpt : ∀ᶠ t in 𝓝 t₀, (∀ r s, X.framePoint L A B i t r s =
      lift (X.box x (uc t r s, φ t)) (zc t r s)) ∧
      A i t = A₀ (φ t) ∧ B i t = X.sgn x * B₀ (φ t) / X.unit := by
    filter_upwards [((hφc.abs).tendsto' t₀ |v₀| (by rw [hφ0])).eventually_lt_const hv₀] with t hlt
    have e : X.underParam x + X.sgn x * (X.unit * φ t) + k * (2 * Real.pi) = t := by
      simp only [φ]
      field_simp
      linear_combination (t - X.underParam x - k * (2 * Real.pi)) * hsg
    obtain ⟨ha, hb⟩ := hfr (φ t) hlt.le
    rw [e] at ha hb
    refine ⟨fun r s => ?_, ha, hb⟩
    have hz : L i t 2 = -(δ * profile (φ t)) := by
      have h := (L.periodic i).int_mul k (X.underParam x + X.sgn x * (X.unit * φ t))
      rw [e] at h
      rw [h, hax x _ (by linarith)]
      simp [lift]
    have hlat : ∀ w, X.lateral i t w = X.box x (-X.sgn x * w / X.unit, φ t) := fun w => by
      have h := (X.lateral_periodic i w).int_mul k
        (X.underParam x + X.sgn x * (X.unit * φ t))
      simp only [e] at h
      rw [h, X.lateral_under x hlt.le]
    rw [framePoint, hz, hlat]
  have hlevel : ∀ t r s, A₀ (φ t) = A i t → X.sgn x * B₀ (φ t) / X.unit = B i t →
      A₀ (φ t) * (zc t r s + δ * profile (φ t)) - B₀ (φ t) * uc t r s =
        (A i t ^ 2 + B i t ^ 2) * r := by
    intro t r s ha hb
    have hb' : B₀ (φ t) = X.sgn x * (X.unit * B i t) := by
      rw [← hb]
      field_simp
      linear_combination -(B₀ (φ t)) * hsg
    simp only [uc, zc, ha, hb']
    field_simp
    linear_combination ((B i t * r + A i t * s) * B i t) * hsg
  obtain ⟨W, hW, hnn, huniq⟩ := hF.eventually_unique hδ (v₀ := v₀) (by linarith)
  refine ⟨?_, fun ρ hρ => ?_⟩
  · have h1 : Tendsto (fun p : ℝ × ℝ × ℝ × ℝ => (φ p.1, uc p.1 p.2.1 p.2.2.1, zc p.1 p.2.1 p.2.2.1))
        (𝓝 (t₀, 0, 0, 0)) (𝓝 (v₀, 0, -(δ * profile v₀))) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp [uc, zc, hφ0])
    have h2 : Tendsto (fun p : ℝ × ℝ × ℝ × ℝ => (φ p.1, uc p.1 p.2.1 p.2.2.2, zc p.1 p.2.1 p.2.2.2))
        (𝓝 (t₀, 0, 0, 0)) (𝓝 (v₀, 0, -(δ * profile v₀))) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp [uc, zc, hφ0])
    filter_upwards [h1.eventually hW, h2.eventually hW, continuous_fst.continuousAt.eventually hpt]
      with p w1 w2 ⟨hq, ha, hb⟩ hm
    obtain ⟨t, r, s, s'⟩ := p
    simp only at w1 w2 hq ha hb hm ⊢
    have hQ : 0 < A i t ^ 2 + B i t ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm (hAB i t))
    rw [hq] at hm
    have hl := hnn _ w1 hm
    simp only at hl
    rw [hlevel t r s ha.symm hb.symm] at hl
    refine ⟨nonneg_of_mul_nonneg_right hl hQ, fun hm' => ?_⟩
    rw [hq] at hm'
    obtain ⟨he1, he2⟩ := huniq _ _ _ _ _ w1 w2 hm hm' (by
      rw [hlevel t r s ha.symm hb.symm, hlevel t r s' ha.symm hb.symm])
    simp only [uc, zc] at he1 he2
    field_simp at he1
    refine mul_left_cancel₀ hQ.ne' ?_
    linear_combination -(A i t * X.sgn x) * he1 - B i t * he2 -
      (A i t ^ 2 * (s - s')) * hsg
  · set sc : ℝ × ℝ × ℝ → ℝ := fun q =>
      (A i q.1 * q.2.1 - B i q.1 * q.2.2) / (A i q.1 ^ 2 + B i q.1 ^ 2) with hsc
    have hscc : Continuous sc := Continuous.div (by fun_prop) (by fun_prop) fun q => hAB i q.1
    obtain ⟨η, hη, hηsub⟩ := Metric.continuous_iff.1 hscc (t₀, 0, 0) ρ hρ
    set ρ' := min (η / 2) (η / (2 * X.unit)) with hρ'
    have hρ'0 : 0 < ρ' := lt_min (half_pos hη) (div_pos hη (mul_pos two_pos X.unit_pos))
    have h1 : Tendsto (fun p : ℝ × ℝ => (φ p.1, (A i p.1 ^ 2 + B i p.1 ^ 2) * p.2))
        (𝓝 (t₀, 0)) (𝓝 (v₀, 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp [hφ0])
    filter_upwards [h1.eventually (hF.eventually_exists hδ (v₀ := v₀) (by linarith) hρ'0),
      continuous_fst.continuousAt.eventually hpt, Metric.ball_mem_nhds (t₀, (0 : ℝ)) hη]
      with p hp ⟨hq, ha, hb⟩ hball h0
    obtain ⟨t, r⟩ := p
    simp only at hp hq ha hb h0 ⊢
    have hQ : 0 < A i t ^ 2 + B i t ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm (hAB i t))
    obtain ⟨u, z, hu', hz', hm, hl⟩ := hp (mul_nonneg hQ.le h0)
    set w₁ := -X.sgn x * X.unit * u with hw₁
    set w₂ := z + δ * profile (φ t) with hw₂
    refine ⟨sc (t, w₁, w₂), ?_, ?_⟩
    · have hd : dist ((t, w₁, w₂) : ℝ × ℝ × ℝ) (t₀, 0, 0) < η := by
        rw [mem_ball, Prod.dist_eq, max_lt_iff] at hball
        rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq w₁, Real.dist_eq w₂, sub_zero, sub_zero]
        refine max_lt hball.1 (max_lt ?_ ?_)
        · have : |w₁| = X.unit * |u| := by
            rw [hw₁]
            rcases X.sgn_eq x with e | e <;> rw [e] <;> simp [abs_mul, abs_of_pos X.unit_pos]
          rw [this]
          have h2 := mul_le_mul_of_nonneg_left (hu'.trans (min_le_right _ _)) X.unit_pos.le
          rw [show X.unit * (η / (2 * X.unit)) = η / 2 by field_simp] at h2
          linarith
        · linarith [hz'.trans (min_le_left _ _)]
      have := hηsub _ hd
      simp only [Real.dist_eq, sc, mul_zero, sub_zero, zero_div] at this
      exact this.le
    · have hb' : B₀ (φ t) = X.sgn x * (X.unit * B i t) := by
        rw [hb]
        field_simp
        linear_combination -(B₀ (φ t)) * hsg
      have hl' : A i t * w₂ + B i t * w₁ = (A i t ^ 2 + B i t ^ 2) * r := by
        rw [← hl, ← ha, hb', hw₁, hw₂]
        ring
      rw [hq]
      have e1 : B i t * r + A i t * sc (t, w₁, w₂) = w₁ := by
        simp only [sc]
        field_simp
        linear_combination -(B i t) * hl'
      have e2 : A i t * r - B i t * sc (t, w₁, w₂) = w₂ := by
        simp only [sc]
        field_simp
        linear_combination -(A i t) * hl'
      have hu2 : uc t r (sc (t, w₁, w₂)) = u := by
        simp only [uc]
        rw [e1, hw₁]
        field_simp
        linear_combination u * hsg
      have hz2 : zc t r (sc (t, w₁, w₂)) = z := by
        simp only [zc]
        rw [e2, hw₂]
        ring
      rw [hu2, hz2]
      exact hm

end BoxSystem.StateDiscs

end SkeinStructure.StateSurface

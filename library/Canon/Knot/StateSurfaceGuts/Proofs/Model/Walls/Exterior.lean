/-
Adapted exteriors of the surface of cans with tubes of an exact shape.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Walls.Sections
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Walls.SkewTubes
import Canon.Knot.StateSurface.Proofs.Model.FrameSections

/-!
# Exteriors of cans and bands

A link in diagram position has exteriors adapted to the surface of cans and bands for all small
radii, inside any neighbourhood of the link, and in the middle half of each undercrossing arc the
tube is exactly a round disc about `ζ = -1` in the coordinates of the sections `p = const`.  Off
these tubes the region above the projection plane off the surface stays connected: near the link
the surface is above the plane only where the frame has no height along the sections.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.hasSkewPoints_canSurface`
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.eventually_exit_canSurface`
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.eventually_exists_adapted_exterior`
-/

open Set Filter Topology Metric
open scoped Manifold NNReal

noncomputable section

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

variable {n : ℕ} {D : PlaneDiagram n}

namespace BoxSystem

variable {X : BoxSystem D}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {A B K : Fin n → ℝ → ℝ} {δ ε : ℝ}

/-- In a slanted frame along an undercrossing arc the coordinates are those of the slanted
sections. -/
theorem skewPoint_under
    (hax : ∀ x : D.crossings, ∀ v : ℝ, |v| ≤ 2 →
      L (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v)) =
        lift (X.box x (0, v)) (-(δ * profile v)))
    {c : ℝ}
    (hfr : ∀ (x : D.crossings) (v : ℝ) (k : ℤ), |v| ≤ 3 / 2 →
      A (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v) + k * (2 * Real.pi)) =
        frameA δ c v ∧
      B (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v) + k * (2 * Real.pi)) =
        X.sgn x * frameB v ∧
      K (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v) + k * (2 * Real.pi)) = slant v)
    (x : D.crossings) (k : ℤ) {v r s : ℝ} (hv : |v| ≤ 5 / 4)
    (hu : |v + slant v * (-(v * r + X.sgn x * (frameA δ c v * s)) / 2)| ≤ 3 / 2) :
    X.skewPoint L A B K (X.underComp x)
        (X.underParam x + X.sgn x * (X.unit * v) + k * (2 * Real.pi)) ⟨r, s⟩ =
      lift (X.box x (-(v * r + X.sgn x * (frameA δ c v * s)) / 2,
          v + slant v * (-(v * r + X.sgn x * (frameA δ c v * s)) / 2)))
        (-(δ * profile v) + (frameA δ c v * r - X.sgn x * (v * s))) := by
  have hne := X.unit_pos.ne'
  have hsg := X.sgn_mul_sgn x
  obtain ⟨hA, hB, hK⟩ := hfr x v k (by linarith)
  rw [frameB_eq hv] at hB
  set i := X.underComp x
  set t := X.underParam x + X.sgn x * (X.unit * v) + k * (2 * Real.pi)
  set u := -(v * r + X.sgn x * (frameA δ c v * s)) / 2 with hudef
  have hz : L i t 2 = -(δ * profile v) := by
    rw [(L.periodic i).int_mul k _, hax x v (by linarith)]
    simp [lift]
  have hω : -X.sgn x * X.skewWidth A B i t ⟨r, s⟩ / X.unit = u := by
    simp only [skewWidth, hA, hB, hudef]
    field_simp
    linear_combination -(v * r) * hsg
  have ht : t - K i t * X.skewWidth A B i t ⟨r, s⟩ =
      X.underParam x + X.sgn x * (X.unit * (v + slant v * u)) + k * (2 * Real.pi) := by
    rw [hK, ← hω]
    generalize X.skewWidth A B i t ⟨r, s⟩ = W
    simp only [t]
    field_simp
    linear_combination slant v * W * hsg
  simp only [skewPoint, ht, hA, hB, hz]
  rw [show ∀ a w, X.lateral i (a + k * (2 * Real.pi)) w = X.lateral i a w from fun a w =>
    (X.lateral_periodic i w).int_mul k a, X.lateral_under x hu, hω]
  congr 1
  ring

namespace StateDiscs

variable (S : X.StateDiscs)

/-- Along the edges outside the boxes the surface of cans has one point in each section. -/
theorem hasSkewPoints_edge (hε : 0 < ε) (hA : ∀ i, Continuous (A i)) (hB : ∀ i, Continuous (B i))
    (hflat : ∀ i r, (∀ x : D.crossings, D i r ∉ X.box x '' square) → L i r = lift (D i r) 0)
    {i : Fin n} {t₀ : ℝ} (h : D i t₀ ∉ ⋃ x, X.box x '' square)
    (hAK : ∀ᶠ t in 𝓝 t₀, A i t < 0 ∧ K i t = 0) :
    X.HasSkewPoints L A B K (S.canSurface δ hε) i t₀ := by
  have hA' := hA i
  have hB' := hB i
  have hlat : Continuous fun p : ℝ × ℝ => X.lateral i p.1 p.2 :=
    (X.contDiff_lateral i).continuous
  have hpt : ∀ᶠ t in 𝓝 t₀, (A i t < 0 ∧ ∀ r s, X.skewPoint L A B K i t ⟨r, s⟩ =
      lift (X.lateral i t (X.skewWidth A B i t ⟨r, s⟩)) (A i t * r - B i t * s)) := by
    filter_upwards [hAK, (D.contDiff i).continuous.continuousAt.eventually
      (X.isCompact_boxes.isClosed.isOpen_compl.mem_nhds h)] with t ht hout
    have hz : L i t = lift (D i t) 0 := hflat i t fun x hx => hout (mem_iUnion.2 ⟨x, hx⟩)
    exact ⟨ht.1, fun r s => by simp [skewPoint, ht.2, hz, lift]⟩
  have hmem : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (t₀, 0, 0),
      (lift (X.lateral i p.1 p.2.1) p.2.2 ∈ S.canSurface δ hε ↔ p.2.1 = 0 ∧ p.2.2 ≤ 0) := by
    have hc : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1) := by fun_prop
    filter_upwards [(hc.tendsto' (t₀, 0, 0) (t₀, 0) rfl).eventually
        (eventually_mem_stateCurves_lateral h),
      (((hlat.comp hc).tendsto' (t₀, 0, 0) (D i t₀) (X.lateral_zero i t₀))).eventually
        (X.isCompact_boxes.isClosed.isOpen_compl.mem_nhds h),
      (continuous_snd.snd.continuousAt (x := ((t₀, 0, 0) : ℝ × ℝ × ℝ))).eventually_const_lt
        (show -3 * ε < 0 by linarith)] with p hp hout hz
    rw [S.mem_canSurface_iff hε, hp]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨j, -, h2⟩ | ⟨y, s, hs, e, he, heq⟩)
      · exact ⟨h1, h2.2⟩
      · linarith [S.depth_nonneg j (X.lateral i p.1 p.2.1)]
      · refine (hout (mem_iUnion.2 ⟨y, _, ?_, (lift_inj.1 heq).1.symm⟩)).elim
        exact ⟨⟨by nlinarith [hs.1, hs.2, he.1, he.2], by nlinarith [hs.1, hs.2, he.1, he.2]⟩,
          by nlinarith [hs.1, hs.2, he.1, he.2], by nlinarith [hs.1, hs.2, he.1, he.2]⟩
    · exact fun hp' => Or.inl ⟨hp'.1, hz.le, hp'.2⟩
  have hmap : Continuous fun p : ℝ × ℝ × ℝ =>
      (p.1, X.skewWidth A B i p.1 ⟨p.2.1, p.2.2⟩, A i p.1 * p.2.1 - B i p.1 * p.2.2) := by
    simp only [skewWidth]
    fun_prop
  have hmap0 := hmap.tendsto' (t₀, 0, 0) (t₀, 0, 0) (by simp [skewWidth])
  have hu := X.unit_pos
  refine ⟨?_, fun ρ hρ => ?_⟩
  · have hc1 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2.1) := by fun_prop
    have hc2 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2.2) := by fun_prop
    filter_upwards [(hc1.tendsto' (t₀, 0, 0, 0) (t₀, 0, 0) rfl).eventually (hmap0.eventually hmem),
      (hc2.tendsto' (t₀, 0, 0, 0) (t₀, 0, 0) rfl).eventually (hmap0.eventually hmem),
      continuous_fst.continuousAt.eventually hpt] with ⟨t, r, s, s'⟩ e1 e2 ⟨ha, hq⟩ hm
    simp only at e1 e2 ha hq hm ⊢
    rw [hq, e1] at hm
    obtain ⟨hω, hz⟩ := hm
    have hlin : B i t * r + A i t * s = 0 :=
      (mul_eq_zero.1 hω).resolve_left (div_pos hu two_pos).ne'
    refine ⟨nonneg_of_mul_nonneg_right (a := A i t ^ 2 + B i t ^ 2) ?_
      (by nlinarith [sq_nonneg (B i t), mul_pos_of_neg_of_neg ha ha]), fun hm' => ?_⟩
    · have e : (A i t ^ 2 + B i t ^ 2) * r = A i t * (A i t * r - B i t * s) := by
        linear_combination B i t * hlin
      rw [e]
      exact mul_nonneg_of_nonpos_of_nonpos ha.le hz
    · rw [hq, e2] at hm'
      have hlin' : B i t * r + A i t * s' = 0 :=
        (mul_eq_zero.1 hm'.1).resolve_left (div_pos hu two_pos).ne'
      exact mul_left_cancel₀ ha.ne (by linarith)
  · have ha0 : A i t₀ ≠ 0 := hAK.self_of_nhds.1.ne
    have hs : ContinuousAt (fun p : ℝ × ℝ => -(B i p.1 * p.2) / A i p.1) (t₀, 0) :=
      ContinuousAt.div (by fun_prop) (by fun_prop) ha0
    have hc3 : ContinuousAt (fun p : ℝ × ℝ => (p.1, p.2, -(B i p.1 * p.2) / A i p.1)) (t₀, 0) :=
      continuous_fst.continuousAt.prodMk (continuous_snd.continuousAt.prodMk hs)
    have hc3' : Tendsto (fun p : ℝ × ℝ => (p.1, p.2, -(B i p.1 * p.2) / A i p.1)) (𝓝 (t₀, 0))
        (𝓝 (t₀, 0, 0)) := by simpa using hc3.tendsto
    filter_upwards [hc3'.eventually (hmap0.eventually hmem),
      hs.abs.eventually_lt_const (show |-(B i (t₀, (0 : ℝ)).1 * (t₀, (0 : ℝ)).2) /
        A i (t₀, (0 : ℝ)).1| < ρ by simpa using hρ),
      continuous_fst.continuousAt.eventually hpt] with ⟨t, r⟩ e hs' ⟨ha, hq⟩ hr
    simp only at e hs' ha hq hr ⊢
    refine ⟨_, hs'.le, ?_⟩
    rw [hq, e]
    have hlin : A i t * (-(B i t * r) / A i t) = -(B i t * r) := mul_div_cancel₀ _ ha.ne
    refine ⟨by simp only [skewWidth]; rw [hlin]; ring, le_of_not_gt fun hpos => ?_⟩
    have := mul_neg_of_neg_of_pos ha hpos
    rw [show A i t * (A i t * r - B i t * (-(B i t * r) / A i t)) =
      (A i t ^ 2 + B i t ^ 2) * r by linear_combination -(B i t) * hlin] at this
    exact this.not_ge (mul_nonneg (by positivity) hr)

/-- Along the overcrossing arcs the surface of cans has one point in each section. -/
theorem hasSkewPoints_over (hε : 0 < ε) (hδ : 0 < δ)
    (hax : ∀ x : D.crossings, ∀ u : ℝ, |u| ≤ 2 →
      L (X.overComp x) (X.overParam x + X.unit * u) = lift (X.box x (u, 0)) (δ * profile u))
    (hfr : ∀ (x : D.crossings) (u : ℝ) (k : ℤ), |u| ≤ 3 / 2 →
      A (X.overComp x) (X.overParam x + X.unit * u + k * (2 * Real.pi)) = -1 ∧
      B (X.overComp x) (X.overParam x + X.unit * u + k * (2 * Real.pi)) = 0 ∧
      K (X.overComp x) (X.overParam x + X.unit * u + k * (2 * Real.pi)) = 0)
    (x : D.crossings) {u₀ : ℝ} (h₀ : |u₀| ≤ 1) (k : ℤ) :
    X.HasSkewPoints L A B K (S.canSurface δ hε) (X.overComp x)
      (X.overParam x + X.unit * u₀ + k * (2 * Real.pi)) := by
  have he := X.unit_pos.ne'
  set i := X.overComp x
  set t₀ := X.overParam x + X.unit * u₀ + k * (2 * Real.pi) with ht₀
  set φ : ℝ → ℝ := fun t => (t - X.overParam x - k * (2 * Real.pi)) / X.unit with hφ
  have hφc : Continuous φ := by fun_prop
  have hφ0 : φ t₀ = u₀ := by rw [hφ, ht₀]; field_simp; ring
  have hpc := contDiff_profile.continuous
  have hpt : ∀ᶠ t in 𝓝 t₀, ∀ r s, X.skewPoint L A B K i t ⟨r, s⟩ =
      lift (X.box x (φ t, -s / 2)) (δ * profile (φ t) - r) := by
    filter_upwards [((hφc.abs).tendsto' t₀ |u₀| (by rw [hφ0])).eventually_lt_const
      (show |u₀| < 3 / 2 by linarith)] with t hlt r s
    have e : X.overParam x + X.unit * φ t + k * (2 * Real.pi) = t := by
      simp only [φ]
      field_simp
      ring
    obtain ⟨hA, hB, hK⟩ := hfr x (φ t) k hlt.le
    rw [e] at hA hB hK
    have hz : L i t 2 = δ * profile (φ t) := by
      conv_lhs => rw [← e]
      rw [(L.periodic i).int_mul k _, hax x _ (by linarith)]
      simp [lift]
    have hlat : X.lateral i t (X.unit / 2 * (-s)) = X.box x (φ t, -s / 2) := by
      conv_lhs => rw [← e]
      rw [show ∀ a w, X.lateral i (a + k * (2 * Real.pi)) w = X.lateral i a w from fun a w =>
          (X.lateral_periodic i w).int_mul k a, X.lateral_over x hlt.le]
      congr 2
      field_simp
    rw [mul_neg] at hlat
    simp [skewPoint, skewWidth, show A i t = -1 from hA, show B i t = 0 from hB,
      show K i t = 0 from hK, hz, hlat, sub_eq_add_neg]
  refine ⟨?_, fun ρ hρ => ?_⟩
  · have hmap : Tendsto (fun p : ℝ × ℝ × ℝ × ℝ =>
        (φ p.1, -p.2.2.1 / 2, -p.2.2.2 / 2, δ * profile (φ p.1) - p.2.1)) (𝓝 (t₀, 0, 0, 0))
        (𝓝 (u₀, 0, 0, δ * profile u₀)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp [hφ0])
    filter_upwards [hmap.eventually (S.eventually_unique_over hε hδ x h₀),
      continuous_fst.continuousAt.eventually hpt] with ⟨t, r, s, s'⟩ hp hq hm
    simp only at hp hq hm ⊢
    rw [hq] at hm
    refine ⟨by linarith [(hp hm).1], fun hm' => ?_⟩
    rw [hq] at hm'
    linarith [(hp hm).2 hm']
  · have hmap : Tendsto (fun p : ℝ × ℝ => (φ p.1, p.2)) (𝓝 (t₀, 0)) (𝓝 (u₀, 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp [hφ0])
    filter_upwards [hmap.eventually (S.eventually_exists_wall_over hε hδ x h₀ (half_pos hρ)),
      continuous_fst.continuousAt.eventually hpt] with p hp hq h0
    obtain ⟨v, hv, hm⟩ := hp h0
    refine ⟨-(2 * v), ?_, ?_⟩
    · rw [abs_neg, abs_mul, abs_two]
      linarith
    · rw [hq, neg_neg, mul_div_cancel_left₀ v two_ne_zero]
      exact hm

/-- Along the undercrossing arcs the surface of cans has one point in each section. -/
theorem hasSkewPoints_under {P : ℝ≥0} (hP : LipschitzWith P profile) (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hδε : δ < ε) (hAB : ∀ i t, A i t ^ 2 + B i t ^ 2 ≠ 0)
    (hax : ∀ x : D.crossings, ∀ v : ℝ, |v| ≤ 2 →
      L (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v)) =
        lift (X.box x (0, v)) (-(δ * profile v)))
    (hfr : ∀ (x : D.crossings) (v : ℝ) (k : ℤ), |v| ≤ 3 / 2 →
      A (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v) + k * (2 * Real.pi)) =
        frameA δ (1 / (8 * (P + 1))) v ∧
      B (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v) + k * (2 * Real.pi)) =
        X.sgn x * frameB v ∧
      K (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v) + k * (2 * Real.pi)) = slant v)
    (x : D.crossings) {v₀ : ℝ} (h₀ : |v₀| ≤ 1) (k : ℤ) :
    X.HasSkewPoints L A B K (S.canSurface δ hε) (X.underComp x)
      (X.underParam x + X.sgn x * (X.unit * v₀) + k * (2 * Real.pi)) := by
  have hne := X.unit_pos.ne'
  have hsg := X.sgn_mul_sgn x
  set i := X.underComp x
  set σ := X.sgn x
  set t₀ := X.underParam x + σ * (X.unit * v₀) + k * (2 * Real.pi) with ht₀
  set φ : ℝ → ℝ := fun t => σ * (t - X.underParam x - k * (2 * Real.pi)) / X.unit with hφ
  have hφc : Continuous φ := by fun_prop
  have hφ0 : φ t₀ = v₀ := by
    rw [hφ, ht₀]
    field_simp
    linear_combination (X.unit * v₀) * hsg
  have he : ∀ t, X.underParam x + σ * (X.unit * φ t) + k * (2 * Real.pi) = t := fun t => by
    simp only [φ]
    field_simp
    linear_combination (t - X.underParam x - k * (2 * Real.pi)) * hsg
  have hpc := contDiff_profile.continuous
  have hsc : Continuous slant := by unfold slant ramp; fun_prop
  set a : ℝ → ℝ := frameA δ (1 / (8 * ((P : ℝ) + 1))) with hadef
  have hac : Continuous a := by rw [hadef]; unfold frameA slant fade ramp; fun_prop
  have hQ : ∀ t, |φ t| ≤ 5 / 4 → 0 < a (φ t) ^ 2 + φ t ^ 2 := fun t ht => by
    obtain ⟨hA, hB, -⟩ := hfr x (φ t) k (by linarith)
    rw [he] at hA hB
    have := hAB i t
    rw [hA, hB, frameB_eq ht, mul_pow, show σ ^ 2 = 1 by rw [sq]; exact hsg, one_mul] at this
    exact lt_of_le_of_ne (by positivity) (Ne.symm this)
  have hnear : ∀ᶠ t in 𝓝 t₀, |φ t| < 5 / 4 :=
    ((hφc.abs).tendsto' t₀ |v₀| (by rw [hφ0])).eventually_lt_const (by linarith)
  set uc : ℝ → ℝ → ℝ → ℝ := fun t r s => -(φ t * r + σ * (a (φ t) * s)) / 2 with huc
  set ηc : ℝ → ℝ → ℝ → ℝ := fun t r s => a (φ t) * r - σ * (φ t * s) with hηc
  have hlevel : ∀ t r s, a (φ t) * ηc t r s - 2 * φ t * uc t r s =
      (a (φ t) ^ 2 + φ t ^ 2) * r := fun t r s => by simp only [uc, ηc]; ring
  have hpt : ∀ t r s, |φ t| ≤ 5 / 4 → |φ t + slant (φ t) * uc t r s| ≤ 3 / 2 →
      X.skewPoint L A B K i t ⟨r, s⟩ = lift (X.box x (uc t r s, φ t + slant (φ t) * uc t r s))
        (-(δ * profile (φ t)) + ηc t r s) := fun t r s ht hu => by
    have h := skewPoint_under hax hfr x k (r := r) (s := s) ht hu
    rwa [he] at h
  refine ⟨?_, fun ρ hρ => ?_⟩
  · have hmap : Tendsto (fun p : ℝ × ℝ × ℝ × ℝ => (φ p.1, uc p.1 p.2.1 p.2.2.1,
        uc p.1 p.2.1 p.2.2.2, ηc p.1 p.2.1 p.2.2.1, ηc p.1 p.2.1 p.2.2.2))
        (𝓝 (t₀, 0, 0, 0)) (𝓝 (v₀, 0, 0, 0, 0)) :=
      Continuous.tendsto' (by simp only [uc, ηc]; fun_prop) _ _ (by simp [uc, ηc, hφ0])
    have hbox : ∀ᶠ p : ℝ × ℝ × ℝ × ℝ in 𝓝 (t₀, 0, 0, 0),
        |φ p.1 + slant (φ p.1) * uc p.1 p.2.1 p.2.2.1| < 3 / 2 ∧
          |φ p.1 + slant (φ p.1) * uc p.1 p.2.1 p.2.2.2| < 3 / 2 :=
      ((Continuous.continuousAt (by simp only [uc]; fun_prop)).eventually_lt_const
        (by simp [uc, hφ0]; linarith)).and
      ((Continuous.continuousAt (by simp only [uc]; fun_prop)).eventually_lt_const
        (by simp [uc, hφ0]; linarith))
    filter_upwards [hmap.eventually (S.eventually_unique_under hP hε hδ hδ1 hδε x h₀), hbox,
      continuous_fst.continuousAt.eventually hnear] with ⟨t, r, s, s'⟩ hp ⟨hb, hb'⟩ ht hm
    simp only at hp hb hb' ht hm ⊢
    rw [hpt t r s ht.le hb.le] at hm
    obtain ⟨hnn, huniq⟩ := hp hm
    rw [hlevel] at hnn
    refine ⟨nonneg_of_mul_nonneg_right hnn (hQ t ht.le), fun hm' => ?_⟩
    rw [hpt t r s' ht.le hb'.le] at hm'
    obtain ⟨e1, e2⟩ := huniq hm' (by rw [hlevel, hlevel])
    simp only [uc, ηc] at e1 e2
    have e : (a (φ t) ^ 2 + φ t ^ 2) * (σ * (s - s')) = 0 := by
      linear_combination -2 * a (φ t) * e1 - φ t * e2
    have hσ0 : σ ≠ 0 := fun h0 => by simp [h0] at hsg
    exact sub_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 e).resolve_left
      (hQ t ht.le).ne')).resolve_left hσ0)
  · set q₀ := a v₀ ^ 2 + v₀ ^ 2 with hq₀
    have hq0 : 0 < q₀ := by simpa [hφ0] using hQ t₀ (by rw [hφ0]; linarith)
    set C := |a v₀| + 1
    set ρ' := min (1 / 4) (ρ * q₀ / (2 * (2 * C + 2))) with hρ'
    have hC : 0 < C := by positivity
    have hρ'0 : 0 < ρ' := lt_min (by norm_num) (by positivity)
    have hmap : Tendsto (fun p : ℝ × ℝ => (φ p.1, (a (φ p.1) ^ 2 + φ p.1 ^ 2) * p.2))
        (𝓝 (t₀, 0)) (𝓝 (v₀, 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp [hφ0])
    have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, 0),
        q₀ / 2 < a (φ p.1) ^ 2 + φ p.1 ^ 2 ∧ |a (φ p.1)| < C :=
      ((Continuous.continuousAt (by fun_prop)).eventually_const_lt
        (by simp only [hφ0, ← hq₀]; linarith)).and
      ((Continuous.continuousAt (by fun_prop)).eventually_lt_const
        (by simp only [hφ0]; exact lt_add_one _))
    filter_upwards [hmap.eventually (S.eventually_exists_wall_under hP hε hδ hδ1 x h₀ hρ'0), hev,
      continuous_fst.continuousAt.eventually hnear] with ⟨t, r⟩ hp ⟨hq, ha⟩ ht hr
    simp only at hp hq ha ht hr ⊢
    have hQt := hQ t ht.le
    obtain ⟨u, η, hu, hη, hm, hℓ⟩ := hp (mul_nonneg hQt.le hr)
    set Q := a (φ t) ^ 2 + φ t ^ 2 with hQdef
    set w := -(2 * a (φ t) * u + φ t * η) / Q with hw
    have hwQ : w * Q = -(2 * a (φ t) * u + φ t * η) := div_mul_cancel₀ _ hQt.ne'
    have hσσ : σ * (a (φ t) * (σ * w)) = a (φ t) * w := by
      linear_combination a (φ t) * w * hsg
    have hu' : uc t r (σ * w) = u := mul_left_cancel₀ hQt.ne' (by
      simp only [uc, hσσ]
      linear_combination -(1 / 2) * φ t * hℓ.symm - (1 / 2) * a (φ t) * hwQ + u * hQdef)
    have hη' : ηc t r (σ * w) = η := mul_left_cancel₀ hQt.ne' (by
      simp only [ηc, show σ * (φ t * (σ * w)) = φ t * w by linear_combination φ t * w * hsg]
      linear_combination a (φ t) * hℓ.symm - φ t * hwQ - η * hQdef)
    refine ⟨σ * w, ?_, ?_⟩
    · rw [abs_mul, show |σ| = 1 by rcases X.sgn_eq x with e | e <;> simp [σ, e], one_mul, hw,
        abs_div, abs_of_pos hQt, div_le_iff₀ hQt, abs_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      have h1 : 2 * |a (φ t)| * |u| + |φ t| * |η| ≤ (2 * C + 2) * ρ' := by
        nlinarith [abs_nonneg (a (φ t)), abs_nonneg (φ t), abs_nonneg u, abs_nonneg η]
      have h2 : ρ' * (2 * (2 * C + 2)) ≤ ρ * q₀ :=
        (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      nlinarith
    · rw [hpt t r (σ * w) ht.le ?_, hu', hη']
      · exact hm
      · rw [hu']
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (show 0 ≤ slant (φ t) from (ramp_mem _).1)]
        linarith [min_le_left (1 / 4) (ρ * q₀ / (2 * (2 * C + 2))),
          mul_le_of_le_one_left (abs_nonneg u) (show slant (φ t) ≤ 1 from (ramp_mem _).2)]

/-- A frame of an undercrossing arc and of the rest of the curves gives the surface of cans one
point in each section. -/
theorem hasSkewPoints_canSurface {P : ℝ≥0} (hP : LipschitzWith P profile) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδε : δ < ε) (hA : ∀ i, Continuous (A i))
    (hB : ∀ i, Continuous (B i)) (hAB : ∀ i t, A i t ^ 2 + B i t ^ 2 ≠ 0)
    (hax : ∀ x : D.crossings, ∀ u : ℝ, |u| ≤ 2 →
      L (X.overComp x) (X.overParam x + X.unit * u) = lift (X.box x (u, 0)) (δ * profile u) ∧
      L (X.underComp x) (X.underParam x + X.sgn x * (X.unit * u)) =
        lift (X.box x (0, u)) (-(δ * profile u)))
    (hflat : ∀ i r, (∀ x : D.crossings, D i r ∉ X.box x '' square) → L i r = lift (D i r) 0)
    (hout : ∀ i t, (∀ x : D.crossings,
        i = X.underComp x → t ∉ near (X.underParam x) (3 / 4 * X.unit)) →
      A i t < 0 ∧ K i t = 0)
    (hover : ∀ (x : D.crossings) (u : ℝ) (k : ℤ), |u| ≤ 3 / 2 →
      A (X.overComp x) (X.overParam x + X.unit * u + k * (2 * Real.pi)) = -1 ∧
      B (X.overComp x) (X.overParam x + X.unit * u + k * (2 * Real.pi)) = 0 ∧
      K (X.overComp x) (X.overParam x + X.unit * u + k * (2 * Real.pi)) = 0)
    (hunder : ∀ (x : D.crossings) (v : ℝ) (k : ℤ), |v| ≤ 3 / 2 →
      A (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v) + k * (2 * Real.pi)) =
        frameA δ (1 / (8 * (P + 1))) v ∧
      B (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v) + k * (2 * Real.pi)) =
        X.sgn x * frameB v ∧
      K (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v) + k * (2 * Real.pi)) = slant v)
    (i : Fin n) (t₀ : ℝ) : X.HasSkewPoints L A B K (S.canSurface δ hε) i t₀ := by
  by_cases h : D i t₀ ∈ ⋃ x, X.box x '' square
  · obtain ⟨x, u, hu, hs⟩ := exists_axis_of_mem_boxes h
    rcases hs with ⟨rfl, k, hk⟩ | ⟨rfl, k, hk⟩
    · rw [show t₀ = X.overParam x + X.unit * u + k * (2 * Real.pi) by linarith]
      exact S.hasSkewPoints_over hε hδ (fun y w hw => (hax y w hw).1) hover x (abs_le.2 hu) k
    · rw [show t₀ = X.underParam x + X.sgn x * (X.unit * u) + k * (2 * Real.pi) by linarith]
      exact S.hasSkewPoints_under hP hε hδ hδ1 hδε hAB (fun y w hw => (hax y w hw).2) hunder x
        (abs_le.2 hu) k
  · refine S.hasSkewPoints_edge hε hA hB hflat h ?_
    filter_upwards [(D.contDiff i).continuous.continuousAt.eventually
      (X.isCompact_boxes.isClosed.isOpen_compl.mem_nhds h)] with t ht
    refine hout i t fun x hi ⟨k, hk⟩ => ht (mem_iUnion.2
      ⟨x, (0, X.sgn x * (t - X.underParam x - k * (2 * Real.pi)) / X.unit), ?_, ?_⟩)
    · have : |X.sgn x * (t - X.underParam x - k * (2 * Real.pi)) / X.unit| ≤ 1 := by
        rw [abs_div, abs_mul, abs_of_pos X.unit_pos, div_le_one X.unit_pos]
        rcases X.sgn_eq x with e | e <;> rw [e] <;> simp <;> linarith [X.unit_pos]
      exact ⟨⟨by norm_num, by norm_num⟩, abs_le.1 this⟩
    · rw [X.box_snd, hi, mul_div_cancel₀ _ X.unit_pos.ne']
      refine D.apply_eq_of_sameParam ⟨rfl, -k, ?_⟩
      push_cast
      linear_combination (t - X.underParam x - k * (2 * Real.pi)) * X.sgn_mul_sgn x

/-- Where a small section of the frame reaches above the projection plane the frame leads down,
and it has no height along the section or the surface is not above the plane there. -/
theorem eventually_exit_canSurface {c : ℝ} (hc : 0 < c) (hε : 0 < ε) (hδ : 0 < δ) (hδε : δ < ε)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ i, Continuous (B i))
    (hax : ∀ x : D.crossings, ∀ u : ℝ, |u| ≤ 2 →
      L (X.overComp x) (X.overParam x + X.unit * u) = lift (X.box x (u, 0)) (δ * profile u) ∧
      L (X.underComp x) (X.underParam x + X.sgn x * (X.unit * u)) =
        lift (X.box x (0, u)) (-(δ * profile u)))
    (hout : ∀ i t, (∀ x : D.crossings,
        i = X.underComp x → t ∉ near (X.underParam x) (3 / 4 * X.unit)) →
      A i t < 0 ∧ K i t = 0)
    (hover : ∀ (x : D.crossings) (u : ℝ) (k : ℤ), |u| ≤ 3 / 2 →
      A (X.overComp x) (X.overParam x + X.unit * u + k * (2 * Real.pi)) = -1 ∧
      B (X.overComp x) (X.overParam x + X.unit * u + k * (2 * Real.pi)) = 0 ∧
      K (X.overComp x) (X.overParam x + X.unit * u + k * (2 * Real.pi)) = 0)
    (hunder : ∀ (x : D.crossings) (v : ℝ) (k : ℤ), |v| ≤ 3 / 2 →
      A (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v) + k * (2 * Real.pi)) =
        frameA δ c v ∧
      B (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v) + k * (2 * Real.pi)) =
        X.sgn x * frameB v ∧
      K (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v) + k * (2 * Real.pi)) = slant v)
    (i : Fin n) (t₀ : ℝ) :
    ∀ᶠ p : ℝ × ℂ in 𝓝 (t₀, 0), 0 < X.skewPoint L A B K i p.1 p.2 2 →
      A i p.1 < 0 ∧ (B i p.1 = 0 ∨ X.skewPoint L A B K i p.1 p.2 ∉ S.canSurface δ hε) := by
  have hA' := hA i
  have hB' := hB i
  have hne := X.unit_pos.ne'
  have hfst : Tendsto (fun p : ℝ × ℂ => p.1) (𝓝 (t₀, 0)) (𝓝 t₀) :=
    continuous_fst.tendsto' _ _ rfl
  by_cases h : D i t₀ ∈ ⋃ x, X.box x '' square
  · obtain ⟨x, u, hu, hs⟩ := exists_axis_of_mem_boxes h
    rcases hs with ⟨rfl, k, hk⟩ | ⟨rfl, k, hk⟩
    · -- over a box the frame is vertical
      set φ : ℝ → ℝ := fun t => (t - X.overParam x - k * (2 * Real.pi)) / X.unit
      have hφ0 : φ t₀ = u := by simp only [φ]; field_simp; linarith
      filter_upwards [hfst.eventually (((Continuous.continuousAt (f := fun t => |φ t|)
        (by fun_prop)).eventually_lt_const (show |φ t₀| < 3 / 2 by
          rw [hφ0]; linarith [abs_le.2 hu])))] with p hp _
      obtain ⟨hA0, hB0, -⟩ := hover x (φ p.1) k hp.le
      rw [show X.overParam x + X.unit * φ p.1 + k * (2 * Real.pi) = p.1 by
        simp only [φ]; field_simp; ring] at hA0 hB0
      exact ⟨by rw [hA0]; norm_num, Or.inl hB0⟩
    · set σ := X.sgn x
      have hsg : σ * σ = 1 := X.sgn_mul_sgn x
      set φ : ℝ → ℝ := fun t => σ * (t - X.underParam x - k * (2 * Real.pi)) / X.unit
      have ht₀ : t₀ = X.underParam x + σ * (X.unit * u) + k * (2 * Real.pi) := by linarith
      have hφc : Continuous φ := by fun_prop
      have hφ0 : φ t₀ = u := by
        simp only [φ, ht₀]
        field_simp
        linear_combination (X.unit * u) * hsg
      have he : ∀ t, X.underParam x + σ * (X.unit * φ t) + k * (2 * Real.pi) = t := fun t => by
        simp only [φ]
        field_simp
        linear_combination (t - X.underParam x - k * (2 * Real.pi)) * hsg
      rcases (abs_le.2 hu).lt_or_eq with hlt | heq
      · -- the inner part of the arc is below the plane
        have hz : L (X.underComp x) t₀ 2 < 0 := by
          rw [ht₀, (L.periodic _).int_mul k _, (hax x u (by linarith)).2]
          simpa [lift] using mul_pos hδ (profile_pos hlt)
        have hcont : Continuous fun p : ℝ × ℂ => L (X.underComp x) p.1 2 +
            (A (X.underComp x) p.1 * p.2.re - B (X.underComp x) p.1 * p.2.im) :=
          (((PiLp.continuous_apply 2 _ 2).comp (L.contMDiff _).continuous).comp
            continuous_fst).add (by fun_prop)
        filter_upwards [(hcont.continuousAt (x := (t₀, (0 : ℂ)))).eventually_lt_const
          (show _ < (0 : ℝ) by simpa using hz)] with p hp hpos
        simp [skewPoint, lift] at hpos
        linarith
      -- near the ends the band and the wall are below the plane
      set uc : ℝ × ℂ → ℝ := fun p => -(φ p.1 * p.2.re + σ * (frameA δ c (φ p.1) * p.2.im)) / 2
      set ηc : ℝ × ℂ → ℝ := fun p => frameA δ c (φ p.1) * p.2.re - σ * (φ p.1 * p.2.im)
      have hmap : Tendsto (fun p : ℝ × ℂ => (φ p.1, uc p, ηc p)) (𝓝 (t₀, 0))
          (𝓝 (u, 0, 0)) := by
        have hac : Continuous (frameA δ c) := by
          have := contDiff_profile.continuous
          unfold frameA slant fade ramp
          fun_prop
        exact Continuous.tendsto' (by simp only [uc, ηc]; fun_prop) _ _ (by simp [uc, ηc, hφ0])
      filter_upwards [hmap.eventually (S.eventually_cases_under hε hδ hδε x (abs_le.2 hu)),
        hfst.eventually ((Continuous.continuousAt (f := fun t => |φ t|) (by fun_prop))
          |>.eventually_lt_const (show |φ t₀| < 5 / 4 by rw [hφ0, heq]; norm_num)),
        hfst.eventually ((Continuous.continuousAt (f := fun t => |φ t|) (by fun_prop))
          |>.eventually_const_lt (show 4 / 5 < |φ t₀| by rw [hφ0, heq]; norm_num))]
        with ⟨t, w⟩ hcases hlt hgt hpos
      simp only at hcases hlt hgt hpos ⊢
      have hsl : slant (φ t) = 0 := slant_eq_zero (by linarith)
      obtain ⟨hA0, -, -⟩ := hunder x (φ t) k (by linarith)
      rw [he] at hA0
      refine ⟨hA0 ▸ frameA_neg hc (by linarith), Or.inr fun hm => ?_⟩
      have hpt := skewPoint_under (fun y v hv => (hax y v hv).2) hunder x k (v := φ t) (r := w.re)
        (s := w.im) hlt.le (by rw [hsl, zero_mul, add_zero]; linarith)
      rw [he, Complex.eta] at hpt
      rw [hpt] at hm hpos
      replace hpos : 0 < -(δ * profile (φ t)) + ηc (t, w) := by simpa [lift, ηc] using hpos
      rcases hcases hm with ⟨τ, hτ, -, -, hz⟩ | ⟨-, -, -, -, hz⟩
      · rw [hsl, sub_zero] at hz
        have hend : bandDrop δ 1 (φ t) (1 / 4) = δ * profile (φ t) :=
          bandDrop_of_end zero_le_one (by norm_num) (by linarith)
        rcases hτ.2.lt_or_eq with hlt' | rfl
        · linarith [(bandDrop_le (v := φ t) hδ ⟨zero_le_one, le_rfl⟩ hτ.1 hlt' le_rfl).1]
        · linarith
      · linarith
  · -- outside the boxes the surface is the walls below the plane
    have hnhds : (⋃ x, X.box x '' square)ᶜ ∈ 𝓝 (D i t₀) :=
      X.isCompact_boxes.isClosed.isOpen_compl.mem_nhds h
    have hw : Continuous fun p : ℝ × ℂ => (p.1, X.skewWidth A B i p.1 p.2) := by
      unfold skewWidth
      fun_prop
    filter_upwards [(((X.contDiff_lateral i).continuous.comp hw).tendsto' (t₀, 0) (D i t₀)
        (by simp [skewWidth, X.lateral_zero])).eventually hnhds,
      hfst.eventually ((D.contDiff i).continuous.continuousAt.eventually hnhds)]
      with ⟨t, w⟩ hq ht hpos
    obtain ⟨hAt, hKt⟩ := hout i t fun x hi ⟨k, hk⟩ => ht (mem_iUnion.2
      ⟨x, (0, X.sgn x * (t - X.underParam x - k * (2 * Real.pi)) / X.unit), by
        have : |X.sgn x * (t - X.underParam x - k * (2 * Real.pi)) / X.unit| ≤ 1 := by
          rw [abs_div, abs_mul, abs_of_pos X.unit_pos, div_le_one X.unit_pos]
          rcases X.sgn_eq x with e | e <;> rw [e] <;> simp <;> linarith [X.unit_pos]
        exact ⟨⟨by norm_num, by norm_num⟩, abs_le.1 this⟩, by
        rw [X.box_snd, hi, mul_div_cancel₀ _ hne]
        refine D.apply_eq_of_sameParam ⟨rfl, -k, ?_⟩
        push_cast
        linear_combination (t - X.underParam x - k * (2 * Real.pi)) * X.sgn_mul_sgn x⟩)
    refine ⟨hAt, Or.inr fun hm => ?_⟩
    simp only [Function.comp_apply] at hq
    simp [skewPoint, hKt, lift] at hpos
    simp only [skewPoint, hKt, zero_mul, sub_zero] at hm
    rcases (S.mem_canSurface_iff hε).1 hm with ⟨-, h2⟩ | ⟨j, -, h2⟩ | ⟨y, s, hs, e, he, heq⟩
    · linarith [h2.2]
    · linarith [S.depth_nonneg j (X.lateral i t (X.skewWidth A B i t w))]
    · refine hq (mem_iUnion.2 ⟨y, _, ?_, (lift_inj.1 heq).1.symm⟩)
      exact ⟨⟨by nlinarith [hs.1, hs.2, he.1, he.2], by nlinarith [hs.1, hs.2, he.1, he.2]⟩,
        by nlinarith [hs.1, hs.2, he.1, he.2], by nlinarith [hs.1, hs.2, he.1, he.2]⟩

/-- **Exteriors of cans and bands with round middles.** For all small radii `r` there is an
exterior adapted to the surface of cans and bands, inside any neighbourhood of the link, in which
the tube of each undercrossing arc is `‖ζ + 1‖ < r` in the sections `p` of its middle half, and
off which the connected region above the plane off the surface stays connected. -/
theorem eventually_exists_adapted_exterior (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδε : δ < ε)
    (hL : D.IsProjectionOf L)
    (hax : ∀ x : D.crossings, ∀ u : ℝ, |u| ≤ 2 →
      L (X.overComp x) (X.overParam x + X.unit * u) = lift (X.box x (u, 0)) (δ * profile u) ∧
      L (X.underComp x) (X.underParam x + X.sgn x * (X.unit * u)) =
        lift (X.box x (0, u)) (-(δ * profile u)))
    (hflat : ∀ i r, (∀ x : D.crossings, D i r ∉ X.box x '' square) → L i r = lift (D i r) 0)
    (hupper : IsPreconnected ({P : EuclideanSpace ℝ (Fin 3) | 0 < P 2} \ S.canSurface δ hε))
    {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : IsOpen U)
    (hLU : L.toSphere.carrier ⊆ U) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ E,
      L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' S.canSurface δ hε) E ∧ Eᶜ ⊆ U ∧
      IsPreconnected (Knot.stereoInv '' ({P | 0 < P 2} \ S.canSurface δ hε) ∩ interior E) ∧
      ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
        (Knot.stereoInv (X.sectionPoint δ x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖) := by
  obtain ⟨P, hP⟩ := exists_lipschitzWith_profile
  obtain ⟨A, B, K, hA, hB, hK, hAper, hBper, hKper, hAB, hout, hover, hunder⟩ :=
    X.exists_slantFrame hδ (show 0 < 1 / (8 * ((P : ℝ) + 1)) by positivity)
  set M : Fin n → Set ℝ := fun i => {t | ∃ (x : D.crossings) (k : ℤ) (v : ℝ), i = X.underComp x ∧
    |v| ≤ 1 / 2 ∧ t = X.underParam x + X.sgn x * (X.unit * v) + k * (2 * Real.pi)}
  have hM : ∀ i, ∀ t ∈ M i, ∀ r ∈ Icc (0 : ℝ) (1 / 4),
      X.skewPoint L A B K i t (r : ℂ) ∈ S.canSurface δ hε := by
    rintro i _ ⟨x, k, v, rfl, hv, rfl⟩ r hr
    have hsl := slant_eq_one hv
    have hc : (r : ℂ) = ⟨r, 0⟩ := Complex.ext (by simp) (by simp)
    rw [hc, skewPoint_under (fun y w hw => (hax y w hw).2) hunder x k (by linarith) (by
      simp only [mul_zero, add_zero, hsl, one_mul]
      refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [(abs_le.1 hv).1, (abs_le.1 hv).2, hr.1, hr.2]),
      S.mem_canSurface_iff hε]
    refine Or.inr (Or.inr ⟨x, ?_⟩)
    have hb := X.band_under_mem (δ := δ) x (v := v) (χ := 1) (τ := r / 2)
      ⟨zero_le_one, le_rfl⟩ ⟨by linarith [hr.1], by linarith [hr.2]⟩ (by simp; linarith)
    convert hb using 2
    · congr 1
      simp only [mul_zero, add_zero, hsl, Prod.mk.injEq]
      constructor <;> ring
    · simp only [mul_zero, sub_zero, frameA_eq hv, bandDrop, sub_self, zero_mul, add_zero,
        mul_one, div_one]
      ring
  obtain ⟨η, hη, htubes⟩ := exists_round_exteriors_of_skewPoints hL hA hB hK hAper hBper hKper
    hAB (S.isCompact_canSurface hε).isClosed
    (S.hasSkewPoints_canSurface hP hε hδ hδ1 hδε hA hB hAB hax hflat hout hover hunder) M
    (by norm_num : (0 : ℝ) < 1 / 4) hM
    (S.eventually_exit_canSurface (by positivity) hε hδ hδε hA hB hax hout hover hunder) hupper
  -- the sections away from the tubes miss the link
  have hpc := contDiff_profile.continuous
  set K₀ := ⋃ x : D.crossings, (fun q : ℝ × ℂ => X.sectionPoint δ x q.1 q.2) ''
    (Icc (-(1 / 2)) (1 / 2) ×ˢ (closedBall (-1) (1 / 2) ∩ {ζ : ℂ | η ≤ ‖ζ + 1‖}))
  have hK₀ : IsCompact K₀ := isCompact_iUnion fun x =>
    (isCompact_Icc.prod ((isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (by fun_prop)))).image
      (liftHomeo.continuous.comp (((X.continuous_box x).comp (by fun_prop)).prodMk (by fun_prop)))
  have hball : ∀ {ζ : ℂ}, ζ ∈ closedBall (-1 : ℂ) (1 / 2) ↔ ‖ζ + 1‖ ≤ 1 / 2 := fun {ζ} => by
    rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
  have hmiss : ∀ i t, L i t ∉ K₀ := by
    intro i t hmem
    obtain ⟨x, ⟨p, ζ⟩, ⟨⟨hp1, hp2⟩, hζ, hζη⟩, he⟩ := mem_iUnion.1 hmem
    rw [hball] at hζ
    simp only [mem_ofPred_eq] at hζη
    simp only [sectionPoint] at he
    set h := δ * profile p with hh
    set w := ζ * ⟨p, h⟩ with hw
    have hpos : 0 < h := mul_pos hδ (profile_pos (abs_lt.2 ⟨by linarith, by linarith⟩))
    have h1 : h ≤ 1 := (mul_le_of_le_one_right hδ.le (profile_le_one p)).trans hδ1
    have hre : |w.re| ≤ 2 := by
      rw [hw, Complex.mul_re]
      have g1 := (Complex.abs_re_le_norm (ζ + 1)).trans hζ
      have g2 := (Complex.abs_im_le_norm (ζ + 1)).trans hζ
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero,
        abs_le] at g1 g2 ⊢
      exact ⟨by nlinarith, by nlinarith⟩
    have hwide : (((p + w.re) / 2, (w.re - p) / 2) : ℝ × ℝ) ∈ wide :=
      ⟨⟨by linarith [(abs_le.1 hre).1], by linarith [(abs_le.1 hre).2]⟩,
        by linarith [(abs_le.1 hre).1], by linarith [(abs_le.1 hre).2]⟩
    have hproj : D i t = X.box x ((p + w.re) / 2, (w.re - p) / 2) := by
      rw [hL.1 i t, ← he]
      ext l
      fin_cases l <;> simp [lift, vertProj]
    have hper : ∀ {j : Fin n} {t' : ℝ}, SameParam i j t t' → L i t = L j t' := by
      rintro _ t' ⟨rfl, k, hk⟩
      rw [show t = t' + k * (2 * Real.pi) by linarith]
      exact (L.periodic i).int_mul k t'
    have hP0 : (⟨p, h⟩ : ℂ) ≠ 0 := fun h0 => hpos.ne' (congrArg Complex.im h0)
    rcases X.axes_of_mem x hwide hproj with ⟨h0, hs⟩ | ⟨h0, hs⟩ <;> simp only at h0 hs
    · have hre' : w.re = p := by linarith
      rw [hper hs, (hax x _ (by rw [hre', abs_le]; constructor <;> linarith)).1] at he
      have him : w.im = h := by
        rw [(lift_inj.1 he).2, hre', show (p + p) / 2 = p by ring]
      have : ζ = 1 := mul_right_cancel₀ hP0 (by
        rw [one_mul, ← hw]; exact Complex.ext hre' him)
      rw [this] at hζ
      norm_num at hζ
    · have hre' : w.re = -p := by linarith
      rw [hper hs, (hax x _ (by rw [hre', abs_le]; constructor <;> linarith)).2] at he
      have him : w.im = -h := by
        rw [(lift_inj.1 he).2, hre', show (-p - p) / 2 = -p by ring, profile_neg]
      have : ζ = -1 := mul_right_cancel₀ hP0 (by
        rw [neg_one_mul, ← hw]; exact Complex.ext (by simpa using hre') (by simpa using him))
      rw [this, neg_add_cancel, norm_zero] at hζη
      linarith
  set U' := U ∩ (Knot.stereoInv '' K₀)ᶜ
  have hLU' : L.toSphere.carrier ⊆ U' := fun q hq => ⟨hLU hq, by
    rintro ⟨y, hy, rfl⟩
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hq
    rw [Knot.Link.toSphere_apply] at ht
    exact hmiss i t (Knot.stereoInv_injective ht ▸ hy)⟩
  filter_upwards [htubes U' (hU.inter (hK₀.image
    Knot.isOpenEmbedding_stereoInv.continuous).isClosed.isOpen_compl) hLU',
    Ioo_mem_nhdsGT hη] with r ⟨E, hE, hEU, hconn, hround⟩ hr
  refine ⟨E, hE, hEU.trans inter_subset_left, hconn, fun x p ζ hp hζ => ?_⟩
  by_cases hsmall : ‖ζ + 1‖ < η
  · have hv : |(-p)| ≤ 1 / 2 := by rwa [abs_neg]
    have hnorm : ‖(⟨1 + ζ.re, X.sgn x * ζ.im⟩ : ℂ)‖ = ‖ζ + 1‖ := by
      rw [Complex.norm_def, Complex.norm_def]
      congr 1
      simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
        Complex.one_im, add_zero]
      linear_combination ζ.im ^ 2 * X.sgn_mul_sgn x
    have h1 : δ * profile p ≤ 1 := (mul_le_of_le_one_right hδ.le (profile_le_one p)).trans hδ1
    have g1 := abs_le.1 ((Complex.abs_re_le_norm (ζ + 1)).trans hζ)
    have g2 := abs_le.1 ((Complex.abs_im_le_norm (ζ + 1)).trans hζ)
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at g1 g2
    have h := hround (X.underComp x) _ ⟨x, 0, -p, rfl, hv, rfl⟩ ⟨1 + ζ.re, X.sgn x * ζ.im⟩
      (by rwa [hnorm])
    rw [skewPoint_under (fun y w hw => (hax y w hw).2) hunder x 0 (by linarith) ?_, hnorm] at h
    · convert h using 4
      simp only [sectionPoint, frameA_eq hv, slant_eq_one hv, profile_neg, Complex.mul_re,
        Complex.mul_im]
      refine lift_inj.2 ⟨congrArg _ (Prod.ext ?_ ?_), ?_⟩
      · linear_combination (δ * profile p * ζ.im / 2) * X.sgn_mul_sgn x
      · linear_combination (δ * profile p * ζ.im / 2) * X.sgn_mul_sgn x
      · linear_combination -(p * ζ.im) * X.sgn_mul_sgn x
    · rw [slant_eq_one hv, frameA_eq hv, profile_neg, one_mul,
        show X.sgn x * (δ * profile p * (X.sgn x * ζ.im)) = δ * profile p * ζ.im by
          linear_combination δ * profile p * ζ.im * X.sgn_mul_sgn x]
      have h0 := mul_nonneg hδ.le (profile_nonneg p)
      obtain ⟨p1, p2⟩ := abs_le.1 hp
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · refine iff_of_true (by_contra fun hn => (hEU hn).2 ⟨_, mem_iUnion.2 ⟨x, (p, ζ),
      ⟨⟨(abs_le.1 hp).1, (abs_le.1 hp).2⟩, hball.2 hζ, not_lt.1 hsmall⟩, rfl⟩, rfl⟩) ?_
    linarith [hr.2, not_lt.1 hsmall]

end StateDiscs

end BoxSystem

end SkeinStructure.StateSurface

end

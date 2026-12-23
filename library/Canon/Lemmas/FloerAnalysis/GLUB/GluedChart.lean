/-
The chart family along a glued strip from chart families along two joined strips.
-/
import Canon.Lemmas.FloerAnalysis.TR.DiscChart

/-!
# The glued chart

Two chart families along strips from `x` to `y` and from `y` to `z` are joined if beyond a time
`R` they are the same near `y`.  Moving the first back by `T` and the second on by `T` then gives
a chart family along a strip from `x` to `z`, whose coefficients are those of the two families,
moved.

## Main definitions

* `FloerAnalysis.GLUB.glueTime`, `FloerAnalysis.GLUB.glueSet`: gluing in time of functions and of
  sets.
* `FloerAnalysis.GLUB.IsJoinedChart`: two chart families are joined.

## Main statements

* `FloerAnalysis.GLUB.IsJoinedChart.isDiscChart_glue`: the glued family is a chart family.
* `FloerAnalysis.GLUB.IsJoinedChart.coefficients_glue`: its coefficients.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FloerAnalysis.GLUB

variable {Z Y : Type*}

/-- The first function moved back by `T` up to the time zero, followed by the second moved on by
`T`. -/
def glueTime (T : ℝ) (f₁ f₂ : (ℝ × ℝ) × Z → Y) (q : (ℝ × ℝ) × Z) : Y :=
  if q.1.2 ≤ 0 then f₁ (q.1 + (0, T), q.2) else f₂ (q.1 + (0, -T), q.2)

/-- The points that lie in the first set moved back by `T`, before the time `T - R`, or in the
second moved on by `T`, after the time `R - T`. -/
def glueSet (T R : ℝ) (S₁ S₂ : Set ((ℝ × ℝ) × Z)) : Set ((ℝ × ℝ) × Z) :=
  {q | q.1.2 < T - R ∧ (q.1 + (0, T), q.2) ∈ S₁} ∪
    {q | R - T < q.1.2 ∧ (q.1 + (0, -T), q.2) ∈ S₂}

/-- Two sets and functions on them agree beyond `R` on the first and `-R` on the second. -/
def AgreeBeyond (R : ℝ) (f₁ f₂ : (ℝ × ℝ) × Z → Y) (S₁ S₂ : Set ((ℝ × ℝ) × Z)) : Prop :=
  ∀ (s t t' : ℝ) (v : Z), R < t → t' < -R →
    (((s, t), v) ∈ S₁ ↔ ((s, t'), v) ∈ S₂) ∧
      (((s, t), v) ∈ S₁ → f₁ ((s, t), v) = f₂ ((s, t'), v))

namespace AgreeBeyond

variable {R T : ℝ} {f₁ f₂ : (ℝ × ℝ) × Z → Y} {S₁ S₂ : Set ((ℝ × ℝ) × Z)}

/-- In the overlap of the two moved sets the moved functions agree. -/
theorem overlap (h : AgreeBeyond R f₁ f₂ S₁ S₂) {q : (ℝ × ℝ) × Z} (h₁ : R - T < q.1.2)
    (h₂ : q.1.2 < T - R) :
    ((q.1 + (0, T), q.2) ∈ S₁ ↔ (q.1 + (0, -T), q.2) ∈ S₂) ∧
      ((q.1 + (0, T), q.2) ∈ S₁ → f₁ (q.1 + (0, T), q.2) = f₂ (q.1 + (0, -T), q.2)) := by
  obtain ⟨⟨s, t⟩, v⟩ := q
  simp only at h₁ h₂
  simpa using h s (t + T) (t + -T) v (by linarith) (by linarith)

/-- Before the time `T - R` the glued function is the first one. -/
theorem glueTime_left (h : AgreeBeyond R f₁ f₂ S₁ S₂) {q : (ℝ × ℝ) × Z}
    (hq : q.1.2 < T - R) (hm : (q.1 + (0, T), q.2) ∈ S₁) :
    glueTime T f₁ f₂ q = f₁ (q.1 + (0, T), q.2) := by
  unfold glueTime
  split_ifs with h0
  · rfl
  · exact ((h.overlap (by linarith [not_le.1 h0]) hq).2 hm).symm

/-- After the time `R - T` the glued function is the second one. -/
theorem glueTime_right (h : AgreeBeyond R f₁ f₂ S₁ S₂) {q : (ℝ × ℝ) × Z}
    (hq : R - T < q.1.2) (hm : (q.1 + (0, -T), q.2) ∈ S₂) :
    glueTime T f₁ f₂ q = f₂ (q.1 + (0, -T), q.2) := by
  unfold glueTime
  split_ifs with h0
  · obtain ⟨hiff, heq⟩ := h.overlap (T := T) hq (by linarith)
    exact heq (hiff.2 hm)
  · rfl

/-- Up to the time zero a point of the glued set comes from the first set. -/
theorem mem_left_of_le (h : AgreeBeyond R f₁ f₂ S₁ S₂) {q : (ℝ × ℝ) × Z}
    (hq : q ∈ glueSet T R S₁ S₂) (h0 : q.1.2 ≤ 0) :
    q.1.2 < T - R ∧ (q.1 + (0, T), q.2) ∈ S₁ := by
  rcases hq with hq | ⟨ht, hm⟩
  · exact hq
  · exact ⟨by linarith, (h.overlap ht (by linarith)).1.2 hm⟩

/-- After the time zero a point of the glued set comes from the second set. -/
theorem mem_right_of_lt (h : AgreeBeyond R f₁ f₂ S₁ S₂) {q : (ℝ × ℝ) × Z}
    (hq : q ∈ glueSet T R S₁ S₂) (h0 : 0 < q.1.2) :
    R - T < q.1.2 ∧ (q.1 + (0, -T), q.2) ∈ S₂ := by
  rcases hq with ⟨ht, hm⟩ | hq
  · exact ⟨by linarith, (h.overlap (by linarith) ht).1.1 hm⟩
  · exact hq

end AgreeBeyond

/-- Inverse maps of families that agree beyond `R` agree there. -/
theorem AgreeBeyond.inverse {E : Type*} {R : ℝ} {Φ₁ Φ₂ : (ℝ × ℝ) × E → Y}
    {Ψ₁ Ψ₂ : (ℝ × ℝ) × Y → E} {V₁ V₂ : Set ((ℝ × ℝ) × E)} {W₁ W₂ : Set ((ℝ × ℝ) × Y)}
    (h : AgreeBeyond R Φ₁ Φ₂ V₁ V₂)
    (hl₁ : ∀ q ∈ V₁, (q.1, Φ₁ q) ∈ W₁ ∧ Ψ₁ (q.1, Φ₁ q) = q.2)
    (hl₂ : ∀ q ∈ V₂, (q.1, Φ₂ q) ∈ W₂ ∧ Ψ₂ (q.1, Φ₂ q) = q.2)
    (hr₁ : ∀ q ∈ W₁, (q.1, Ψ₁ q) ∈ V₁ ∧ Φ₁ (q.1, Ψ₁ q) = q.2)
    (hr₂ : ∀ q ∈ W₂, (q.1, Ψ₂ q) ∈ V₂ ∧ Φ₂ (q.1, Ψ₂ q) = q.2) :
    AgreeBeyond R Ψ₁ Ψ₂ W₁ W₂ := by
  intro s t t' w ht ht'
  refine ⟨⟨fun hw => ?_, fun hw => ?_⟩, fun hw => ?_⟩
  · obtain ⟨hV, hΦ⟩ := hr₁ _ hw
    obtain ⟨hiff, heq⟩ := h s t t' (Ψ₁ ((s, t), w)) ht ht'
    have := (hl₂ _ (hiff.1 hV)).1
    rwa [← heq hV, hΦ] at this
  · obtain ⟨hV, hΦ⟩ := hr₂ _ hw
    obtain ⟨hiff, heq⟩ := h s t t' (Ψ₂ ((s, t'), w)) ht ht'
    have := (hl₁ _ (hiff.2 hV)).1
    rwa [heq (hiff.2 hV), hΦ] at this
  · obtain ⟨hV, hΦ⟩ := hr₁ _ hw
    obtain ⟨hiff, heq⟩ := h s t t' (Ψ₁ ((s, t), w)) ht ht'
    have := (hl₂ _ (hiff.1 hV)).2
    rw [← heq hV, hΦ] at this
    exact this.symm

theorem isOpen_glueSet [TopologicalSpace Z] {T R : ℝ} {S₁ S₂ : Set ((ℝ × ℝ) × Z)}
    (h₁ : IsOpen S₁) (h₂ : IsOpen S₂) : IsOpen (glueSet T R S₁ S₂) :=
  ((isOpen_lt (continuous_snd.comp continuous_fst) continuous_const).inter
      (h₁.preimage (by fun_prop : Continuous fun q : (ℝ × ℝ) × Z => (q.1 + (0, T), q.2)))).union
    ((isOpen_lt continuous_const (continuous_snd.comp continuous_fst)).inter
      (h₂.preimage (by fun_prop : Continuous fun q : (ℝ × ℝ) × Z => (q.1 + (0, -T), q.2))))

/-- Near a point of the glued set the glued function is a moved one. -/
theorem AgreeBeyond.eventually_eq [TopologicalSpace Z] {R T : ℝ} {f₁ f₂ : (ℝ × ℝ) × Z → Y}
    {S₁ S₂ : Set ((ℝ × ℝ) × Z)} (h : AgreeBeyond R f₁ f₂ S₁ S₂) (h₁ : IsOpen S₁)
    (h₂ : IsOpen S₂) {q : (ℝ × ℝ) × Z} (hq : q ∈ glueSet T R S₁ S₂) :
    ((q.1 + (0, T), q.2) ∈ S₁ ∧
        glueTime T f₁ f₂ =ᶠ[𝓝 q] fun q => f₁ (q.1 + (0, T), q.2)) ∨
      ((q.1 + (0, -T), q.2) ∈ S₂ ∧
        glueTime T f₁ f₂ =ᶠ[𝓝 q] fun q => f₂ (q.1 + (0, -T), q.2)) := by
  rcases hq with hq | hq
  · refine Or.inl ⟨hq.2, mem_of_superset (((isOpen_lt (continuous_snd.comp continuous_fst)
      continuous_const).inter (h₁.preimage (by fun_prop :
        Continuous fun q : (ℝ × ℝ) × Z => (q.1 + (0, T), q.2)))).mem_nhds hq) ?_⟩
    exact fun r hr => h.glueTime_left hr.1 hr.2
  · refine Or.inr ⟨hq.2, mem_of_superset (((isOpen_lt continuous_const
      (continuous_snd.comp continuous_fst)).inter (h₂.preimage (by fun_prop :
        Continuous fun q : (ℝ × ℝ) × Z => (q.1 + (0, -T), q.2)))).mem_nhds hq) ?_⟩
    exact fun r hr => h.glueTime_right hr.1 hr.2

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ : Set X} {x y z : X} {ρ R T : ℝ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)}

/-- The chart families along strips from `x` to `y` and from `y` to `z` are joined at `y`: both
have radius `ρ` and time `R`, and beyond that time they are the same. -/
structure IsJoinedChart (Tα Tβ : Set X) (x y z : X) (Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ) (V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ)))
    (W₁ W₂ : Set ((ℝ × ℝ) × X)) (ρ R : ℝ) : Prop where
  /-- The first chart family. -/
  fst : TR.IsDiscChart Tα Tβ x y Φ₁ Ψ₁ V₁ W₁ ρ R
  /-- The second chart family. -/
  snd : TR.IsDiscChart Tα Tβ y z Φ₂ Ψ₂ V₂ W₂ ρ R
  /-- The families agree at `y`. -/
  agree : AgreeBeyond R Φ₁ Φ₂ V₁ V₂

namespace IsJoinedChart

variable (h : IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)

include h

/-- The inverses agree at `y`. -/
theorem agree_inverse : AgreeBeyond R Ψ₁ Ψ₂ W₁ W₂ :=
  h.agree.inverse h.fst.left_inv h.snd.left_inv h.fst.right_inv h.snd.right_inv

/-- Up to the time zero the glued coefficients are those of the first family, after it those of
the second, moved. -/
theorem coefficients_glue
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) {q : (ℝ × ℝ) × (Fin d → ℂ)}
    (hq : q ∈ glueSet T R V₁ V₂) :
    chartA (glueTime T Φ₁ Φ₂) J q = glueTime T (chartA Φ₁ J) (chartA Φ₂ J) q ∧
      chartB (glueTime T Φ₁ Φ₂) J q = glueTime T (chartB Φ₁ J) (chartB Φ₂ J) q := by
  rcases le_or_gt q.1.2 0 with h0 | h0
  · obtain ⟨ht, hm⟩ := h.agree.mem_left_of_le hq h0
    have hev : glueTime T Φ₁ Φ₂ =ᶠ[𝓝 q] fun q => Φ₁ (q.1 + (0, T), q.2) :=
      mem_of_superset (((isOpen_lt (continuous_snd.comp continuous_fst) continuous_const).inter
        (h.fst.isOpen_source.preimage (by fun_prop :
          Continuous fun q : (ℝ × ℝ) × (Fin d → ℂ) => (q.1 + (0, T), q.2)))).mem_nhds ⟨ht, hm⟩)
        fun r hr => h.agree.glueTime_left hr.1 hr.2
    have hd := (h.fst.contMDiffOn.contMDiffAt
      (h.fst.isOpen_source.mem_nhds hm)).mdifferentiableAt (by simp)
    rw [chartA_congr_translate hd hev, chartB_congr_translate hd hev]
    simp only [glueTime, if_pos h0, and_self]
  · obtain ⟨ht, hm⟩ := h.agree.mem_right_of_lt hq h0
    have hev : glueTime T Φ₁ Φ₂ =ᶠ[𝓝 q] fun q => Φ₂ (q.1 + (0, -T), q.2) :=
      mem_of_superset (((isOpen_lt continuous_const (continuous_snd.comp continuous_fst)).inter
        (h.snd.isOpen_source.preimage (by fun_prop :
          Continuous fun q : (ℝ × ℝ) × (Fin d → ℂ) => (q.1 + (0, -T), q.2)))).mem_nhds ⟨ht, hm⟩)
        fun r hr => h.agree.glueTime_right hr.1 hr.2
    have hd := (h.snd.contMDiffOn.contMDiffAt
      (h.snd.isOpen_source.mem_nhds hm)).mdifferentiableAt (by simp)
    rw [chartA_congr_translate hd hev, chartB_congr_translate hd hev]
    simp only [glueTime, if_neg (not_le.2 h0), and_self]

/-- The glued family is a chart family from `x` to `z`. -/
theorem isDiscChart_glue (hT : R < T) :
    TR.IsDiscChart Tα Tβ x z (glueTime T Φ₁ Φ₂) (glueTime T Ψ₁ Ψ₂) (glueSet T R V₁ V₂)
      (glueSet T R W₁ W₂) ρ (R + T) where
  radius_pos := h.fst.radius_pos
  time_nonneg := by linarith [h.fst.time_nonneg]
  isOpen_source := isOpen_glueSet h.fst.isOpen_source h.snd.isOpen_source
  isOpen_target := isOpen_glueSet h.fst.isOpen_target h.snd.isOpen_target
  subset_source := by
    rintro ⟨⟨s, t⟩, v⟩ ⟨hp, hv⟩
    rcases le_or_gt t 0 with h0 | h0
    · exact Or.inl ⟨by simp only; linarith,
        h.fst.subset_source ⟨⟨by simpa using hp.1, mem_univ _⟩, hv⟩⟩
    · exact Or.inr ⟨by simp only; linarith,
        h.snd.subset_source ⟨⟨by simpa using hp.1, mem_univ _⟩, hv⟩⟩
  contMDiffOn := by
    intro q hq
    have hsm : ∀ τ : ℝ, ContMDiff 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) ∞
        fun q : (ℝ × ℝ) × (Fin d → ℂ) => (q.1 + (0, τ), q.2) := fun τ =>
      ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contMDiff
    rcases h.agree.eventually_eq h.fst.isOpen_source h.snd.isOpen_source hq with
      ⟨hm, hev⟩ | ⟨hm, hev⟩
    · exact (((h.fst.contMDiffOn.contMDiffAt (h.fst.isOpen_source.mem_nhds hm)).comp q
        (hsm T).contMDiffAt).congr_of_eventuallyEq hev).contMDiffWithinAt
    · exact (((h.snd.contMDiffOn.contMDiffAt (h.snd.isOpen_source.mem_nhds hm)).comp q
        (hsm (-T)).contMDiffAt).congr_of_eventuallyEq hev).contMDiffWithinAt
  isInvertible := by
    intro q hq
    rcases h.agree.eventually_eq h.fst.isOpen_source h.snd.isOpen_source hq with
      ⟨hm, hev⟩ | ⟨hm, hev⟩
    · have hf : fibreDeriv (glueTime T Φ₁ Φ₂) q = fibreDeriv Φ₁ (q.1 + (0, T), q.2) :=
        ContinuousLinearMap.ext fun w => mfderiv_congr_translate
          ((h.fst.contMDiffOn.contMDiffAt
            (h.fst.isOpen_source.mem_nhds hm)).mdifferentiableAt (by simp)) hev _
      exact hf ▸ h.fst.isInvertible _ hm
    · have hf : fibreDeriv (glueTime T Φ₁ Φ₂) q = fibreDeriv Φ₂ (q.1 + (0, -T), q.2) :=
        ContinuousLinearMap.ext fun w => mfderiv_congr_translate
          ((h.snd.contMDiffOn.contMDiffAt
            (h.snd.isOpen_source.mem_nhds hm)).mdifferentiableAt (by simp)) hev _
      exact hf ▸ h.snd.isInvertible _ hm
  contMDiffOn_inverse := by
    intro q hq
    have hsm : ∀ τ : ℝ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ))
        (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞ fun q : (ℝ × ℝ) × X => (q.1 + (0, τ), q.2) :=
      fun τ => ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    rcases h.agree_inverse.eventually_eq h.fst.isOpen_target h.snd.isOpen_target hq with
      ⟨hm, hev⟩ | ⟨hm, hev⟩
    · exact (((h.fst.contMDiffOn_inverse.contMDiffAt (h.fst.isOpen_target.mem_nhds hm)).comp q
        (hsm T).contMDiffAt).congr_of_eventuallyEq hev).contMDiffWithinAt
    · exact (((h.snd.contMDiffOn_inverse.contMDiffAt (h.snd.isOpen_target.mem_nhds hm)).comp q
        (hsm (-T)).contMDiffAt).congr_of_eventuallyEq hev).contMDiffWithinAt
  left_inv := by
    rintro q (⟨ht, hm⟩ | ⟨ht, hm⟩)
    · obtain ⟨hW, hinv⟩ := h.fst.left_inv _ hm
      rw [h.agree.glueTime_left ht hm]
      exact ⟨Or.inl ⟨ht, hW⟩, (h.agree_inverse.glueTime_left ht hW).trans hinv⟩
    · obtain ⟨hW, hinv⟩ := h.snd.left_inv _ hm
      rw [h.agree.glueTime_right ht hm]
      exact ⟨Or.inr ⟨ht, hW⟩, (h.agree_inverse.glueTime_right ht hW).trans hinv⟩
  right_inv := by
    rintro q (⟨ht, hm⟩ | ⟨ht, hm⟩)
    · obtain ⟨hV, hinv⟩ := h.fst.right_inv _ hm
      rw [h.agree_inverse.glueTime_left ht hm]
      exact ⟨Or.inl ⟨ht, hV⟩, (h.agree.glueTime_left ht hV).trans hinv⟩
    · obtain ⟨hV, hinv⟩ := h.snd.right_inv _ hm
      rw [h.agree_inverse.glueTime_right ht hm]
      exact ⟨Or.inr ⟨ht, hV⟩, (h.agree.glueTime_right ht hV).trans hinv⟩
  static_pos := by
    rintro ⟨⟨s, r⟩, v⟩ t hq hr ht
    have hR := h.fst.time_nonneg
    simp only at hr
    obtain ⟨hlt, hm⟩ := h.agree.mem_right_of_lt hq (by simp only; linarith)
    obtain ⟨hm', he⟩ := h.snd.static_pos _ (t + -T) hm
      (show R < r + -T by linarith) (by linarith)
    have hm'' : (((s, t) : ℝ × ℝ) + (0, -T), v) ∈ V₂ := by simpa using hm'
    refine ⟨Or.inr ⟨by simp only; linarith, hm''⟩, ?_⟩
    rw [h.agree.glueTime_right hlt hm,
      h.agree.glueTime_right (q := ((s, t), v)) (by simp only; linarith) hm'']
    simpa using he
  static_neg := by
    rintro ⟨⟨s, r⟩, v⟩ t hq hr ht
    have hR := h.fst.time_nonneg
    simp only at hr
    obtain ⟨hlt, hm⟩ := h.agree.mem_left_of_le hq (by simp only; linarith)
    obtain ⟨hm', he⟩ := h.fst.static_neg _ (t + T) hm
      (show r + T < -R by linarith) (by linarith)
    have hm'' : (((s, t) : ℝ × ℝ) + (0, T), v) ∈ V₁ := by simpa using hm'
    refine ⟨Or.inl ⟨by simp only; linarith, hm''⟩, ?_⟩
    rw [h.agree.glueTime_left hlt hm,
      h.agree.glueTime_left (q := ((s, t), v)) (by simp only; linarith) hm'']
    simpa using he
  zero_pos := by
    intro p hp hpR
    have hR := h.fst.time_nonneg
    obtain ⟨hlt, hm⟩ := h.agree.mem_right_of_lt hp (by simp only; linarith)
    rw [h.agree.glueTime_right hlt hm]
    exact h.snd.zero_pos _ hm (by simp only [Prod.snd_add]; linarith)
  zero_neg := by
    intro p hp hpR
    have hR := h.fst.time_nonneg
    obtain ⟨hlt, hm⟩ := h.agree.mem_left_of_le hp (by simp only; linarith)
    rw [h.agree.glueTime_left hlt hm]
    exact h.fst.zero_neg _ hm (by simp only [Prod.snd_add]; linarith)
  edge_zero := by
    intro t v hv
    unfold glueTime
    split_ifs
    · simpa using h.fst.edge_zero (t + T) v hv
    · simpa using h.snd.edge_zero (t + -T) v hv
  edge_one := by
    intro t v hv
    unfold glueTime
    split_ifs
    · simpa using h.fst.edge_one (t + T) v hv
    · simpa using h.snd.edge_one (t + -T) v hv

end IsJoinedChart

end FloerAnalysis.GLUB

/-
The chart family along a disc glued with a triangle at its first vertex.
-/
import Canon.Lemmas.FloerAnalysis.TRI.GluedTriangleChart

/-!
# A disc chart glued with a triangle chart at the first vertex

A chart family along a disc from `x` to `x'` and one along a triangle with vertices `x'`, `y`, `v`
are joined if beyond a time `R` they are the same near `x'`.  The first moved back by `2 T` up to
the time `-T`, followed by the second, is then a chart family along a triangle with vertices `x`,
`y`, `v`, whose puncture stays at the time zero and whose coefficients are those of the two
families, moved.

## Main definitions

* `FarFloer.Signs.glueBottom`, `FarFloer.Signs.glueBottomSet`: gluing of functions and of sets.
* `FarFloer.Signs.IsJoinedBottom`: the hypotheses on two joined chart families.

## Main results

* `FarFloer.Signs.IsJoinedBottom.isTriangleChart_glue`: the glued family is a chart family.
* `FarFloer.Signs.IsJoinedBottom.coefficients_left`,
  `FarFloer.Signs.IsJoinedBottom.coefficients_right`: its coefficients.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FloerAnalysis
open FloerAnalysis.GLUB (AgreeBeyond)
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FarFloer.Signs

variable {Z Y : Type*}

/-- The first function moved back by `2 T` up to the time `-T`, followed by the second. -/
def glueBottom (T : ℝ) (f₁ f₂ : (ℝ × ℝ) × Z → Y) (q : (ℝ × ℝ) × Z) : Y :=
  glueTop T f₁ f₂ (q.1 + (0, 2 * T), q.2)

/-- The points that lie in the first set moved back by `2 T` before the time `-R`, or in the
second after the time `R - 2 T`. -/
def glueBottomSet (T R : ℝ) (S₁ S₂ : Set ((ℝ × ℝ) × Z)) : Set ((ℝ × ℝ) × Z) :=
  (fun q => (q.1 + (0, 2 * T), q.2)) ⁻¹' glueTopSet T R S₁ S₂

variable {T R : ℝ} {f₁ f₂ : (ℝ × ℝ) × Z → Y} {S₁ S₂ : Set ((ℝ × ℝ) × Z)}

/-- On by `2 T` and back again is no move. -/
theorem add_two_mul_add_neg (p : ℝ × ℝ) (T : ℝ) : p + (0, 2 * T) + (0, -(2 * T)) = p := by
  ext <;> simp

/-- Up to the time `-T` the glued function is the first one, moved. -/
theorem glueBottom_of_le {q : (ℝ × ℝ) × Z} (h : q.1.2 ≤ -T) :
    glueBottom T f₁ f₂ q = f₁ (q.1 + (0, 2 * T), q.2) :=
  glueTop_of_le (show q.1.2 + 2 * T ≤ T by linarith)

/-- After the time `-T` the glued function is the second one. -/
theorem glueBottom_of_lt {q : (ℝ × ℝ) × Z} (h : -T < q.1.2) : glueBottom T f₁ f₂ q = f₂ q := by
  rw [glueBottom, glueTop_of_lt (show T < q.1.2 + 2 * T by linarith), add_two_mul_add_neg]

/-- The glued set. -/
theorem mem_glueBottomSet_iff {q : (ℝ × ℝ) × Z} :
    q ∈ glueBottomSet T R S₁ S₂ ↔
      (q.1.2 < -R ∧ (q.1 + (0, 2 * T), q.2) ∈ S₁) ∨ (R - 2 * T < q.1.2 ∧ q ∈ S₂) := by
  simp only [glueBottomSet, mem_preimage, mem_glueTopSet_iff, add_two_mul_add_neg, Prod.snd_add]
  constructor <;> rintro (⟨h, hm⟩ | ⟨h, hm⟩)
  exacts [Or.inl ⟨by linarith, hm⟩, Or.inr ⟨by linarith, hm⟩, Or.inl ⟨by linarith, hm⟩,
    Or.inr ⟨by linarith, hm⟩]

/-- The glued set of open sets is open. -/
theorem isOpen_glueBottomSet [TopologicalSpace Z] (h₁ : IsOpen S₁) (h₂ : IsOpen S₂) :
    IsOpen (glueBottomSet T R S₁ S₂) :=
  (isOpen_glueTopSet h₁ h₂).preimage (by fun_prop)

section Agree

variable (h : AgreeBeyond R f₁ f₂ S₁ S₂)
include h

/-- Up to the time `-T` a point of the glued set comes from the first set. -/
theorem mem_first_of_le {q : (ℝ × ℝ) × Z} (hq : q ∈ glueBottomSet T R S₁ S₂) (hT : q.1.2 ≤ -T) :
    q.1.2 < -R ∧ (q.1 + (0, 2 * T), q.2) ∈ S₁ := by
  obtain ⟨hlt, hm⟩ := mem_left_of_le h hq (show q.1.2 + 2 * T ≤ T by linarith)
  exact ⟨by simp only [Prod.snd_add] at hlt; linarith, hm⟩

/-- After the time `-T` a point of the glued set comes from the second set. -/
theorem mem_second_of_lt {q : (ℝ × ℝ) × Z} (hq : q ∈ glueBottomSet T R S₁ S₂)
    (hT : -T < q.1.2) : R - 2 * T < q.1.2 ∧ q ∈ S₂ := by
  obtain ⟨hlt, hm⟩ := mem_right_of_lt h hq (show T < q.1.2 + 2 * T by linarith)
  rw [add_two_mul_add_neg] at hm
  exact ⟨by simp only [Prod.snd_add] at hlt; linarith, hm⟩

/-- Near a point of the moved first set before the time `-R` the glued function is the first one,
moved. -/
theorem glueBottom_eventuallyEq_left [TopologicalSpace Z] (h₁ : IsOpen S₁) {q : (ℝ × ℝ) × Z}
    (hq : q.1.2 < -R) (hm : (q.1 + (0, 2 * T), q.2) ∈ S₁) :
    glueBottom T f₁ f₂ =ᶠ[𝓝 q] fun q => f₁ (q.1 + (0, 2 * T), q.2) :=
  (glueTop_eventuallyEq_left h h₁ (show q.1.2 + 2 * T < 2 * T - R by linarith) hm).comp_tendsto
    (((continuous_fst.add continuous_const).prodMk continuous_snd).tendsto q)

/-- Near a point of the second set after the time `R - 2 T` the glued function is the second
one. -/
theorem glueBottom_eventuallyEq_right [TopologicalSpace Z] (h₂ : IsOpen S₂) {q : (ℝ × ℝ) × Z}
    (hq : R - 2 * T < q.1.2) (hm : q ∈ S₂) : glueBottom T f₁ f₂ =ᶠ[𝓝 q] f₂ := by
  refine mem_of_superset (((isOpen_lt continuous_const (continuous_snd.comp continuous_fst)).inter
    h₂).mem_nhds ⟨hq, hm⟩) fun r hr => ?_
  show glueTop T f₁ f₂ (r.1 + (0, 2 * T), r.2) = f₂ r
  rw [glueTop_right h (show R < r.1.2 + 2 * T by linarith [show R - 2 * T < r.1.2 from hr.1])
    (by rw [add_two_mul_add_neg]; exact hr.2), add_two_mul_add_neg]

end Agree

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ Tγ : Set X} {x x' y v : X} {ρ : ℝ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)}

/-- A chart family along a disc from `x` to `x'` and one along a triangle with vertices `x'`, `y`,
`v` are joined at `x'`: both have radius `ρ` and time `R`, and beyond that time they are the
same. -/
structure IsJoinedBottom (Tα Tβ Tγ : Set X) (x x' y v : X)
    (Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ)
    (V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W₁ W₂ : Set ((ℝ × ℝ) × X)) (ρ R : ℝ) : Prop where
  /-- The chart family along the disc. -/
  fst : TR.IsDiscChart Tα Tβ x x' Φ₁ Ψ₁ V₁ W₁ ρ R
  /-- The chart family along the triangle. -/
  snd : IsTriangleChart Tα Tβ Tγ x' y v Φ₂ Ψ₂ V₂ W₂ ρ R
  /-- The families agree at `x'`. -/
  agree : AgreeBeyond R Φ₁ Φ₂ V₁ V₂

namespace IsJoinedBottom

variable (h : IsJoinedBottom Tα Tβ Tγ x x' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
include h

/-- The inverses agree at `x'`. -/
theorem agree_inverse : AgreeBeyond R Ψ₁ Ψ₂ W₁ W₂ :=
  h.agree.inverse h.fst.left_inv h.snd.left_inv h.fst.right_inv h.snd.right_inv

/-- Before the time `-R` the coefficients of the glued family are those of the first, moved. -/
theorem coefficients_left
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : q.1.2 < -R) (hm : (q.1 + (0, 2 * T), q.2) ∈ V₁) :
    GLUB.chartA (glueBottom T Φ₁ Φ₂) J q = GLUB.chartA Φ₁ J (q.1 + (0, 2 * T), q.2) ∧
      GLUB.chartB (glueBottom T Φ₁ Φ₂) J q = GLUB.chartB Φ₁ J (q.1 + (0, 2 * T), q.2) := by
  have hev := glueBottom_eventuallyEq_left h.agree h.fst.isOpen_source hq hm
  have hd := (h.fst.contMDiffOn.contMDiffAt
    (h.fst.isOpen_source.mem_nhds hm)).mdifferentiableAt (by simp)
  exact ⟨GLUB.chartA_congr_translate hd hev, GLUB.chartB_congr_translate hd hev⟩

/-- After the time `R - 2 T` they are those of the second. -/
theorem coefficients_right
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : R - 2 * T < q.1.2) (hm : q ∈ V₂) :
    GLUB.chartA (glueBottom T Φ₁ Φ₂) J q = GLUB.chartA Φ₂ J q ∧
      GLUB.chartB (glueBottom T Φ₁ Φ₂) J q = GLUB.chartB Φ₂ J q := by
  have h0 : ∀ p : ℝ × ℝ, p + (0, 0) = p := fun p => by ext <;> simp
  have hev : glueBottom T Φ₁ Φ₂ =ᶠ[𝓝 q] fun q => Φ₂ (q.1 + (0, 0), q.2) := by
    simpa only [h0, Prod.mk.eta] using
      glueBottom_eventuallyEq_right h.agree h.snd.isOpen_source hq hm
  have hd : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ₂
      (q.1 + (0, 0), q.2) := by
    rw [h0]
    exact (h.snd.contMDiffOn.contMDiffAt
      (h.snd.isOpen_source.mem_nhds hm)).mdifferentiableAt (by simp)
  exact ⟨by simpa only [h0] using GLUB.chartA_congr_translate hd hev,
    by simpa only [h0] using GLUB.chartB_congr_translate hd hev⟩

/-- The glued family is a chart family along a triangle with vertices `x`, `y`, `v`. -/
theorem isTriangleChart_glue (hT : R + 1 ≤ T) :
    IsTriangleChart Tα Tβ Tγ x y v (glueBottom T Φ₁ Φ₂) (glueBottom T Ψ₁ Ψ₂)
      (glueBottomSet T R V₁ V₂) (glueBottomSet T R W₁ W₂) ρ (R + 2 * T) where
  radius_pos := h.fst.radius_pos
  time_nonneg := by linarith [h.fst.time_nonneg]
  isOpen_source := isOpen_glueBottomSet h.fst.isOpen_source h.snd.isOpen_source
  isOpen_target := isOpen_glueBottomSet h.fst.isOpen_target h.snd.isOpen_target
  subset_source := by
    rintro ⟨⟨s, t⟩, w⟩ ⟨hp, hw⟩
    have hR := h.fst.time_nonneg
    rw [mem_glueBottomSet_iff]
    rcases le_or_gt t (-T) with h0 | h0
    · exact Or.inl ⟨show t < -R by linarith,
        h.fst.subset_source ⟨⟨by simpa using hp.1.1, mem_univ _⟩, hw⟩⟩
    · exact Or.inr ⟨show R - 2 * T < t by linarith, h.snd.subset_source ⟨hp, hw⟩⟩
  contMDiffOn := by
    intro q hq
    rcases le_or_gt q.1.2 (-T) with h0 | h0
    · obtain ⟨hlt, hm⟩ := mem_first_of_le h.agree hq h0
      exact (((h.fst.contMDiffOn.contMDiffAt (h.fst.isOpen_source.mem_nhds hm)).comp q
        ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contMDiff.contMDiffAt
        ).congr_of_eventuallyEq
        (glueBottom_eventuallyEq_left h.agree h.fst.isOpen_source hlt hm)).contMDiffWithinAt
    · obtain ⟨hlt, hm⟩ := mem_second_of_lt h.agree hq h0
      exact ((h.snd.contMDiffOn.contMDiffAt
        (h.snd.isOpen_source.mem_nhds hm)).congr_of_eventuallyEq
        (glueBottom_eventuallyEq_right h.agree h.snd.isOpen_source hlt hm)).contMDiffWithinAt
  isInvertible := by
    intro q hq
    rcases le_or_gt q.1.2 (-T) with h0 | h0
    · obtain ⟨hlt, hm⟩ := mem_first_of_le h.agree hq h0
      have hf : GLUB.fibreDeriv (glueBottom T Φ₁ Φ₂) q =
          GLUB.fibreDeriv Φ₁ (q.1 + (0, 2 * T), q.2) :=
        ContinuousLinearMap.ext fun w => GLUB.mfderiv_congr_translate
          ((h.fst.contMDiffOn.contMDiffAt
            (h.fst.isOpen_source.mem_nhds hm)).mdifferentiableAt (by simp))
          (glueBottom_eventuallyEq_left h.agree h.fst.isOpen_source hlt hm) _
      exact hf ▸ h.fst.isInvertible _ hm
    · obtain ⟨hlt, hm⟩ := mem_second_of_lt h.agree hq h0
      have hev := glueBottom_eventuallyEq_right h.agree h.snd.isOpen_source hlt hm
      have hf : GLUB.fibreDeriv (glueBottom T Φ₁ Φ₂) q = GLUB.fibreDeriv Φ₂ q := by
        simp only [GLUB.fibreDeriv, GLUB.flatDeriv]
        rw [hev.mfderiv_eq]
      exact hf ▸ h.snd.isInvertible _ hm
  contMDiffOn_inverse := by
    intro q hq
    rcases le_or_gt q.1.2 (-T) with h0 | h0
    · obtain ⟨hlt, hm⟩ := mem_first_of_le h.agree_inverse hq h0
      exact (((h.fst.contMDiffOn_inverse.contMDiffAt (h.fst.isOpen_target.mem_nhds hm)).comp q
        (((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst).prodMk
          contMDiff_snd).contMDiffAt).congr_of_eventuallyEq
        (glueBottom_eventuallyEq_left h.agree_inverse h.fst.isOpen_target hlt hm)).contMDiffWithinAt
    · obtain ⟨hlt, hm⟩ := mem_second_of_lt h.agree_inverse hq h0
      exact ((h.snd.contMDiffOn_inverse.contMDiffAt
        (h.snd.isOpen_target.mem_nhds hm)).congr_of_eventuallyEq
        (glueBottom_eventuallyEq_right h.agree_inverse h.snd.isOpen_target hlt
          hm)).contMDiffWithinAt
  left_inv := by
    intro q hq
    rcases le_or_gt q.1.2 (-T) with h0 | h0
    · obtain ⟨hlt, hm⟩ := mem_first_of_le h.agree hq h0
      obtain ⟨hW, hinv⟩ := h.fst.left_inv _ hm
      simp only [glueBottom_of_le, h0]
      exact ⟨mem_glueBottomSet_iff.2 (Or.inl ⟨hlt, hW⟩), hinv⟩
    · obtain ⟨hlt, hm⟩ := mem_second_of_lt h.agree hq h0
      obtain ⟨hW, hinv⟩ := h.snd.left_inv _ hm
      simp only [glueBottom_of_lt, h0]
      exact ⟨mem_glueBottomSet_iff.2 (Or.inr ⟨hlt, hW⟩), hinv⟩
  right_inv := by
    intro q hq
    rcases le_or_gt q.1.2 (-T) with h0 | h0
    · obtain ⟨hlt, hm⟩ := mem_first_of_le h.agree_inverse hq h0
      obtain ⟨hV, hinv⟩ := h.fst.right_inv _ hm
      simp only [glueBottom_of_le, h0]
      exact ⟨mem_glueBottomSet_iff.2 (Or.inl ⟨hlt, hV⟩), hinv⟩
    · obtain ⟨hlt, hm⟩ := mem_second_of_lt h.agree_inverse hq h0
      obtain ⟨hV, hinv⟩ := h.snd.right_inv _ hm
      simp only [glueBottom_of_lt, h0]
      exact ⟨mem_glueBottomSet_iff.2 (Or.inr ⟨hlt, hV⟩), hinv⟩
  static_pos := by
    rintro ⟨⟨s, r⟩, w⟩ t hq hr ht
    have hR := h.fst.time_nonneg
    simp only at hr
    obtain ⟨-, hm⟩ := mem_second_of_lt h.agree hq (show -T < r by linarith)
    obtain ⟨hm', he⟩ := h.snd.static_pos _ t hm (show R < r by linarith) (by linarith)
    refine ⟨mem_glueBottomSet_iff.2 (Or.inr ⟨show R - 2 * T < t by linarith, hm'⟩), ?_⟩
    rw [glueBottom_of_lt (show -T < r by linarith), glueBottom_of_lt (show -T < t by linarith)]
    exact he
  static_neg := by
    rintro ⟨⟨s, r⟩, w⟩ t hq hr ht
    have hR := h.fst.time_nonneg
    simp only at hr
    obtain ⟨-, hm⟩ := mem_first_of_le h.agree hq (show r ≤ -T by linarith)
    obtain ⟨hm', he⟩ := h.fst.static_neg _ (t + 2 * T) hm
      (show r + 2 * T < -R by linarith) (by linarith)
    have hm'' : (((s, t) : ℝ × ℝ) + (0, 2 * T), w) ∈ V₁ := by simpa using hm'
    refine ⟨mem_glueBottomSet_iff.2 (Or.inl ⟨show t < -R by linarith, hm''⟩), ?_⟩
    rw [glueBottom_of_le (show r ≤ -T by linarith), glueBottom_of_le (show t ≤ -T by linarith)]
    simpa using he
  static_corner := by
    intro q p hq hqs hps hq' hp' hs
    have hR := h.fst.time_nonneg
    have h₁ := abs_lt.1 (abs_snd_lt_of_cornerCoord_lt (p := q.1) (by linarith))
    have h₂ := abs_lt.1 (abs_snd_lt_of_cornerCoord_lt (p := p) (by linarith))
    obtain ⟨-, hm⟩ := mem_second_of_lt h.agree hq (by linarith)
    obtain ⟨hm', he⟩ := h.snd.static_corner q p hm hqs hps (by linarith) (by linarith) hs
    refine ⟨mem_glueBottomSet_iff.2 (Or.inr ⟨show R - 2 * T < p.2 by linarith, hm'⟩), ?_⟩
    rw [glueBottom_of_lt (by linarith), glueBottom_of_lt (show -T < p.2 by linarith)]
    exact he
  zero_pos := by
    intro p hp hpR
    have hR := h.fst.time_nonneg
    obtain ⟨-, hm⟩ := mem_second_of_lt h.agree hp (show -T < p.2 by linarith)
    rw [glueBottom_of_lt (show -T < p.2 by linarith)]
    exact h.snd.zero_pos p hm (by linarith)
  zero_neg := by
    intro p hp hpR
    have hR := h.fst.time_nonneg
    obtain ⟨-, hm⟩ := mem_first_of_le h.agree hp (show p.2 ≤ -T by linarith)
    rw [glueBottom_of_le (show p.2 ≤ -T by linarith)]
    exact h.fst.zero_neg _ hm (by simp only [Prod.snd_add]; linarith)
  zero_corner := by
    intro p hp hlt
    have hR := h.fst.time_nonneg
    have h₁ := abs_lt.1 (abs_snd_lt_of_cornerCoord_lt (p := p) (by linarith))
    rw [glueBottom_of_lt (show -T < p.2 by linarith)]
    exact h.snd.zero_corner p hp (by linarith)
  edge_one := by
    intro t w hw
    rcases le_or_gt t (-T) with h0 | h0
    · rw [glueBottom_of_le h0]
      simpa using h.fst.edge_one (t + 2 * T) w hw
    · rw [glueBottom_of_lt h0]
      exact h.snd.edge_one t w hw
  edge_lower := by
    intro t ht w hw
    rcases le_or_gt t (-T) with h0 | h0
    · rw [glueBottom_of_le h0]
      simpa using h.fst.edge_zero (t + 2 * T) w hw
    · rw [glueBottom_of_lt h0]
      exact h.snd.edge_lower t ht w hw
  edge_upper := by
    intro t ht w hw
    have hR := h.fst.time_nonneg
    rw [glueBottom_of_lt (show -T < t by linarith)]
    exact h.snd.edge_upper t ht w hw

end IsJoinedBottom

end FarFloer.Signs

end

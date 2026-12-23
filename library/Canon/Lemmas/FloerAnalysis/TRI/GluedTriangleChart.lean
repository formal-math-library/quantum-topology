/-
The chart family along a triangle glued with a disc at its top vertex.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.GluedChart
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChart

/-!
# A triangle chart glued with a disc chart

A chart family along a triangle with vertices `x`, `y`, `v` and one along a disc from `v` to `z`
are joined if beyond a time `R` they are the same near `v`.  The first up to the time `T`,
followed by the second moved on by `2T`, is then a chart family along a triangle with vertices
`x`, `y`, `z`, whose coefficients are those of the two families, moved.

## Main definitions

* `FloerAnalysis.glueTop`, `FloerAnalysis.glueTopSet`: gluing at the time `T` of functions and of
  sets.
* `FloerAnalysis.IsJoinedTop`: the hypotheses on two joined chart families.

## Main statements

* `FloerAnalysis.IsJoinedTop.isTriangleChart_glue`: the glued family is a chart family.
* `FloerAnalysis.IsJoinedTop.coefficients_left`, `FloerAnalysis.IsJoinedTop.coefficients_right`:
  its coefficients.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FloerAnalysis

open GLUB (AgreeBeyond glueTime glueSet)

variable {Z Y : Type*}

/-- The first function up to the time `T`, followed by the second moved on by `2T`. -/
def glueTop (T : ℝ) (f₁ f₂ : (ℝ × ℝ) × Z → Y) (q : (ℝ × ℝ) × Z) : Y :=
  glueTime T f₁ f₂ (q.1 + (0, -T), q.2)

/-- The points that lie in the first set before the time `2T - R`, or in the second moved on by
`2T` after the time `R`. -/
def glueTopSet (T R : ℝ) (S₁ S₂ : Set ((ℝ × ℝ) × Z)) : Set ((ℝ × ℝ) × Z) :=
  (fun q => (q.1 + (0, -T), q.2)) ⁻¹' glueSet T R S₁ S₂

variable {T R : ℝ} {f₁ f₂ : (ℝ × ℝ) × Z → Y} {S₁ S₂ : Set ((ℝ × ℝ) × Z)}

/-- Back by `T` and on again is no move. -/
private theorem add_neg_add (p : ℝ × ℝ) (T : ℝ) : p + (0, -T) + (0, T) = p := by
  ext <;> simp

/-- Back by `T` twice is back by `2T`. -/
private theorem add_neg_neg (p : ℝ × ℝ) (T : ℝ) : p + (0, -T) + (0, -T) = p + (0, -(2 * T)) := by
  ext
  · simp
  · simp only [Prod.snd_add]; ring

/-- Up to the time `T` the glued function is the first one. -/
theorem glueTop_of_le {q : (ℝ × ℝ) × Z} (h : q.1.2 ≤ T) : glueTop T f₁ f₂ q = f₁ q := by
  rw [glueTop, glueTime, if_pos (by simp only [Prod.snd_add]; linarith), add_neg_add]

/-- After the time `T` the glued function is the second one, moved. -/
theorem glueTop_of_lt {q : (ℝ × ℝ) × Z} (h : T < q.1.2) :
    glueTop T f₁ f₂ q = f₂ (q.1 + (0, -(2 * T)), q.2) := by
  rw [glueTop, glueTime, if_neg (by simp only [Prod.snd_add]; linarith), add_neg_neg]

/-- The glued set. -/
theorem mem_glueTopSet_iff {q : (ℝ × ℝ) × Z} :
    q ∈ glueTopSet T R S₁ S₂ ↔
      (q.1.2 < 2 * T - R ∧ q ∈ S₁) ∨
        (R < q.1.2 ∧ (q.1 + (0, -(2 * T)), q.2) ∈ S₂) := by
  simp only [glueTopSet, glueSet, mem_preimage, mem_union, mem_ofPred_eq, add_neg_add,
    add_neg_neg, Prod.snd_add]
  constructor <;> rintro (⟨h, hm⟩ | ⟨h, hm⟩)
  exacts [Or.inl ⟨by linarith, hm⟩, Or.inr ⟨by linarith, hm⟩, Or.inl ⟨by linarith, hm⟩,
    Or.inr ⟨by linarith, hm⟩]

/-- The glued set of open sets is open. -/
theorem isOpen_glueTopSet [TopologicalSpace Z] (h₁ : IsOpen S₁) (h₂ : IsOpen S₂) :
    IsOpen (glueTopSet T R S₁ S₂) :=
  (GLUB.isOpen_glueSet h₁ h₂).preimage (by fun_prop)

section Agree

variable (h : AgreeBeyond R f₁ f₂ S₁ S₂)
include h

/-- Before the time `2T - R` the glued function is the first one. -/
theorem glueTop_left {q : (ℝ × ℝ) × Z} (hq : q.1.2 < 2 * T - R) (hm : q ∈ S₁) :
    glueTop T f₁ f₂ q = f₁ q := by
  rw [glueTop, h.glueTime_left (by simp only [Prod.snd_add]; linarith)
    (by rwa [add_neg_add]), add_neg_add]

/-- After the time `R` the glued function is the second one, moved. -/
theorem glueTop_right {q : (ℝ × ℝ) × Z} (hq : R < q.1.2)
    (hm : (q.1 + (0, -(2 * T)), q.2) ∈ S₂) :
    glueTop T f₁ f₂ q = f₂ (q.1 + (0, -(2 * T)), q.2) := by
  rw [glueTop, h.glueTime_right (by simp only [Prod.snd_add]; linarith)
    (by rwa [add_neg_neg]), add_neg_neg]

/-- Up to the time `T` a point of the glued set comes from the first set. -/
theorem mem_left_of_le {q : (ℝ × ℝ) × Z} (hq : q ∈ glueTopSet T R S₁ S₂) (hT : q.1.2 ≤ T) :
    q.1.2 < 2 * T - R ∧ q ∈ S₁ := by
  obtain ⟨hlt, hm⟩ := h.mem_left_of_le hq (by simp only [Prod.snd_add]; linarith)
  rw [add_neg_add] at hm
  exact ⟨by simp only [Prod.snd_add] at hlt; linarith, hm⟩

/-- After the time `T` a point of the glued set comes from the second set. -/
theorem mem_right_of_lt {q : (ℝ × ℝ) × Z} (hq : q ∈ glueTopSet T R S₁ S₂) (hT : T < q.1.2) :
    R < q.1.2 ∧ (q.1 + (0, -(2 * T)), q.2) ∈ S₂ := by
  obtain ⟨hlt, hm⟩ := h.mem_right_of_lt hq (by simp only [Prod.snd_add]; linarith)
  rw [add_neg_neg] at hm
  exact ⟨by simp only [Prod.snd_add] at hlt; linarith, hm⟩

/-- Near a point of the first set before the time `2T - R` the glued function is the first one. -/
theorem glueTop_eventuallyEq_left [TopologicalSpace Z] (h₁ : IsOpen S₁) {q : (ℝ × ℝ) × Z}
    (hq : q.1.2 < 2 * T - R) (hm : q ∈ S₁) : glueTop T f₁ f₂ =ᶠ[𝓝 q] f₁ :=
  mem_of_superset (((isOpen_lt (continuous_snd.comp continuous_fst) continuous_const).inter
    h₁).mem_nhds ⟨hq, hm⟩) fun _ hr => glueTop_left h hr.1 hr.2

/-- Near a point of the moved second set after the time `R` the glued function is the second one,
moved. -/
theorem glueTop_eventuallyEq_right [TopologicalSpace Z] (h₂ : IsOpen S₂) {q : (ℝ × ℝ) × Z}
    (hq : R < q.1.2) (hm : (q.1 + (0, -(2 * T)), q.2) ∈ S₂) :
    glueTop T f₁ f₂ =ᶠ[𝓝 q] fun q => f₂ (q.1 + (0, -(2 * T)), q.2) :=
  mem_of_superset (((isOpen_lt continuous_const (continuous_snd.comp continuous_fst)).inter
    (h₂.preimage (by fun_prop : Continuous fun q : (ℝ × ℝ) × Z =>
      (q.1 + (0, -(2 * T)), q.2)))).mem_nhds ⟨hq, hm⟩) fun _ hr => glueTop_right h hr.1 hr.2

end Agree

/-- Deep in the end at the puncture the time is small. -/
theorem abs_snd_lt_of_cornerCoord_lt {p : ℝ × ℝ} (h : (cornerCoord p).2 < -(1 / 2)) :
    |p.2| < 1 / 4 := by
  set z := Complex.equivRealProdCLM.symm p with hz
  have hlog : Real.log ‖cornerExp 0 z - 1‖ / Real.pi < -(1 / 2) :=
    (im_cornerMap (c := 0) z).symm.trans_lt h
  rw [div_lt_iff₀ Real.pi_pos] at hlog
  have hpos : 0 < ‖cornerExp 0 z - 1‖ := by
    rcases (norm_nonneg (cornerExp 0 z - 1)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', Real.log_zero] at hlog
      nlinarith [Real.pi_pos]
  have hsmall : ‖cornerExp 0 z - 1‖ < 1 / 2 := by
    refine (Real.log_lt_log_iff hpos (by norm_num)).1 ?_
    rw [one_div, Real.log_inv]
    nlinarith [Real.log_two_lt_d9, Real.pi_gt_three]
  have hsz : cornerSize 0 z < 1 / 4 := by
    rw [cornerSize, Complex.normSq_eq_norm_sq]
    nlinarith
  simpa [hz, Complex.equivRealProdCLM_symm_apply] using abs_sub_lt_of_cornerSize_lt hsz

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ Tγ : Set X} {x y v z : X} {ρ : ℝ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)}

/-- A chart family along a triangle with vertices `x`, `y`, `v` and one along a disc from `v` to
`z` are joined at `v`: both have radius `ρ` and time `R`, and beyond that time they are the
same. -/
structure IsJoinedTop (Tα Tβ Tγ : Set X) (x y v z : X) (Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ) (V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ)))
    (W₁ W₂ : Set ((ℝ × ℝ) × X)) (ρ R : ℝ) : Prop where
  /-- The chart family along the triangle. -/
  fst : IsTriangleChart Tα Tβ Tγ x y v Φ₁ Ψ₁ V₁ W₁ ρ R
  /-- The chart family along the disc. -/
  snd : TR.IsDiscChart Tα Tγ v z Φ₂ Ψ₂ V₂ W₂ ρ R
  /-- The families agree at `v`. -/
  agree : AgreeBeyond R Φ₁ Φ₂ V₁ V₂

namespace IsJoinedTop

variable (h : IsJoinedTop Tα Tβ Tγ x y v z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
include h

/-- The inverses agree at `v`. -/
theorem agree_inverse : AgreeBeyond R Ψ₁ Ψ₂ W₁ W₂ :=
  h.agree.inverse h.fst.left_inv h.snd.left_inv h.fst.right_inv h.snd.right_inv

/-- Before the time `2T - R` the coefficients of the glued family are those of the first. -/
theorem coefficients_left
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : q.1.2 < 2 * T - R) (hm : q ∈ V₁) :
    GLUB.chartA (glueTop T Φ₁ Φ₂) J q = GLUB.chartA Φ₁ J q ∧
      GLUB.chartB (glueTop T Φ₁ Φ₂) J q = GLUB.chartB Φ₁ J q := by
  have h0 : ∀ p : ℝ × ℝ, p + (0, 0) = p := fun p => by ext <;> simp
  have hev : glueTop T Φ₁ Φ₂ =ᶠ[𝓝 q] fun q => Φ₁ (q.1 + (0, 0), q.2) := by
    simpa only [h0, Prod.mk.eta] using glueTop_eventuallyEq_left h.agree h.fst.isOpen_source hq hm
  have hd : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ₁
      (q.1 + (0, 0), q.2) := by
    rw [h0]
    exact (h.fst.contMDiffOn.contMDiffAt
      (h.fst.isOpen_source.mem_nhds hm)).mdifferentiableAt (by simp)
  exact ⟨by simpa only [h0] using GLUB.chartA_congr_translate hd hev,
    by simpa only [h0] using GLUB.chartB_congr_translate hd hev⟩

/-- After the time `R` they are those of the second, moved. -/
theorem coefficients_right
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : R < q.1.2) (hm : (q.1 + (0, -(2 * T)), q.2) ∈ V₂) :
    GLUB.chartA (glueTop T Φ₁ Φ₂) J q = GLUB.chartA Φ₂ J (q.1 + (0, -(2 * T)), q.2) ∧
      GLUB.chartB (glueTop T Φ₁ Φ₂) J q = GLUB.chartB Φ₂ J (q.1 + (0, -(2 * T)), q.2) := by
  have hev := glueTop_eventuallyEq_right h.agree h.snd.isOpen_source hq hm
  have hd := (h.snd.contMDiffOn.contMDiffAt
    (h.snd.isOpen_source.mem_nhds hm)).mdifferentiableAt (by simp)
  exact ⟨GLUB.chartA_congr_translate hd hev, GLUB.chartB_congr_translate hd hev⟩

/-- The glued family is a chart family along a triangle with vertices `x`, `y`, `z`. -/
theorem isTriangleChart_glue (hT : R + 1 ≤ T) :
    IsTriangleChart Tα Tβ Tγ x y z (glueTop T Φ₁ Φ₂) (glueTop T Ψ₁ Ψ₂)
      (glueTopSet T R V₁ V₂) (glueTopSet T R W₁ W₂) ρ (R + 2 * T) where
  radius_pos := h.fst.radius_pos
  time_nonneg := by linarith [h.fst.time_nonneg]
  isOpen_source := isOpen_glueTopSet h.fst.isOpen_source h.snd.isOpen_source
  isOpen_target := isOpen_glueTopSet h.fst.isOpen_target h.snd.isOpen_target
  subset_source := by
    rintro ⟨⟨s, t⟩, w⟩ ⟨hp, hw⟩
    rw [mem_glueTopSet_iff]
    rcases le_or_gt t T with h0 | h0
    · exact Or.inl ⟨show t < 2 * T - R by linarith [h.fst.time_nonneg],
        h.fst.subset_source ⟨hp, hw⟩⟩
    · exact Or.inr ⟨show R < t by linarith,
        h.snd.subset_source ⟨⟨by simpa using hp.1.1, mem_univ _⟩, hw⟩⟩
  contMDiffOn := by
    intro q hq
    rcases le_or_gt q.1.2 T with h0 | h0
    · obtain ⟨hlt, hm⟩ := mem_left_of_le h.agree hq h0
      exact ((h.fst.contMDiffOn.contMDiffAt
        (h.fst.isOpen_source.mem_nhds hm)).congr_of_eventuallyEq
        (glueTop_eventuallyEq_left h.agree h.fst.isOpen_source hlt hm)).contMDiffWithinAt
    · obtain ⟨hlt, hm⟩ := mem_right_of_lt h.agree hq h0
      exact (((h.snd.contMDiffOn.contMDiffAt (h.snd.isOpen_source.mem_nhds hm)).comp q
        ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contMDiff.contMDiffAt
        ).congr_of_eventuallyEq
        (glueTop_eventuallyEq_right h.agree h.snd.isOpen_source hlt hm)).contMDiffWithinAt
  isInvertible := by
    intro q hq
    rcases le_or_gt q.1.2 T with h0 | h0
    · obtain ⟨hlt, hm⟩ := mem_left_of_le h.agree hq h0
      have hev := glueTop_eventuallyEq_left h.agree h.fst.isOpen_source hlt hm
      have hf : GLUB.fibreDeriv (glueTop T Φ₁ Φ₂) q = GLUB.fibreDeriv Φ₁ q := by
        simp only [GLUB.fibreDeriv, GLUB.flatDeriv]
        rw [hev.mfderiv_eq]
      exact hf ▸ h.fst.isInvertible _ hm
    · obtain ⟨hlt, hm⟩ := mem_right_of_lt h.agree hq h0
      have hf : GLUB.fibreDeriv (glueTop T Φ₁ Φ₂) q =
          GLUB.fibreDeriv Φ₂ (q.1 + (0, -(2 * T)), q.2) :=
        ContinuousLinearMap.ext fun w => GLUB.mfderiv_congr_translate
          ((h.snd.contMDiffOn.contMDiffAt
            (h.snd.isOpen_source.mem_nhds hm)).mdifferentiableAt (by simp))
          (glueTop_eventuallyEq_right h.agree h.snd.isOpen_source hlt hm) _
      exact hf ▸ h.snd.isInvertible _ hm
  contMDiffOn_inverse := by
    intro q hq
    rcases le_or_gt q.1.2 T with h0 | h0
    · obtain ⟨hlt, hm⟩ := mem_left_of_le h.agree_inverse hq h0
      exact ((h.fst.contMDiffOn_inverse.contMDiffAt
        (h.fst.isOpen_target.mem_nhds hm)).congr_of_eventuallyEq
        (glueTop_eventuallyEq_left h.agree_inverse h.fst.isOpen_target hlt hm)).contMDiffWithinAt
    · obtain ⟨hlt, hm⟩ := mem_right_of_lt h.agree_inverse hq h0
      exact (((h.snd.contMDiffOn_inverse.contMDiffAt (h.snd.isOpen_target.mem_nhds hm)).comp q
        (((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst).prodMk
          contMDiff_snd).contMDiffAt).congr_of_eventuallyEq
        (glueTop_eventuallyEq_right h.agree_inverse h.snd.isOpen_target hlt hm)).contMDiffWithinAt
  left_inv := by
    intro q hq
    rcases le_or_gt q.1.2 T with h0 | h0
    · obtain ⟨hlt, hm⟩ := mem_left_of_le h.agree hq h0
      obtain ⟨hW, hinv⟩ := h.fst.left_inv _ hm
      simp only [glueTop_of_le, h0]
      exact ⟨mem_glueTopSet_iff.2 (Or.inl ⟨hlt, hW⟩), hinv⟩
    · obtain ⟨hlt, hm⟩ := mem_right_of_lt h.agree hq h0
      obtain ⟨hW, hinv⟩ := h.snd.left_inv _ hm
      simp only [glueTop_of_lt, h0]
      exact ⟨mem_glueTopSet_iff.2 (Or.inr ⟨hlt, hW⟩), hinv⟩
  right_inv := by
    intro q hq
    rcases le_or_gt q.1.2 T with h0 | h0
    · obtain ⟨hlt, hm⟩ := mem_left_of_le h.agree_inverse hq h0
      obtain ⟨hV, hinv⟩ := h.fst.right_inv _ hm
      simp only [glueTop_of_le, h0]
      exact ⟨mem_glueTopSet_iff.2 (Or.inl ⟨hlt, hV⟩), hinv⟩
    · obtain ⟨hlt, hm⟩ := mem_right_of_lt h.agree_inverse hq h0
      obtain ⟨hV, hinv⟩ := h.snd.right_inv _ hm
      simp only [glueTop_of_lt, h0]
      exact ⟨mem_glueTopSet_iff.2 (Or.inr ⟨hlt, hV⟩), hinv⟩
  static_pos := by
    rintro ⟨⟨s, r⟩, w⟩ t hq hr ht
    have hR := h.fst.time_nonneg
    simp only at hr
    obtain ⟨hlt, hm⟩ := mem_right_of_lt h.agree hq (show T < r by linarith)
    obtain ⟨hm', he⟩ := h.snd.static_pos _ (t + -(2 * T)) hm
      (show R < r + -(2 * T) by linarith) (by linarith)
    have hm'' : (((s, t) : ℝ × ℝ) + (0, -(2 * T)), w) ∈ V₂ := by simpa using hm'
    refine ⟨mem_glueTopSet_iff.2 (Or.inr ⟨show R < t by linarith, hm''⟩), ?_⟩
    rw [glueTop_of_lt (show T < r by linarith), glueTop_of_lt (show T < t by linarith)]
    simpa using he
  static_neg := by
    rintro ⟨⟨s, r⟩, w⟩ t hq hr ht
    have hR := h.fst.time_nonneg
    simp only at hr
    obtain ⟨hlt, hm⟩ := mem_left_of_le h.agree hq (show r ≤ T by linarith)
    obtain ⟨hm', he⟩ := h.fst.static_neg _ t hm (show r < -R by linarith) (by linarith)
    refine ⟨mem_glueTopSet_iff.2 (Or.inl ⟨show t < 2 * T - R by linarith, hm'⟩), ?_⟩
    rw [glueTop_of_le (show r ≤ T by linarith), glueTop_of_le (show t ≤ T by linarith)]
    exact he
  static_corner := by
    intro q p hq hqs hps hq' hp' hs
    have hR := h.fst.time_nonneg
    have h₁ := abs_lt.1 (abs_snd_lt_of_cornerCoord_lt (p := q.1) (by linarith))
    have h₂ := abs_lt.1 (abs_snd_lt_of_cornerCoord_lt (p := p) (by linarith))
    obtain ⟨hlt, hm⟩ := mem_left_of_le h.agree hq (by linarith)
    obtain ⟨hm', he⟩ := h.fst.static_corner q p hm hqs hps (by linarith) (by linarith) hs
    refine ⟨mem_glueTopSet_iff.2 (Or.inl ⟨show p.2 < 2 * T - R by linarith, hm'⟩), ?_⟩
    rw [glueTop_of_le (by linarith), glueTop_of_le (show p.2 ≤ T by linarith)]
    exact he
  zero_pos := by
    intro p hp hpR
    have hR := h.fst.time_nonneg
    obtain ⟨hlt, hm⟩ := mem_right_of_lt h.agree hp (show T < p.2 by linarith)
    rw [glueTop_of_lt (show T < p.2 by linarith)]
    exact h.snd.zero_pos _ hm (by simp only [Prod.snd_add]; linarith)
  zero_neg := by
    intro p hp hpR
    have hR := h.fst.time_nonneg
    obtain ⟨hlt, hm⟩ := mem_left_of_le h.agree hp (show p.2 ≤ T by linarith)
    rw [glueTop_of_le (show p.2 ≤ T by linarith)]
    exact h.fst.zero_neg _ hm (by linarith)
  zero_corner := by
    intro p hp hlt
    have hR := h.fst.time_nonneg
    have h₁ := abs_lt.1 (abs_snd_lt_of_cornerCoord_lt (p := p) (by linarith))
    rw [glueTop_of_le (show p.2 ≤ T by linarith)]
    exact h.fst.zero_corner p hp (by linarith)
  edge_one := by
    intro t w hw
    rcases le_or_gt t T with h0 | h0
    · rw [glueTop_of_le h0]
      exact h.fst.edge_one t w hw
    · rw [glueTop_of_lt h0]
      simpa using h.snd.edge_one (t + -(2 * T)) w hw
  edge_lower := by
    intro t ht w hw
    have hR := h.fst.time_nonneg
    rw [glueTop_of_le (show t ≤ T by linarith)]
    exact h.fst.edge_lower t ht w hw
  edge_upper := by
    intro t ht w hw
    rcases le_or_gt t T with h0 | h0
    · rw [glueTop_of_le h0]
      exact h.fst.edge_upper t ht w hw
    · rw [glueTop_of_lt h0]
      simpa using h.snd.edge_zero (t + -(2 * T)) w hw

end IsJoinedTop

end FloerAnalysis

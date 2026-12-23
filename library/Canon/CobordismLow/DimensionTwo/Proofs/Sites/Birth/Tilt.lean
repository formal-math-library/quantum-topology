import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Model
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Star

/-!
# Tilting a straight fold of a birth

A moving fold is straight between two first times `p < q` when the intervals of the first time lie
outside, where the fold is rising outside the window, and the levels in the intervals of the last
time are taken rising between them.  Adding `λ (X - η)`, with `η` the least point of the slope on
`[p, q]` and `λ` growing from zero until the slope is positive, keeps the fold straight over the
same intervals: critical values stay between those of the start, no critical point appears, and at
the end none is left.  The second derivative does not change, so alignment is kept, and the tilt is
natural in the parameters.

## Main definitions

* `CobordismLow.Sites.IsStraightFold`: straight folds.
* `CobordismLow.Sites.IsStraightFold.tiltPoint`, `tiltBound`, `tilt`: the tilt.

## Main results

* `CobordismLow.Sites.IsStraightFold.isFoldModel`, `isStarFold`: straight folds give fold models
  and are stars.
* `CobordismLow.Sites.IsStraightFold.isStraightFold_tilt`: tilts are straight.
* `CobordismLow.Sites.IsStraightFold.deriv_tilt_pos`, `exists_criticalValues_of_tilt`,
  `tilt_zero`, `tilt_comap`.
-/

open Set Filter Canon Canon.Bordism
open scoped ContDiff Topology unitInterval

noncomputable section

namespace CobordismLow.Sites

variable {P : Type} [TopologicalSpace P] {k : Fin 2 → ℕ}

/-- A moving fold straight between two first times: outside them it rises outside the window and
the intervals of the first time lie there, between them the levels in the intervals of the last
time are taken rising and the critical values lie in the window. -/
structure IsStraightFold (D : MovingGrid P k) (μ : ℝ × P → ℝ) (p q : C(P, ℝ)) : Prop where
  /-- The critical values are smooth along fibres. -/
  smooth : IsSmoothAlongFibres μ univ
  /-- Their third derivative is positive. -/
  third : ∀ s, HasPositiveThird fun x ↦ μ (x, s)
  /-- Both times lie in the span, in their order. -/
  inside : ∀ s, D.lo 0 0 s < p s ∧ p s < q s ∧ q s < D.hi 0 (Fin.last _) s
  /-- The intervals of the first time lie outside. -/
  first : ∀ s j, D.hi 0 j s ≤ p s ∨ q s ≤ D.lo 0 j s
  /-- On the left the fold is rising below the window. -/
  left : ∀ s X, D.lo 0 0 s < X → X ≤ p s →
    μ (X, s) ≤ D.lo 1 0 s ∧ 0 < deriv (fun x ↦ μ (x, s)) X
  /-- On the right the fold is rising above the window. -/
  right : ∀ s X, q s ≤ X → X < D.hi 0 (Fin.last _) s →
    D.hi 1 (Fin.last _) s ≤ μ (X, s) ∧ 0 < deriv (fun x ↦ μ (x, s)) X
  /-- Between them the levels of the last intervals are taken rising. -/
  rise : ∀ s X, X ∈ Icc (p s) (q s) → ∀ j, μ (X, s) ∈ Icc (D.lo 1 j s) (D.hi 1 j s) →
    0 < deriv (fun x ↦ μ (x, s)) X
  /-- The critical values between them lie in the window. -/
  window : ∀ s X, X ∈ Icc (p s) (q s) → deriv (fun x ↦ μ (x, s)) X = 0 →
    μ (X, s) ∈ Ioo (D.lo 1 0 s) (D.hi 1 (Fin.last _) s)

namespace IsStraightFold

variable {D : MovingGrid P k} {μ : ℝ × P → ℝ} {p q : C(P, ℝ)} (h : IsStraightFold D μ p q)
include h

/-- The first time comes first. -/
theorem lt (s : P) : p s < q s :=
  (h.inside s).2.1

/-- The fold rises at both times. -/
theorem deriv_ends (s : P) :
    0 < deriv (fun x ↦ μ (x, s)) (p s) ∧ 0 < deriv (fun x ↦ μ (x, s)) (q s) :=
  ⟨(h.left s _ (h.inside s).1 le_rfl).2, (h.right s _ le_rfl (h.inside s).2.2).2⟩

/-- The critical values of a member are three times differentiable. -/
theorem contDiff (s : P) : ContDiff ℝ 3 fun x ↦ μ (x, s) :=
  contDiff_iff_contDiffAt.2 fun x ↦ (h.smooth.1 (x, s) trivial).of_le
    (WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤))

/-- The slope is continuous in the time and the parameter. -/
theorem continuous_slope : Continuous fun z : ℝ × P ↦ deriv (fun x ↦ μ (x, z.2)) z.1 := by
  refine ((continuousOn_univ.1 (h.smooth.fibreDeriv isOpen_univ).continuousOn).clm_apply
    continuous_const (g := fun _ ↦ (1 : ℝ))).congr fun z ↦ ?_
  exact ((h.smooth.hasFDerivAt (q := z) trivial).hasDerivAt.deriv).symm

/-- The least point of the slope between the two times. -/
def tiltPoint (s : P) : ℝ :=
  (existsUnique_isMinOn_deriv (h.contDiff s) (h.third s) (h.lt s).le).exists.choose

/-- The tilt point lies between the two times, where it is the least point of the slope. -/
theorem tiltPoint_spec (s : P) : h.tiltPoint s ∈ Icc (p s) (q s) ∧
    IsMinOn (deriv fun x ↦ μ (x, s)) (Icc (p s) (q s)) (h.tiltPoint s) :=
  (existsUnique_isMinOn_deriv (h.contDiff s) (h.third s) (h.lt s).le).exists.choose_spec

/-- The least point is the tilt point. -/
theorem eq_tiltPoint {s : P} {x : ℝ} (hx : x ∈ Icc (p s) (q s))
    (hmin : IsMinOn (deriv fun x ↦ μ (x, s)) (Icc (p s) (q s)) x) : x = h.tiltPoint s :=
  (existsUnique_isMinOn_deriv (h.contDiff s) (h.third s) (h.lt s).le).unique ⟨hx, hmin⟩
    (h.tiltPoint_spec s)

/-- The tilt point moves continuously. -/
theorem continuous_tiltPoint : Continuous h.tiltPoint :=
  continuous_of_isMinOn_Icc h.continuous_slope p.continuous q.continuous
    (fun s ↦ (h.tiltPoint_spec s).1) (fun s ↦ (h.tiltPoint_spec s).2)
    fun _ _ hx hmin ↦ h.eq_tiltPoint hx hmin

/-- A tilt after which the slope is positive. -/
def tiltBound (s : P) : ℝ := max (-deriv (fun x ↦ μ (x, s)) (h.tiltPoint s)) 0 + 1

/-- The tilt is positive. -/
theorem tiltBound_pos (s : P) : 0 < h.tiltBound s :=
  add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos

/-- The tilt moves continuously. -/
theorem continuous_tiltBound : Continuous h.tiltBound :=
  (((h.continuous_slope.comp (h.continuous_tiltPoint.prodMk continuous_id)).neg.max
    continuous_const).add continuous_const)

/-- The tilted critical values. -/
def tilt (z : ℝ × P × I) : ℝ :=
  μ (z.1, z.2.1) + (z.2.2 : ℝ) * h.tiltBound z.2.1 * (z.1 - h.tiltPoint z.2.1)

/-- The tilt starts at the given fold. -/
theorem tilt_zero (X : ℝ) (s : P) : h.tilt (X, s, 0) = μ (X, s) := by
  simp [tilt]

/-- The tilted critical values are smooth along fibres. -/
theorem isSmoothAlongFibres_tilt : IsSmoothAlongFibres h.tilt univ := by
  have h₁ : IsSmoothAlongFibres (fun z : ℝ × P × I ↦ μ (z.1, z.2.1)) univ :=
    (h.smooth.pullback continuous_fst).mono fun _ _ ↦ trivial
  have h₂ : IsSmoothAlongFibres (fun z : ℝ × P × I ↦
      (z.2.2 : ℝ) * h.tiltBound z.2.1 * (z.1 - h.tiltPoint z.2.1)) univ := by
    have := h.continuous_tiltBound
    have := h.continuous_tiltPoint
    exact IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : ℝ × ℝ × ℝ ↦ z.2.1 * (z.1 - z.2.2)) (by fun_prop)
      (φ := fun r : P × I ↦ ((r.2 : ℝ) * h.tiltBound r.1, h.tiltPoint r.1)) (by fun_prop) _
  exact (h₁.prodMk h₂).comp_contDiff (g := fun z : ℝ × ℝ ↦ z.1 + z.2)
    (contDiff_fst.add contDiff_snd) isOpen_univ

/-- The slope of the tilt. -/
theorem deriv_tilt (X : ℝ) (r : P × I) :
    deriv (fun x ↦ h.tilt (x, r)) X =
      deriv (fun x ↦ μ (x, r.1)) X + (r.2 : ℝ) * h.tiltBound r.1 := by
  refine (((h.contDiff r.1).differentiable (by norm_num) X).hasDerivAt.fun_add
    (((hasDerivAt_id X).sub_const (h.tiltPoint r.1)).const_mul
      ((r.2 : ℝ) * h.tiltBound r.1))).deriv.trans ?_
  ring

/-- The tilt keeps the second and the higher derivatives. -/
theorem iteratedDeriv_tilt (j : ℕ) (X : ℝ) (r : P × I) :
    iteratedDeriv (j + 2) (fun x ↦ h.tilt (x, r)) X =
      iteratedDeriv (j + 2) (fun x ↦ μ (x, r.1)) X := by
  rw [iteratedDeriv_succ', funext fun Y ↦ h.deriv_tilt Y r, iteratedDeriv_succ',
    deriv_add_const', ← iteratedDeriv_succ', ← iteratedDeriv_succ']

/-- Where the tilted slope is non-positive, the tilted value lies between critical values of the
start, taken between the two times. -/
theorem exists_criticalValues_of_tilt {X : ℝ} {r : P × I} (hX : X ∈ Icc (p r.1) (q r.1))
    (hd : deriv (fun x ↦ h.tilt (x, r)) X ≤ 0) :
    X ∈ Ioo (p r.1) (q r.1) ∧ ∃ c₁ c₂, p r.1 < c₁ ∧ c₁ ≤ c₂ ∧ c₂ < q r.1 ∧
      deriv (fun x ↦ μ (x, r.1)) c₁ = 0 ∧ deriv (fun x ↦ μ (x, r.1)) c₂ = 0 ∧
        h.tilt (X, r) ∈ Icc (μ (c₂, r.1)) (μ (c₁, r.1)) := by
  rw [h.deriv_tilt] at hd
  exact exists_criticalValues_tilt (h.contDiff r.1) (h.third r.1) (h.tiltPoint_spec r.1).1
    (h.tiltPoint_spec r.1).2 (h.deriv_ends r.1).1 (h.deriv_ends r.1).2
    (mul_nonneg r.2.2.1 (h.tiltBound_pos r.1).le) hX hd

/-- At the end of the tilt the slope is positive between the two times. -/
theorem deriv_tilt_pos {X : ℝ} {s : P} (hX : X ∈ Icc (p s) (q s)) :
    0 < deriv (fun x ↦ h.tilt (x, s, 1)) X := by
  rw [h.deriv_tilt]
  simp only [Icc.coe_one, one_mul]
  refine tilt_deriv_pos (h.tiltPoint_spec s).2 hX ?_
  simp only [tiltBound]
  linarith [le_max_left (-deriv (fun x ↦ μ (x, s)) (h.tiltPoint s)) 0]

/-- **A tilt of a straight fold is straight over the same intervals.** -/
theorem isStraightFold_tilt : IsStraightFold (D.comap (⟨Prod.fst, continuous_fst⟩ : C(P × I, P)))
    h.tilt (p.comp ⟨Prod.fst, continuous_fst⟩) (q.comp ⟨Prod.fst, continuous_fst⟩) := by
  have hw : ∀ r : P × I, 0 ≤ (r.2 : ℝ) * h.tiltBound r.1 := fun r ↦
    mul_nonneg r.2.2.1 (h.tiltBound_pos r.1).le
  have hsplit : ∀ X (r : P × I), h.tilt (X, r) =
      μ (X, r.1) + (r.2 : ℝ) * h.tiltBound r.1 * (X - h.tiltPoint r.1) := fun _ _ ↦ rfl
  refine
    { smooth := h.isSmoothAlongFibres_tilt
      third := fun r X ↦ (h.iteratedDeriv_tilt 1 X r).symm ▸ h.third r.1 X
      inside := fun r ↦ h.inside r.1
      first := fun r j ↦ h.first r.1 j
      left := fun r X hX hX' ↦ ?_
      right := fun r X hX hX' ↦ ?_
      rise := fun r X hX j hj ↦ ?_
      window := fun r X hX hd ↦ ?_ }
  · obtain ⟨h₁, h₂⟩ := h.left r.1 X hX hX'
    have hη : X ≤ h.tiltPoint r.1 := hX'.trans (h.tiltPoint_spec r.1).1.1
    refine ⟨?_, by rw [h.deriv_tilt]; linarith [hw r]⟩
    show h.tilt (X, r) ≤ D.lo 1 0 r.1
    rw [hsplit]
    nlinarith [hw r]
  · obtain ⟨h₁, h₂⟩ := h.right r.1 X hX hX'
    have hη : h.tiltPoint r.1 ≤ X := (h.tiltPoint_spec r.1).1.2.trans hX
    refine ⟨?_, by rw [h.deriv_tilt]; linarith [hw r]⟩
    show D.hi 1 (Fin.last _) r.1 ≤ h.tilt (X, r)
    rw [hsplit]
    nlinarith [hw r]
  · by_contra! hle
    obtain ⟨-, c₁, c₂, hc₁, hc, hc₂, e₁, e₂, hv⟩ := h.exists_criticalValues_of_tilt hX hle
    exact Set.disjoint_left.1 (disjoint_Icc_criticalValues (h.contDiff r.1) (h.third r.1)
      (L := Icc (D.lo 1 j r.1) (D.hi 1 j r.1)) hc e₁ e₂
      (show Icc c₁ c₂ ⊆ Icc (p r.1) (q r.1) from Icc_subset_Icc hc₁.le hc₂.le)
      fun v hv Y hY hY' ↦ h.rise r.1 Y hY j (hY'.symm ▸ hv)) hj hv
  · obtain ⟨-, c₁, c₂, hc₁, hc, hc₂, e₁, e₂, hv⟩ := h.exists_criticalValues_of_tilt hX hd.le
    exact ⟨(h.window r.1 c₂ ⟨hc₁.le.trans hc, hc₂.le⟩ e₂).1.trans_le hv.1,
      hv.2.trans_lt (h.window r.1 c₁ ⟨hc₁.le, hc.trans hc₂.le⟩ e₁).2⟩

/-- Straight folds over the box lie strictly between the two times. -/
theorem mem_Ioo_of_mem_span {X : ℝ} {s : P} (hX : ![X, μ (X, s)] ∈ D.span s) :
    X ∈ Ioo (p s) (q s) := by
  have h₀ : X ∈ Ioo (D.lo 0 0 s) (D.hi 0 (Fin.last _) s) := hX 0
  have h₁ : μ (X, s) ∈ Ioo (D.lo 1 0 s) (D.hi 1 (Fin.last _) s) := hX 1
  exact ⟨not_le.1 fun hle ↦ (h.left s X h₀.1 hle).1.not_gt h₁.1,
    not_le.1 fun hle ↦ (h.right s X hle h₀.2).1.not_gt h₁.2⟩

/-- **A straight fold with independent continuous frames gives a fold model.** -/
theorem isFoldModel {m : ℕ} {ε : ℝ} (hε : ε ≠ 0) {F : (Fin 2 → ℝ) × P → Fin 2 → Fin 2 → ℝ}
    (hF : ContinuousOn F {x | foldTimes ε μ x ∈ D.span x.2})
    (hFind : ∀ x, foldTimes ε μ x ∈ D.span x.2 → LinearIndependent ℝ (F x)) (o : Option (Fin m)) :
    IsFoldModel D μ ε F o where
  ne_zero := hε
  smooth := h.smooth
  continuousOn_frame := hF
  frame_indep := hFind
  first _ s X j hX hj := by
    obtain ⟨h₀, h₁⟩ := h.mem_Ioo_of_mem_span hX
    rcases h.first s j with hle | hle
    · exact h₀.not_ge (hj.2.trans hle)
    · exact h₁.not_ge (hle.trans hj.1)
  last _ s X j hX hd hj :=
    (h.rise s X (Ioo_subset_Icc_self (h.mem_Ioo_of_mem_span hX)) j hj).ne' hd

/-- **A straight fold is a star on its whole fold over the box.** -/
theorem isStarFold : IsStarFold D μ (spanFold D μ) := by
  have hc : Continuous μ := continuousOn_univ.1 h.smooth.continuousOn
  have hcs : ∀ s, Continuous fun x ↦ μ (x, s) := fun s ↦ hc.comp (Continuous.prodMk_left s)
  have hspan : ∀ {s : P} {X : ℝ}, X ∈ spanFold D μ s → X ∈ Icc (p s) (q s) := fun hX ↦
    Ioo_subset_Icc_self (h.mem_Ioo_of_mem_span hX)
  refine
    { isOpen := ?_
      subset := fun s ↦ subset_rfl
      closed := fun s ↦ inter_subset_right
      avoid := fun s X hX j hj ↦ ?_
      exists_level := fun s j v hv ↦ ?_
      unique := fun s j v hv X hX Y hY eX eY ↦ ?_
      rise := fun s j v hv X hX eX ↦ h.rise s X (hspan hX) j (eX ▸ Ioo_subset_Icc_self hv) }
  · have e : {z : ℝ × P | z.1 ∈ spanFold D μ z.2} =
        {z | z.1 ∈ Ioo (D.lo 0 0 z.2) (D.hi 0 (Fin.last _) z.2)} ∩
          {z | μ z ∈ Ioo (D.lo 1 0 z.2) (D.hi 1 (Fin.last _) z.2)} :=
      Set.ext fun z ↦ ⟨fun hz ↦ ⟨hz 0, hz 1⟩,
        fun hz r ↦ by fin_cases r; exacts [hz.1, hz.2]⟩
    rw [e]
    exact ((isOpen_lt ((D.lo 0 0).continuous.comp continuous_snd) continuous_fst).inter
      (isOpen_lt continuous_fst ((D.hi 0 _).continuous.comp continuous_snd))).inter
      ((isOpen_lt ((D.lo 1 0).continuous.comp continuous_snd) hc).inter
        (isOpen_lt hc ((D.hi 1 _).continuous.comp continuous_snd)))
  · obtain ⟨h₀, h₁⟩ := h.mem_Ioo_of_mem_span hX
    rcases h.first s j with hle | hle
    · exact h₀.not_ge (hj.2.trans hle)
    · exact h₁.not_ge (hle.trans hj.1)
  · have hv₀ : D.lo 1 0 s < v := (D.monotone_lo 1 s (Fin.zero_le j)).trans_lt hv.1
    have hv₁ : v < D.hi 1 (Fin.last _) s := hv.2.trans_le (D.monotone_hi 1 s (Fin.le_last j))
    obtain ⟨X, hX, eX⟩ := intermediate_value_Ioo (h.lt s).le (hcs s).continuousOn
      (show v ∈ Ioo (μ (p s, s)) (μ (q s, s)) from
        ⟨(h.left s _ (h.inside s).1 le_rfl).1.trans_lt hv₀,
          hv₁.trans_le (h.right s _ le_rfl (h.inside s).2.2).1⟩)
    refine ⟨X, fun r ↦ ?_, eX⟩
    fin_cases r
    · exact ⟨(h.inside s).1.trans hX.1, hX.2.trans (h.inside s).2.2⟩
    · exact ⟨hv₀.trans_eq eX.symm, eX.trans_lt hv₁⟩
  · have hval : ∀ c ∈ Icc (p s) (q s), deriv (fun x ↦ μ (x, s)) c = 0 → μ (c, s) ≠ v :=
      fun c hc' hd e ↦ (h.rise s c hc' j (e.symm ▸ Ioo_subset_Icc_self hv)).ne' hd
    -- all critical values lie on one side of the level
    have hside : ∀ c ∈ Icc (p s) (q s), ∀ d ∈ Icc (p s) (q s), deriv (fun x ↦ μ (x, s)) c = 0 →
        deriv (fun x ↦ μ (x, s)) d = 0 → μ (c, s) < v → μ (d, s) < v := by
      intro c hc' d hd' ec ed hlt
      by_contra! hle
      obtain ⟨Z, hZ, eZ⟩ := intermediate_value_uIcc (hcs s).continuousOn
        (Icc_subset_uIcc (⟨hlt.le, hle⟩ : v ∈ Icc (μ (c, s)) (μ (d, s))))
      have hsub : uIcc c d ⊆ Icc (p s) (q s) := uIcc_subset_Icc hc' hd'
      refine (h.rise s Z (hsub hZ) j
        ((show μ (Z, s) = v from eZ).symm ▸ Ioo_subset_Icc_self hv)).not_ge ?_
      rcases le_total c d with hcd | hcd
      · rw [uIcc_of_le hcd] at hZ
        exact deriv_nonpos_of_mem_Icc (h.contDiff s) (h.third s) ec.le ed.le hZ
      · rw [uIcc_of_ge hcd] at hZ
        exact deriv_nonpos_of_mem_Icc (h.contDiff s) (h.third s) ed.le ec.le hZ
    have hkey : ∀ v₀ v₁ : ℝ, v ∉ Ioo v₀ v₁ → (∀ c ∈ Icc (p s) (q s),
        deriv (fun x ↦ μ (x, s)) c = 0 → μ (c, s) ∈ Ioo v₀ v₁) → X = Y := fun v₀ v₁ hn hcr ↦
      eq_of_level (h.contDiff s) (h.third s) (h.tiltPoint_spec s).1 (h.tiltPoint_spec s).2
        (h.deriv_ends s).1 (h.deriv_ends s).2 hcr (hspan hX) (hspan hY) hn eX eY
    by_cases hc₀ : ∃ c ∈ Icc (p s) (q s), deriv (fun x ↦ μ (x, s)) c = 0 ∧ μ (c, s) < v
    · obtain ⟨c, hc', ec, hlt⟩ := hc₀
      exact hkey (D.lo 1 0 s) v (fun hn ↦ hn.2.false) fun d hd' ed ↦
        ⟨(h.window s d hd' ed).1, hside c hc' d hd' ec ed hlt⟩
    · push Not at hc₀
      exact hkey v (D.hi 1 (Fin.last _) s) (fun hn ↦ hn.1.false) fun d hd' ed ↦
        ⟨(hc₀ d hd' ed).lt_of_ne (hval d hd' ed).symm, (h.window s d hd' ed).2⟩

/-- The tilt is natural in the parameters. -/
theorem tilt_comap {P' : Type} [TopologicalSpace P'] {D' : MovingGrid P' k} {μ' : ℝ × P' → ℝ}
    {p' q' : C(P', ℝ)} (h' : IsStraightFold D' μ' p' q') (φ : C(P', P))
    (hμ : ∀ x s, μ' (x, s) = μ (x, φ s)) (hp : ∀ s, p' s = p (φ s)) (hq : ∀ s, q' s = q (φ s))
    (X : ℝ) (r : P' × I) : h'.tilt (X, r) = h.tilt (X, φ r.1, r.2) := by
  have hf : ∀ s, (fun x ↦ μ' (x, s)) = fun x ↦ μ (x, φ s) := fun s ↦ funext fun x ↦ hμ x s
  have e : h'.tiltPoint r.1 = h.tiltPoint (φ r.1) := by
    refine h.eq_tiltPoint ?_ ?_
    · rw [← hp, ← hq]
      exact (h'.tiltPoint_spec r.1).1
    · rw [← hp, ← hq, ← hf]
      exact (h'.tiltPoint_spec r.1).2
  simp only [tilt, tiltBound, e, hμ]

end IsStraightFold

end CobordismLow.Sites

/-
The surfaces of a bowl and a disc beside it can be cut along lines and at levels.
-/
import Canon.Lemmas.CircleCore.Geometry.Bowl.Heights
import Canon.Lemmas.CircleCore.Geometry.PlanarCells

/-!
# The parts of a bowl as planar surfaces

The bowl of `Heights.lean`, its sides and the surface beside it can be cut along two outer lines,
outside the bounding circle, and two inner lines, which meet the sides of the bowl, and at six
levels. Up to the fourth level the surface beside the bowl is separate. The falling side passes it
before the fifth level. The bounding circle is at the sixth level.

## Main definitions

* `AdditionalLemmas.CircleCore.Bowl.grid`: the lines and levels.

## Main results

* `AdditionalLemmas.CircleCore.Bowl.isPlanar_whole`, `AdditionalLemmas.CircleCore.Bowl.isPlanar_top`: the
  whole bowl can be cut.
* `AdditionalLemmas.CircleCore.Bowl.whole_eq_iff`, `AdditionalLemmas.CircleCore.Bowl.top_eq_iff_or`: its
  parts.
-/

open CategoryTheory Simplicial HigherBord HigherFusion Set Real

open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore.Bowl

/-- The outer lines are those of the bounding circle, the inner ones cut the sides of the bowl. -/
def lines : Fin 4 → ℝ × ℝ :=
  ![(0, 1 / 4), (125 / 256, 126 / 256), (130 / 256, 131 / 256), (3 / 4, 1)]

/-- The levels. -/
def levels : Fin 6 → ℝ := ![-208, -206, -192, -189, -172, 0]

/-- All lines and levels. -/
@[simps]
def grid : CutGrid 3 5 where
  line := lines
  level := levels
  lt j := by fin_cases j <;> norm_num [lines]
  mono := Fin.monotone_iff_le_succ.2 fun j => by
    fin_cases j <;> exact Prod.mk_le_mk.2 (by norm_num [lines])
  mono_level := Fin.monotone_iff_le_succ.2 fun j => by
    fin_cases j <;> simp [levels, Matrix.cons_val] <;> norm_num

/-- The outer lines. -/
theorem le_abs_along {q : ℝ × ℝ} {j : Fin 2}
    (hq : q.2 ∈ Icc (lines (![0, 3] j)).1 (lines (![0, 3] j)).2) : 64 ≤ |along q| := by
  rw [along]
  fin_cases j
  · have h : q.2 ≤ 1 / 4 := hq.2
    exact le_abs.2 (.inr (by linarith))
  · have h : 3 / 4 ≤ q.2 := hq.1
    exact le_abs.2 (.inl (by linarith))

/-- The inner lines. -/
theorem abs_along_mem_Icc {q : ℝ × ℝ} {j : Fin 2}
    (hq : q.2 ∈ Icc (lines (![1, 2] j)).1 (lines (![1, 2] j)).2) : |along q| ∈ Icc 2 3 := by
  rw [along]
  fin_cases j
  · have h : 125 / 256 ≤ q.2 ∧ q.2 ≤ 126 / 256 := hq
    exact ⟨le_abs.2 (.inr (by linarith)), abs_le.2 ⟨by linarith, by linarith⟩⟩
  · have h : 130 / 256 ≤ q.2 ∧ q.2 ≤ 131 / 256 := hq
    exact ⟨le_abs.2 (.inl (by linarith)), abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem abs_along_mem {q : ℝ × ℝ} {j : Fin 4} (hq : q.2 ∈ Icc (lines j).1 (lines j).2) :
    |along q| ∈ Icc 2 3 ∨ 64 ≤ |along q| := by
  fin_cases j
  · exact .inr (le_abs_along (j := 0) hq)
  · exact .inl (abs_along_mem_Icc (j := 0) hq)
  · exact .inl (abs_along_mem_Icc (j := 1) hq)
  · exact .inr (le_abs_along (j := 1) hq)

theorem fderiv_fall (q : ℝ × ℝ) : fderiv ℝ fall q (1, 0) = -(4 * 256) :=
  fderiv_apply_fst (isBase_fall.contDiff.differentiable (by simp) q)
    ((((hasDerivAt_id q.1).const_mul (256 : ℝ)).const_mul 4).const_sub (-200) |>.congr_deriv
      (by norm_num))

theorem isPlanar_fall : IsPlanar grid fall := by
  refine ⟨isBase_fall.contDiff, ⟨1, fun q hq => ?_⟩, fun _ q _ _ => ?_, fun _ q _ _ => ⟨(1, 0), ?_⟩⟩
  · have h₁ : -208 < -200 - 4 * (256 * q.1) := hq.2.1
    have h₂ : -200 - 4 * (256 * q.1) < 0 + 1 := hq.2.2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [fderiv_fall]
    norm_num
  · rw [fderiv_fall]
    norm_num

theorem contDiff_rise : ContDiff ℝ ∞ rise := by
  unfold rise across
  fun_prop

theorem isPlanar_rise : IsPlanar grid rise := by
  have h (q) : fderiv ℝ rise q (1, 0) = 4 * 256 := fderiv_apply_fst
    (contDiff_rise.differentiable (by simp) q)
    ((((hasDerivAt_id q.1).const_mul (256 : ℝ)).const_mul 4).const_add (-200) |>.congr_deriv
      (by norm_num))
  refine ⟨contDiff_rise, ⟨1, fun q hq => ?_⟩, fun _ q _ _ => ?_, fun _ q _ _ => ⟨(1, 0), ?_⟩⟩
  · have h₁ : -208 < -200 + 4 * (256 * q.1) := hq.2.1
    have h₂ : -200 + 4 * (256 * q.1) < 0 + 1 := hq.2.2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [h]
    norm_num
  · rw [h]
    norm_num

/-- The three highest levels of the bowl. -/
theorem mem_of_mem_level {t : ℝ} {j : Fin 3}
    (ht : t ∈ Icc (levels (![2, 3, 4] j)) (levels (![2, 3, 4] j) + 1)) :
    t ∈ Icc (-192) (-191) ∪ Icc (-189) (-188) ∪ Ici (-172) := by
  fin_cases j
  · exact .inl (.inl ⟨ht.1, (show t ≤ -192 + 1 from ht.2).trans (by norm_num)⟩)
  · exact .inl (.inr ⟨ht.1, (show t ≤ -189 + 1 from ht.2).trans (by norm_num)⟩)
  · exact .inr ht.1

theorem lt_discHeight {q : ℝ × ℝ} (h : 2 ≤ |along q|) : 5 / 2 < discHeight disc q := by
  rw [discHeight_disc, ← sq_abs (along q)]
  nlinarith [sq_nonneg (across q + 5)]

theorem abs_le_of_whole_le {q : ℝ × ℝ} (h : whole q ≤ -171) :
    |across q| ≤ 8 ∧ |along q| ≤ 8 := by
  rcases le_or_gt (discHeight disc q) (5 / 2) with h₁ | h₁
  · obtain ⟨h₂, h₃⟩ := mem_of_discHeight_le h₁
    exact ⟨abs_le.2 ⟨by linarith [h₂.1], by linarith [h₂.2]⟩,
      abs_le.2 ⟨by linarith [h₃.1], by linarith [h₃.2]⟩⟩
  · rw [whole, pit_of_ge h₁.le, add_zero] at h
    exact (abs_le_of_bowl_le h).imp_left fun h => h.trans (by norm_num)

theorem contDiff_whole : ContDiff ℝ ∞ whole :=
  contDiff_bowl.add contDiff_pit

theorem abs_fst_le {q : ℝ × ℝ} (h : |across q| ≤ 256) : |q.1| ≤ 1 := by
  have h₁ : |256 * q.1| ≤ 256 := h
  rw [abs_mul, abs_of_pos (by norm_num)] at h₁
  linarith

/-- From the third level on. -/
theorem isPlanar_whole : IsPlanar (grid.select .id (pick ![2, 3, 4])) whole where
  contDiff := contDiff_whole
  bounded := ⟨1, fun q hq => abs_fst_le ((abs_le_of_whole_le
    ((show whole q < -172 + 1 from hq.2.2).le.trans (by norm_num))).1.trans (by norm_num))⟩
  line j q hq hj := by
    have h₁ := (abs_le_of_whole_le ((show whole q < -172 + 1 from hq.2.2).le.trans (by norm_num))).2
    have h₃ : |along q| ∈ Icc 2 3 := (abs_along_mem hj).resolve_right (by linarith)
    have h₄ := lt_discHeight h₃.1
    have h₅ : fderiv ℝ whole q = fderiv ℝ bowl q := IsBase.fderiv_add_pit h₄
    rw [h₅]
    refine fderiv_bowl_ne_zero (one_lt_abs_across ?_ (h₃.2.trans (by norm_num)))
    refine (show -192 < whole q from hq.2.1).le.trans_eq ?_
    rw [whole, pit_of_ge h₄.le, add_zero]
  level j q hq hj :=
    isBase_bowl.exists_fderiv_ne_zero exists_fderiv_bowl_ne_zero (mem_of_mem_level hj)

theorem isPlanar_bowl : IsPlanar (grid.select .id (pick ![2, 3, 4])) bowl where
  contDiff := contDiff_bowl
  bounded := ⟨1, fun q hq => abs_fst_le ((abs_le_of_bowl_le
    ((show bowl q < -172 + 1 from hq.2.2).le.trans (by norm_num))).1.trans (by norm_num))⟩
  line j q hq hj := by
    have h₁ := (abs_le_of_bowl_le ((show bowl q < -172 + 1 from hq.2.2).le.trans (by norm_num))).2
    have h₃ : |along q| ∈ Icc 2 3 := (abs_along_mem hj).resolve_right (by linarith)
    exact fderiv_bowl_ne_zero (one_lt_abs_across (show -192 < bowl q from hq.2.1).le
      (h₃.2.trans (by norm_num)))
  level j q hq hj := exists_fderiv_bowl_ne_zero (show -192 < bowl q from hq.2.1).le

/-- Surfaces that do not reach the outer lines. -/
theorem isPlanar_of_lt {b : ℕ} {β : Fin (b + 1) →o Fin 6} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h₁ : ∀ q, f q < levels (β (Fin.last b)) + 1 → |across q| < 64 ∧ |along q| < 64)
    (h₂ : ∀ j q, f q ∈ Icc (levels (β j)) (levels (β j) + 1) → ∃ v, fderiv ℝ f q v ≠ 0) :
    IsPlanar (grid.select (pick ![0, 3]) β) f where
  contDiff := hf
  bounded := ⟨1, fun q hq => abs_fst_le ((h₁ q hq.2.2).1.le.trans (by norm_num))⟩
  line _ q hq hj := absurd (le_abs_along hj) (h₁ q hq.2.2).2.not_ge
  level j q _ := h₂ j q

theorem le_whole (q : ℝ × ℝ) : -204 ≤ whole q := by
  rcases le_or_gt (discHeight disc q) (5 / 2) with h₁ | h₁
  · rcases le_or_gt (discHeight disc q) (3 / 2) with h₂ | h₂
    · have h₃ := isBase_bowl.add_pit_of_le h₂
      rw [discHeight_disc] at h₃
      rw [whole, h₃]
      nlinarith [sq_nonneg (across q + 5), sq_nonneg (along q)]
    · exact ((isBase_bowl.add_pit_mem h₂.le h₁).1.trans' (by norm_num)).le
  · rw [whole, pit_of_ge h₁.le, add_zero]
    exact le_bowl q

/-- From a level below it on. -/
theorem isPlanar_whole_outer :
    IsPlanar (grid.select (pick ![0, 3]) (pick ![0, 2, 3, 4])) whole := by
  refine isPlanar_of_lt contDiff_whole (fun q hq => ?_) fun j q hj => ?_
  · have h := abs_le_of_whole_le ((show whole q < -172 + 1 from hq).le.trans (by norm_num))
    exact ⟨h.1.trans_lt (by norm_num), h.2.trans_lt (by norm_num)⟩
  · induction j using Fin.cases with
    | zero =>
      have h : whole q ≤ -208 + 1 := hj.2
      linarith [le_whole q]
    | succ j =>
      refine isBase_bowl.exists_fderiv_ne_zero exists_fderiv_bowl_ne_zero
        (mem_of_mem_level (j := j) ?_)
      fin_cases j <;> exact hj

theorem isPlanar_bowl_outer :
    IsPlanar (grid.select (pick ![0, 3]) (pick ![0, 1, 2, 3])) bowl := by
  refine isPlanar_of_lt contDiff_bowl (fun q hq => ?_) fun j q hj => ?_
  · have h := abs_le_of_bowl_le ((show bowl q < -189 + 1 from hq).le.trans (by norm_num))
    exact ⟨h.1.trans_lt (by norm_num), h.2.trans_lt (by norm_num)⟩
  · refine exists_fderiv_bowl_ne_zero ?_
    fin_cases j
    · have h : bowl q ≤ -208 + 1 := hj.2
      linarith [le_bowl q]
    · have h : bowl q ≤ -206 + 1 := hj.2
      linarith [le_bowl q]
    · exact hj.1
    · exact (show (-192 : ℝ) ≤ -189 by norm_num).trans hj.1

theorem le_discHeight (q : ℝ × ℝ) : -1 / 2 ≤ discHeight disc q := by
  rw [discHeight_disc]
  nlinarith [sq_nonneg (across q + 5), sq_nonneg (along q)]

theorem contDiff_cap : ContDiff ℝ ∞ cap :=
  (contDiff_discHeight disc).sub contDiff_const

theorem exists_fderiv_cap_ne_zero {q : ℝ × ℝ} (h : -189 ≤ cap q) : ∃ v, fderiv ℝ cap q v ≠ 0 := by
  have h₁ : fderiv ℝ cap q = fderiv ℝ (discHeight disc) q := fderiv_sub_const _
  rw [h₁]
  exact exists_fderiv_discHeight_ne_zero (by
    rw [cap] at h
    linarith)

theorem isPlanar_cap : IsPlanar (grid.select .id (pick ![0, 1, 2, 3])) cap := by
  have h₁ {q} (h : cap q < -189 + 1) : discHeight disc q ≤ 5 / 2 := by
    rw [cap] at h
    linarith
  refine ⟨contDiff_cap, ⟨1, fun q hq => abs_fst_le ?_⟩, fun j q hq hj => ?_, fun j q _ hj =>
    exists_fderiv_cap_ne_zero ?_⟩
  · have h₂ := (mem_of_discHeight_le (h₁ hq.2.2)).1
    exact abs_le.2 ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
  · have h₂ := (mem_of_discHeight_le (h₁ hq.2.2)).2
    have h₃ : |along q| < 2 := abs_lt.2 h₂
    rcases abs_along_mem hj with h₄ | h₄
    · exact absurd h₄.1 h₃.not_ge
    · linarith
  · have h₂ := le_discHeight q
    have h₃ : cap q = discHeight disc q - 189 := rfl
    fin_cases j
    · have h : cap q ≤ -208 + 1 := hj.2
      linarith
    · have h : cap q ≤ -206 + 1 := hj.2
      linarith
    · have h : cap q ≤ -192 + 1 := hj.2
      linarith
    · exact hj.1

theorem isPlanar_side : IsPlanar (grid.select (pick ![1, 2]) (pick ![2, 3, 4])) side where
  contDiff := isBase_fall.contDiff.add contDiff_pit
  bounded := ⟨1, fun q hq => abs_fst_le (by
    have h₁ : -192 < side q := hq.2.1
    have h₂ : side q < -172 + 1 := hq.2.2
    rcases le_or_gt (discHeight disc q) (5 / 2) with h | h
    · have h₃ := (mem_of_discHeight_le h).1
      exact abs_le.2 ⟨by linarith [h₃.1], by linarith [h₃.2]⟩
    · rw [side, pit_of_ge h.le, add_zero, fall] at h₁ h₂
      exact abs_le.2 ⟨by linarith, by linarith⟩)⟩
  line j q _ hj := by
    have h₁ : fderiv ℝ side q = fderiv ℝ fall q :=
      IsBase.fderiv_add_pit (lt_discHeight (abs_along_mem_Icc hj).1)
    rw [h₁, fderiv_fall]
    norm_num
  level j q _ hj := isBase_fall.exists_fderiv_ne_zero (fun _ => ⟨(1, 0), by
    rw [fderiv_fall]
    norm_num⟩) (mem_of_mem_level hj)

/-- The surface round the core is the lowest part. -/
theorem isCut_core {f : ℝ × ℝ → ℝ} (h₁ : ∀ q, discHeight disc q ≤ 0 → f q = cap q + well q)
    (h₂ : ∀ q, 0 < discHeight disc q → -205 < f q) :
    IsCut (fun d : ({core} : Set ((ℝ × ℝ) × ℝ × ℝ)) => discHeight d.1) (-206) f := by
  have h₃ {q} (h : discHeight disc q ≤ -3 / 8) : f q = discHeight core q - 206 := by
    rw [h₁ q (by linarith), cap, well_of_le h, discHeight_core]
    ring
  refine ⟨?_, ?_, fun {q} h => ?_⟩
  · rintro ⟨_, rfl⟩ q - h
    change discHeight core q < 9 / 8 at h
    rw [discHeight_core] at h
    exact h₃ (by linarith)
  · rintro ⟨_, rfl⟩ q h
    change discHeight core q ≤ -1 / 8 at h
    rw [h₃ (by rw [discHeight_core] at h; linarith)]
    linarith
  · have h₄ : 9 / 8 ≤ discHeight core q := h ⟨core, rfl⟩
    rw [discHeight_core] at h₄
    rcases le_or_gt (discHeight disc q) 0 with h₅ | h₅
    · rw [h₁ q h₅, cap]
      rcases le_total (discHeight disc q) (-1 / 4) with h₆ | h₆
      · linarith [(well_mem h₆).1]
      · rw [well_of_ge h₆]
        linarith
    · linarith [h₂ q h₅]

theorem contDiff_well : ContDiff ℝ ∞ well := by
  have h := contDiff_discHeight disc
  exact (contDiff_const.sub (smoothTransition.contDiff.comp ((contDiff_const.mul h).add
    contDiff_const))).mul ((contDiff_const.mul h).sub contDiff_const)

/-- The deeper surface in the pit. -/
def deepCap (q : ℝ × ℝ) : ℝ := cap q + well q

/-- Regular levels of surfaces that are lowest at the core. -/
theorem exists_fderiv_ne_zero_of_isCut {f : ℝ × ℝ → ℝ}
    (h : IsCut (fun d : ({core} : Set ((ℝ × ℝ) × ℝ × ℝ)) => discHeight d.1) (-206) f) {q : ℝ × ℝ}
    (hq : f q ∈ Icc (-206) (-206 + 1)) : ∃ v, fderiv ℝ f q v ≠ 0 :=
  h.exists_fderiv_ne_zero (fun d => continuous_discHeight d.1)
    (fun _ _ hq => exists_fderiv_discHeight_ne_zero (by linarith [hq.1])) hq.1 hq.2

theorem add_well_eventuallyEq {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (h : -1 / 4 < discHeight disc q) :
    (fun p => f p + well p) =ᶠ[𝓝 q] f := by
  filter_upwards [(continuous_discHeight disc).continuousAt.eventually (lt_mem_nhds h)] with p hp
  rw [well_of_ge hp.le, add_zero]

theorem isCut_deepCap :
    IsCut (fun d : ({core} : Set ((ℝ × ℝ) × ℝ × ℝ)) => discHeight d.1) (-206) deepCap :=
  isCut_core (fun _ _ => rfl) fun q hq => by
    rw [deepCap, cap, well_of_ge (by linarith)]
    linarith

theorem le_deepCap (q : ℝ × ℝ) : -413 / 2 ≤ deepCap q := by
  have h := le_discHeight q
  rw [deepCap, cap]
  rcases le_total (discHeight disc q) (-1 / 4) with h₁ | h₁
  · linarith [(well_mem h₁).1]
  · rw [well_of_ge h₁]
    linarith

theorem abs_lt_of_deepCap_lt {q : ℝ × ℝ} (hq : deepCap q < -189 + 1) :
    |across q| < 64 ∧ |along q| < 64 := by
  have h₁ : discHeight disc q ≤ 5 / 2 := by
    by_contra! h₁
    rw [deepCap, cap, well_of_ge (by linarith)] at hq
    linarith
  obtain ⟨h₂, h₃⟩ := mem_of_discHeight_le h₁
  exact ⟨abs_lt.2 ⟨by linarith [h₂.1], by linarith [h₂.2]⟩,
    abs_lt.2 ⟨by linarith [h₃.1], by linarith [h₃.2]⟩⟩

theorem exists_fderiv_deepCap_ne_zero {q : ℝ × ℝ} (h : -189 ≤ deepCap q) :
    ∃ v, fderiv ℝ deepCap q v ≠ 0 := by
  have h₁ : -189 ≤ cap q := by linarith [well_nonpos q, show deepCap q = cap q + well q from rfl]
  have h₂ : deepCap =ᶠ[𝓝 q] cap := add_well_eventuallyEq (by
    rw [cap] at h₁
    linarith)
  rw [h₂.fderiv_eq]
  exact exists_fderiv_cap_ne_zero h₁

theorem isPlanar_deepCap :
    IsPlanar (grid.select (pick ![0, 3]) (pick ![0, 1, 3])) deepCap := by
  refine isPlanar_of_lt (contDiff_cap.add contDiff_well) (fun q => abs_lt_of_deepCap_lt)
    fun j q hj => ?_
  fin_cases j
  · have h₁ : deepCap q ≤ -208 + 1 := hj.2
    linarith [le_deepCap q]
  · exact exists_fderiv_ne_zero_of_isCut isCut_deepCap hj
  · exact exists_fderiv_deepCap_ne_zero hj.1

theorem contDiff_top : ContDiff ℝ ∞ top := by
  have h₁ : ContDiff ℝ ∞ circleHeight := circleHeight_eq_discHeight ▸ contDiff_discHeight _
  have h₂ := contDiff_whole.add contDiff_well
  exact h₂.add ((smoothTransition.contDiff.comp ((contDiff_const.mul h₁).add contDiff_const)).mul
    (h₁.sub h₂))

theorem top_of_lt {q : ℝ × ℝ} (h : circleHeight q ≤ -3 / 8) : top q = whole q + well q := by
  rw [top, smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

theorem top_mem {q : ℝ × ℝ} {s : Set ℝ} (hs : Convex ℝ s) (h₁ : whole q + well q ∈ s)
    (h₂ : circleHeight q ∈ s) : top q ∈ s :=
  hs.add_smul_sub_mem h₁ h₂ ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem whole_of_le {q : ℝ × ℝ} (h : discHeight disc q ≤ 3 / 2) : whole q = cap q :=
  isBase_bowl.add_pit_of_le h

theorem circleHeight_lt_of_le {q : ℝ × ℝ} (h : discHeight disc q ≤ 5 / 2) :
    circleHeight q < -3 / 8 := by
  obtain ⟨h₁, h₂⟩ := mem_of_discHeight_le h
  rw [circleHeight_eq]
  nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]

theorem isCut_top :
    IsCut (fun d : ({core} : Set ((ℝ × ℝ) × ℝ × ℝ)) => discHeight d.1) (-206) top := by
  refine isCut_core (fun q hq => ?_) fun q hq => ?_
  · rw [top_of_lt (circleHeight_lt_of_le (by linarith)).le, whole_of_le (by linarith)]
  · refine mem_Ioi.1 (top_mem (convex_Ioi _) (mem_Ioi.2 ?_) (mem_Ioi.2 ?_))
    · rw [well_of_ge (by linarith), add_zero]
      exact (show (-205 : ℝ) < -204 by norm_num).trans_le (le_whole q)
    · rw [circleHeight_eq]
      nlinarith [sq_nonneg (across q), sq_nonneg (along q)]

theorem isCut_top_zero : IsCut (fun _ : Unit => circleHeight) 0 top := by
  have h {q} (h : -1 / 8 ≤ circleHeight q) : top q = circleHeight q := by
    rw [top, smoothTransition.one_of_one_le (by linarith)]
    ring
  refine ⟨fun h₁ _ => by rw [h h₁.le, add_zero], fun {_ q} h₁ => ?_, fun {q} h₁ => ?_⟩
  · refine mem_Iio.1 (top_mem (convex_Iio _) (mem_Iio.2 ?_) (mem_Iio.2 (by linarith)))
    refine (add_le_of_nonpos_right (well_nonpos q)).trans_lt ?_
    rcases le_or_gt (discHeight disc q) (5 / 2) with h₂ | h₂
    · rcases le_or_gt (discHeight disc q) (3 / 2) with h₃ | h₃
      · rw [whole_of_le h₃, cap]
        linarith
      · exact (isBase_bowl.add_pit_mem h₃.le h₂).2.trans (by norm_num)
    · rw [whole, pit_of_ge h₂.le, add_zero, bowl]
      rw [circleHeight_eq] at h₁
      have h₃ : |across q| ≤ 20 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (along q)])
        (by norm_num)
      have h₄ := (le_abs_self _).trans ((abs_valley_le (across q)).trans h₃)
      have h₅ : expNegInvGlue (along q ^ 2 - 16) ≤ 1 := by
        rw [expNegInvGlue]
        split_ifs with h₆
        · exact zero_le_one
        · exact exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h₆).le))
      linarith
  · have h₂ := h₁ ()
    rw [h (by linarith)]
    linarith

/-- Above the disc the surface is the bowl. -/
theorem lt_discHeight_of_le {q : ℝ × ℝ} (h : -189 ≤ whole q + well q) :
    -1 / 4 < discHeight disc q := by
  by_contra! h₁
  rw [whole_of_le (by linarith), cap] at h
  linarith [well_nonpos q]

theorem top_eventuallyEq {q : ℝ × ℝ} (h : top q ∈ Icc (-189) (-171)) : top =ᶠ[𝓝 q] whole := by
  have h₁ := (top_eq_iff h.2).1 rfl
  have h₂ : Continuous circleHeight := circleHeight_eq_discHeight ▸ continuous_discHeight _
  filter_upwards [add_well_eventuallyEq (f := whole) (lt_discHeight_of_le (h.1.trans_eq h₁.symm)),
    h₂.continuousAt.eventually (gt_mem_nhds (circleHeight_lt (h₁.trans_le h.2)))] with p hp hp'
  rw [top_of_lt hp'.le, hp]

theorem abs_lt_of_top_lt {q : ℝ × ℝ} (hq : top q < 0 + 1) : |across q| < 64 ∧ |along q| < 64 := by
  have h : circleHeight q < 9 / 8 := by
    by_contra! h
    exact (isCut_top_zero.above fun _ => h).not_gt hq
  rw [circleHeight_eq] at h
  exact ⟨abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (along q)]) (by norm_num),
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (across q)]) (by norm_num)⟩

theorem lt_top (q : ℝ × ℝ) : -207 < top q := by
  by_contra! h
  have h₁ := (top_eq_iff (h.trans (by norm_num))).1 rfl
  have h₂ : discHeight disc q ≤ -1 / 4 := by
    by_contra! h₂
    rw [well_of_ge h₂.le] at h₁
    linarith [le_whole q]
  rw [whole_of_le (by linarith)] at h₁
  have h₃ := le_deepCap q
  rw [deepCap] at h₃
  linarith

theorem isPlanar_top :
    IsPlanar (grid.select (pick ![0, 3]) (pick ![0, 1, 3, 4, 5])) top := by
  have hr {q} {j : Fin 3} (h₁ : top q ∈ Icc (-189) (-171))
      (h₂ : top q ∈ Icc (levels (![2, 3, 4] j)) (levels (![2, 3, 4] j) + 1)) :
      ∃ v, fderiv ℝ top q v ≠ 0 := by
    have h₃ := top_eventuallyEq h₁
    rw [h₃.fderiv_eq]
    rw [h₃.self_of_nhds] at h₂
    exact isBase_bowl.exists_fderiv_ne_zero exists_fderiv_bowl_ne_zero (mem_of_mem_level h₂)
  refine isPlanar_of_lt contDiff_top (fun q => abs_lt_of_top_lt) fun j q hj => ?_
  fin_cases j
  · have h : top q ≤ -208 + 1 := hj.2
    linarith [lt_top q]
  · exact exists_fderiv_ne_zero_of_isCut isCut_top hj
  · exact hr (j := 1) ⟨hj.1, (show top q ≤ -189 + 1 from hj.2).trans (by norm_num)⟩ hj
  · exact hr (j := 2) ⟨(show (-189 : ℝ) ≤ -172 by norm_num).trans hj.1,
      (show top q ≤ -172 + 1 from hj.2).trans (by norm_num)⟩ hj
  · refine isCut_top_zero.exists_fderiv_ne_zero (fun _ => ?_) (fun _ p hp => ?_) hj.1 hj.2
    · exact circleHeight_eq_discHeight ▸ continuous_discHeight _
    · rw [circleHeight_eq_discHeight] at hp ⊢
      exact exists_fderiv_discHeight_ne_zero (by linarith [hp.1])

/-- The surface in the pit is separate as long as the side has not reached it. -/
theorem IsBase.add_pit_eq_iff {B : ℝ × ℝ → ℝ} (hB : IsBase B) {q : ℝ × ℝ} {t : ℝ}
    (ht : t ≤ -188) : B q + pit q = t ↔ B q = t ∨ cap q = t := by
  rcases le_or_gt (discHeight disc q) (5 / 2) with h | h
  · have h₁ : B q ≠ t := fun e => (ht.trans_lt (fall_mem h).1).ne' ((hB.eq_fall h).symm.trans e)
    rw [or_iff_right h₁]
    rcases le_or_gt (discHeight disc q) (3 / 2) with h₂ | h₂
    · rw [hB.add_pit_of_le h₂, cap]
    · refine iff_of_false (fun e => ?_) fun e => ?_
      · exact (ht.trans_lt (hB.add_pit_mem h₂.le h).1).ne' e
      · rw [cap] at e
        linarith
  · rw [pit_of_ge h.le, add_zero, or_iff_left]
    rw [cap]
    intro e
    linarith

theorem deepCap_eq_iff {q : ℝ × ℝ} {t : ℝ} (ht : -189 ≤ t) : deepCap q = t ↔ cap q = t := by
  rcases le_or_gt (discHeight disc q) (-1 / 4) with h | h
  · have h₁ := (well_mem h).2
    refine iff_of_false (fun e => ?_) fun e => ?_ <;> simp only [deepCap, cap] at e <;> linarith
  · rw [deepCap, well_of_ge h.le, add_zero]

/-- In the second order of birth, too, the pit is separate at first. -/
theorem top_eq_iff_or {q : ℝ × ℝ} {t : ℝ} (ht : t ≤ -188) :
    top q = t ↔ bowl q = t ∨ deepCap q = t := by
  rw [top_eq_iff (ht.trans (by norm_num))]
  rcases le_or_gt (discHeight disc q) (3 / 2) with h | h
  · rw [whole_of_le h, or_iff_right, deepCap]
    rw [bowl_eq_fall (by linarith)]
    exact (ht.trans_lt (fall_mem (by linarith)).1).ne'
  · rw [deepCap, well_of_ge (by linarith), add_zero, add_zero]
    exact isBase_bowl.add_pit_eq_iff ht

/-- Between the inner lines the bowl has two sides. -/
theorem bowl_eq_iff {q : ℝ × ℝ} (hq : |along q| ≤ 4) {t : ℝ} (ht : -192 ≤ t) :
    bowl q = t ↔ fall q = t ∨ rise q = t := by
  have h₁ : along q ^ 2 - 16 ≤ 0 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (along q)]
  rw [bowl, expNegInvGlue.zero_of_nonpos h₁, fall, rise]
  have h₂ := valley_eq_iff (x := across q) (t := (t + 200) / 4) (by linarith)
  constructor
  · intro h
    exact (h₂.1 (by linarith)).imp (fun h => by linarith) fun h => by linarith
  · intro h
    have := h₂.2 (h.imp (fun h => by linarith) fun h => by linarith)
    linarith

theorem whole_eq_iff {q : ℝ × ℝ} (hq : |along q| ≤ 4) {t : ℝ} (ht : -192 ≤ t) :
    whole q = t ↔ side q = t ∨ rise q = t := by
  rcases le_or_gt (discHeight disc q) (5 / 2) with h | h
  · rw [whole, side, bowl_eq_fall h, or_iff_left]
    rw [rise]
    intro e
    linarith [(mem_of_discHeight_le h).1.2]
  · rw [whole, side, pit_of_ge h.le, add_zero, add_zero]
    exact bowl_eq_iff hq ht

theorem top_eq_whole_iff {q : ℝ × ℝ} {t : ℝ} (ht : t ∈ Icc (-189) (-171)) :
    top q = t ↔ whole q = t := by
  rw [top_eq_iff ht.2]
  rcases le_or_gt (discHeight disc q) (-1 / 4) with h | h
  · have h₁ := (well_mem h).2
    rw [whole_of_le (by linarith), cap]
    refine iff_of_false (fun e => ?_) fun e => ?_ <;> linarith [ht.1]
  · rw [well_of_ge h.le, add_zero]

/-- The two sides between the inner lines, from the third level on. -/
theorem arePlanar_sides :
    ArePlanar (grid.select (pick ![1, 2]) (pick ![2, 3, 4])) ![side, rise] := by
  refine (isPlanar_rise.select _ _).arePlanar.cons isPlanar_side fun β q hq e => ?_
  obtain rfl := Fin.fin_one_eq_zero β
  have h₁ : -192 < side q := hq.2.1
  have h₂ : side q = rise q := e
  have h₃ : 5 / 2 < discHeight disc q := by
    by_contra! h₃
    rw [h₂, rise] at h₁
    linarith [(mem_of_discHeight_le h₃).1.2]
  rw [side, pit_of_ge h₃.le, add_zero, fall] at h₁ h₂
  rw [rise] at h₂
  linarith

theorem bowl_ne_cap {q : ℝ × ℝ} (h : bowl q < -188) : bowl q ≠ cap q := fun e => by
  have h₁ : discHeight disc q ≤ 5 / 2 := by
    rw [e, cap] at h
    linarith
  exact (h.trans (fall_mem h₁).1).ne (bowl_eq_fall h₁)

/-- The bowl and the surface beside it, from the third to the fourth level. -/
theorem arePlanar_bowl : ArePlanar (grid.select .id (pick ![2, 3])) ![bowl, cap] := by
  refine (isPlanar_cap.reselect .id (pick ![2, 3])).arePlanar.cons
    (isPlanar_bowl.reselect .id (pick ![0, 1])) fun β q hq => ?_
  obtain rfl := Fin.fin_one_eq_zero β
  exact bowl_ne_cap ((show bowl q < -189 + 1 from hq.2.2).trans_le (by norm_num))

/-- The two sides between the inner lines and the surface beside them. -/
theorem arePlanar_pieces :
    ArePlanar (grid.select (pick ![1, 2]) (pick ![2, 3])) ![fall, rise, cap] := by
  refine ((isPlanar_cap.reselect (pick ![1, 2]) (pick ![2, 3])).arePlanar.cons
    (isPlanar_rise.select _ _) fun β q hq e => ?_).cons (isPlanar_fall.select _ _)
      fun β q hq e => ?_
  · obtain rfl := Fin.fin_one_eq_zero β
    have h₁ : -192 < rise q := hq.2.1
    have h₂ : rise q < -189 + 1 := hq.2.2
    have h₃ : rise q = discHeight disc q - 189 := e
    have h₄ := mem_of_discHeight_le (q := q) (by linarith)
    rw [rise] at h₁
    linarith [h₄.1.2]
  · have h₁ : -192 < fall q := hq.2.1
    have h₂ : fall q < -189 + 1 := hq.2.2
    rw [fall] at h₁ h₂
    fin_cases β
    · have h₃ : fall q = rise q := e
      rw [fall, rise] at h₃
      linarith
    · have h₃ : fall q = discHeight disc q - 189 := e
      rw [fall] at h₃
      have h₄ := mem_of_discHeight_le (q := q) (by linarith)
      linarith [h₄.1.2]

/-- The bowl is born before the surface beside it. -/
theorem arePlanar_birth :
    ArePlanar (grid.select (pick ![0, 3]) (pick ![0, 2, 3])) ![bowl, cap] := by
  refine (isPlanar_cap.reselect (pick ![0, 3]) (pick ![0, 2, 3])).arePlanar.cons
    (isPlanar_bowl_outer.reselect .id (pick ![0, 2, 3])) fun β q hq => ?_
  obtain rfl := Fin.fin_one_eq_zero β
  exact bowl_ne_cap ((show bowl q < -189 + 1 from hq.2.2).trans_le (by norm_num))

/-- The bowl is born after the core. -/
theorem arePlanar_deep :
    ArePlanar (grid.select (pick ![0, 3]) (pick ![0, 1, 3])) ![bowl, deepCap] := by
  refine isPlanar_deepCap.arePlanar.cons
    (isPlanar_bowl_outer.reselect .id (pick ![0, 1, 3])) fun β q hq e => ?_
  obtain rfl := Fin.fin_one_eq_zero β
  have h₁ : bowl q < -188 := (show bowl q < -189 + 1 from hq.2.2).trans_le (by norm_num)
  rcases le_total (discHeight disc q) (-1 / 4) with h₂ | h₂
  · rw [bowl_eq_fall (by linarith)] at h₁
    exact (fall_mem (by linarith)).1.not_gt h₁
  · exact bowl_ne_cap h₁ (Eq.trans e (by simp [deepCap, well_of_ge h₂]))

end AdditionalLemmas.CircleCore.Bowl

end

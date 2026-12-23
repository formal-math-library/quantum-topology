/-
An isotopy which pulls the crossings of a loop below the insertion.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.InsertionDisc
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Shear

/-!
# The shear of a loop

In the coordinates of the disc of an insertion a shear along the verticals carries the levels on
which a loop crosses the columns to levels near `-295 / 100`, keeping the levels above them, so
that the loop runs outside the radius `293 / 100`.

## Main definitions

* `DefectTQFT.FRS.loopDrop`: the displacement.
* `DefectTQFT.FRS.IsLoopShear`: the properties of the shear.

## Main results

* `DefectTQFT.FRS.exists_loopShear`: the isotopy of the plane.
* `DefectTQFT.FRS.BulkFrame.exists_loopShear_push`: the isotopy of the world sheet.
-/

open CategoryTheory Set Function Real Clasper
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The displacement which takes the level of the lower pair of a loop to `-295 / 100`. -/
def loopDrop : ℝ :=
  -(295 / 100) - (1 - 23 / 4 * chartEps)

/-- The part of the levels which is moved: `1` on `[-299/100, 1 - 509/100 ε]`. -/
def dropWindow (v : ℝ) : ℝ :=
  smoothStep (-(7 / 2)) (-(299 / 100)) v -
    smoothStep (1 - 509 / 100 * chartEps) (1 - 101 / 20 * chartEps) v

theorem contDiff_dropWindow : ContDiff ℝ ∞ dropWindow :=
  (contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _)

theorem dropWindow_eq_zero {v : ℝ} (h : v ≤ -(7 / 2) ∨ 1 - 101 / 20 * chartEps ≤ v) :
    dropWindow v = 0 := by
  have := chartEps_pos
  have := chartEps_le
  rcases h with h | h
  · rw [dropWindow, smoothStep_of_le (by norm_num) h,
      smoothStep_of_le (by linarith) (by linarith), sub_self]
  · rw [dropWindow, smoothStep_of_ge (by norm_num) (by linarith),
      smoothStep_of_ge (by linarith) h, sub_self]

theorem dropWindow_eq_one {v : ℝ} (h : v ∈ Icc (-(299 / 100)) (1 - 509 / 100 * chartEps)) :
    dropWindow v = 1 := by
  rw [dropWindow, smoothStep_of_ge (by norm_num) h.1,
    smoothStep_of_le (by linarith [chartEps_pos]) h.2, sub_zero]

/-- **The change of the levels**: an increasing function, the identity off `[-7/2, 1 - 101/20 ε]`,
which moves `[1 - 6 ε, 1 - 509/100 ε]` by the displacement. -/
theorem exists_dropProfile :
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ (∀ v, 0 < deriv q v) ∧
      (∀ v, v ≤ -(7 / 2) ∨ 1 - 101 / 20 * chartEps ≤ v → q v = v) ∧
      ∀ v ∈ Icc (1 - 6 * chartEps) (1 - 509 / 100 * chartEps), q v = v + loopDrop := by
  have := chartEps_pos
  have := chartEps_le
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(7 / 2 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_dropWindow.continuous_deriv (by simp)).continuousOn
  have hM' : ∀ v, |deriv dropWindow v| ≤ max M 0 := fun v => by
    by_cases hv : v ∈ Icc (-(7 / 2 : ℝ)) 1
    · exact (hM v hv).trans (le_max_left _ _)
    · have hev : dropWindow =ᶠ[nhds v] fun _ => 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hv] with u hu
        refine dropWindow_eq_zero ?_
        rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hu
        exact hu.imp le_of_lt fun h => by linarith
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact le_max_right _ _
  obtain ⟨n, hn⟩ := exists_nat_gt (|loopDrop| * max M 0)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  set T : ℝ → ℝ := fun v => v + loopDrop / n * dropWindow v with hT
  have hTs : ContDiff ℝ ∞ T := contDiff_id.add (contDiff_const.mul contDiff_dropWindow)
  have hTd : ∀ v, 0 < deriv T v := fun v => by
    have hd : HasDerivAt T (1 + loopDrop / n * deriv dropWindow v) v :=
      (hasDerivAt_id' v).add
        (((contDiff_dropWindow.differentiable (by simp)) v).hasDerivAt.const_mul _)
    rw [hd.deriv]
    have h1 : |loopDrop / n * deriv dropWindow v| < 1 := by
      rw [abs_mul, abs_div, abs_of_pos hn0, div_mul_eq_mul_div, div_lt_one hn0]
      exact (mul_le_mul_of_nonneg_left (hM' v) (abs_nonneg _)).trans_lt hn
    linarith [(abs_lt.1 h1).1]
  have key : ∀ j : ℕ, j ≤ n → ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ (∀ v, 0 < deriv q v) ∧
      (∀ v, v ≤ -(7 / 2) ∨ 1 - 101 / 20 * chartEps ≤ v → q v = v) ∧
      ∀ v ∈ Icc (1 - 6 * chartEps) (1 - 509 / 100 * chartEps),
        q v = v + j * (loopDrop / n) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨id, contDiff_id, fun v => by simp [deriv_id], fun v _ => rfl,
        fun v _ => by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨q, hq, hqd, hq0, hq1⟩ := ih (by lia)
      refine ⟨T ∘ q, hTs.comp hq, fun v => ?_, fun v hv => ?_, fun v hv => ?_⟩
      · rw [deriv_comp v (hTs.differentiable (by simp) _) (hq.differentiable (by simp) _)]
        exact mul_pos (hTd _) (hqd v)
      · simp only [comp_apply, hT, hq0 v hv, dropWindow_eq_zero hv, mul_zero, add_zero]
      · have hjn : (j : ℝ) ≤ n := by exact_mod_cast (show j ≤ n by lia)
        have hd : loopDrop ≤ 0 := by unfold loopDrop; linarith
        have hlo : loopDrop ≤ j * (loopDrop / n) := by
          have h1 : (n : ℝ) * (loopDrop / n) = loopDrop := by field_simp
          nlinarith [div_nonpos_of_nonpos_of_nonneg hd hn0.le]
        have hhi : j * (loopDrop / n) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j)
            (div_nonpos_of_nonpos_of_nonneg hd hn0.le)
        simp only [comp_apply, hT, hq1 v hv]
        have hD : loopDrop = -(295 / 100) - (1 - 23 / 4 * chartEps) := rfl
        rw [dropWindow_eq_one ⟨by linarith [hv.1], by linarith [hv.2]⟩]
        push_cast
        ring
  obtain ⟨q, hq, hqd, hq0, hq1⟩ := key n le_rfl
  refine ⟨q, hq, hqd, hq0, fun v hv => (hq1 v hv).trans ?_⟩
  rw [mul_div_cancel₀ _ hn0.ne']

/-- `φ` shears the coordinates of the disc along the verticals: it moves no point at the right
of `3`, at the left of `-3` or above the level `1 - 101/20 ε`, and between `-295 / 100` and
`295 / 100` it moves the levels of the lower pair by the displacement. -/
structure IsLoopShear (φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) : Prop where
  support : φ.support ⊆ Icc (-3) 3 ×ˢ Icc (-(7 / 2)) (1 - 101 / 20 * chartEps)
  fst : ∀ p, (φ.toFun 1 p).1 = p.1
  deriv_pos : ∀ u v, 0 < deriv (fun v => (φ.toFun 1 (u, v)).2) v
  drop : ∀ u ∈ Icc (-(295 / 100) : ℝ) (295 / 100),
    ∀ v ∈ Icc (1 - 6 * chartEps) (1 - 509 / 100 * chartEps), φ.toFun 1 (u, v) = (u, v + loopDrop)
  mem_of_mem : ∀ u, ∀ v ∈ Icc (1 - 6 * chartEps) 1,
    (φ.toFun 1 (u, v)).2 ∈ Icc (-(297 / 100)) 1

/-- **The shear of a loop exists.** -/
theorem exists_loopShear :
    ∃ φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), IsLoopShear φ := by
  have := chartEps_pos
  have := chartEps_le
  obtain ⟨q, hq, hqd, hq0, hq1⟩ := exists_dropProfile
  set w : ℝ → ℝ := fun u => smoothStep (-3) (-(295 / 100)) u - smoothStep (295 / 100) 3 u with hw
  have hw01 : ∀ u, w u ∈ Icc (0 : ℝ) 1 := fun u => by
    have a1 : smoothStep (-3) (-(295 / 100)) u ≤ 1 := smoothTransition.le_one _
    have a2 : 0 ≤ smoothStep (295 / 100) 3 u := smoothTransition.nonneg _
    refine ⟨sub_nonneg.2 ?_, by simp only [hw]; linarith⟩
    rcases le_or_gt u (295 / 100) with h | h
    · rw [smoothStep_of_le (by norm_num) h]
      exact smoothTransition.nonneg _
    · rw [smoothStep_of_ge (lo := -3) (by norm_num) (by linarith)]
      exact smoothTransition.le_one _
  have hw1 : ∀ u ∈ Icc (-(295 / 100) : ℝ) (295 / 100), w u = 1 := fun u hu => by
    simp only [hw, smoothStep_of_ge (lo := -3) (hi := -(295 / 100)) (by norm_num) hu.1,
      smoothStep_of_le (lo := 295 / 100) (hi := 3) (by norm_num) hu.2, sub_zero]
  set g : ℝ × ℝ → ℝ := fun p => w p.1 * (q p.2 - p.2) with hg
  obtain ⟨φ, hφs, hφ, -⟩ := exists_shearY (g := g)
    ((((contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _)).comp contDiff_fst).mul
      ((hq.comp contDiff_snd).sub contDiff_snd))
    (isCompact_Icc.prod isCompact_Icc)
    (S := Icc (-3) 3 ×ˢ Icc (-(7 / 2)) (1 - 101 / 20 * chartEps))
    (fun p hp => by
      rw [mem_prod, not_and_or, mem_Icc, mem_Icc, not_and_or, not_and_or, not_le, not_le, not_le,
        not_le] at hp
      rcases hp with (h | h) | h
      · simp only [hg, hw, smoothStep_of_le (lo := -3) (hi := -(295 / 100)) (by norm_num) h.le,
          smoothStep_of_le (lo := 295 / 100) (hi := 3) (by norm_num)
            (by linarith : p.1 ≤ 295 / 100),
          sub_self, zero_mul]
      · simp only [hg, hw, smoothStep_of_ge (lo := -3) (hi := -(295 / 100)) (by norm_num)
          (by linarith : -(295 / 100) ≤ p.1),
          smoothStep_of_ge (lo := 295 / 100) (hi := 3) (by norm_num) h.le, sub_self, zero_mul]
      · simp only [hg, hq0 p.2 (h.imp le_of_lt le_of_lt), sub_self, mul_zero])
    fun u v => by
      show -1 < deriv (fun v => w u * (q v - v)) v
      have hd : HasDerivAt (fun v => w u * (q v - v)) (w u * (deriv q v - 1)) v :=
        (((hq.differentiable (by simp)) v).hasDerivAt.sub (hasDerivAt_id' v)).const_mul _
      rw [hd.deriv]
      obtain ⟨h1, h2⟩ := hw01 u
      rcases h1.eq_or_lt with h | h
      · simp [← h]
      · nlinarith [mul_pos h (hqd v)]
  have hone : ∀ u v, φ.toFun 1 (u, v) = (u, v + w u * (q v - v)) := fun u v => by
    rw [hφ, smoothTransition.one_of_one_le le_rfl, one_mul]
  refine ⟨φ, hφs.subset, fun p => by rw [← Prod.eta p, hone], fun u v => ?_, fun u hu v hv => ?_,
    fun u v hv => ?_⟩
  · have hd : HasDerivAt (fun v => (φ.toFun 1 (u, v)).2) (1 + w u * (deriv q v - 1)) v := by
      simp only [hone]
      exact (hasDerivAt_id' v).add
        ((((hq.differentiable (by simp)) v).hasDerivAt.sub (hasDerivAt_id' v)).const_mul _)
    rw [hd.deriv]
    obtain ⟨h1, h2⟩ := hw01 u
    rcases h1.eq_or_lt with h | h
    · simp [← h]
    · nlinarith [mul_pos h (hqd v)]
  · rw [hone, hw1 u hu, hq1 v hv, one_mul, add_sub_cancel_left]
  · rw [hone]
    have hmono : StrictMono q := strictMono_of_deriv_pos hqd
    have hlo : -(297 / 100) ≤ q v := by
      refine le_trans ?_ (hmono.monotone hv.1)
      rw [hq1 _ (left_mem_Icc.2 (by linarith)), loopDrop]
      linarith
    have hhi : q v ≤ 1 :=
      (hmono.monotone hv.2).trans_eq (hq0 1 (Or.inr (by linarith)))
    obtain ⟨h1, h2⟩ := hw01 u
    constructor
    · show -(297 / 100) ≤ v + w u * (q v - v)
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (by linarith [hv.1] : (0 : ℝ) ≤ v + 297 / 100),
        mul_nonneg h1 (by linarith : (0 : ℝ) ≤ q v + 297 / 100)]
    · show v + w u * (q v - v) ≤ 1
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hv.2), mul_nonneg h1 (sub_nonneg.2 hhi)]

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk}

/-- **An isotopy of the disc coordinates on the world sheet.** -/
theorem BulkFrame.exists_loopShear_push (F : BulkFrame X b)
    (φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
    (hφ : φ.support ⊆ Icc (-3) 3 ×ˢ Icc (-(7 / 2)) (1 - 101 / 20 * chartEps)) :
    ∃ ψ : SupportedIsotopy (𝓡∂ 2) X.carrier, ψ.support ⊆ F '' {q | discSq q ≤ 85 / 4} ∧
      ∀ t, ∀ q ∈ F.dom, rebend (φ.toFun t (unbend q)) ∈ F.dom ∧
        ψ.toFun t (F q) = F (rebend (φ.toFun t (unbend q))) := by
  have hO : IsOpen {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 25} :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hdisc : ∀ p, discSq (rebend p) = p.1 ^ 2 + p.2 ^ 2 := fun p => by simp [discSq, rebend]
  have hdom : ∀ p ∈ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 25}, rebend p ∈ F.dom := fun p hp =>
    F.rect_subset (mem_frameRect_of_discSq ((hdisc p).trans_le (le_of_lt hp)))
  have hsm : ∀ p ∈ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 25},
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun p => F (rebend p)) p := fun p hp =>
    (F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds (hdom p hp))).comp p
      contDiff_rebend.contMDiff.contMDiffAt
  have hbox : Icc (-3 : ℝ) 3 ×ˢ Icc (-(7 / 2)) (1 - 101 / 20 * chartEps) ⊆
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 85 / 4} := by
    rintro ⟨u, v⟩ ⟨⟨h1, h2⟩, h3, h4⟩
    have := chartEps_pos
    show u ^ 2 + v ^ 2 ≤ 85 / 4
    nlinarith
  obtain ⟨ψ, hψs, hψ, -⟩ := φ.exists_push (I := 𝓡∂ 2) (j := fun p => F (rebend p)) hO
    (fun p _ => BoundarylessManifold.isInteriorPoint) (fun p hp => (hsm p hp).contMDiffWithinAt)
    (fun p hp p' hp' e => by
      have := congrArg unbend (F.injOn (hdom p hp) (hdom p' hp') e)
      rwa [unbend_rebend, unbend_rebend] at this)
    (fun p hp => by
      have hd : HasFDerivAt rebend (fderiv ℝ rebend p) p :=
        (contDiff_rebend.differentiable (by simp) p).hasFDerivAt
      have h := ((F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds (hdom p hp))).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp p hd.hasMFDerivAt
      have h' : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun p => F (rebend p)) p _ := h
      rw [h'.mfderiv]
      have hinv : Injective (fderiv ℝ rebend p) := by
        have hu : ContDiff ℝ ∞ unbend :=
          (contDiff_fst.sub (contDiff_lineShift.comp contDiff_snd)).prodMk contDiff_snd
        intro v v' e
        have h2 := ((hu.differentiable (by simp) _).hasFDerivAt.comp p hd).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => (unbend_rebend y).symm)
        have e2 := h2.unique (hasFDerivAt_id p)
        have := congrArg (fderiv ℝ unbend (rebend p)) e
        simpa [← ContinuousLinearMap.comp_apply, e2] using this
      exact (F.bijective_diff (hdom p hp)).comp
        ⟨hinv, (LinearMap.injective_iff_surjective
          (f := (fderiv ℝ rebend p).toLinearMap)).1 hinv⟩)
    (hφ.trans (hbox.trans fun p hp => lt_of_le_of_lt (show _ ≤ (85 / 4 : ℝ) from hp) (by norm_num)))
  refine ⟨ψ, hψs.trans_subset ?_, fun t q hq => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨rebend p, (hdisc p).trans_le (hbox (hφ hp)), rfl⟩
  by_cases hd : discSq q < 25
  · refine ⟨?_, ?_⟩
    · by_cases hs : unbend q ∈ φ.support
      · exact hdom _ (lt_of_le_of_lt (hbox (hφ (φ.mapsTo_support t hs)))
          (show (85 / 4 : ℝ) < 25 by norm_num))
      · rwa [φ.fixed t _ hs, rebend_unbend]
    · conv_lhs => rw [← rebend_unbend q]
      exact hψ t (unbend q) (show (unbend q).1 ^ 2 + (unbend q).2 ^ 2 < 25 from hd)
  · have hs : unbend q ∉ φ.support := fun h =>
      hd (lt_of_le_of_lt (hbox (hφ h)) (show (85 / 4 : ℝ) < 25 by norm_num))
    rw [φ.fixed t _ hs, rebend_unbend]
    refine ⟨hq, ψ.fixed t _ fun h => hd ?_⟩
    obtain ⟨p, hp, e⟩ := hψs ▸ h
    rw [← F.injOn (hdom p (lt_of_le_of_lt (hbox (hφ hp)) (show (85 / 4 : ℝ) < 25 by norm_num))) hq
      e, hdisc]
    exact lt_of_le_of_lt (show p.1 ^ 2 + p.2 ^ 2 ≤ (85 / 4 : ℝ) from hbox (hφ hp)) (by norm_num)

end DefectTQFT.FRS

end

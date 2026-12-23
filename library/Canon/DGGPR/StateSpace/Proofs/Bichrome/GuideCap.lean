import Canon.DGGPR.StateSpace.Proofs.Bichrome.Boxes
import Canon.DGGPR.StateSpace.Proofs.Bichrome.GuideArch
import Canon.DGGPR.StateSpace.Proofs.Bichrome.GuideMotion

/-!
# Short strands under a small cap

The arch of a site is a cap with one maximum on two straight legs.  In the column about two strands
it is the lift of two strands with a small cap.

## Main definitions

* `FieldTheoryResults.DGGPR.guideSide`, `FieldTheoryResults.DGGPR.guideRise`: the profile of the cap.
* `FieldTheoryResults.DGGPR.shortGuide`: the strands with the cap.

## Main results

* `FieldTheoryResults.DGGPR.map_shortGuide`: the arch of a site is a lift of the strands with the cap.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function
open DGGPR DGGPR.Finger DGGPR.Spanning
open CGP (tubeWidth)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

/-! ### The profile -/

/-- The end of the arch above its straight legs. -/
def guideEnd : ℝ :=
  √(9 / 20)

theorem guideEnd_pos : 0 < guideEnd :=
  Real.sqrt_pos.2 (by norm_num)

theorem guideEnd_sq : guideEnd ^ 2 = 9 / 20 :=
  Real.sq_sqrt (by norm_num)

/-- The place of the arch in the row. -/
def guideSide (s : ℝ) : ℝ :=
  1 / 2 + 25 / 18 * legOffset (arch (guideEnd * (2 * s - 1)) 1)

/-- The height of the arch. -/
def guideRise (s : ℝ) : ℝ :=
  2 * (29 / 30 - arch (guideEnd * (2 * s - 1)) 2)

theorem arch_guideEnd : arch guideEnd 2 = 29 / 30 := by
  rw [arch_apply_two, guideEnd_sq, rise_of_mem ⟨by norm_num, by norm_num⟩]
  norm_num

theorem isCapProfile_guide : IsCapProfile guideSide guideRise := by
  have h : ∀ u : ℝ, HasDerivAt (fun u : ℝ => 2 * (29 / 30 - u)) (2 * -1) u := fun u =>
    ((hasDerivAt_id u).const_sub _).const_mul _
  refine isCapProfile_of_arch (H := fun u => 2 * (29 / 30 - u)) guideEnd_pos
    (by rw [guideEnd_sq]; constructor <;> norm_num)
    (contDiff_const.mul (contDiff_const.sub contDiff_id)) (fun u => ?_) ?_ (by norm_num)
  · rw [(h u).deriv]
    norm_num
  · simp [arch_guideEnd]

/-- The arch in its cube. -/
theorem guide_mem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    guideSide s ∈ Ioo (6 / 25 : ℝ) (19 / 25) ∧ guideRise s ∈ Icc (0 : ℝ) (3 / 5) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_legOffset_lt (arch (guideEnd * (2 * s - 1)) 1))
  refine ⟨⟨by rw [guideSide]; linarith, by rw [guideSide]; linarith⟩, ?_, ?_⟩
  · have h3 : arch (guideEnd * (2 * s - 1)) 2 ≤ arch guideEnd 2 := by
      rw [arch_apply_two, arch_apply_two]
      refine strictMono_rise.monotone ?_
      have : (2 * s - 1) ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      rw [mul_pow, guideEnd_sq]
      linarith
    rw [arch_guideEnd] at h3
    rw [guideRise]
    linarith
  · have := two_thirds_le_arch_height (guideEnd * (2 * s - 1))
    rw [guideRise]
    linarith

/-! ### The short strands -/

variable {C : Type u} [Category.{v} C]

/-- Two straight strands with a small cap. -/
def shortGuide (A : C) (h r : ℝ) : Figure C :=
  (rowLines (archRow A) (fun a _ => a) (Ioc (-18) (h + r / 2)), ∅) ⊔
    (capFigure guideSide guideRise A).map (boxPlace (3 / 16) (3 / 4) (h + r / 2) (r / 4))

omit [Category.{v} C] in
theorem place_archRow (A : C) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ (RibbonDiagramB.boundary (archRow A)).pts) : a.1.2 ∈ ({3 / 8, 3 / 4} : Set ℝ) := by
  obtain ⟨top, rfl⟩ := (mem_pts_archRow A).1 ha
  cases top <;> simp [outward] <;> norm_num

/-- **The arch of a site is a lift of short strands.** -/
theorem map_shortGuide (g : ℕ) (b : Bool) {δ h r : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hr : 0 < r)
    {K : ℝ → ℝ} (hK : ContDiff ℝ ∞ K) (hK' : ∀ u, deriv K u < 0) (hK1 : K 1 = -18) (A : C)
    {V : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hV : Differentiable ℝ V) {ξ : ℝ → ℝ} (hξ : ContDiff ℝ ∞ ξ)
    (hξ' : ∀ t, 0 < deriv ξ t) (hξ0 : ξ (-18) = -18)
    (hξK : ∀ t ∈ Icc (h + r / 2 - r / 120) (h + 7 / 10 * r),
      ξ t = K (29 / 30 - (t - (h + r / 2)) * (2 / r)))
    (hVξ : ∀ p : ℝ × ℝ × ℝ, p.1 ∈ Icc (3 / 8 : ℝ) (5 / 8) → p.2.1 ∈ Icc (9 / 25 : ℝ) (77 / 100) →
      V p = (p.1, p.2.1, ξ p.2.2)) :
    (shortGuide A h r).map V = (cubeBand (guideWindow g b δ K) A {t | t ^ 2 < 1 / 2}, ∅) := by
  have hbend : BendsLines V ξ (fun a _ => a) {3 / 8, 3 / 4} :=
    bendsLines_of_eventually hV (hξ.differentiable (by simp)) hξ' (fun a => by fun_prop)
      (X := fun _ x => x) (fun _ => rfl) (fun _ => by simp) fun a ha t => by
        filter_upwards [Icc_mem_nhds (a := (3 / 8 : ℝ)) (b := 5 / 8) (by norm_num) (by norm_num)]
          with x hx
        refine hVξ (x, a, t) hx ?_
        rcases ha with rfl | rfl <;> constructor <;> norm_num
  have hξm : StrictMono ξ := strictMono_of_deriv_pos hξ'
  have hKa : StrictAnti K := strictAnti_of_deriv_neg hK'
  have hr2 : r * (2 / r) = 2 := mul_div_cancel₀ _ hr.ne'
  have hJ : ξ '' Ioc (-18) (h + r / 2) = K '' Ico (29 / 30) 1 := by
    have e : ξ (h + r / 2) = K (29 / 30) := by
      rw [hξK _ ⟨by linarith, by linarith⟩, sub_self, zero_mul, sub_zero]
    have h1 := intermediate_value_Ioc (by linarith) (hξ.continuous.continuousOn
      (s := Icc (-18) (h + r / 2)))
    have h2 := intermediate_value_Ico' (by norm_num) (hK.continuous.continuousOn
      (s := Icc (29 / 30 : ℝ) 1))
    rw [hξ0, e] at h1
    rw [hK1] at h2
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact h2 ⟨hξ0 ▸ hξm ht.1, e ▸ hξm.monotone ht.2⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact h1 ⟨hK1 ▸ hKa hu.2, hKa.antitone hu.1⟩
  have hset : {t : ℝ | t ^ 2 < 1 / 2} = {t | arch t 2 ∈ Ico (29 / 30 : ℝ) 1} ∪
      Icc (-guideEnd) guideEnd := by
    ext t
    have h1 : (29 / 30 : ℝ) ≤ arch t 2 ↔ 9 / 20 ≤ t ^ 2 := by
      rw [← arch_guideEnd, arch_apply_two, arch_apply_two, strictMono_rise.le_iff_le, guideEnd_sq]
      constructor <;> intro h <;> linarith
    have h2 : t ∈ Icc (-guideEnd) guideEnd ↔ t ^ 2 ≤ 9 / 20 := by
      rw [← guideEnd_sq, mem_Icc, ← abs_le, sq_le_sq, abs_of_pos guideEnd_pos]
    simp only [mem_union, mem_ofPred_eq, h2, mem_Ico, h1, arch_height_lt_one_iff]
    constructor
    · intro h
      rcases le_total (9 / 20) (t ^ 2) with h' | h'
      exacts [Or.inl ⟨h', h⟩, Or.inr h']
    · rintro (h | h)
      exacts [h.2, by linarith]
  refine Prod.ext ?_ (by simp [shortGuide, Figure.map, capFigure])
  rw [shortGuide, Figure.map_sup]
  show (fun z => (V z.1, fderiv ℝ V z.1 z.2.1, fderiv ℝ V z.1 z.2.2.1, z.2.2.2)) ''
      rowLines (archRow A) (fun a _ => a) (Ioc (-18) (h + r / 2)) ∪ (Figure.map V _).1 =
    cubeBand (guideWindow g b δ K) A {t | t ^ 2 < 1 / 2}
  rw [image_rowLines hbend (fun a ha => place_archRow A ha), hJ,
    ← cubeBand_guideLegs g b hδ hK hK' A (fun u hu => ⟨by linarith [hu.1], hu.2⟩),
    Figure.map_map (differentiable_boxPlace _ _ _ _) hV, hset,
    map_capFigure guideEnd_pos isCapProfile_guide
      (hV.comp (differentiable_boxPlace _ _ _ _))
      ((contDiff_guideWindow g b δ hK).differentiable (by simp)) ?_ A]
  · rw [cubeBand_eq_iUnion _ A (_ ∪ _), biUnion_union, ← cubeBand_eq_iUnion, ← cubeBand_eq_iUnion]
  · intro s hs
    obtain ⟨h1, h2⟩ := guide_mem s hs
    obtain ⟨c, hc, hcross⟩ := exists_fderiv_guideWindow g b hδ hK (guideEnd * (2 * s - 1))
    have hcont : Continuous fun s => (guideSide s, guideRise s) :=
      isCapProfile_guide.contDiff_side.continuous.prodMk
        isCapProfile_guide.contDiff_height.continuous
    have hbox : ∀ x y z : ℝ, x ∈ Icc (3 / 8 : ℝ) (5 / 8) → y ∈ Ioo (6 / 25 : ℝ) (19 / 25) →
        z ∈ Ioo (-(1 / 30) : ℝ) (4 / 5) →
        V (boxPlace (3 / 16) (3 / 4) (h + r / 2) (r / 4) (x, y, z)) =
          (x, 3 / 16 + 3 / 4 * y, K (29 / 30 - z / 2)) := fun x y z hx hy hz => by
      rw [boxPlace, hVξ _ hx ⟨by simp only; linarith [hy.1], by simp only; linarith [hy.2]⟩]
      simp only
      rw [hξK _ ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp only
      congr 1
      linear_combination (-(z / 4)) * hr2
    refine ⟨c⁻¹, inv_pos.2 hc, ?_, ?_⟩
    · filter_upwards [hcont.continuousAt.preimage_mem_nhds ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        (show (guideSide s, guideRise s) ∈ Ioo (6 / 25 : ℝ) (19 / 25) ×ˢ Ioo (-(1 / 30) : ℝ) (4 / 5)
          from ⟨h1, by linarith [h2.1], by linarith [h2.2]⟩))] with u hu
      rw [guideWindow_arch, Function.comp_apply,
        hbox _ _ _ ⟨by norm_num, by norm_num⟩ hu.1 hu.2]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · simp only [guideSide]
        ring
      · simp only [guideRise]
        congr 1
        ring
    · rw [hcross]
      have hd : HasDerivAt (fun x : ℝ => (V ∘ boxPlace (3 / 16) (3 / 4) (h + r / 2) (r / 4))
          (x, guideSide s, guideRise s)) (1, 0, 0) (1 / 2) := by
        refine HasDerivAt.congr_of_eventuallyEq ((hasDerivAt_id (1 / 2 : ℝ)).prodMk
          (hasDerivAt_const _ (3 / 16 + 3 / 4 * guideSide s, K (29 / 30 - guideRise s / 2)))) ?_
        filter_upwards [Icc_mem_nhds (a := (3 / 8 : ℝ)) (b := 5 / 8) (by norm_num) (by norm_num)]
          with x hx
        exact hbox _ _ _ hx h1 ⟨by linarith [h2.1], by linarith [h2.2]⟩
      have hl : HasDerivAt (fun x : ℝ => (x, guideSide s, guideRise s)) (1, 0, 0) (1 / 2) :=
        (hasDerivAt_id _).prodMk (hasDerivAt_const _ (guideSide s, guideRise s))
      have hd' := (hV.comp (differentiable_boxPlace (3 / 16) (3 / 4) (h + r / 2) (r / 4))
        (1 / 2, guideSide s, guideRise s)).hasFDerivAt.comp_hasDerivAt (1 / 2 : ℝ) hl
      refine (hd'.unique hd).trans ?_
      simp [hc.ne']

end FieldTheoryResults.DGGPR

end

/-
The linking part of the closing turned in a hole.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Sphere
import Canon.DefectTQFT.Proofs.RT.Handlebody.Rim.LinkColumn

/-!
# The turned linking part

The turn in a hole fixes the linking ribbon there and rotates the directions across it by the
angle of the turn. So in the column round the ribbon the turned linking part is a ribbon with one
full turn, and outside the column it is the linking part.

## Main results

* `DefectTQFT.HandlebodyModel.hasDerivAt_discTurn`: a turn rotates the directions at its point.
* `DefectTQFT.HandlebodyModel.linkingFigure_map_rimTurn`: the turned linking part.
-/

open scoped ContDiff Topology
open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open DGGPR.StateSpace.Handlebody (solid openSolid)
open DGGPR.Spanning (column columnSlab columnSlab_subset_column)
open DefectTQFT.RT (turnColumn IsRestingAngle)
open LatticeConjectures.Skein.LabelledLanes

noncomputable section

universe v u

namespace DefectTQFT.HandlebodyModel

open Complex in
/-- A turn rotates the directions at its point by its angle. -/
theorem hasDerivAt_discTurn {ρ : ℝ} {p : ℂ} (hp : normSq p < ρ) (φ : ℝ) (v : ℂ) :
    HasDerivAt (fun s : ℝ => discTurn ρ p φ (p + (s : ℂ) * v)) ((Circle.exp φ : ℂ) * v) 0 := by
  have hρ : (ρ : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (ne_of_gt (lt_of_le_of_lt (normSq_nonneg p) hp))
  have hd : (ρ : ℂ) - (starRingEnd ℂ) p * p ≠ 0 := discMap_den_ne_zero hp hp.le
  have h1 : HasDerivAt (fun s : ℝ => p + (s : ℂ) * v) v 0 :=
    ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const v).const_add p).congr_deriv (by simp)
  have hin : HasDerivAt (fun s : ℝ => discMap ρ p (p + (s : ℂ) * v))
      ((ρ : ℂ) * v / ((ρ : ℂ) - (starRingEnd ℂ) p * p)) 0 := by
    refine (((h1.sub_const p).const_mul (ρ : ℂ)).div
      ((h1.const_mul ((starRingEnd ℂ) p)).const_sub (ρ : ℂ)) (by simpa using hd)).congr_deriv ?_
    simp only [ofReal_zero, zero_mul, add_zero, sub_self, mul_zero]
    field_simp
    ring
  have h2 := hin.const_mul (Circle.exp φ : ℂ)
  refine (((h2.sub_const (-p)).const_mul (ρ : ℂ)).div
    ((h2.const_mul ((starRingEnd ℂ) (-p))).const_sub (ρ : ℂ))
      (by simpa [discMap_self] using hρ)).congr_deriv ?_
  simp only [ofReal_zero, zero_mul, add_zero, discMap_self, mul_zero, sub_zero, map_neg]
  field_simp
  ring

variable {g : ℕ} (j : Fin (g + 1))

/-- The ribbon in the window is inside the disc of its height. -/
theorem rimCentre_mem_disc {h : ℝ} (hh : h ∈ Ioo (-2 : ℝ) 3) :
    (rimCentre j h).2.2 ∈ rimWindow j ∧
      rimReading j (rimCentre j h) = rimPoint j (rimCentre j h).2.2 ∧
      rimParam j (rimCentre j h).2.2 = h ∧
      Complex.normSq (rimReading j (rimCentre j h)) < rimRadiusSq g (rimCentre j h).2.2 := by
  have e : rimParam j (rimHeight j h) = h := rimParam_rimHeight hh
  have hw : rimHeight j h ∈ rimWindow j := ⟨h, hh, rfl⟩
  have hr : rimReading j (rimCentre j h) = rimPoint j (rimHeight j h) := by
    apply Complex.ext <;> simp [rimReading, rimCentre, rimPoint, e]
  exact ⟨hw, hr, e, hr ▸ normSq_rimPoint_lt hw⟩

/-- The turn fixes the ribbon. -/
theorem rimTurn_rimCentre (A : ℝ → ℝ) {h : ℝ} (hh : h ∈ Ioo (-2 : ℝ) 3) :
    rimTurn g j A (rimCentre j h) = rimCentre j h := by
  obtain ⟨hw, hr, -, hn⟩ := rimCentre_mem_disc j hh
  rw [rimTurn_of_disc hw hn.le, hr, discTurn_self _
    (ne_of_gt (lt_of_le_of_lt (Complex.normSq_nonneg _) (hr ▸ hn))), ← hr, rimPlace_rimReading]

/-- Off the handlebody the turn is differentiable. -/
theorem differentiableAt_rimTurn {A : ℝ → ℝ} (hAs : ContDiff ℝ ∞ A)
    (hA : ∀ h, h ∉ Icc (4 / 9 : ℝ) (5 / 9) → ∃ n : ℤ, A h = n * (2 * Real.pi))
    {q : ℝ × ℝ × ℝ} (hq : q ∉ solid g) : DifferentiableAt ℝ (rimTurn g j A) q :=
  ((contDiffWithinAt_rimTurn hA j hAs q).contDiffAt (mem_of_superset
    ((isClosed_solid g).isOpen_compl.mem_nhds hq)
    (compl_subset_compl.2 (DGGPR.StateSpace.Handlebody.openSolid_subset_solid g)))).differentiableAt
      (by simp)

/-- **The derivative of the turn along the column.** -/
theorem fderiv_rimTurn_linkColumn {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) (y w : ℝ) :
    fderiv ℝ (rimTurn g j (-rimAngle)) (rimCentre j t)
        (w • rimVelocity j t + (0, y / 100, 0)) =
      w • rimVelocity j t +
        (y * Real.sin (rimAngle t) / 100, y * Real.cos (rimAngle t) / 100, 0) := by
  have hh : t ∈ Ioo (-2 : ℝ) 3 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hoff : rimCentre j t ∉ solid g := by
    rw [← linkColumn_centre]
    exact linkColumn_notMem_solid g j
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
        by linarith [ht.1], by linarith [ht.2]⟩
  have hd := differentiableAt_rimTurn j contDiff_rimAngle.neg (fun _ => neg_rimAngle_int) hoff
  have h1 : fderiv ℝ (rimTurn g j (-rimAngle)) (rimCentre j t) (rimVelocity j t) =
      rimVelocity j t := by
    refine (hd.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_rimCentre j t)).unique
      ((hasDerivAt_rimCentre j t).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_Ioo.mem_nhds hh] with x hx
    exact rimTurn_rimCentre j _ hx
  obtain ⟨hw, hr, hpar, hn⟩ := rimCentre_mem_disc j hh
  set z := (rimCentre j t).2.2 with hz
  have h2 : fderiv ℝ (rimTurn g j (-rimAngle)) (rimCentre j t) (0, 1, 0) =
      (Real.sin (rimAngle t), Real.cos (rimAngle t), 0) := by
    have hl : HasDerivAt (fun s : ℝ => rimPlace j (rimPoint j z + (s : ℂ) * Complex.I) z)
        (0, 1, 0) 0 := by
      have e : (fun s : ℝ => rimPlace j (rimPoint j z + (s : ℂ) * Complex.I) z) = fun s =>
          (holeMiddle j + (rimPoint j z).re, (rimPoint j z).im + s, z) := by
        funext s; simp [rimPlace]
      rw [e]
      exact (hasDerivAt_const _ _).prodMk
        (((hasDerivAt_id 0).const_add _).prodMk (hasDerivAt_const _ _))
    have e0 : rimPlace j (rimPoint j z + ((0 : ℝ) : ℂ) * Complex.I) z = rimCentre j t := by
      rw [Complex.ofReal_zero, zero_mul, add_zero, ← hr, rimPlace_rimReading]
    have hpn : Complex.normSq (rimPoint j z) < rimRadiusSq g z := hr ▸ hn
    have hT := hasDerivAt_discTurn hpn (-rimAngle t) Complex.I
    have hv : HasDerivAt (fun s : ℝ => rimPlace j (discTurn (rimRadiusSq g z) (rimPoint j z)
        (-rimAngle t) (rimPoint j z + (s : ℂ) * Complex.I)) z)
        (Real.sin (rimAngle t), Real.cos (rimAngle t), 0) 0 := by
      refine (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hT).const_add _).prodMk
        ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hT).prodMk
          (hasDerivAt_const _ _))).congr_deriv ?_
      simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re, Complex.mul_im,
        Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      simp
    have hd' : HasFDerivAt (rimTurn g j (-rimAngle))
        (fderiv ℝ (rimTurn g j (-rimAngle)) (rimCentre j t))
        (rimPlace j (rimPoint j z + ((0 : ℝ) : ℂ) * Complex.I) z) := by
      rw [e0]; exact hd.hasFDerivAt
    refine (hd'.comp_hasDerivAt 0 hl).unique (hv.congr_of_eventuallyEq ?_)
    have hc : Continuous fun s : ℝ =>
        Complex.normSq (rimPoint j z + (s : ℂ) * Complex.I) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (eventually_lt_nhds
      (show (fun s : ℝ => Complex.normSq (rimPoint j z + (s : ℂ) * Complex.I)) 0 <
        rimRadiusSq g z by simpa using hpn))] with s hs
    show rimTurn g j (-rimAngle) (rimPlace j _ z) = _
    rw [rimTurn_of_disc (show (rimPlace j _ z).2.2 ∈ _ from hw)
      (by rw [rimReading_rimPlace]; exact hs.le), rimReading_rimPlace]
    show rimPlace j (discTurn _ _ ((-rimAngle) (rimParam j z)) _) z = _
    rw [hpar]
    rfl
  rw [show ((0, y / 100, 0) : ℝ × ℝ × ℝ) = (y / 100) • (0, 1, 0) by simp, map_add, map_smul,
    map_smul, h1, h2]
  simp [div_mul_eq_mul_div]

theorem isRestingAngle_rimAngle : IsRestingAngle rimAngle := by
  refine ⟨contDiff_rimAngle, 4 / 9, by norm_num, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · simp [rimAngle, smoothStep_of_le (show (4 / 9 : ℝ) < 5 / 9 by norm_num) ht,
      smoothStep_of_le (show (4 / 9 : ℝ) < 5 / 9 by norm_num) (show (0 : ℝ) ≤ 4 / 9 by norm_num)]
  · simp [rimAngle, smoothStep_of_ge (show (4 / 9 : ℝ) < 5 / 9 by norm_num)
      (show 5 / 9 ≤ t by linarith),
      smoothStep_of_ge (show (4 / 9 : ℝ) < 5 / 9 by norm_num) (show (5 / 9 : ℝ) ≤ 1 by norm_num)]

theorem rimAngle_zero_one : rimAngle 0 = 0 ∧ rimAngle 1 = 2 * Real.pi := by
  simp [rimAngle, smoothStep_of_le (show (4 / 9 : ℝ) < 5 / 9 by norm_num)
    (show (0 : ℝ) ≤ 4 / 9 by norm_num), smoothStep_of_ge (show (4 / 9 : ℝ) < 5 / 9 by norm_num)
    (show (5 / 9 : ℝ) ≤ 1 by norm_num)]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {X Y : ℕ → C}
  {f : 𝟙_ C ⟶ labelObj (footColour X Y) (linkRow (g + 1))}

/-- The turn is the identity near the linking part outside the column. -/
theorem rimTurn_eventuallyEq_of_rest
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (linkRest g j X Y f).1) :
    rimTurn g j (-rimAngle) =ᶠ[𝓝 z.1] id := by
  by_cases hK : z.1.2.2 ∈ rimHeight j '' Icc (4 / 9) (5 / 9)
  swap
  · exact rimTurn_eventuallyEq_id (fun _ => neg_rimAngle_int) hK
  obtain ⟨h', hh', e⟩ := hK
  have hh : h' ∈ Ioo (-2 : ℝ) 3 := ⟨by linarith [hh'.1], by linarith [hh'.2]⟩
  have hw : z.1.2.2 ∈ rimWindow j := ⟨h', hh, e⟩
  have hb := (rimWindow_bounds hw).2
  rcases le_or_gt (Complex.normSq (rimReading j z.1)) (3 / 2) with hn | hn
  · exfalso
    obtain ⟨h, hmem, a, -, b, -, c, rfl⟩ := exists_of_mem_linkingFigure hz.1 hw hn
    obtain rfl : h' = h := strictAntiOn_rimHeight.injOn hh hmem e
    exact hz.2 ⟨(1 / 2, 1 / 2, h'), centre_mem_columnSlab
      ⟨by linarith [hh'.1], by linarith [hh'.2]⟩, linkColumn_centre _ _⟩
  · have hc : ContinuousAt (fun x : ℝ × ℝ × ℝ =>
        rimRadiusSq g x.2.2 - Complex.normSq (rimReading j x)) z.1 :=
      ((contDiffAt_rimRadiusSq hb).continuousAt.comp (f := fun x : ℝ × ℝ × ℝ => x.2.2)
        (by fun_prop)).sub (Complex.continuous_normSq.comp continuous_rimReading).continuousAt
    filter_upwards [hc.eventually (eventually_lt_nhds
      (show rimRadiusSq g z.1.2.2 - Complex.normSq (rimReading j z.1) < 0 by
        linarith [(rimRadiusSq_mem (g := g) hb).2]))] with x hx
    exact rimTurn_of_far (Or.inr (by linarith))

/-- **The turned linking part shows a full turn in the column.** -/
theorem linkingFigure_map_rimTurn :
    (linkSpace g X Y f).map (rimTurn g j (-rimAngle)) =
      linkRest g j X Y f ⊔ (turnColumn (Y j) rimAngle).map (linkColumn j) := by
  have hrest : ∀ z ∈ (linkRest g j X Y f).1, (rimTurn g j (-rimAngle) z.1,
      fderiv ℝ (rimTurn g j (-rimAngle)) z.1 z.2.1,
      fderiv ℝ (rimTurn g j (-rimAngle)) z.1 z.2.2.1, z.2.2.2) = z := fun z hz => by
    have e := rimTurn_eventuallyEq_of_rest j hz
    rw [e.eq_of_nhds, e.fderiv_eq, fderiv_id]
    rfl
  have hcol : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ x y w : ℝ,
      (rimTurn g j (-rimAngle) (rimCentre j t),
        fderiv ℝ (rimTurn g j (-rimAngle)) (rimCentre j t) (x • rimVelocity j t),
        fderiv ℝ (rimTurn g j (-rimAngle)) (rimCentre j t)
          (w • rimVelocity j t + (0, y / 100, 0)), Y j) =
      (rimCentre j t, x • rimVelocity j t, w • rimVelocity j t +
        (y * Real.sin (rimAngle t) / 100, y * Real.cos (rimAngle t) / 100, 0), Y j) := by
    intro t ht x y w
    have hx := fderiv_rimTurn_linkColumn j ht 0 x
    simp only [zero_mul, zero_div, Prod.mk_zero_zero, add_zero] at hx
    rw [rimTurn_rimCentre j _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, hx,
      fderiv_rimTurn_linkColumn j ht y w]
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · constructor
    · rintro ⟨z₀, hz₀, rfl⟩
      rw [linkingFigure_eq_column j.2] at hz₀
      rcases hz₀ with hz₀ | hz₀
      · refine Or.inl ?_
        show _ ∈ (linkRest g j X Y f).1
        simp only [hrest z₀ hz₀]
        exact hz₀
      · obtain ⟨t, ht, x, hx, y, hy, w, rfl⟩ := (mem_turnColumn_linkColumn _ _ _).1 hz₀
        simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_div]
        exact Or.inr ((mem_turnColumn_linkColumn _ _ _).2
          ⟨t, ht, x, hx, y, hy, w, hcol t ht x y w⟩)
    · rintro (hz | hz)
      · exact ⟨z, hz.1, hrest z hz⟩
      · obtain ⟨t, ht, x, hx, y, hy, w, rfl⟩ := (mem_turnColumn_linkColumn _ _ _).1 hz
        refine ⟨(rimCentre j t, x • rimVelocity j t,
          w • rimVelocity j t + (0, y / 100, 0), Y j), ?_, hcol t ht x y w⟩
        rw [linkingFigure_eq_column j.2]
        exact Or.inr ((mem_turnColumn_linkColumn _ _ _).2 ⟨t, ht, x, hx, y, hy, w, by simp⟩)
  · have hfix : ∀ w ∈ (linkSpace g X Y f).2, (rimTurn g j (-rimAngle) ∘ w.1, w.2) = w :=
      fun w hw => Prod.ext (funext fun q => rimTurn_of_far (Or.inl fun h =>
        (rimWindow_bounds h).1.ne' (linkSpace_coupon_height hw q))) rfl
    show (fun w => (rimTurn g j (-rimAngle) ∘ w.1, w.2)) '' (linkSpace g X Y f).2 = _
    rw [image_congr (g := id) hfix, image_id]
    simp [linkRest, turnColumn, Figure.map]

end DefectTQFT.HandlebodyModel

end

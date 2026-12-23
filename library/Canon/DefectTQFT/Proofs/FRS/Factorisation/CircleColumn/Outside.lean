/-
The figures of the glued filling and of the filling of the sheet outside the tube.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.PartGraph
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BandFigures
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.Local
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.TubeBall
import Canon.DefectTQFT.Proofs.FRS.Filling.Figure
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandParts
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CircleNarrow

/-!
# The glued filling outside the tube

The band `|a| ≤ 1/4` at the level zero goes into the closed tube of radius one, on the sheet and
over the two caps alike.  Over the outside of the band the fold is the carry, read through the
rest.  So networks spliced from one layout by two fills, one of the sheet and one of the cut
sheet, give outside the tube one figure on the surgery.

## Main results

* `DefectTQFT.FRS.CircleColumn.carry_mem_tubeBall_of_level_zero`,
  `DefectTQFT.FRS.CircleColumn.foldGlue_mem_tubeBall_of_level_zero`: the band at the level zero.
* `DefectTQFT.FRS.BandLayout.carry_mem_tubeBall_of_notMem_outside`,
  `DefectTQFT.FRS.BandLayout.foldGlue_mem_tubeBall_of_notMem_target`: off the outside.
* `DefectTQFT.FRS.gluedFigure_outside`: one figure outside the tube.
-/

open CategoryTheory MonoidalCategory MonObj BordismB DGGPR RibbonGraphB Set Filter Manifold
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ} {hf : IsCircleCollar X f ε} {D : Double X}

namespace BandLayout

variable (B : BandLayout hf D)

omit [RightRigidCategory C] in
/-- A point off the outside is a point of the closed band of height an eighth of the width. -/
theorem exists_of_notMem_outside {x : X.carrier} (hx : x ∉ B.outside) :
    ∃ q ∈ roundSphere, |q.2.2| ≤ B.width / 8 ∧ f q = x := by
  obtain ⟨q, ⟨-, hq⟩, rfl⟩ := not_not.1 hx
  have hw := B.width_pos
  have habs : |B.width / 2 * q.2| ≤ B.width / 8 := by
    rw [abs_mul, abs_of_pos (half_pos hw)]
    linarith [mul_le_mul_of_nonneg_left hq (half_pos hw).le]
  exact ⟨_, annulusPoint_mem_roundSphere (habs.trans (by linarith [B.width_mul, hf.width.2])),
    habs, rfl⟩

omit [RightRigidCategory C] in
/-- The outside avoids the annulus of height an eighth of the width. -/
theorem notMem_image_annulus_of_mem_outside {x : X.carrier} (hx : x ∈ B.outside) :
    x ∉ f '' equatorialAnnulus (B.width / 8) := by
  rintro ⟨q, hq, rfl⟩
  have hw := B.width_pos
  have hq1 : |q.2.2| < 1 := hq.2.trans (by linarith [B.width_mul, hf.width.2])
  obtain ⟨φ, hφ⟩ := exists_annulusPoint_eq hq.1 hq1
  have hmul : B.width / 2 * (q.2.2 / (B.width / 2)) = q.2.2 :=
    mul_div_cancel₀ _ (half_pos hw).ne'
  refine hx ?_
  have h := bandMap_mem_bandSet f B.width (q := (φ, q.2.2 / (B.width / 2))) (s := 1 / 4) (by
    show |q.2.2 / (B.width / 2)| ≤ 1 / 4
    rw [abs_div, abs_of_pos (half_pos hw), div_le_iff₀ (half_pos hw)]
    linarith [hq.2])
  rwa [bandMap, hmul, hφ] at h

end BandLayout

namespace CircleColumn

open CircleFold

variable {r : ℝ} {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}
  {Y : CircleCut X f r i j i' j' φ φ'} {D' : Double Y.sheet}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {eX : W.carrier → X.carrier × ℝ} {τ : Circle × ℂ → W.carrier} {S : RT.TubeSurgery W τ}
  {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
  {eY : W'.carrier → Y.sheet.carrier × ℝ}

/-- A point of the narrow band at the level zero is a point of the closed tube of radius one. -/
theorem exists_tubePoint_level_zero (hr : 0 < r) (hr1 : r ≤ 1) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ roundSphere) (hz : |q.2.2| ≤ r / 8) :
    ∃ c : Circle, ∃ v : ℂ, ‖v‖ ≤ 1 ∧ tubePoint r (c, v) = (q, 0) := by
  have hq1 : |q.2.2| < 1 := hz.trans_lt (by linarith)
  obtain ⟨φ, hφ⟩ := exists_annulusPoint_eq hq hq1
  set s := 2 * q.2.2 / r with hs
  have hs4 : |s| ≤ 1 / 4 := by
    rw [hs, abs_div, abs_mul, abs_two, abs_of_pos hr, div_le_iff₀ hr]
    linarith
  have hsq : s ^ 2 ≤ 1 / 16 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg s]
  have hd : 0 < 1 - 4 * s ^ 2 := by linarith
  set a := 2 * s / √(1 - 4 * s ^ 2) with ha
  have hsd := Real.sqrt_pos.2 hd
  have hroot : √(1 + a ^ 2) = 1 / √(1 - 4 * s ^ 2) := by
    rw [one_div, ← Real.sqrt_inv]
    refine congrArg _ (eq_inv_of_mul_eq_one_left ?_)
    rw [ha, div_pow, Real.sq_sqrt hd.le, add_mul, div_mul_cancel₀ _ hd.ne']
    ring
  refine ⟨Circle.exp φ, (a : ℂ), ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, ha, abs_div, abs_of_pos hsd, div_le_one hsd,
      abs_mul, abs_two]
    calc 2 * |s| ≤ 1 / 2 := by linarith
      _ ≤ √(1 - 4 * s ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  · have hval : r / 2 * (a / (2 * √(1 + a ^ 2))) = q.2.2 := by
      rw [hroot, ha, mul_one_div, div_div_div_cancel_right₀ hsd.ne', hs]
      field_simp
    have hn : ‖(a : ℂ)‖ ^ 2 = a ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine Prod.ext ?_ ?_
    · show latitude _ (r / 2 * ((a : ℂ).re / (2 * √(1 + ‖(a : ℂ)‖ ^ 2)))) = q
      rw [hn, Complex.ofReal_re, hval]
      refine Eq.trans ?_ hφ
      rw [latitude, annulusPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
    · show (a : ℂ).im / _ = 0
      rw [Complex.ofReal_im, zero_div]

variable (he : D.IsConnectingManifold W eX) (hτ : ∀ p, eX (τ p) = circlePoint f r D.height p)

include he hτ

omit [RightRigidCategory C] in
/-- **The narrow band at the level zero is carried into the tube of radius one.** -/
theorem carry_mem_tubeBall_of_level_zero (hr : 0 < r) (hr1 : r ≤ 1) {w : W.carrier}
    {q : ℝ × ℝ × ℝ} (hq : q ∈ roundSphere) (hz : |q.2.2| ≤ r / 8) (hw : eX w = (f q, 0))
    (hoff : w ∉ Canon.coreCircle τ) : S.carry w ∈ tubeBall S 1 := by
  obtain ⟨c, v, hv, hcv⟩ := exists_tubePoint_level_zero hr hr1 hq hz
  obtain rfl : w = τ (c, v) := he.injective (by
    rw [hw, ← regionPoint_tubePoint hτ, hcv]
    simp [regionPoint])
  exact carry_tube_mem_tubeBall (fun h0 => hoff ⟨c, by rw [h0]⟩) hv

variable (hf' : IsCircleCollar X f r)

include hf'

omit [RightRigidCategory C] in
/-- **Over the caps the fold takes the level zero above the band into the tube of radius one.** -/
theorem foldGlue_mem_tubeBall_of_level_zero {b : Bool} {p : ℝ × ℝ × ℝ} {z : W'.carrier}
    (hp : p ∈ sphereCap r b) (hlow : -(r / 8) ≤ side b * p.2.2)
    (hz : eY z = (Y.cap b p, 0)) : foldGlue Y D D' eX S eY z ∈ tubeBall S 1 := by
  obtain ⟨hr, hr1⟩ := hf'.width
  have hlev : levelOf Y D' (eY z) = 0 := by rw [levelOf, hz, zero_div]
  rw [foldGlue_of_cap hp (congrArg Prod.fst hz), hlev]
  by_cases hne : p = pole b
  · rw [columnMap, if_pos hne, newTube_mem_tubeBall_iff]
    simp
  obtain ⟨w, hw, hwx, hcol⟩ := exists_carry_of_ne_pole hf' he hτ hp hne
    (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) (S := S)
  rw [hcol]
  obtain ⟨hmem, -, -, -⟩ := bandFold_mem hr hr1.le hp hne
    (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
  have hband : band r (side b * p.2.2) ≤ 1 / 4 := by
    rw [band, div_le_iff₀ hr]
    linarith
  have hζ1 : -1 ≤ side b * p.2.2 := by linarith
  have hgap : gap r (side b * p.2.2) ≤ 1 / 4 := by
    rcases le_or_gt (band r (side b * p.2.2)) (poleRadius (side b * p.2.2)) with hle | hgt
    · have := mul_nonneg (Real.smoothTransition.nonneg (8 * band r (side b * p.2.2) - 1))
        (sub_nonneg.2 hle)
      rw [gap]
      linarith [poleRadius_lt hζ1]
    · have := mul_le_mul_of_nonneg_right
        (Real.smoothTransition.le_one (8 * band r (side b * p.2.2) - 1)) (sub_pos.2 hgt).le
      rw [gap]
      linarith
  refine carry_mem_tubeBall_of_level_zero he hτ hr hr1.le hmem.1 ?_ ?_ hw
  · rw [bandFold_snd_snd, abs_mul, abs_mul, abs_neg, abs_of_pos (half_pos hr),
      show (fold r (side b * p.2.2, (0 : ℝ))).1 = gap r (side b * p.2.2) by
        simp [fold, level_zero, spread_zero],
      abs_of_nonneg (gap_nonneg hζ1)]
    rw [show |side b| = 1 by cases b <;> simp [side]]
    linarith [mul_le_mul_of_nonneg_left hgap (half_pos hr).le]
  · rw [hwx, regionPoint]
    have h0 : (bandFold r b (p, 0)).2 = 0 := fold_snd_of_snd_eq_zero rfl
    rw [h0, zero_mul]

variable (hh : ∀ x ∉ f '' equator, D'.height (Y.rest x) = D.height x)
  {P : SheetPart X Y.sheet} (hrest : ∀ x, P.toPart x = Y.rest x) {w : W.carrier} {z : W'.carrier}

include hh hrest

omit [RightRigidCategory C] hτ in
/-- Off the narrow band the fold is the carry, read through the rest. -/
theorem foldGlue_eq_carry (hx : (eX w).1 ∉ f '' equatorialAnnulus (r / 8))
    (hz : eY z = (P.toPart (eX w).1, (eX w).2)) :
    foldGlue Y D D' eX S eY z = S.carry w := by
  rw [foldGlue_of_rest hf' hh hx (by rw [hz, hrest]), ← liftCarry_apply (S := S) he w, hz]

omit [RightRigidCategory C] in
/-- There the differential of the fold is that of the carry. -/
theorem mfderiv_foldGlue_eq_carry (he' : D'.IsConnectingManifold W' eY)
    {U : Set X.carrier} (hU : IsOpen U) (hUs : U ⊆ P.toPart.source)
    (hUb : ∀ x ∈ U, x ∉ f '' equatorialAnnulus (r / 8))
    (hx : (eX w).1 ∈ U) (hw : (𝓡∂ (2 + 1)).IsInteriorPoint w)
    (hz : eY z = (P.toPart (eX w).1, (eX w).2)) {v v' : EuclideanSpace ℝ (Fin (2 + 1))}
    (hv : (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) eY z v' :
        EuclideanSpace ℝ (Fin 2) × ℝ) =
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (fun y : X.carrier × ℝ => (P.toPart y.1, y.2)) (eX w)
        (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) eX w v)) :
    (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (foldGlue Y D D' eX S eY) z v' :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) S.carry w v := by
  set Ψ : Y.sheet.carrier × ℝ → X.carrier × ℝ := fun y => (P.toPart.symm y.1, y.2) with hΨ
  set Pp : X.carrier × ℝ → Y.sheet.carrier × ℝ := fun y => (P.toPart y.1, y.2) with hPp
  have hsrc := hUs hx
  have hoff : w ∉ Canon.coreCircle τ := by
    rintro ⟨c, rfl⟩
    refine hUb _ hx ⟨_, equator_subset_equatorialAnnulus (by linarith [hf'.width.1])
      (tubePoint_zero_mem_equator r c), ?_⟩
    rw [← regionPoint_tubePoint hτ]
    rfl
  have hPd : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Pp (eX w) :=
    (P.toSheetPatch.hasMFDerivAt_prod hsrc).mdifferentiableAt
  have hΨd : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Ψ (Pp (eX w)) :=
    ((((P.isSmoothPart.smooth_symm).contMDiffAt (P.toPart.open_target.mem_nhds
      (P.toPart.map_source hsrc))).mdifferentiableAt (by simp)).comp (Pp (eX w))
        mdifferentiableAt_fst).prodMk mdifferentiableAt_snd
  have hΨP : Ψ ∘ Pp =ᶠ[𝓝 (eX w)] id := by
    filter_upwards [(P.toPart.open_source.preimage continuous_fst).mem_nhds hsrc] with y hy
    exact Prod.ext (P.toPart.left_inv hy) rfl
  have hΨw : Ψ (eY z) = eX w := by
    rw [hz]
    exact hΨP.self_of_nhds
  have hev : foldGlue Y D D' eX S eY =ᶠ[𝓝 z] liftCarry D eX S ∘ (Ψ ∘ eY) := by
    have hc : Continuous fun z => (eY z).1 := he'.contMDiff.continuous.fst
    have hmem : (eY z).1 ∈ P.toPart '' U := ⟨_, hx, by rw [hz]⟩
    filter_upwards [((P.toPart.isOpen_image_of_subset_source hU hUs).preimage hc).mem_nhds
      hmem] with u hu
    obtain ⟨x, hxU, hxu⟩ := hu
    show foldGlue Y D D' eX S eY u = liftCarry D eX S (P.toPart.symm (eY u).1, (eY u).2)
    dsimp only at hxu
    rw [← hxu, P.toPart.left_inv (hUs hxU)]
    exact foldGlue_of_rest hf' hh (hUb x hxU) (by rw [← hxu, hrest])
  have hL : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) (liftCarry D eX S) (eX w) :=
    (isLocalDiffeomorphAt_liftCarry he hw hoff).mdifferentiableAt (by simp)
  have hde' : MDifferentiableAt (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) eY z :=
    he'.contMDiff.mdifferentiableAt (by simp)
  have hde : MDifferentiableAt (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) eX w :=
    he.contMDiff.mdifferentiableAt (by simp)
  have hΨdz : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Ψ (eY z) := by
    rw [hz]
    exact hΨd
  -- the two chains
  have e1 : (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (foldGlue Y D D' eX S eY) z v' :
      EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) (liftCarry D eX S) (eX w)
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Ψ (Pp (eX w))
          (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) eY z v')) := by
    rw [hev.mfderiv_eq, mfderiv_comp z (by rw [Function.comp_apply, hΨw]; exact hL)
      (hΨdz.comp z hde'), mfderiv_comp z hΨdz hde', Function.comp_apply, hΨw, hz]
    rfl
  have e2 : (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) S.carry w v : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) (liftCarry D eX S) (eX w)
        (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) eX w v) := by
    rw [show S.carry = liftCarry D eX S ∘ eX from funext fun u => (liftCarry_apply he u).symm,
      mfderiv_comp w hL hde]
    rfl
  rw [e1, e2, hv]
  refine congrArg _ ?_
  have e3 := mfderiv_comp (eX w) hΨd hPd
  rw [hΨP.mfderiv_eq, mfderiv_id] at e3
  exact (congrArg (fun L => L (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) eX w v)) e3).symm

end CircleColumn

namespace BandLayout

variable {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}
  (B : BandLayout hf D)
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {e : W.carrier → X.carrier × ℝ} {τ : Circle × ℂ → W.carrier}

omit [RightRigidCategory C] in
/-- **The level zero off the outside is carried into the tube.** -/
theorem carry_mem_tubeBall_of_notMem_outside {Sg : RT.TubeSurgery W τ}
    (he : D.IsConnectingManifold W e) (hτ : ∀ p, e (τ p) = circlePoint f B.width D.height p)
    {u : W.carrier} (hu1 : (e u).1 ∉ B.outside) (hu2 : (e u).2 = 0)
    (hoff : u ∉ Canon.coreCircle τ) : Sg.carry u ∈ tubeBall Sg 1 := by
  obtain ⟨q, hq, hqz, hqx⟩ := B.exists_of_notMem_outside hu1
  exact CircleColumn.carry_mem_tubeBall_of_level_zero he hτ B.width_pos
    (by linarith [B.width_mul, hf.width.2, B.width_pos]) hq hqz (Prod.ext hqx.symm hu2) hoff

omit [RightRigidCategory C] in
/-- **The fold takes the level zero off the image of the outside into the tube.** -/
theorem foldGlue_mem_tubeBall_of_notMem_target {Sg : RT.TubeSurgery W τ}
    (Y : CircleCut X f ε i j i' j' φ φ') (hw : B.width ≤ ε) {D' : Double Y.sheet}
    {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
    {e' : W'.carrier → Y.sheet.carrier × ℝ}
    (he : D.IsConnectingManifold W e) (hτ : ∀ p, e (τ p) = circlePoint f B.width D.height p)
    {u : W'.carrier} (hu1 : (e' u).1 ∉ (B.cutPart Y).toPart.target) (hu2 : (e' u).2 = 0) :
    CircleColumn.foldGlue (Y.narrow hf B.width_pos hw) D D' e Sg e' u ∈ tubeBall Sg 1 := by
  set Yn := Y.narrow hf B.width_pos hw
  have hfw := hf.narrow B.width_pos hw
  obtain ⟨hr, hr1⟩ := hfw.width
  have hrest : ∀ x, (B.cutPart Y).toPart x = Yn.rest x := fun x => by
    show (Y.restPart hf) x = _
    rw [Y.coe_restPart]
    rfl
  have hsrc : B.outside ⊆ (B.cutPart Y).toPart.source := (B.source_cutPart Y).ge
  have hrim : ∀ x ∈ B.outside, Yn.rest x ≠ (e' u).1 := fun x hx e0 => hu1 (by
    rw [← e0, ← hrest]
    exact (B.cutPart Y).toPart.map_source (hsrc hx))
  have hcap : ∀ b, ∀ p ∈ sphereCap B.width b, Yn.cap b p = (e' u).1 →
      CircleColumn.foldGlue Yn D D' e Sg e' u ∈ tubeBall Sg 1 := by
    intro b p hp hpu
    refine CircleColumn.foldGlue_mem_tubeBall_of_level_zero he hτ hfw hp ?_
      (Prod.ext hpu.symm hu2)
    by_contra hlt
    have hneg : side b * p.2.2 < 0 := by linarith
    have hann : p ∈ equatorialAnnulus B.width := ⟨hp.1, by
      rw [← CircleFold.abs_side_mul' b]
      exact abs_lt.2 ⟨hp.2, hneg.trans hr⟩⟩
    have hx : f p ∉ f '' equator := fun ⟨q, hq, e0⟩ => by
      obtain rfl := hfw.injOn (CircleColumn.equator_subset_equatorialAnnulus hr hq) hann e0
      simp [hq.2] at hneg
    refine hrim (f p) ?_ (((Yn.overlap _ hx b p hp).2 ⟨hneg, rfl⟩).trans hpu)
    intro hb
    obtain ⟨q, hq, hqz, hqp⟩ := B.exists_of_notMem_outside (not_not_intro hb)
    obtain rfl := hfw.injOn (show q ∈ equatorialAnnulus B.width from
      ⟨hq, hqz.trans_lt (by linarith)⟩) hann hqp
    have h8 := (abs_le.1 ((CircleFold.abs_side_mul' b q.2.2).trans_le hqz)).1
    exact hlt (by linarith)
  rcases Yn.cover (e' u).1 with ⟨x, hx, hxu⟩ | ⟨b, p, hp, hpu⟩
  · obtain ⟨q, hq, hqz, rfl⟩ := B.exists_of_notMem_outside fun hxo => hrim x hxo hxu
    have hqne : q.2.2 ≠ 0 := fun e0 => hx ⟨q, ⟨hq, e0⟩, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, side b * q.2.2 < 0 := by
      rcases hqne.lt_or_gt with h0 | h0
      exacts [⟨true, by simpa [side] using h0⟩, ⟨false, by simpa [side] using h0⟩]
    have h8 := (abs_le.1 ((CircleFold.abs_side_mul' b q.2.2).trans_le hqz)).1
    have hqc : q ∈ sphereCap B.width b := ⟨hq, by linarith⟩
    exact hcap b q hqc (((Yn.overlap _ hx b q hqc).2 ⟨hb, rfl⟩).symm.trans hxu)
  · exact hcap b p hp hpu

end BandLayout

variable {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}
  {B : BandLayout hf D} {M : DecoratedCobordism DecoratedSurface.empty D.surface}
  {e : M.toBordismB.carrier → X.carrier × ℝ} {τ : Circle × ℂ → M.toBordismB.carrier}
  {g : ∀ s, (B.layout.piece s).part.Inner → ℝ → X.carrier × ℝ}
  {ν : ∀ s, (B.layout.piece s).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
  (h : ∀ s, (B.layout.piece s).part.IsDrawn D B.chart B.domain (g s) (ν s))
  (Y : CircleCut X f ε i j i' j' φ φ') {D' : Double Y.sheet}

/-- **Outside the tube the glued filling and the sheet's, carried, have one figure**: the two
networks are spliced from one layout by two fills and are drawn alike at the old places; new
curves are in the slice, or for the cut sheet in the tube; the core is cut out of the sheet's
figure. -/
theorem gluedFigure_outside (he : D.IsConnectingManifold M.toBordismB e)
    (hτ : ∀ p, e (τ p) = circlePoint f B.width D.height p)
    (hw : B.width ≤ ε) (hP : (Y.sheetPart hf).toSheetPatch.Matches D D')
    {hc : range B.collar.map ⊆ B.outsidePart.toPart.source} (F : BandFill B B.outsidePart hc)
    (T : F.splice.NewDrawing D)
    {hc' : range B.collar.map ⊆ (B.cutPart Y).toPart.source} (F' : BandFill B (B.cutPart Y) hc')
    (T' : F'.splice.NewDrawing D')
    {M' : DecoratedCobordism DecoratedSurface.empty D'.surface}
    {e' : M'.toBordismB.carrier → Y.sheet.carrier × ℝ}
    (he' : D'.IsConnectingManifold M'.toBordismB e')
    (hh : ∀ x ∉ f '' equator, D'.height (Y.rest x) = D.height x)
    (hM : HasFigureOf M e (F.splice.splicedNetwork (SheetPart.matches_ofOpen _ _ _ _ D)
      B.chart_apart B.isFieldChart B.chart_mapsTo_outsidePart (fun s _ => h s) T))
    (hM' : HasFigureOf M' e'
      (F'.splice.splicedNetwork ((Y.sheetPart hf).matches_restrict _ _ _ _ hP)
        B.chart_apart B.isFieldChart (B.chart_mapsTo_cutPart Y) (fun s _ => h s) T'))
    (hMc : (fun w => (e ∘ w.1, w.2)) '' M.graph.figure.2 = (F.splice.splicedNetwork
      (SheetPart.matches_ofOpen _ _ _ _ D) B.chart_apart B.isFieldChart B.chart_mapsTo_outsidePart
      (fun s _ => h s) T).couponFigure)
    (hMc' : (fun w => (e' ∘ w.1, w.2)) '' M'.graph.figure.2 = (F'.splice.splicedNetwork
      ((Y.sheetPart hf).matches_restrict _ _ _ _ hP) B.chart_apart B.isFieldChart
      (B.chart_mapsTo_cutPart Y) (fun s _ => h s) T').couponFigure)
    (Sg : RT.TubeSurgery M.toBordismB τ) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (hcore : ∀ w ∈ M.graph.figure.2, ∀ q, w.1 q ∉ τ '' (univ ×ˢ Metric.closedBall 0 ρ))
    (hplanar : ∀ n r, ∀ s ∈ Icc (0 : ℝ) 1, (T.curve n r s).2 = 0)
    (hinside : ∀ n r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, e' z = T'.curve n r s →
      CircleColumn.foldGlue (Y.narrow hf B.width_pos hw) D D' e Sg e' z ∈ tubeBall Sg 1 ∨
        (T'.curve n r s).2 = 0) :
    let g' := CircleColumn.foldGlue (Y.narrow hf B.width_pos hw) D D' e Sg e'
    (BordismFigure.map g' M'.graph.figure).part (tubeBall Sg 1)ᶜ =
      (BordismFigure.map Sg.carry ({z ∈ M.graph.figure.1 |
          z.1 ∉ τ '' (univ ×ˢ Metric.closedBall 0 ρ)}, M.graph.figure.2)).part
        (tubeBall Sg 1)ᶜ := by
  set Yn := Y.narrow hf B.width_pos hw
  intro g'
  have hfw := hf.narrow B.width_pos hw
  obtain ⟨hr, hr1⟩ := hfw.width
  have hrest : ∀ x, (B.cutPart Y).toPart x = Yn.rest x := fun x => by
    show (Y.restPart hf) x = _
    rw [Y.coe_restPart]
    rfl
  have hsrc : B.outside ⊆ (B.cutPart Y).toPart.source := (B.source_cutPart Y).ge
  have hband : ∀ x ∈ B.outside, x ∉ f '' equatorialAnnulus (B.width / 8) :=
    fun _ hx => B.notMem_image_annulus_of_mem_outside hx
  -- the core, and the old tube
  have hcoreρ : ∀ u ∈ Canon.coreCircle τ, u ∈ τ '' (univ ×ˢ Metric.closedBall 0 ρ) := by
    rintro _ ⟨c, rfl⟩
    exact ⟨(c, 0), ⟨mem_univ _, by simpa using hρ.1⟩, rfl⟩
  have hin : ∀ {x : X.carrier}, x ∈ B.outside → ∀ u, (e u).1 = x → u ∉ Canon.coreCircle τ := by
    rintro x hx _ hu ⟨c, rfl⟩
    refine hband x hx (hu ▸ ⟨_, CircleColumn.equator_subset_equatorialAnnulus (by linarith)
      (CircleColumn.tubePoint_zero_mem_equator B.width c), ?_⟩)
    rw [← CircleColumn.regionPoint_tubePoint hτ]
    rfl
  have hball : ∀ u, Sg.carry u ∉ tubeBall Sg 1 → u ∉ Canon.coreCircle τ →
      u ∉ τ '' (univ ×ˢ Metric.closedBall 0 ρ) := by
    rintro _ hu hoff ⟨⟨c, v⟩, ⟨-, hv⟩, rfl⟩
    refine hu (carry_tube_mem_tubeBall (fun h0 => hoff ⟨c, by rw [h0]⟩) ?_)
    rw [mem_closedBall_zero_iff] at hv
    exact hv.trans hρ.2
  -- the level zero off the outside is in the tube
  have hzeroX : ∀ u, (e u).1 ∉ B.outside → (e u).2 = 0 →
      u ∉ τ '' (univ ×ˢ Metric.closedBall 0 ρ) → Sg.carry u ∈ tubeBall Sg 1 := fun u h1 h2 h3 =>
    B.carry_mem_tubeBall_of_notMem_outside he hτ h1 h2 fun hc => h3 (hcoreρ u hc)
  have hzeroY : ∀ u, (e' u).1 ∉ (B.cutPart Y).toPart.target → (e' u).2 = 0 →
      g' u ∈ tubeBall Sg 1 := fun u h1 h2 =>
    B.foldGlue_mem_tubeBall_of_notMem_target Y hw he hτ h1 h2
  -- a point over the outside
  have hid : ∀ z₀ : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C,
      movePoint (fun y : X.carrier × ℝ => (B.outsidePart.toPart y.1, y.2)) z₀ = z₀ := fun z₀ => by
    show movePoint id z₀ = z₀
    refine Network.figurePoint_ext rfl ?_ ?_ <;> rw [mfderiv_id] <;> rfl
  have hbridge : ∀ (z : Σ x : M.toBordismB.carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)
      (z' : Σ x : M'.toBordismB.carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C),
      ∀ z₀ ∈ B.outerStrands g ν,
      (⟨e z.1, mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
          TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) = z₀ →
      (⟨e' z'.1, mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e' z'.1 z'.2.1,
        mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e' z'.1 z'.2.2.1, z'.2.2.2⟩ :
        Σ y : Y.sheet.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) y ×
          TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) y × C) =
        movePoint (fun y : X.carrier × ℝ => ((B.cutPart Y).toPart y.1, y.2)) z₀ →
      (⟨g' z'.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) g' z'.1 z'.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) g' z'.1 z'.2.2.1, z'.2.2.2⟩ :
        Σ x : Sg.manifold.carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
      ⟨Sg.carry z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Sg.carry z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Sg.carry z.1 z.2.2.1, z.2.2.2⟩ := by
    intro z z' z₀ hz₀ hz hz'
    obtain ⟨hx, ht⟩ := B.outerStrands_mem g ν h hz₀
    have hint := he.isInteriorPoint_of_sq_lt (z := z.1) (by
      rw [← hz] at ht
      exact ht)
    rw [← hz] at hx hz'
    have h1 : e' z'.1 = ((B.cutPart Y).toPart (e z.1).1, (e z.1).2) := congrArg Sigma.fst hz'
    have hd := fun {v v' : EuclideanSpace ℝ (Fin (2 + 1))} hv =>
      CircleColumn.mfderiv_foldGlue_eq_carry (Y := Yn) (P := B.cutPart Y) (S := Sg) he hτ hfw hh
        hrest he' B.isOpen_outside hsrc hband hx hint h1 (v := v) (v' := v') hv
    have hcol : z'.2.2.2 = z.2.2.2 := congrArg (fun p => p.2.2.2) hz'
    rw [hcol]
    exact DGGPR.figurePoint_ext
      (CircleColumn.foldGlue_eq_carry he hfw hh hrest (hband _ hx) h1)
      (hd (congrArg (fun p : Σ y : Y.sheet.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) y ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) y × C => (p.2.1 : EuclideanSpace ℝ (Fin 2) × ℝ)) hz'))
      (hd (congrArg (fun p : Σ y : Y.sheet.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) y ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) y × C =>
          (p.2.2.1 : EuclideanSpace ℝ (Fin 2) × ℝ)) hz')) _
  have hval : ∀ u u', (e u).1 ∈ B.outside →
      e' u' = ((B.cutPart Y).toPart (e u).1, (e u).2) → g' u' = Sg.carry u := fun u u' hu hu' =>
    CircleColumn.foldGlue_eq_carry he hfw hh hrest (hband _ hu) hu'
  have hPX := SheetPart.matches_ofOpen B.outside B.isOpen_outside B.boundary_subset_outside
    B.bulkPt_mem_outside D
  have hPY := (Y.sheetPart hf).matches_restrict B.outside B.isOpen_outside
    B.boundary_subset_outside B.bulkPt_mem_outside hP
  refine Prod.ext (Subset.antisymm ?_ ?_) (Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨z', hz', rfl⟩, hout⟩
    change g' z'.1 ∉ tubeBall Sg 1 at hout
    rcases F'.strandFigure_cases h hPY (B.chart_mapsTo_cutPart Y) T'
      (hM'.subset (mem_image_of_mem _ hz')) with ⟨z₀, hz₀, hmove⟩ | ⟨htgt, hcase⟩
    · have hzX := F.movePoint_mem_strandFigure h hPX B.chart_mapsTo_outsidePart T hz₀
      rw [hid] at hzX
      obtain ⟨z, hz, hze⟩ := hM.superset hzX
      have heq := hbridge z z' z₀ hz₀ hze hmove.symm
      have hpt : g' z'.1 = Sg.carry z.1 := congrArg Sigma.fst heq
      have hxo : (e z.1).1 ∈ B.outside := by
        have := (B.outerStrands_mem g ν h hz₀).1
        rwa [← hze] at this
      refine ⟨⟨z, ⟨hz, ?_⟩, heq.symm⟩, hout⟩
      exact hball _ (hpt ▸ hout) (hin hxo _ rfl)
    · refine absurd ?_ hout
      rcases hcase with h0 | ⟨n, r, s, hs, hcurve⟩
      · exact hzeroY z'.1 htgt h0
      · rcases hinside n r s hs z'.1 hcurve.symm with hi | h0
        · exact hi
        · rw [hcurve] at h0
          exact hzeroY z'.1 htgt h0
  · rintro _ ⟨⟨z, ⟨hz, hzρ⟩, rfl⟩, hout⟩
    change Sg.carry z.1 ∉ tubeBall Sg 1 at hout
    rcases F.strandFigure_cases h hPX B.chart_mapsTo_outsidePart T
      (hM.subset (mem_image_of_mem _ hz)) with ⟨z₀, hz₀, hmove⟩ | ⟨htgt, hcase⟩
    · rw [hid] at hmove
      obtain ⟨z', hz', hze'⟩ := hM'.superset
        (F'.movePoint_mem_strandFigure h hPY (B.chart_mapsTo_cutPart Y) T' hz₀)
      have heq := hbridge z z' z₀ hz₀ hmove.symm hze'
      exact ⟨⟨z', hz', heq⟩, hout⟩
    · refine absurd ?_ hout
      rw [B.target_outsidePart] at htgt
      refine hzeroX z.1 htgt ?_ hzρ
      rcases hcase with h0 | ⟨n, r, s, hs, hcurve⟩
      · exact h0
      · show (e z.1).2 = 0
        rw [← show T.curve n r s = e z.1 from hcurve]
        exact hplanar n r s hs
  · rintro _ ⟨⟨w', hw', rfl⟩, hout⟩
    rcases F'.couponFigure_cases h hPY (B.chart_mapsTo_cutPart Y) T'
      (hMc'.subset (mem_image_of_mem _ hw')) with ⟨w₀, hw₀, hmove⟩ | hall
    · obtain ⟨w, hw, hwe⟩ := hMc.superset
        (F.mem_couponFigure_of_outer h hPX B.chart_mapsTo_outsidePart T hw₀)
      have hw1 : e ∘ w.1 = w₀.1 := congrArg Prod.fst hwe
      have hw2 : w.2 = w₀.2 := (congrArg Prod.snd hwe :)
      have hpt : Sg.carry ∘ w.1 = g' ∘ w'.1 := funext fun q => by
        refine (hval _ _ ?_ ?_).symm
        · rw [show e (w.1 q) = w₀.1 q from congrFun hw1 q]
          exact (B.outerCoupons_mem hw₀ q).1
        · rw [show e (w.1 q) = w₀.1 q from congrFun hw1 q]
          exact (congrFun (congrArg Prod.fst hmove) q).symm
      exact ⟨⟨w, hw, Prod.ext hpt (hw2.trans (congrArg Prod.snd hmove))⟩, hout⟩
    · exact absurd (hzeroY _ (hall ⟨(0, 0), by simp [unitSquare]⟩).1
        (hall ⟨(0, 0), by simp [unitSquare]⟩).2) (hout _)
  · rintro _ ⟨⟨w, hw, rfl⟩, hout⟩
    rcases F.couponFigure_cases h hPX B.chart_mapsTo_outsidePart T
      (hMc.subset (mem_image_of_mem _ hw)) with ⟨w₀, hw₀, hmove⟩ | hall
    · obtain ⟨w', hw', hwe'⟩ := hMc'.superset
        (F'.mem_couponFigure_of_outer h hPY (B.chart_mapsTo_cutPart Y) T' hw₀)
      have hw1 : w₀.1 = e ∘ w.1 := congrArg Prod.fst hmove
      have hpt : g' ∘ w'.1 = Sg.carry ∘ w.1 := funext fun q => by
        refine hval _ _ ?_ ?_
        · rw [show e (w.1 q) = w₀.1 q from (congrFun hw1 q).symm]
          exact (B.outerCoupons_mem hw₀ q).1
        · rw [show e (w.1 q) = w₀.1 q from (congrFun hw1 q).symm]
          exact congrFun (congrArg Prod.fst hwe') q
      exact ⟨⟨w', hw', Prod.ext hpt
        ((congrArg Prod.snd hwe').trans (congrArg Prod.snd hmove))⟩, hout⟩
    · have q₀ : unitSquare := ⟨(0, 0), by simp [unitSquare]⟩
      obtain ⟨h1, h2⟩ := hall q₀
      rw [B.target_outsidePart] at h1
      exact absurd (hzeroX _ h1 h2 (hcore w hw q₀)) (hout q₀)

end DefectTQFT.FRS

end

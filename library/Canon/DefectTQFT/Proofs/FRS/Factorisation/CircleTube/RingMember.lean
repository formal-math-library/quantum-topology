/-
The member of one colour in the new tube of the surgery along a circle that is cut.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.CoreColours
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.Pictures
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.TubeBall
import Canon.DGGPR.Proofs.ClosedInvariant.PartGraph

/-!
# The member of one colour in the tube

In the new tube the carried figure of the sheet, the bent arc and the core of one colour with its
lower coupons make the picture of the sheet and the coupon on the lower arc: the arc reaches the
two verticals where the carried figure leaves them off, and the loop of the core is the axis.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.ringMember_inside`: the member in the tube and outside it.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Real Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

open Net (Plane)

section Places

variable {R ρ : ℝ}

/-- The tangents of the arc past its middle. -/
theorem deriv_arcPlace_outside (hR : 0 < R) {x : ℝ} :
    (4 / 5 * R ≤ x → deriv (arcPlace R) x = (0, -1, 0)) ∧
      (x ≤ -(4 / 5 * R) → deriv (arcPlace R) x = (0, 1, 0)) := by
  have hd : DifferentiableAt ℝ (arcPlace R) x := (contDiff_arcPlace hR).differentiable (by simp) x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have h : HasDerivWithinAt (arcPlace R) (0, -1, 0) (Ici x) x :=
      (((hasDerivAt_const x (0 : ℝ)).prodMk ((hasDerivAt_neg x).prodMk (hasDerivAt_const x 0))
        ).hasDerivWithinAt).congr (fun y hy => (arcPlace_of_le hR (hx.trans hy)).1)
        (arcPlace_of_le hR hx).1
    exact (uniqueDiffWithinAt_Ici x).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt h
  · have h : HasDerivWithinAt (arcPlace R) (0, 1, 0) (Iic x) x :=
      (((hasDerivAt_const x π).prodMk ((hasDerivAt_id' x).prodMk (hasDerivAt_const x 0))
        ).hasDerivWithinAt).congr
        (fun y hy => (arcPlace_of_ge hR (le_trans (mem_Iic.1 hy) hx)).1)
        (arcPlace_of_ge hR hx).1
    exact (uniqueDiffWithinAt_Iic x).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt h

/-- The vertical of a window and its tangent. -/
theorem windowPlace_line (b : Bool) (c o t : ℝ) :
    windowPlace b c o !₂[0, t] = (capAngle b, -side b * (c * (t - o)), 0) ∧
      deriv (fun t => windowPlace b c o !₂[0, t]) t = (0, -side b * c, 0) := by
  have h : ∀ t : ℝ, windowPlace b c o !₂[0, t] = (capAngle b, -side b * (c * (t - o)), 0) :=
    fun t => by simp [windowPlace]
  refine ⟨h t, ?_⟩
  rw [funext h]
  exact ((hasDerivAt_const t _).prodMk ((((hasDerivAt_id' t).sub_const o).const_mul c).const_mul
    (-side b) |>.congr_deriv (by ring) |>.prodMk (hasDerivAt_const t 0))).deriv

/-- The two ends of the arc are those of the two verticals. -/
theorem windowLine_end_subset {C : Type u} [Category.{v} C] (A : C) {l : ℝ} (hl : 0 < l)
    (hR : 0 < R) (hRρ : 4 / 5 * R ≤ ρ) :
    (windowLine false l 3 {3 - ρ / l} A).1 ⊆ arcPoints R ρ A ∧
      (windowLine true 1 0 {ρ} A).1 ⊆ arcPoints R ρ A := by
  have hρ : 0 < ρ := (by positivity : (0 : ℝ) < 4 / 5 * R).trans_le hRρ
  constructor
  · rintro _ ⟨_, rfl, a, ha, b, hb, e, rfl⟩
    obtain ⟨h1, h2⟩ := windowPlace_line false l 3 (3 - ρ / l)
    obtain ⟨p1, p2⟩ := arcPlace_of_le hR hRρ
    refine ⟨ρ, ⟨by linarith, le_rfl⟩, a * l, mul_pos ha hl, b * ρ, mul_pos hb hρ, -(e * l), ?_⟩
    simp only [h1, h2, p1, p2, (deriv_arcPlace_outside hR).1 hRρ, windowFraming, capAngle, side,
      Bool.false_eq_true, if_false, mul_one, Prod.mk.injEq, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul, mul_zero, add_zero, zero_add, and_true, true_and]
    refine ⟨by field_simp; ring, by ring, by field_simp, by ring⟩
  · rintro _ ⟨t, ht, a, ha, b, hb, e, rfl⟩
    rw [mem_singleton_iff.1 ht]
    obtain ⟨h1, h2⟩ := windowPlace_line true 1 0 ρ
    obtain ⟨p1, p2⟩ := arcPlace_of_ge hR (neg_le_neg hRρ)
    refine ⟨-ρ, ⟨le_rfl, by linarith⟩, a, ha, b * ρ, mul_pos hb hρ, -e, ?_⟩
    simp only [h1, h2, p1, p2, (deriv_arcPlace_outside hR).2 (neg_le_neg hRρ), windowFraming,
      capAngle, side, if_true, mul_one, Prod.mk.injEq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      mul_zero, add_zero, zero_add, and_true, true_and]
    refine ⟨by ring, by ring, by field_simp, by ring⟩

/-- The bent arc stays near the core. -/
theorem norm_bendLine_le (hR : 0 < R) (hRρ : 4 / 5 * R ≤ ρ) {x : ℝ} (hx : |x| ≤ ρ) :
    ‖(⟨x, bendHeight R x⟩ : ℂ)‖ ≤ R + ρ := by
  have hn := norm_bendLine_of_le_abs hR (x := x)
  rcases le_or_gt |x| (4 / 5 * R) with h | h
  · have := (neg_arcPlace_snd_mem hR h).2
    simp only [arcPlace, neg_neg] at this
    linarith [abs_nonneg x]
  · rw [(hn h.le).2.2]
    linarith

/-- What the carried figure and the arc have on the windows. -/
theorem windows_union_arcPoints {C : Type u} [Category.{v} C] (A : C) {l : ℝ} (hl : 0 < l)
    (hR : 0 < R) (hRρ : 4 / 5 * R ≤ ρ) (hρl : ρ ≤ l) :
    {z ∈ (windowLoop false l 3 (⋃ i, apexInside i) A).1 ∪
        (windowLine false l 3 (Icc (1 + CapPiece.apexHeight 0) 3 ∪
          Ici (5 + CapPiece.apexHeight 1)) A).1 ∪
        (windowLine true 1 0 (Ici 0) A).1 | ρ < |z.1.2.1| ∨ z.1.2.2 ≠ 0} ∪ arcPoints R ρ A =
      (windowLoop false l 3 (⋃ i, apexInside i) A).1 ∪
        (windowLine false l 3 (Icc (1 + CapPiece.apexHeight 0) (3 - ρ / l) ∪
          Ici (5 + CapPiece.apexHeight 1)) A).1 ∪
        (windowLine true 1 0 (Ici ρ) A).1 ∪ arcPoints R ρ A := by
  obtain ⟨hend, hend'⟩ := windowLine_end_subset A hl hR hRρ
  have hρ : 0 < ρ := (by positivity : (0 : ℝ) < 4 / 5 * R).trans_le hRρ
  have hq : ρ / l ≤ 1 := (div_le_one hl).2 hρl
  have hh : 1 + CapPiece.apexHeight 0 ≤ 2 ∧ 5 ≤ 5 + CapPiece.apexHeight 1 := by
    norm_num [CapPiece.apexHeight]
  have habs : ∀ t, |-side false * (l * (t - 3))| = l * |t - 3| := fun t => by
    simp [side, abs_mul, abs_of_pos hl]
  have hfar : ∀ t, ρ < l * |t - 3| ↔ ρ / l < |t - 3| := fun t => (div_lt_iff₀' hl).symm
  ext z
  constructor
  · rintro (⟨(hz | hz) | hz, hcond⟩ | hz)
    · exact Or.inl (Or.inl (Or.inl hz))
    · obtain ⟨t, ht, h⟩ := hz
      refine Or.inl (Or.inl (Or.inr ⟨t, ?_, h⟩))
      obtain ⟨a, -, b, -, e, rfl⟩ := h
      simp only [(windowPlace_line false l 3 t).1, habs, hfar] at hcond
      rcases ht with ht | ht
      · refine Or.inl ⟨ht.1, ?_⟩
        have hd := hcond.resolve_right fun h => h rfl
        rw [abs_of_nonpos (by linarith [ht.2])] at hd
        linarith
      · exact Or.inr ht
    · obtain ⟨t, ht, h⟩ := hz
      refine Or.inl (Or.inr ⟨t, ?_, h⟩)
      obtain ⟨a, -, b, -, e, rfl⟩ := h
      simp only [(windowPlace_line true 1 0 t).1] at hcond
      have hd := hcond.resolve_right fun h => h rfl
      simp [side, abs_of_nonneg (mem_Ici.1 ht)] at hd
      exact hd.le
    · exact Or.inr hz
  · rintro (((hz | hz) | hz) | hz)
    · refine Or.inl ⟨Or.inl (Or.inl hz), Or.inr ?_⟩
      have key : ∀ t, CapPiece.loop t ∉ ⋃ i, apexInside i →
          (windowPlace false l 3 (CapPiece.loop t)).2.2 ≠ 0 := fun t ht h => by
        have hc : cos t = 0 := by simpa [windowPlace, hl.ne'] using h
        have hs : sin t = 1 ∨ sin t = -1 := by
          have := sin_sq_add_cos_sq t
          rw [hc, zero_pow two_ne_zero, add_zero] at this
          exact sq_eq_one_iff.1 this
        have hmid : ∀ i, CapPiece.loop t = CapPiece.place i → False := fun i he =>
          ht (mem_iUnion.2 ⟨i, ((1 / 2 : ℝ), (1 / 2 : ℝ)), ⟨by norm_num, by norm_num⟩, by
            rw [he]
            ext k
            fin_cases k <;> simp [affineSquare, apexCorner, apexBase, apexSide]⟩)
        rcases hs with hs | hs
        · refine hmid 1 ?_
          ext k
          fin_cases k <;> simp [CapPiece.loop, CapPiece.place, hc, hs]
          all_goals norm_num
        · refine hmid 0 ?_
          ext k
          fin_cases k <;> simp [CapPiece.loop, CapPiece.place, hc, hs]
          all_goals norm_num
      rcases hz with ⟨t, ⟨ht, -⟩, a, -, b, -, e, rfl⟩ | ⟨t, ⟨ht, -⟩, a, -, b, -, e, rfl⟩ <;>
      exact key t ht
    · obtain ⟨t, ht, h⟩ := hz
      rcases eq_or_ne t (3 - ρ / l) with rfl | hne
      · exact Or.inr (hend ⟨_, rfl, h⟩)
      refine Or.inl ⟨Or.inl (Or.inr ⟨t, ht.imp_left fun h => ⟨h.1, h.2.trans
        (by linarith [div_pos hρ hl])⟩, h⟩), Or.inl ?_⟩
      obtain ⟨a, -, b, -, e, rfl⟩ := h
      simp only [(windowPlace_line false l 3 t).1, habs, hfar]
      rcases ht with ht | ht
      · rw [abs_of_nonpos (by linarith [ht.2, div_pos hρ hl])]
        linarith [lt_of_le_of_ne ht.2 hne]
      · rw [abs_of_nonneg (by linarith [mem_Ici.1 ht, hh.2])]
        linarith [mem_Ici.1 ht, hh.2]
    · obtain ⟨t, ht, h⟩ := hz
      rcases eq_or_ne t ρ with rfl | hne
      · exact Or.inr (hend' ⟨_, rfl, h⟩)
      refine Or.inl ⟨Or.inr ⟨t, hρ.le.trans ht, h⟩, Or.inl ?_⟩
      obtain ⟨a, -, b, -, e, rfl⟩ := h
      simp only [(windowPlace_line true 1 0 t).1]
      simpa [side, abs_of_nonneg (hρ.le.trans ht)] using lt_of_le_of_ne (mem_Ici.1 ht) hne.symm
    · exact Or.inr hz

/-- Off an open interval shorter than a turn the angles are those of the rest of the turn. -/
theorem compl_image_angle_Ioo {top b : ℝ} (h : top < b) (h' : b ≤ top + 2 * π) (c : ℝ) :
    ((fun u : ℝ => ((u - c : ℝ) : Real.Angle)) '' Ioo top b)ᶜ =
      (fun u : ℝ => ((u - c : ℝ) : Real.Angle)) '' Icc (b - 2 * π) top := by
  ext θ
  constructor
  · intro hθ
    induction θ using Real.Angle.induction_on with | _ x =>
    set u := toIcoMod Real.two_pi_pos (b - 2 * π) (x + c)
    have hu := toIcoMod_mem_Ico Real.two_pi_pos (b - 2 * π) (x + c)
    have he : ((u - c : ℝ) : Real.Angle) = x := by
      refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.2
        ⟨-toIcoDiv Real.two_pi_pos (b - 2 * π) (x + c), ?_⟩
      simp only [u, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
      push_cast
      ring
    by_cases hut : u ≤ top
    · exact ⟨u, ⟨hu.1, hut⟩, he⟩
    · exact absurd ⟨u, ⟨not_le.1 hut, by linarith [hu.2]⟩, he⟩ hθ
  · rintro ⟨u, hu, rfl⟩ ⟨u', hu', he⟩
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 he
    have h1 : (0 : ℝ) < n := by nlinarith [Real.two_pi_pos, hu.2, hu'.1]
    have h2 : (n : ℝ) < 1 := by nlinarith [Real.two_pi_pos, hu.1, hu'.2]
    norm_cast at h1 h2
    omega

end Places

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] (A : C) [FrobeniusObj A] {S : DecoratedSurface C}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface S.surface}
  {τ : Circle × ℂ → W.carrier} (Sg : RT.TubeSurgery W τ)

omit [Preadditive C] [MonoidalCategory C] [RigidCategory C] in
/-- An arc of the loop at the core is the axis of the tube. -/
theorem loopArc_tubeLoop {R : ℝ} (hR : 0 < R) (x : C) (b : Bool) (I : Set ℝ) :
    RT.loopArc (Sg.tubeLoop R (π / 4)) (x, b)
        ((fun u : ℝ => ((u - π / 4 : ℝ) : Real.Angle)) '' I) =
      (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg)
        (curveFigureOn I (fun t => (t, 0, 0)) (fun _ => (0, 0, -1)) (outward b) x)).1 := by
  let L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((-(R • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
      (-(R • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
  have hv : ∀ u : ℝ, ∀ v, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Sg.tubeLoop R (π / 4))
      (u - π / 4, 0, 0) v : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePlace Sg) (u, 0, 0) (L v) := fun u v => by
    have hd : HasFDerivAt (fun p => L p + ((π / 4 : ℝ), (0 : ℝ), (0 : ℝ))) L (u - π / 4, 0, 0) :=
      L.hasFDerivAt.add_const _
    rw [show Sg.tubeLoop R (π / 4) =
        tubePlace Sg ∘ fun p => L p + ((π / 4 : ℝ), (0 : ℝ), (0 : ℝ)) from
      funext fun p => by simp [RT.TubeSurgery.tubeLoop, tubePlace, L],
      mfderiv_comp (u - π / 4, ((0 : ℝ), (0 : ℝ))) (mdifferentiable_tubePlace Sg _)
        hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.fderiv,
      show L ((u - π / 4, (0 : ℝ), (0 : ℝ)) : ℝ × ℝ × ℝ) + (π / 4, 0, 0) = (u, 0, 0) by simp [L]]
    rfl
  have hpt : ∀ u : ℝ, Sg.tubeLoop R (π / 4) (u - π / 4, 0, 0) = tubePlace Sg (u, 0, 0) :=
    fun u => by simp [RT.TubeSurgery.tubeLoop, tubePlace]
  have hder : ∀ t : ℝ, deriv (fun t : ℝ => ((t, 0, 0) : ℝ × ℝ × ℝ)) t = (1, 0, 0) := fun t =>
    ((hasDerivAt_id' t).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk
      (hasDerivAt_const t (0 : ℝ)))).deriv
  have hLt : L ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = (1, 0, 0) := by simp [L]
  have hLn : L ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = R • ((0 : ℝ), (0 : ℝ), (-1 : ℝ)) := by simp [L]
  let M : ℝ → ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) := fun u =>
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePlace Sg) (u, 0, 0)
  have hvec : ∀ u, RT.loopTangent (Sg.tubeLoop R (π / 4)) (u - π / 4) = M u (1, 0, 0) ∧
      RT.loopNormal (Sg.tubeLoop R (π / 4)) (u - π / 4) = R • M u (0, 0, -1) := fun u =>
    ⟨(hv u _).trans (congrArg (M u) hLt),
      (hv u _).trans ((congrArg (M u) hLn).trans (map_smul (M u) _ _))⟩
  ext z
  rw [show (fun u : ℝ => ((u - π / 4 : ℝ) : Real.Angle)) '' I =
      (fun t : ℝ => (t : Real.Angle)) '' ((· - π / 4) '' I) from (image_image ..).symm,
    (Sg.isLoopCoords_tubeLoop hR _).mem_loopArc_image_iff]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, a, ha, y, hy, w, rfl⟩
    refine ⟨_, ⟨u, hu, a, ha, y * R, mul_pos hy hR, w, rfl⟩, ?_⟩
    obtain ⟨ht, hn⟩ := hvec u
    rw [ht, hn, hder]
    exact figurePoint_ext (hpt u).symm (map_smul (M u) _ _)
      ((map_add (M u) _ _).trans (congrArg₂ (· + ·)
        ((map_smul (M u) _ _).trans (mul_smul _ _ _)) (map_smul (M u) _ _))) _
  · rintro ⟨_, ⟨u, hu, a, ha, y, hy, w, rfl⟩, rfl⟩
    refine ⟨u - π / 4, mem_image_of_mem _ hu, a, ha, y / R, div_pos hy hR, w, ?_⟩
    obtain ⟨ht, hn⟩ := hvec u
    rw [ht, hn, hder]
    refine figurePoint_ext (hpt u).symm (map_smul (M u) _ _)
      ((map_add (M u) _ _).trans (congrArg₂ (· + ·) ?_ (map_smul (M u) _ _))) _
    exact (map_smul (M u) _ _).trans (by rw [smul_smul, div_mul_cancel₀ _ hR.ne'])

/-- **The member of one colour in the tube.**  The carried part, the bent arc and the core of one
colour are there the picture of the sheet and the coupon on the lower arc, and elsewhere the
member is the carried part. -/
theorem ringMember_inside {x y : C} (e : y ≅ (xᘁ : C)) (d : k) {l R ρ s δ w top bot : ℝ}
    (hl : 0 < l) (hl' : l ≤ 1 / 32) (hR : 0 < R) (hRρ : 4 / 5 * R ≤ ρ) (hρl : ρ ≤ l)
    (hs : s ∈ Ioo (0 : ℝ) (1 / 4)) (hδ : δ ∈ Ioo (0 : ℝ) 1) (hw : 0 < w) (hw' : w ≤ 1)
    (htop : π < top) (hbot : top < bot) (hbot' : bot < 3 * π / 2 - π * s / 2)
    (F : BordismFigure C Sg.manifold.carrier)
    (hX : F.part (tubeBall Sg 1) =
      BordismFigure.part (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg)
        (({z ∈ (windowLoop false l 3 (⋃ i, apexInside i) A).1 ∪
            (windowLine false l 3 (Icc (1 + CapPiece.apexHeight 0) 3 ∪
              Ici (5 + CapPiece.apexHeight 1)) A).1 ∪
            (windowLine true 1 0 (Ici 0) A).1 | ρ < |z.1.2.1| ∨ z.1.2.2 ≠ 0},
          range (siteCoupon A false l 3)) : Figure C)) (tubeBall Sg 1)) :
    let G := F ⊔ (pushPoint (tubePlace Sg) '' arcPoints R ρ A, ∅) ⊔
      lowerFigure Sg R e d s δ w top bot
    G.part (tubeBall Sg 1) =
      BordismFigure.part (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg)
        (ringPicture A e.hom l R ρ s w top bot ⊔
          ((∅, {((fun q : unitSquare => ((3 * π / 2 - π * (s * (2 * (q : ℝ × ℝ).2 - 1)) / 2,
              δ * ((q : ℝ × ℝ).1 - 1 / 2) / 16, 0) : ℝ × ℝ × ℝ)),
            Arrow.mk (d⁻¹ • e.inv))}) : Figure C))) (tubeBall Sg 1) ∧
    G.part (tubeBall Sg 1)ᶜ = F.part (tubeBall Sg 1)ᶜ := by
  intro G
  set B := tubeBall Sg 1
  set arc : BordismFigure C Sg.manifold.carrier :=
    (pushPoint (tubePlace Sg) '' arcPoints R ρ A, ∅)
  set low := lowerFigure Sg R e d s δ w top bot
  -- arc and core are within the tube
  have hcore : ∀ z ∈ low.1, z.1 ∈ B := by
    rintro z (⟨θ, -, a, -, b, -, c, rfl⟩ | ⟨θ, -, a, -, b, -, c, rfl⟩) <;>
    exact newTube_mem_tubeBall_iff.2 (by simp [show (⟨0, 0⟩ : ℂ) = 0 from rfl])
  have hcoupon : ∀ z ∈ low.2, ∀ q, z.1 q ∈ B := by
    rintro z (⟨-, hz⟩ | ⟨-, hz⟩) q <;> obtain ⟨q', hq'⟩ := hz.range_eq.le (mem_range_self q) <;>
    rw [← hq'] <;> refine newTube_mem_tubeBall_iff.2 ?_ <;>
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le] <;> constructor <;>
    nlinarith [q'.2.1.1, q'.2.1.2, hδ.1, hδ.2]
  have harc : ∀ z ∈ arc.1, z.1 ∈ B := by
    rintro _ ⟨_, ⟨x, hx, a, -, b, -, c, rfl⟩, rfl⟩
    refine newTube_mem_tubeBall_iff.2 ?_
    have hn := norm_bendLine_le hR hRρ (abs_le.2 hx)
    show ‖(⟨-‖(⟨x, bendHeight R x⟩ : ℂ)‖, 0⟩ : ℂ)‖ ≤ 1
    rw [show (⟨-‖(⟨x, bendHeight R x⟩ : ℂ)‖, 0⟩ : ℂ) =
      ((-‖(⟨x, bendHeight R x⟩ : ℂ)‖ : ℝ) : ℂ) from rfl, Complex.norm_real, norm_neg, norm_norm]
    linarith
  refine ⟨?_, ?_⟩
  swap
  · rw [BordismFigure.part_sup, BordismFigure.part_sup,
      BordismFigure.part_eq_bot (T := arc) (fun z hz => not_not.2 (harc z hz)) (by simp [arc]),
      BordismFigure.part_eq_bot (T := low) (fun z hz => not_not.2 (hcore z hz))
        (fun z hz q => not_not.2 (hcoupon z hz q)), sup_bot_eq, sup_bot_eq]
  rw [BordismFigure.part_sup, BordismFigure.part_sup, hX, ← BordismFigure.part_sup,
    ← BordismFigure.part_sup]
  refine congrArg (BordismFigure.part · B) (Prod.ext ?_ ?_)
  · -- the points
    have hlow : low.1 =
        (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg)
          (curveFigureOn (Icc (-(π / 2) + π * s / 2) top) (fun t => (t, 0, 0))
            (fun _ => (0, 0, -1)) 1 x)).1 ∪
        (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg)
          (curveFigureOn (Icc bot (3 * π / 2 - π * s / 2)) (fun t => (t, 0, 0))
            (fun _ => (0, 0, -1)) (-1) y)).1 := by
      have h1 := loopArc_tubeLoop Sg hR x true (Icc (3 * π / 2 + π * s / 2 - 2 * π) top)
      have h2 := loopArc_tubeLoop Sg hR y false (Icc bot (3 * π / 2 - π * s / 2))
      rw [show 3 * π / 2 + π * s / 2 - 2 * π = -(π / 2) + π * s / 2 by ring] at h1
      rw [show low.1 = _ ∪ _ from rfl, compl_image_angle_Ioo (by nlinarith [pi_pos, hs.1])
        (by nlinarith [pi_pos, hs.2]), show 3 * π / 2 + π * s / 2 - 2 * π =
          -(π / 2) + π * s / 2 by ring, h1, h2]
      simp [outward]
    show pushPoint (tubePlace Sg) '' _ ∪ pushPoint (tubePlace Sg) '' arcPoints R ρ A ∪ low.1 =
      pushPoint (tubePlace Sg) '' _
    rw [hlow, ← image_union, windows_union_arcPoints A hl hR hRρ hρl]
    simp only [ringPicture, Figure.image, Prod.fst_sup, sup_eq_union, image_union, union_empty,
      union_assoc]
    rfl
  · -- the coupons
    have hcast : ∀ p : ℝ × ℝ, Sg.newTube (Circle.exp p.1, (p.2 : ℂ)) =
        tubePlace Sg (p.1, p.2, 0) := fun p => rfl
    ext z
    constructor
    · rintro ((⟨w₀, hw₀, h⟩ | h) | ⟨h, h'⟩ | ⟨h, h'⟩)
      · exact ⟨w₀, Or.inl (Or.inr (Or.inl hw₀)), h⟩
      · exact absurd h (notMem_empty _)
      · exact ⟨_, Or.inr rfl, h, h'⟩
      · exact ⟨_, Or.inl (Or.inr (Or.inr rfl)), h, h'⟩
    · rintro ⟨w₀, (hw₀ | hw₀ | hw₀) | hw₀, h⟩
      · rcases hw₀ with ((((((h' | h') | h') | h') | h') | h') | h') <;> exact h'.elim
      · exact Or.inl (Or.inl ⟨w₀, hw₀, h⟩)
      · obtain rfl := hw₀
        exact Or.inr (Or.inr h)
      · obtain rfl := hw₀
        exact Or.inr (Or.inl h)

end DefectTQFT.FRS

end

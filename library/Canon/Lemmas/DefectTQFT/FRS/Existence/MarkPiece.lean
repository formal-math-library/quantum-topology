/-
Pieces at the boundary insertions of a world sheet.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.BoundaryStar
import Canon.Lemmas.DefectTQFT.FRS.Existence.FreeStarts
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk

/-!
# Pieces at boundary insertions

In the coordinates of a collar at a boundary insertion the square of the boundary field is tilted,
so that the line of the collar over the insertion meets its bottom; the two rays along the
boundary cross its top and its bottom, forwards and backwards, and carry the modules of the two
segments.  The leg along the collar line may be framed so as to make a half twist.

## Main results

* `DefectTQFT.FRS.exists_side_label`: the labels on the two sides.
* `DefectTQFT.FRS.BoundaryFrame.exists_halfTwist`: the framing with a half twist.
* `DefectTQFT.FRS.exists_piece_mark`: the pieces.
-/

open CategoryTheory MonoidalCategory Set Metric Filter Manifold
open RibbonGraphB (level outward unitSquare)
open scoped ContDiff Manifold Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane dir polar)

/-- A plane curve with the derivatives of its coordinates. -/
theorem hasDerivWithinAt_pair {f g : ℝ → ℝ} {a b t : ℝ} {S : Set ℝ}
    (hf : HasDerivWithinAt f a S t) (hg : HasDerivWithinAt g b S t) :
    HasDerivWithinAt (fun x => (!₂[f x, g x] : Plane)) !₂[a, b] S t := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  intro i
  fin_cases i
  · refine hf.hasFDerivWithinAt.congr_fderiv ?_
    ext
    simp
  · refine hg.hasFDerivWithinAt.congr_fderiv ?_
    ext
    simp

theorem continuous_linePlace : Continuous fun x : ℝ => (!₂[0, x] : Plane) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)

section Frame

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {c : BoundaryCollar X} {o : Manifold.Orientation (𝓡∂ 2) X} {q : X}

theorem isBoundaryPositive_of_eq {x y : X} (h : x = y) (v : Plane) :
    IsBoundaryPositive o x v → IsBoundaryPositive o y v := by
  subst h
  exact id

namespace BoundaryFrame

variable (F : BoundaryFrame c o q)

theorem line_mem_strip {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 2) :
    (!₂[t, F.disc.centre 1] : Plane) ∈ strip F.disc :=
  ⟨by simpa using ht, by simp [F.disc.radius_pos]⟩

theorem symm_centre : F.disc.coord.symm !₂[0, F.disc.centre 1] = q := by
  rw [← F.centre_eq]
  exact F.centrePt_eq

/-- The vectors of the drawing at the centre in the preferred chart: those along the line of
depth `0` are along the boundary, the one of growing depth is inwards. -/
theorem exists_coord_deriv [T2Space X] : ∃ D : Plane →L[ℝ] Plane,
    D = drawDeriv F.disc.coord.symm (strip F.disc) !₂[0, F.disc.centre 1] ∧
    HasFDerivWithinAt (extChartAt (𝓡∂ 2) q ∘ F.disc.coord.symm) D (strip F.disc)
      !₂[0, F.disc.centre 1] ∧
    ∃ m > (0 : ℝ), ∀ a, D a 0 = m * a 0 := by
  set u := F.disc.centre 1 with hu
  set Φ := F.disc.coord.symm with hΦ
  have hz₀ := F.line_mem_strip (t := 0) ⟨le_rfl, two_pos⟩
  set D : Plane →L[ℝ] Plane := drawDeriv Φ (strip F.disc) !₂[0, u] with hD
  have hE : HasFDerivWithinAt (extChartAt (𝓡∂ 2) q ∘ Φ) D (strip F.disc) !₂[0, u] := by
    have h := (F.drawing.hasMFDerivWithinAt hz₀).2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, Function.comp_id, preimage_id, modelWithCornersSelf_coe, range_id,
      inter_univ, id_eq] at h
    rwa [← hΦ, F.symm_centre] at h
  have hline : D !₂[0, 1] 0 = 0 := by
    set S := Ioo (u - F.disc.radius) (u + F.disc.radius) with hS
    have hu' : u ∈ S := ⟨by linarith [F.disc.radius_pos], by linarith [F.disc.radius_pos]⟩
    have hmaps : MapsTo (fun x => (!₂[(0 : ℝ), x] : Plane)) S (strip F.disc) := fun x hx =>
      ⟨⟨le_rfl, two_pos⟩, hx⟩
    have hd := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).hasFDerivAt.comp_hasDerivWithinAt u
      (hE.comp_hasDerivWithinAt u (hasDerivWithinAt_pair (hasDerivWithinAt_const u S (0 : ℝ))
        (hasDerivWithinAt_id u S)) hmaps)
    have hev : ∀ᶠ x in 𝓝[S] u, Φ !₂[0, x] ∈ (chartAt (EuclideanHalfSpace 2) q).source := by
      refine (ContinuousWithinAt.comp (f := fun x => (!₂[0, x] : Plane)) (x := u)
        (F.drawing.smooth.continuousOn _ hz₀) continuous_linePlace.continuousWithinAt hmaps)
        ((chartAt (EuclideanHalfSpace 2) q).open_source.mem_nhds ?_)
      show Φ !₂[0, u] ∈ _
      rw [F.symm_centre]
      exact mem_chart_source _ q
    have h0 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (D !₂[0, 1] 0) S u := by
      have hz : ∀ x ∈ S, Φ !₂[0, x] ∈ (chartAt (EuclideanHalfSpace 2) q).source →
          (extChartAt (𝓡∂ 2) q) (Φ !₂[0, x]) 0 = 0 := fun x hx hsrc => by
        refine (Net.isBoundaryPoint_iff_zero (chartAt (EuclideanHalfSpace 2) q) hsrc).1
          ((c.isCollar.1.eq_zero_iff _).1 ?_)
        exact F.depth_eq 0 ⟨le_rfl, two_pos⟩ x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      refine hd.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hev, self_mem_nhdsWithin] with x h1 h2 using (hz x h2 h1).symm
      · exact (hz u hu' (by rw [F.symm_centre]; exact mem_chart_source _ q)).symm
    exact ((isOpen_Ioo.uniqueDiffWithinAt hu').eq_deriv S h0
      (hasDerivWithinAt_const u S (0 : ℝ)))
  refine ⟨D, rfl, hE, D !₂[1, 0] 0, ?_, ?_⟩
  · have hne : D !₂[1, 0] 0 ≠ 0 := fun h => by
      obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1
        (F.drawing.injective_drawDeriv hz₀) !₂[1, 0]
      have h1 : D a 0 = a 0 * D !₂[1, 0] 0 + a 1 * D !₂[0, 1] 0 := by
        conv_lhs => rw [show a = a 0 • !₂[1, 0] + a 1 • !₂[0, 1] by
          ext i; fin_cases i <;> simp]
        rw [map_add, map_smul, map_smul]
        simp
      rw [h, hline, mul_zero, mul_zero, add_zero] at h1
      have h2 : D a 0 = 1 := by rw [show D a = !₂[1, 0] from ha]; simp
      linarith
    refine lt_of_le_of_ne ?_ hne.symm
    have hmaps : MapsTo (fun t => (!₂[t, u] : Plane)) (Ico 0 2) (strip F.disc) := fun t ht =>
      F.line_mem_strip ht
    have hd := hasDerivWithinAt_iff_tendsto_slope.1
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).hasFDerivAt.comp_hasDerivWithinAt 0
        (hE.comp_hasDerivWithinAt 0 (hasDerivWithinAt_pair (hasDerivWithinAt_id 0 (Ico 0 2))
          (hasDerivWithinAt_const 0 (Ico (0 : ℝ) 2) u)) hmaps))
    have hnb : (𝓝[Ico (0 : ℝ) 2 \ {0}] (0 : ℝ)).NeBot := by
      rw [Ico_sdiff_left]
      exact left_nhdsWithin_Ioo_neBot two_pos
    refine ge_of_tendsto hd (eventually_nhdsWithin_of_forall fun t ht => ?_)
    have ht0 : 0 < t := ht.1.1.lt_of_ne fun e => ht.2 e.symm
    have h00 : (extChartAt (𝓡∂ 2) q) (Φ !₂[0, u]) 0 = 0 := by
      rw [F.symm_centre]
      exact (Net.isBoundaryPoint_iff_zero (chartAt (EuclideanHalfSpace 2) q)
        (mem_chart_source _ q)).1 (by
          rw [← F.symm_centre]
          exact (c.isCollar.1.eq_zero_iff _).1
            (F.depth_eq 0 ⟨le_rfl, two_pos⟩ u (by simp [← hu, F.disc.radius_pos.le])))
    rw [slope_def_field]
    refine div_nonneg ?_ (by linarith)
    show 0 ≤ (extChartAt (𝓡∂ 2) q) (Φ !₂[t, u]) 0 - (extChartAt (𝓡∂ 2) q) (Φ !₂[0, u]) 0
    rw [h00, sub_zero]
    exact (chartAt (EuclideanHalfSpace 2) q (Φ !₂[t, u])).2
  · intro a
    conv_lhs => rw [show a = a 0 • !₂[1, 0] + a 1 • !₂[0, 1] by
      ext i; fin_cases i <;> simp]
    rw [map_add, map_smul, map_smul]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hline]
    ring

/-- Backwards along the line of depth `0` is positive for the boundary. -/
theorem isBoundaryPositive_back [T2Space X] : IsBoundaryPositive o q
    (drawDeriv F.disc.coord.symm (strip F.disc) !₂[0, F.disc.centre 1] !₂[0, -F.sign] : Plane) := by
  obtain ⟨D, rfl, -, m, hm, hD⟩ := F.exists_coord_deriv
  refine isBoundaryPositive_of_eq F.symm_centre _ ⟨?_, fun n hn => ?_⟩
  · exact (hD _).trans (by simp)
  · have hz₀ := F.line_mem_strip (t := 0) ⟨le_rfl, two_pos⟩
    obtain ⟨a, rfl⟩ := (LinearMap.injective_iff_surjective
      (f := (drawDeriv F.disc.coord.symm (strip F.disc) !₂[0, F.disc.centre 1]).toLinearMap)).1
      (F.drawing.injective_drawDeriv hz₀) n
    have ha : 0 < a 0 := (mul_pos_iff_of_pos_left hm).1 ((hD a).symm.trans_gt hn)
    refine (F.positive _ hz₀ _ _).2 ?_
    simp only [area, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
    nlinarith [F.sign_mul_self]

end BoundaryFrame

end Frame

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

omit [RightRigidCategory C] in
/-- **The labels on the two sides** of a boundary insertion in the coordinates of a collar: the
source backwards, the target forwards. -/
theorem exists_side_label {c : BoundaryCollar X.carrier} (b : X.Bdry)
    (F : BoundaryFrame c X.orientation (X.bdryPt b)) :
    ∃ ε > (0 : ℝ), ∀ ρ ∈ Ioc 0 ε, ∀ y : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt),
      (y.1 = F.disc.coord.symm !₂[0, F.disc.centre 1 - ρ * F.sign] →
        X.segmentLabel y = X.bdrySource b) ∧
      (y.1 = F.disc.coord.symm !₂[0, F.disc.centre 1 + ρ * F.sign] →
        X.segmentLabel y = X.bdryTarget b) := by
  set u := F.disc.centre 1 with hu
  set Φ := F.disc.coord.symm with hΦ
  obtain ⟨O, hO, hlab⟩ := X.segmentLabel_near b _ F.isBoundaryPositive_back
  obtain ⟨D, hDeq, hE, m, hm, hD0⟩ := F.exists_coord_deriv
  have hz₀ := F.line_mem_strip (t := 0) ⟨le_rfl, two_pos⟩
  set w := D !₂[0, 1] 1 with hw
  have hw0 : w ≠ 0 := fun h => by
    have : D !₂[0, 1] = D 0 := by
      rw [map_zero]
      ext i
      fin_cases i
      · exact (hD0 _).trans (by simp)
      · exact h
    have := (hDeq ▸ F.drawing.injective_drawDeriv hz₀ : Function.Injective D) this
    simpa using congrArg (fun z : Plane => z 1) this
  have hv : D !₂[0, -F.sign] 1 = -F.sign * w := by
    rw [show (!₂[0, -F.sign] : Plane) = -F.sign • !₂[0, 1] by ext i; fin_cases i <;> simp,
      map_smul]
    rfl
  set S := Ioo (u - F.disc.radius) (u + F.disc.radius) with hS
  have hu' : u ∈ S := ⟨by linarith [F.disc.radius_pos], by linarith [F.disc.radius_pos]⟩
  have hmaps : MapsTo (fun x => (!₂[(0 : ℝ), x] : Plane)) S (strip F.disc) := fun x hx =>
    ⟨⟨le_rfl, two_pos⟩, hx⟩
  set g : ℝ → ℝ := fun x => extChartAt (𝓡∂ 2) (X.bdryPt b) (Φ !₂[0, x]) 1 with hg
  have hgd : HasDerivAt g w u := by
    have h1 := HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun x => (!₂[0, x] : Plane)) u hE
      (hasDerivWithinAt_pair (hasDerivWithinAt_const u S (0 : ℝ)) (hasDerivWithinAt_id u S)) hmaps
    exact ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).hasFDerivAt.comp_hasDerivWithinAt u
      h1).hasDerivAt (isOpen_Ioo.mem_nhds hu')
  have hgu : g u = extChartAt (𝓡∂ 2) (X.bdryPt b) (X.bdryPt b) 1 := by
    rw [hg]
    simp only [hΦ, hu, F.symm_centre]
  have hline : ContinuousWithinAt (fun x => Φ !₂[0, x]) S u :=
    ContinuousWithinAt.comp (f := fun x => (!₂[0, x] : Plane)) (x := u)
      (F.drawing.smooth.continuousOn _ hz₀) continuous_linePlace.continuousWithinAt hmaps
  have hOev : ∀ᶠ x in 𝓝 u, Φ !₂[0, x] ∈ O :=
    (hline.continuousAt (isOpen_Ioo.mem_nhds hu')).preimage_mem_nhds (by
      rwa [show Φ !₂[0, u] = X.bdryPt b from F.symm_centre])
  have hsl : ∀ᶠ x in 𝓝[≠] u, 0 < slope g u x * w :=
    ((hasDerivAt_iff_tendsto_slope.1 hgd).mul_const w).eventually_const_lt
      (mul_self_pos.2 hw0)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hOev.filter_mono nhdsWithin_le_nhds).and hsl)
  refine ⟨δ / 2, half_pos hδ, fun ρ hρ y => ?_⟩
  have key : ∀ e : ℝ, (e = 1 ∨ e = -1) → y.1 = Φ !₂[0, u + e * ρ * F.sign] →
      (0 < -e → X.segmentLabel y = X.bdrySource b) ∧
        (-e < 0 → X.segmentLabel y = X.bdryTarget b) := by
    intro e he hy
    set x := u + e * ρ * F.sign with hx
    have hxu : |x - u| = ρ := by
      rw [hx, add_sub_cancel_left, abs_mul, abs_mul, F.abs_sign, abs_of_pos hρ.1]
      rcases he with rfl | rfl <;> simp
    have hne : x ≠ u := fun h => hρ.1.ne' (by rw [← hxu, h, sub_self, abs_zero])
    obtain ⟨hxO, hxs⟩ := hball ⟨by rw [mem_ball, Real.dist_eq, hxu]; linarith [hρ.2], hne⟩
    obtain ⟨h1, h2⟩ := hlab y (hy ▸ hxO)
    have hval : (extChartAt (𝓡∂ 2) (X.bdryPt b) y.1 1 -
        extChartAt (𝓡∂ 2) (X.bdryPt b) (X.bdryPt b) 1) *
        tangentCoord (p := X.bdryPt b)
          (drawDeriv Φ (strip F.disc) !₂[0, u] !₂[0, -F.sign] : Plane) 1 =
        -e * (ρ * (slope g u x * w)) := by
      show _ * (drawDeriv Φ (strip F.disc) !₂[0, u] !₂[0, -F.sign] : Plane) 1 = _
      rw [← hDeq, hv, hy, ← hgu]
      show (g x - g u) * _ = _
      have hgx : e * ρ * F.sign * slope g u x = g x - g u := by
        rw [← smul_eq_mul, ← show x - u = e * ρ * F.sign from add_sub_cancel_left _ _,
          sub_smul_slope]
        rfl
      linear_combination F.sign * w * hgx - e * ρ * slope g u x * w * F.sign_mul_self
    rw [hval] at h1 h2
    exact ⟨fun h => h1 (mul_pos h (mul_pos hρ.1 hxs)),
      fun h => h2 (mul_neg_of_neg_of_pos h (mul_pos hρ.1 hxs))⟩
  exact ⟨fun h => (key (-1) (Or.inr rfl) (h.trans (by simp [sub_eq_add_neg]))).1 (by norm_num),
    fun h => (key 1 (Or.inl rfl) (h.trans (by simp))).2 (by norm_num)⟩

omit [RightRigidCategory C] in
/-- **A half twist** of a curve along the line of the collar over the centre of a frame. -/
theorem BoundaryFrame.exists_halfTwist {c : BoundaryCollar X.carrier} {q : X.carrier}
    (F : BoundaryFrame c X.orientation q) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 2) :
    ∃ ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ,
      Network.IsSmoothFraming
        (fun s => (F.disc.coord.symm !₂[s * a, F.disc.centre 1], (0 : ℝ))) ν ∧
      IsHalfTwist X.orientation
        (fun s => (F.disc.coord.symm !₂[s * a, F.disc.centre 1], (0 : ℝ))) ν ∧
      ν 1 = (0, 1) ∧ ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), (ν s).1 = 0 := by
  set u := F.disc.centre 1 with hu
  set Φ := F.disc.coord.symm with hΦ
  set U := strip F.disc with hU
  set γ : ℝ → Plane := fun s => !₂[s * a, u] with hγ
  set φ : ℝ → ℝ := fun s => π * Real.smoothTransition (3 * s - 1) with hφ
  set D : ℝ → Plane →L[ℝ] Plane := fun s => drawDeriv Φ U (γ s) with hD
  set ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun s =>
    (D s (Real.sin (φ s) • !₂[0, F.sign]), -Real.cos (φ s)) with hν
  have hγU : MapsTo γ (Icc 0 1) U := fun s hs =>
    F.line_mem_strip ⟨mul_nonneg hs.1 ha.1.le, by nlinarith [hs.2, ha.1, ha.2]⟩
  have hγd : ContDiff ℝ ∞ γ := by
    refine (contDiff_piLp 2).2 fun i => ?_
    fin_cases i <;> simp [hγ] <;> fun_prop
  have hφd : ContDiff ℝ ∞ φ :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have hφmem : ∀ s, φ s ∈ Icc 0 π := fun s =>
    ⟨mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg _),
      mul_le_of_le_one_right Real.pi_pos.le (Real.smoothTransition.le_one _)⟩
  have hφ0 : ∀ s ≤ (1 / 3 : ℝ), φ s = 0 := fun s hs => by
    simp [hφ, Real.smoothTransition.zero_of_nonpos (show 3 * s - 1 ≤ 0 by linarith)]
  have hvel : ∀ s ∈ Icc (0 : ℝ) 1,
      curveVelocity (fun s => (Φ (γ s), (0 : ℝ))) s = (D s !₂[a, 0], 0) := fun s hs => by
    have hd : derivWithin γ (Icc 0 1) s = !₂[a, 0] := by
      refine (hasDerivWithinAt_pair ?_ (hasDerivWithinAt_const s _ u)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one s hs)
      simpa using (hasDerivWithinAt_id s (Icc (0 : ℝ) 1)).mul_const a
    erw [curveVelocity_slice (f := Φ ∘ γ) hs ((F.drawing.smooth.comp hγd.contMDiff.contMDiffOn hγU
      s hs).mdifferentiableWithinAt (by simp))]
    refine Prod.ext ?_ rfl
    rw [← hd]
    exact F.drawing.mfderivWithin_comp hγd.contDiffOn hγU hs
  have hlean : ∃ s ∈ Ioo (0 : ℝ) 1, (ν s).1 ≠ 0 := by
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun h => ?_⟩
    have hpos : 0 < Real.sin (φ (1 / 2)) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos (Real.smoothTransition.pos_of_pos (by norm_num)))
      (mul_lt_of_lt_one_right Real.pi_pos (Real.smoothTransition.lt_one_of_lt_one (by norm_num)))
    have hD0 := F.drawing.injective_drawDeriv (hγU ⟨by norm_num, by norm_num⟩)
      (h.trans (map_zero (D (1 / 2))).symm)
    have h1 : Real.sin (φ (1 / 2)) * F.sign = 0 := congrArg (fun z : Plane => z 1) hD0
    rcases F.sign_eq with hs | hs <;> rw [hs] at h1 <;> linarith
  refine ⟨ν, ⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, fun s hs => ?_, hlean⟩, ?_, ?_⟩
  · set Ψ : Plane × ℝ → X.carrier × ℝ := fun p => (Φ p.1, p.2) with hΨ
    have huU : UniqueMDiffOn 𝓘(ℝ, Plane × ℝ) (U ×ˢ (univ : Set ℝ)) :=
      (F.drawing.uniqueDiffOn.prod uniqueDiffOn_univ).uniqueMDiffOn
    have hΨs : ContMDiffOn 𝓘(ℝ, Plane × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Ψ (U ×ˢ univ) :=
      (F.drawing.smooth.comp contDiff_fst.contMDiff.contMDiffOn fun p hp => hp.1).prodMk
        contDiff_snd.contMDiff.contMDiffOn
    have hsec : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane × ℝ).tangent ∞
        (fun s => (⟨(γ s, 0), (Real.sin (φ s) • !₂[0, F.sign], -Real.cos (φ s))⟩ :
          TangentBundle 𝓘(ℝ, Plane × ℝ) (Plane × ℝ))) (Icc 0 1) :=
      Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.2
        ⟨(hγd.prodMk contDiff_const).contMDiff.contMDiffOn,
          ((hφd.sin.smul contDiff_const).prodMk hφd.cos.neg).contMDiff.contMDiffOn⟩
    refine ((hΨs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) huU).comp hsec
      fun s hs => ⟨hγU hs, mem_univ _⟩).congr fun s hs => ?_
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show ν s = mfderivWithin 𝓘(ℝ, Plane × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Ψ (U ×ˢ univ) (γ s, 0)
      (Real.sin (φ s) • !₂[0, F.sign], -Real.cos (φ s))
    have hf : HasMFDerivWithinAt 𝓘(ℝ, Plane × ℝ) 𝓘(ℝ, Plane) (Prod.fst : Plane × ℝ → Plane)
        (U ×ˢ (univ : Set ℝ)) (γ s, (0 : ℝ)) (ContinuousLinearMap.fst ℝ Plane ℝ) :=
      (ContinuousLinearMap.fst ℝ Plane ℝ).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
    have hg : HasMFDerivWithinAt 𝓘(ℝ, Plane) (𝓡∂ 2) Φ U (Prod.fst (γ s, (0 : ℝ))) _ :=
      F.drawing.hasMFDerivWithinAt (hγU hs)
    have h1 := hg.comp (γ s, (0 : ℝ)) hf fun p hp => hp.1
    have h2 := ((ContinuousLinearMap.snd ℝ Plane ℝ).hasFDerivAt
      (x := (γ s, (0 : ℝ)))).hasMFDerivAt.hasMFDerivWithinAt (s := U ×ˢ (univ : Set ℝ))
    erw [(h1.prodMk h2).mfderivWithin (huU _ ⟨hγU hs, mem_univ _⟩)]
    rfl
  · intro s hs
    rw [hvel s hs, LinearIndependent.pair_iff]
    intro x y h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h1' : D s (x • !₂[a, 0] + y • (Real.sin (φ s) • !₂[0, F.sign])) = 0 := by
      rw [map_add, map_smul, map_smul]
      exact h1
    have h2' : y * Real.cos (φ s) = 0 := by simpa [hν] using h2
    have e := F.drawing.injective_drawDeriv (hγU hs) (h1'.trans (map_zero (D s)).symm)
    have e0 : x = 0 := by simpa [ha.1.ne'] using congrArg (fun z : Plane => z 0) e
    have e1 : y * (Real.sin (φ s) * F.sign) = 0 := by
      simpa using congrArg (fun z : Plane => z 1) e
    refine ⟨e0, by_contra fun hy => ?_⟩
    have hc := (mul_eq_zero.1 h2').resolve_left hy
    have hsn : Real.sin (φ s) = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left hy)).resolve_right
        fun h => by simpa [h] using F.sign_mul_self
    simpa [hc, hsn] using Real.sin_sq_add_cos_sq (φ s)
  · show D 0 _ = 0
    rw [hφ0 0 (by norm_num), Real.sin_zero, zero_smul, map_zero]
  · show -Real.cos _ < 0
    rw [hφ0 0 (by norm_num), Real.cos_zero]
    norm_num
  · rcases eq_or_ne (Real.sin (φ s)) 0 with h | h
    · left
      show D s _ = 0
      rw [h, zero_smul, map_zero]
    · right
      rw [hvel s (Ioo_subset_Icc_self hs)]
      refine (F.positive _ (hγU (Ioo_subset_Icc_self hs)) _ _).2 ?_
      have hp := (Real.sin_nonneg_of_mem_Icc (hφmem s)).lt_of_ne' h
      simp [area]
      have := mul_pos (mul_pos hp ha.1) (show 0 < F.sign * F.sign by rw [F.sign_mul_self]; norm_num)
      linarith
  · show (D 1 (Real.sin (φ 1) • !₂[0, F.sign]), -Real.cos (φ 1)) = _
    have h1 : φ 1 = π := by
      norm_num [hφ, Real.smoothTransition.one_of_one_le]
    rw [h1, Real.sin_pi, Real.cos_pi, zero_smul, map_zero, neg_neg]
  · filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds (show (0 : ℝ) < 1 / 3 by norm_num))]
      with s hs
    show D s _ = 0
    rw [hφ0 s hs, Real.sin_zero, zero_smul, map_zero]

omit [RightRigidCategory C] in
/-- **Pieces at boundary insertions.** -/
theorem exists_piece_mark (c : BoundaryCollar X.carrier) {G : Set X.carrier} (hG : Net.IsNet G)
    (b : X.Bdry) {W₀ : Net.Disc X.carrier} {t : ℝ} (hc : W₀.centrePt = X.bdryPt b)
    (hstar : Net.IsStar G W₀ ![fun _ => t, fun _ => t + π])
    {Nb : Set X.carrier} (hNb : Nb ∈ 𝓝 (X.bdryPt b)) :
    ∃ (W : Net.Disc X.carrier) (θ : Fin 2 → ℝ → ℝ)
      (P : Piece c G W.openPart ∅ (X.bdryPt b) W θ),
      W.centrePt = X.bdryPt b ∧ W.carrier ⊆ Nb ∧ Net.IsStar G W θ ∧
      (∀ j, W.rayCurve θ j (P.a j) ∈ (𝓡∂ 2).boundary X.carrier) ∧
      ∀ r, P.part.IsLeg b r →
        ¬ IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b) →
        ∃ ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ,
          Network.IsSmoothFraming (fun s => (P.part.core r s, 0)) ν ∧
          IsHalfTwist X.orientation (fun s => (P.part.core r s, 0)) ν ∧ ν 1 = (0, 1) ∧
          ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), (ν s).1 = 0 := by
  classical
  set q := X.bdryPt b with hq
  obtain ⟨F, hF⟩ := exists_boundaryFrame c X.orientation (X.bdryPt_boundary b) hNb
  obtain ⟨θ, r₀, hr₀, hr₀R, hθ⟩ := hstar.exists_star_in F.disc (F.centrePt_eq.trans hc.symm)
  obtain ⟨ε, hε, hlabel⟩ := exists_side_label b F
  set u := F.disc.centre 1 with hu
  set σ := F.sign with hσ
  set Φ := F.disc.coord.symm with hΦ
  set r := min r₀ ε with hr
  have hr0 : 0 < r := lt_min hr₀ hε
  have hrR : r ≤ F.disc.radius := (min_le_left _ _).trans hr₀R
  have hS := hθ r hr0 hrR (min_le_left _ _)
  set W := F.disc.shrink r hr0 hrR with hW
  obtain ⟨jF, hdF⟩ := hS.exists_boundary_ray hG.boundary_subset F.centre_zero F.sign_eq
  obtain ⟨jB, hdB⟩ := hS.exists_boundary_ray hG.boundary_subset F.centre_zero (w := -σ)
    (F.sign_eq.symm.imp (by rintro h; rw [hσ, h]; norm_num) (by rintro h; rw [hσ, h]))
  change ∀ ρ ∈ Icc 0 r, dir (θ jF ρ) = _ at hdF
  change ∀ ρ ∈ Icc 0 r, dir (θ jB ρ) = _ at hdB
  have hFB : jF ≠ jB := by
    rintro rfl
    have h0 := congrArg (fun z : Plane => z 1)
      ((hdF 0 (left_mem_Icc.2 hr0.le)).symm.trans (hdB 0 (left_mem_Icc.2 hr0.le)))
    rcases F.sign_eq with h | h <;> simp [hσ, h] at h0 <;> norm_num at h0
  have htwo : ∀ j, j = jF ∨ j = jB :=
    (show ∀ a b : Fin 2, a ≠ b → ∀ j, j = a ∨ j = b by decide) jF jB hFB
  set L := r / 6 with hL
  have hL0 : 0 < L := by positivity
  have hLr : (3 + 2 * (1 : ℝ)) * L < r := by rw [hL]; linarith
  have hLr' : L < r := by rw [hL]; linarith
  have hr12 : r ≤ 1 / 2 := hrR.trans F.radius_le
  have hL1 : L < 1 := by linarith
  set d : Fin 2 → ℝ := fun j => if j = jB then -σ else σ with hd
  set P : Fin 2 → ℝ → Plane := fun j => F.pushedRay (θ j) with hP
  have hPline : ∀ j, ∀ ρ ∈ Icc 0 r, P j ρ = !₂[1, u + ρ * d j] := fun j ρ hρ => by
    rcases htwo j with rfl | rfl
    · simpa [hd, hFB] using F.pushedRay_of_line (hdF ρ hρ)
    · simpa [hd] using F.pushedRay_of_line (hdB ρ hρ)
  have hheight : ∀ j, ∀ ρ ∈ Icc 0 r, F.height 1 (P j ρ) = if j = jB then -ρ else ρ :=
    fun j ρ hρ => by
      simp only [hPline j ρ hρ, BoundaryFrame.height, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_self, mul_zero, add_zero, hd]
      split_ifs
      · linear_combination -ρ * F.sign_mul_self
      · linear_combination ρ * F.sign_mul_self
  have habs : ∀ j, ∀ ρ ∈ Icc 0 r, |F.height 1 (P j ρ)| = ρ := fun j ρ hρ => by
    rw [hheight j ρ hρ]
    split_ifs <;> simp [abs_of_nonneg hρ.1]
  have hsq : ∀ j, ∀ ρ ∈ Icc 0 L, P j ρ ∈ F.square 1 L '' unitSquare := fun j ρ hρ => by
    have hρ' : ρ ∈ Icc 0 r := ⟨hρ.1, hρ.2.trans hLr'.le⟩
    refine (F.mem_square_iff hL0).2 ⟨?_, (habs j ρ hρ').trans_le hρ.2⟩
    simp [hPline j ρ hρ', hL0.le]
  have hray : ∀ j, ∀ ρ ∈ Icc 0 r, c.push (W.rayCurve θ j ρ) = Φ (P j ρ) := fun j ρ hρ =>
    F.push_rayCurve hS j hρ
  have hLI : L ∈ Icc 0 r := ⟨hL0.le, hLr'.le⟩
  have hrayB : ∀ j, W.rayCurve θ j L = Φ !₂[0, u + L * d j] := fun j => by
    show Φ (polar F.disc.centre L (θ j L)) = _
    congr 1
    ext i
    rcases htwo j with rfl | rfl
    · fin_cases i <;> simp [polar, hdF L hLI, F.centre_zero, hd, hFB, hu, hσ, -Net.dir_zero_apply]
    · fin_cases i <;> simp [polar, hdB L hLI, F.centre_zero, hd, hu, hσ, -Net.dir_zero_apply]
  have hdir0 : ∀ j, dir (θ j L) 0 = 0 := fun j => by
    rcases htwo j with rfl | rfl
    · simp [hdF L hLI, -Net.dir_zero_apply]
    · simp [hdB L hLI, -Net.dir_zero_apply]
  have hbd : ∀ j, W.rayCurve θ j L ∈ (𝓡∂ 2).boundary X.carrier := fun j => by
    rw [F.rayCurve_mem_boundary_iff hS j hLI, hdir0, mul_zero]
  -- the part
  set kd : CouponKind X := .boundaryField b with hkd
  set out : Fin 2 → Bool := fun j => decide (j ≠ jB) with houtdef
  set col : Fin 2 → C := fun j =>
    if j = jB then (X.bdrySource b).X else (X.bdryTarget b).X with hcol
  have hstrip : ∀ j, ∀ ρ ∈ Icc 0 L, P j ρ ∈ strip F.disc := fun j ρ hρ => by
    obtain ⟨p, hp, he⟩ := hsq j ρ hρ
    exact he ▸ F.square_mem_strip zero_le_one hL0 hLr hrR hp
  set leg : ℝ → Plane := fun s => !₂[s * (1 - L), u] with hleg
  have hlegc : ContDiff ℝ ∞ leg := by
    refine (contDiff_piLp 2).2 fun i => ?_
    fin_cases i <;> simp [hleg] <;> fun_prop
  have hlegd : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin leg (Icc 0 1) s = !₂[1 - L, 0] := fun s hs => by
    refine (hasDerivWithinAt_pair ?_ (hasDerivWithinAt_const s _ u)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs)
    simpa using (hasDerivWithinAt_id s (Icc (0 : ℝ) 1)).mul_const (1 - L)
  have hlegU : MapsTo leg (Icc 0 1) (strip F.disc) := fun s hs =>
    F.line_mem_strip ⟨mul_nonneg hs.1 (by linarith), by nlinarith [hs.1, hs.2]⟩
  have hlegh : ∀ s, F.height 1 (leg s) = s * (1 - L) - 1 := fun s => by
    simp [hleg, BoundaryFrame.height, ← hu]
  have hlegend : leg 1 = affineSquare (F.corner 1 L) (F.base 1 L) (F.rise L) (3 / 4, 0) := by
    obtain ⟨h0, h1⟩ := F.square_apply 1 L (3 / 4, 0)
    ext i
    fin_cases i
    · exact Eq.trans (by simp [hleg]; ring) h0.symm
    · exact Eq.trans (show u = _ by rw [hu]; ring) h1.symm
  set Lp : PlanePart X (strip F.disc) (-F.sign) 2 (fun j => P j L) (fun j => !₂[0, d j]) out col :=
    { Coupon := Unit
      Inner := Unit
      colour := fun _ => X.bdryColour b
      kind := fun _ => kd
      corner := fun _ => F.corner 1 L
      base := fun _ => F.base 1 L
      height := fun _ => F.rise L
      core := fun _ => leg
      legs := fun _ t => if t then [.inr jF] else [.inr jB, .inl ()]
      morph := fun _ => kd.morphism
      morph_left := fun _ => by
        simp [hkd, hcol, CouponKind.morphism, RibbonGraphB.tensorList]
      morph_right := fun _ => by
        simp [hkd, hcol, hFB, CouponKind.morphism, RibbonGraphB.tensorList]
      positive := fun _ => F.area_pos hL0
      square_mem := fun _ => F.square_mem_strip zero_le_one hL0 hLr hrR
      square_disjoint := fun d d' hne => absurd (Subsingleton.elim d d') hne
      core_smooth := fun _ => hlegc.contDiffOn
      core_mem := fun _ => hlegU
      core_regular := fun _ s hs e => by
        rw [hlegd s hs] at e
        have := congrArg (fun z : Plane => z 0) e
        simp at this
        linarith
      core_injective := fun _ _ s _ s' _ e => ⟨rfl, by
        have h0 := congrArg (fun z : Plane => z 0) e
        simp [hleg] at h0
        exact h0.resolve_right (by linarith)⟩
      core_square := fun _ _ s hs p hp e => by
        have h2 := F.height_square 1 L p
        rw [show F.square 1 L p = leg s from e.symm, hlegh] at h2
        have hs1 : s = 1 := le_antisymm hs.2 (by nlinarith [hp.2.1, hp.2.2])
        refine ⟨false, by simp, hs1.trans (by simp [level]), ?_⟩
        simp [level]
        nlinarith [hp.2.1]
      pt_mem := fun j => hstrip j L ⟨hL0.le, le_rfl⟩
      core_pt := fun _ j s _ e => by
        have h1 := congrArg (fun z : Plane => z 1) e
        rw [hPline j L hLI] at h1
        rcases htwo j with rfl | rfl <;> rcases F.sign_eq with h | h <;>
          simp [hleg, hd, hFB, hσ, h] at h1 <;> linarith
      legs_nodup := fun _ t => by cases t <;> simp
      legs_unique := fun d d' _ _ _ _ => Subsingleton.elim d d'
      legs_out := fun _ t j hj => by
        cases t <;> simp at hj <;> simp [houtdef, hj, hFB]
      slot_leg := fun j => ⟨(), by rcases htwo j with rfl | rfl <;> simp [houtdef, hFB]⟩
      legs_attached := fun _ t => by
        have hplace : ∀ j, ∀ top : Bool, F.height 1 (P j L) = L * outward top →
            P j L = affineSquare (F.corner 1 L) (F.base 1 L) (F.rise L) (1 / 2, level top) := by
          intro j top hh
          have h := F.square_places (K := 1) hL0 (P j L)
          rw [hh, mul_div_cancel_left₀ _ hL0.ne', show P j L 0 = 1 by simp [hPline j L hLI]] at h
          rw [show level top = (1 + outward top) / 2 by cases top <;> simp [level, outward]]
          refine Eq.trans h.symm ?_
          simp [BoundaryFrame.square]
        cases t
        · refine ⟨[1 / 2, 3 / 4], by simp [List.sortedLT_iff_pairwise]; norm_num, by norm_num, ?_⟩
          refine List.Forall₂.cons ⟨hplace jB false ?_, F.leavesSide hL0 ?_⟩
            (List.Forall₂.cons ⟨?_, F.leavesSide hL0 ?_⟩ List.Forall₂.nil)
          · rw [hheight jB L hLI]
            simp [outward]
          · simp [hd, hσ, outward, F.sign_mul_self]
          · simpa [level] using hlegend
          · simp [level, hlegd 1 (right_mem_Icc.2 zero_le_one), outward]
            linarith
        · refine ⟨[1 / 2], by simp [List.sortedLT_iff_pairwise], by norm_num, ?_⟩
          refine List.Forall₂.cons ⟨hplace jF true ?_, F.leavesSide hL0 ?_⟩ List.Forall₂.nil
          · rw [hheight jF L hLI]
            simp [outward, hFB]
          · simp [hd, hσ, hFB, outward, F.sign_mul_self] } with hLp
  set part := Lp.toLocalPart F.drawing (fun z hz p p' h => (F.positive z hz p p').2 h)
    (fun _ p hp => F.square_interior zero_le_one hL0 hLr hrR hp) with hpart
  have hplaque : ∀ d : part.Coupon, part.plaque d = Φ ∘ F.square 1 L := fun _ => rfl
  have hcore : ∀ e : part.Inner, part.core e = Φ ∘ leg := fun _ => rfl
  have himage : part.image = (Φ ∘ F.square 1 L) '' unitSquare ∪ (Φ ∘ leg) '' Icc 0 1 := by
    have : Nonempty part.Inner := ⟨()⟩
    have : Nonempty part.Coupon := ⟨()⟩
    rw [LocalPart.image, iUnion_congr fun d => congrArg (· '' unitSquare) (hplaque d),
      iUnion_congr fun e => congrArg (· '' Icc (0 : ℝ) 1) (hcore e), iUnion_const, iUnion_const]
  have hLeg : ∀ e : part.Inner, part.IsLeg b e := fun _ => ⟨(), rfl, rfl⟩
  have hband : |u - F.disc.centre 1| ≤ F.disc.radius := by
    rw [← hu, sub_self, abs_zero]
    exact F.disc.radius_pos.le
  have hlineI : ∀ t ∈ Ico (0 : ℝ) 2, c.depth (Φ !₂[t, u]) = t ∧ c.proj (Φ !₂[t, u]) = q :=
    fun t ht => ⟨F.depth_eq t ht u hband, by rw [F.proj_eq t ht u hband, F.symm_centre]⟩
  have hlegT : ∀ s ∈ Icc (0 : ℝ) 1, s * (1 - L) ∈ Ico (0 : ℝ) 2 ∧ s * (1 - L) < 1 := fun s hs =>
    ⟨⟨mul_nonneg hs.1 (by linarith), by nlinarith [hs.2]⟩, by nlinarith [hs.1, hs.2]⟩
  refine ⟨W, θ, {
    a := fun _ => L
    pt := fun j => Φ (P j L)
    vec := fun j => drawDeriv Φ (strip F.disc) (P j L) !₂[0, d j]
    out := out
    col := col
    part := part
    a_mem := fun _ => ⟨hL0, hLr'⟩
    pt_eq := fun j => (hray j L hLI).symm
    vec_eq := fun j => ⟨1, one_pos, ?_⟩
    col_interior := fun j hj => absurd (hbd j) hj
    col_boundary := ?_
    out_boundary := ?_
    image_subset := ?_
    meet := ?_
    covered := fun j ρ hρ => Or.inl ⟨(), by
      obtain ⟨p, hp, he⟩ := hsq j ρ hρ
      exact ⟨p, hp, (congrArg Φ he).trans (hray j ρ ⟨hρ.1, hρ.2.trans hLr'.le⟩).symm⟩⟩
    shapes := fun d => ⟨?_, ?_, rfl⟩
    top_slot := ?_
    top_inner := ?_
    bottom_slot := ?_
    line_bottom := fun d _ => ⟨jB, rfl, hbd jB⟩
    free := ?_
    inner := fun e => Or.inr (Or.inl ⟨b, hLeg e, ?_, fun s hs => ?_⟩)
    crosses := fun d _ => ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      (F.crosses zero_le_one hL0 hLr hrR).1, fun y hy => absurd hy (by simp [hkd, part, Lp,
        PlanePart.toLocalPart])⟩
    deeper := fun d hd => absurd (Or.inr ⟨b, rfl⟩) hd
    collar := ?_
    bulk_at := fun b' d h => by rcases h with h | h <;> exact absurd h (by simp [hkd, part, Lp,
      PlanePart.toLocalPart])
    bulkField := fun b' hb => hb.elim
    pair := fun b' hb => hb.elim
    boundaryField_at := fun b' d h => by
      obtain rfl : b = b' := CouponKind.boundaryField.inj h
      rfl
    boundaryField := fun b' hb => by
      obtain rfl := X.bdryPt_injective hb
      exact ⟨(), rfl, fun _ _ => rfl⟩
    fills := fun d => ?_ }, F.centrePt_eq, (F.disc.carrier_shrink_subset _ _).trans hF, hS,
    fun j => hbd j, fun e _ _ => ?_⟩
  · rw [one_smul]
    have hv : derivWithin (P j) (Icc 0 r) L = !₂[0, d j] := by
      refine (derivWithin_congr (hPline j) (hPline j L hLI)).trans ?_
      refine (hasDerivWithinAt_pair (hasDerivWithinAt_const L _ (1 : ℝ)) ?_).derivWithin
        (uniqueDiffOn_Icc hr0 L hLI)
      simpa using ((hasDerivWithinAt_id L (Icc 0 r)).mul_const (d j)).const_add u
    rw [← hv]
    exact F.velocity_rayCurve hS j ⟨hL0, hLr'⟩ (hstrip j L ⟨hL0.le, le_rfl⟩)
      (by show 0 < P j L 0; simp [hPline j L hLI])
  · intro j y hy
    have hρ : L ∈ Ioc 0 ε := ⟨hL0, hLr'.le.trans (min_le_right _ _)⟩
    rw [hrayB] at hy
    rcases htwo j with rfl | rfl
    · simp only [hcol, if_neg hFB]
      rw [(hlabel L hρ y).2 (by simpa [hd, hFB] using hy)]
    · simp only [hcol, if_pos rfl]
      rw [(hlabel L hρ y).1 (by simpa [hd, ← sub_eq_add_neg] using hy)]
  · intro j _ v hv
    have hz := hstrip j L ⟨hL0.le, le_rfl⟩
    refine F.forward hz (by simp) ?_ v hv
    rcases htwo j with rfl | rfl <;> simp [hd, hσ, houtdef, hFB, F.sign_mul_self]
  · rw [himage]
    refine union_subset (F.image_square_subset zero_le_one hL0 hLr hrR) ?_
    rintro _ ⟨s, hs, rfl⟩
    refine Or.inr ⟨((hlineI _ (hlegT s hs).1).1).trans_lt (hlegT s hs).2, ?_⟩
    show c.proj (Φ !₂[s * (1 - L), u]) ∈ _
    rw [(hlineI _ (hlegT s hs).1).2, hq, ← F.centrePt_eq]
    exact W.centrePt_mem_openPart
  · intro y hy hyi
    rw [himage] at hyi
    rcases hyi with hyi | ⟨s, hs, he⟩
    · exact (F.meet_square hS zero_le_one hL0 hLr hy hyi).imp id fun ⟨j, ρ, hρ, he, hh⟩ =>
        ⟨j, ρ, ⟨hρ.1, (habs j ρ (Ioc_subset_Icc_self hρ)).symm.trans_le hh⟩, he⟩
    · have h1 : 1 ≤ c.depth (c.push y) := c.range_push.le (mem_range_self y)
      rw [← he, Function.comp_apply, (hlineI _ (hlegT s hs).1).1] at h1
      exact absurd h1 (not_le.2 (hlegT s hs).2)
  · simp [hkd, hcol, part, Lp, PlanePart.toLocalPart, CouponKind.bottom]
  · simp [hkd, hcol, hFB, part, Lp, PlanePart.toLocalPart, CouponKind.top]
  · intro d i j hi
    change ([Sum.inr jF] : List (Unit ⊕ Fin 2))[i]? = some (Sum.inr j) at hi
    rcases i with _ | i <;> simp at hi
    subst hi
    exact ⟨⟨fun h => h.elim, fun h => absurd (hbd jF) h⟩, by simp [hkd, part, Lp,
      PlanePart.toLocalPart]⟩
  · intro d i e hi
    change ([Sum.inr jF] : List (Unit ⊕ Fin 2))[i]? = some (Sum.inl e) at hi
    rcases i with _ | i
    · exact nomatch Option.some.inj hi
    · simp at hi
  · intro j hj
    obtain rfl : j = jB := by simpa [houtdef] using hj
    exact ⟨(), fun _ => ⟨Or.inr ⟨_, rfl⟩, rfl⟩, fun h => absurd (hbd j) h⟩
  · intro e f
    cases f
    · exact iff_of_true (fun d h => nomatch List.mem_singleton.1 h)
        ⟨rfl, Or.inr ⟨b, hLeg e⟩⟩
    · exact iff_of_false (fun h => h () (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
        fun h => by simp at h
  · show Φ (leg 0) = X.bdryPt b
    simp only [hleg, zero_mul]
    exact F.symm_centre
  · have h := hlineI _ (hlegT s hs).1
    refine ⟨h.1.trans_lt (hlegT s hs).2, h.2, fun hs0 => ?_⟩
    rw [← ModelWithCorners.compl_boundary]
    intro hb
    have h0 := (c.isCollar.1.eq_zero_iff _).2 hb
    exact (mul_pos hs0 (by linarith : (0 : ℝ) < 1 - L)).ne' (h.1.symm.trans h0)
  · intro b' hb' x hx
    obtain rfl := X.bdryPt_injective hb'
    have hmap := c.isCollar.2.2.2.2.mapsTo hx.1
    have ht : c.depth x ∈ Ico (0 : ℝ) 2 := ⟨hmap.2.1, hx.1.trans_lt one_lt_two⟩
    have hxe : Φ !₂[c.depth x, u] = x := c.isCollar.2.2.2.2.injOn
      ((hlineI _ ht).1.trans_le hx.1) hx.1
      (Prod.ext ((hlineI _ ht).2.trans hx.2.symm) (hlineI _ ht).1)
    by_cases h : c.depth x ≤ 1 - L
    · refine Or.inl ⟨(), hLeg _, c.depth x / (1 - L), ⟨div_nonneg ht.1 (by linarith),
        (div_le_one (by linarith)).2 h⟩, ?_⟩
      show Φ !₂[c.depth x / (1 - L) * (1 - L), u] = x
      rw [div_mul_cancel₀ _ (show (1 - L) ≠ 0 by linarith)]
      exact hxe
    · refine Or.inr ⟨(), rfl, ?_⟩
      show _ ∈ (Φ ∘ F.square 1 L) '' unitSquare
      rw [image_comp]
      refine ⟨_, (F.mem_square_iff hL0).2 ⟨?_, ?_⟩, hxe⟩
      · simp only [Matrix.cons_val_zero, abs_le]
        constructor <;> linarith [hx.1]
      · simp only [BoundaryFrame.height, Matrix.cons_val_zero, Matrix.cons_val_one, ← hu,
          sub_self, mul_zero, zero_add, one_mul, abs_le]
        constructor <;> linarith [hx.1]
  · rw [hplaque]
    refine F.fills_star hS zero_le_one hL0 hLr hG.boundary_subset (fun _ => L)
      fun j ρ hρ hh hne => ?_
    rw [habs j ρ (Ioc_subset_Icc_self hρ)] at hh
    refine hh.eq_of_not_lt fun hlt => hne ⟨?_, ?_⟩
    · show |P j ρ 0 - 1| < 2 * L
      rw [hPline j ρ (Ioc_subset_Icc_self hρ)]
      simpa using mul_pos two_pos hL0
    · exact (habs j ρ (Ioc_subset_Icc_self hρ)).trans_lt hlt
  · rw [hcore]
    exact F.exists_halfTwist (a := 1 - L) ⟨by linarith, by linarith⟩

end DefectTQFT.FRS

end

/-
Moving the point of a connected sum across an upper circle by two handleslides.
-/
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm
import Canon.Lemmas.FloerAnalysis.Stab.MiddleAdmissible
import Canon.Lemmas.FloerAnalysis.Stab.ModelStabilisation

/-!
# Moving the point of a connected sum

At a point of an upper circle off the lower circles the stabilisations at points on the two sides
differ by two handleslides over the upper circle of the summand, through an admissible diagram,
and every nearby region is the region of one of the two points.

## Main results

* `FloerAnalysis.Stab.exists_movePoint`: the two stabilisations and the middle diagram.
-/

open Set Metric Topology Function Filter
open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

namespace MoveData

variable {D : PointedDiagram} {z : Set D.Surface} (M : MoveData D z)
  {c : ℝ} (hc : c = Real.exp (1 / 2) ∨ c = Real.exp (-(1 / 2)))

/-- The pushed model has a map forming the connected sum that is the old map at the basepoints and
the further points. -/
theorem exists_isStabilisationMap_shifted :
    ∃ f, PointedDiagram.IsStabilisationMap D (M.shifted hc)
        ((M.shift hc).symm (M.neck.chart.symm 0)) f ∧
      ∀ x ∈ range D.w ∪ z, f x = oldMap M.neck.coords x := by
  obtain ⟨hor, hA, hw, hz, -⟩ := M.shift_spec hc
  obtain ⟨-, -, hws, hzs⟩ := M.notMem_coords_source
  obtain ⟨f, hf, hold⟩ := exists_isStabilisationMap_modelDiagram (M.pushed hc) M.neck.coords
    M.neck.coords_target (M.disjoint_pushed hc)
  obtain ⟨g, hg, hgf⟩ := exists_isStabilisationMap_of_pushDiagram D (M.shift hc) hA hw hor hf
  refine ⟨g, hg, ?_⟩
  rintro x (⟨m, rfl⟩ | hx)
  · exact (hgf _).trans ((congrArg f (hw m)).trans (hold (hws m)))
  · exact (hgf _).trans ((congrArg f (hz x hx)).trans (hold (hzs x hx)))

/-- The pushed model is a stabilisation at the point that the push carries to the centre. -/
theorem isStabilisationAt_shifted :
    PointedDiagram.IsStabilisationAt D z (M.shifted hc) (oldMap M.neck.coords '' z)
      ((M.shift hc).symm (M.neck.chart.symm 0)) := by
  obtain ⟨hor, hA, hw, hz, -⟩ := M.shift_spec hc
  refine isStabilisationAt_of_pushDiagram D (M.shift hc) hA hw hor ?_
    (isStabilisation_modelDiagram (M.pushed hc) M.neck.coords M.neck.coords_target
      (M.disjoint_pushed hc) ?_)
  · exact (EqOn.image_eq fun x hx => hz x hx).trans (image_id _)
  · exact Set.disjoint_right.2 fun x hx => M.notMem_coords_source.2.2.2 x hx

/-- A point of the old piece outside the band is on neither pair of pants. -/
theorem oldMap_notMem_pants {U : Set ℂ} {P : ℂ → ModelSurface M.neck.coords}
    (hP : M.neck.IsSidePants c U P) {x : D.Surface} (hx : x ∈ (oldMap M.neck.coords).source)
    (hband : ∀ W ∈ annulus, x ≠ M.neck.band W) :
    oldMap M.neck.coords x ∉ P '' Manifold3.discWithHoles 2 := by
  intro h
  rcases hP.2.2.2.2.2.1 h with ⟨W, hW, he⟩ | ⟨V, hV, he⟩
  · exact hband W ⟨hW.1, hW.2.1⟩
      ((oldMap M.neck.coords).injOn hx (M.neck.band_mem_oldMap_source hW) he.symm)
  · obtain ⟨-, W, hW, hxW, -⟩ := M.neck.exists_band_of_eq_torusPiece hx hV he.symm
    exact hband W ⟨hW.1, hW.2.1⟩ hxW

/-- The upper circles of the pushed model slide to those of the middle diagram off the images of
the marked points, on one surface. -/
theorem isSmoothHandleslide_shifted :
    IsSmoothHandleslide (range M.middleDiagram.w ∪ oldMap M.neck.coords '' z)
      (M.shifted hc).upper M.middleDiagram.upper := by
  obtain ⟨U, P, hP⟩ : ∃ U P, M.neck.IsSidePants c U P := by
    rcases hc with rfl | rfl
    exacts [M.neck.exists_outerPants, M.neck.exists_innerPants]
  obtain ⟨hU, hsub, hinj, hsm, hd, -, h3, h0, h1⟩ := id hP
  obtain ⟨-, hb, hw, hzs⟩ := M.mem_oldMap_source
  refine ⟨Equiv.refl (Fin (D.d + 1)), Fin.last D.d, M.index.castSucc,
    (Fin.castSucc_lt_last M.index).ne', fun l hl => ?_, U, P, hU, hsub, hinj, hsm, hd, ?_,
    fun l hl hl' => ?_, ?_⟩
  · exact congrArg range (M.middleUpper_eq_shifted hc hl)
  · refine Set.disjoint_right.2 ?_
    rintro _ (⟨m, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact M.oldMap_notMem_pants hP (hw m) fun W hW he => (M.band_avoid W hW).2.1 ⟨m, he⟩
    · exact M.oldMap_notMem_pants hP (hzs x hx) fun W hW he => (M.band_avoid W hW).2.2 (he ▸ hx)
  · induction l using Fin.lastCases with
    | last => exact absurd rfl hl
    | cast l =>
      have hne : l ≠ M.index := fun h => hl' (congrArg Fin.castSucc h)
      have e1 := (M.middleUpper_eq_shifted hc hl').symm.trans (M.middleUpper_castSucc hne)
      refine Set.disjoint_right.2 ?_
      rintro _ ⟨t, rfl⟩ h
      exact M.oldMap_notMem_pants hP (hb l hne t)
        (fun W hW he => (M.band_avoid W hW).1 l hne ⟨t, he⟩)
        (Set.mem_of_eq_of_mem (congrFun e1 t).symm h)
  · have hlast : range ((M.shifted hc).upper (Fin.last D.d)) =
        range (newMap M.neck.coords ∘ torusUpper) := by
      rw [← M.middleUpper_eq_shifted hc (Fin.castSucc_lt_last M.index).ne', M.middleUpper_last]; rfl
    have hpush : range ((M.shifted hc).upper M.index.castSucc) =
        M.neck.bandPiece '' sphere 0 c := by
      show range (modelCircles (M.pushed hc) M.neck.coords (M.pushed hc).upper torusUpper
        M.index.castSucc) = _
      refine (congrArg range (Fin.snoc_castSucc
        (α := fun _ => Circle → ModelSurface M.neck.coords) _
        (fun i => oldMap M.neck.coords ∘ (M.pushed hc).upper i) M.index)).trans ?_
      show range (oldMap M.neck.coords ∘ (M.shift hc ∘ D.upper M.index)) = _
      rw [range_comp, range_comp, (M.shift_spec hc).2.2.2.2.2.1, image_image]
      rfl
    show ({P '' sphere 0 3, P '' sphere 0 (1 / 4), P '' sphere 1 (1 / 4)} : Set (Set _)) =
      {range ((M.shifted hc).upper (Fin.last D.d)),
        range ((M.shifted hc).upper M.index.castSucc), range (M.middleUpper M.index.castSucc)}
    rw [hlast, hpush, M.middleUpper_index, M.neck.range_middleCircle, h3, h0, h1]
    ext A
    show (A = _ ∨ A = _ ∨ A = _) ↔ (A = _ ∨ A = _ ∨ A = _)
    tauto

/-- **The handleslide from the pushed model to the middle diagram.** -/
theorem isHandleslide_shifted :
    PointedDiagram.IsHandleslide (M.shifted hc) (oldMap M.neck.coords '' z) M.middleDiagram
      (oldMap M.neck.coords '' z) :=
  ⟨Diffeomorph.refl 𝓘(ℂ) (ModelSurface M.neck.coords) ∞, image_id _, image_id _,
    Or.inl ⟨rfl, M.isSmoothHandleslide_shifted hc⟩⟩

/-- The further points, off the circles of the diagram, are off those of the models. -/
theorem notMem_circles (hz : ∀ x ∈ z, ∀ i, x ∉ range (D.lower i) ∪ range (D.upper i))
    {x : D.Surface} (hx : x ∈ z) :
    (∀ i, oldMap M.neck.coords x ∉
      range ((M.shifted hc).lower i) ∪ range ((M.shifted hc).upper i)) ∧
    ∀ i, oldMap M.neck.coords x ∉
      range (M.middleDiagram.lower i) ∪ range (M.middleDiagram.upper i) := by
  have hxs := M.mem_oldMap_source.2.2.2 x hx
  have hl : oldMap M.neck.coords x ∉
      ⋃ i, range (modelCircles D M.neck.coords D.lower torusLower i) := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 ((M.oldMap_mem_middleLower_iff hxs).1 h)
    exact hz x hx i (Or.inl hi)
  have hu : oldMap M.neck.coords x ∉ ⋃ i, range (M.middleUpper i) := fun h => by
    obtain ⟨l, t, ht⟩ := mem_iUnion.1 ((M.oldMap_mem_middleUpper_iff hxs).1 h)
    exact hz x hx l (Or.inr ⟨t, M.straighten.injective
      (ht.trans (M.straighten_eq_self x (Or.inr (Or.inr (Or.inr hx)))).symm)⟩)
  refine ⟨fun i => ?_, fun i h => h.elim (fun h => hl (mem_iUnion.2 ⟨i, h⟩))
    fun h => hu (mem_iUnion.2 ⟨i, h⟩)⟩
  rintro (h | h)
  · exact hl (mem_iUnion.2 ⟨i, h⟩)
  · by_cases hi : i = M.index.castSucc
    · subst hi
      obtain ⟨t, ht⟩ := h
      change (modelCircles (M.pushed hc) M.neck.coords (M.pushed hc).upper torusUpper
        M.index.castSucc) t = _ at ht
      rw [show modelCircles (M.pushed hc) M.neck.coords (M.pushed hc).upper torusUpper
        M.index.castSucc = oldMap M.neck.coords ∘ (M.shift hc ∘ D.upper M.index) from
        Fin.snoc_castSucc (α := fun _ => Circle → ModelSurface M.neck.coords) _
          (fun i => oldMap M.neck.coords ∘ (M.pushed hc).upper i) M.index] at ht
      have hsrc : M.shift hc (D.upper M.index t) ∈ (oldMap M.neck.coords).source := by
        rw [oldMap_source]
        exact notMem_small_disc _ ((M.shift_spec hc).2.2.2.2.2.2.1 t)
      have := (oldMap M.neck.coords).injOn hsrc hxs ht
      exact hz x hx M.index (Or.inr ⟨t, (M.shift hc).injective
        (this.trans ((M.shift_spec hc).2.2.2.1 x hx).symm)⟩)
    · rw [← M.middleUpper_eq_shifted hc hi] at h
      exact hu (mem_iUnion.2 ⟨i, h⟩)

/-- What the straightened point has to avoid. -/
def straightenedAvoided : Set D.Surface := (⋃ k, range (D.lower k)) ∪ M.upperSet ∪ range D.w ∪ z

/-- The straightening carries the points to avoid to those of the straightened diagram. -/
theorem straighten_mem_avoided_iff (x : D.Surface) :
    M.straighten x ∈ M.straightenedAvoided ↔
      x ∈ (⋃ k, range (D.lower k)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪ z := by
  have hA := M.straighten_mem_iff (A := ⋃ k, range (D.lower k))
    (fun y hy => M.straighten_eq_self y (Or.inl hy)) x
  have hw := M.straighten_mem_iff (A := range D.w)
    (fun y hy => M.straighten_eq_self y (Or.inr (Or.inr (Or.inl hy)))) x
  have hz := M.straighten_mem_iff (A := z)
    (fun y hy => M.straighten_eq_self y (Or.inr (Or.inr (Or.inr hy)))) x
  have hB : M.straighten x ∈ M.upperSet ↔ x ∈ ⋃ j, range (D.upper j) := by
    simp only [upperSet, mem_iUnion, mem_range, comp_apply]
    exact exists_congr fun j => exists_congr fun t => M.straighten.injective.eq_iff
  simp only [straightenedAvoided, mem_union, hA, hB, hw, hz]

/-- The part of a side of the neck along the ray of the centre and near the centre. -/
def sideStar (s : ℝ) : Set D.Surface :=
  M.neck.band '' {W ∈ annulus | W.arg = 0 ∧ s * Real.log ‖W‖ < 0} ∪
    M.neck.chart.symm '' halfBall s (4 / M.neck.scale)

/-- A side near the centre is preconnected and free of the circles and the marked points. -/
theorem sideStar_spec {s : ℝ} (hs : s = 1 ∨ s = -1) :
    IsPreconnected (M.sideStar s) ∧ M.sideStar s ⊆ M.straightenedAvoidedᶜ := by
  have hl := M.neck.scale_pos
  obtain ⟨-, h24, h4, -⟩ := M.neck.radius_bounds
  have hpos : 0 < 2 / M.neck.scale := by positivity
  refine ⟨?_, union_subset ?_ ?_⟩
  · have hray : {W ∈ annulus | W.arg = 0 ∧ s * Real.log ‖W‖ < 0} =
        (fun r : ℝ => Complex.exp r) '' {r : ℝ | r ∈ Ioo (-1 : ℝ) 1 ∧ s * r < 0} := by
      ext W
      constructor
      · rintro ⟨hW, ha, hlt⟩
        obtain ⟨h0, habs⟩ := abs_log_lt_of_mem_annulus hW
        refine ⟨Real.log ‖W‖, ⟨abs_lt.1 habs, hlt⟩, ?_⟩
        show Complex.exp (Real.log ‖W‖ : ℂ) = W
        rw [← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 h0)]
        simpa [ha] using Complex.norm_mul_exp_arg_mul_I W
      · rintro ⟨r, ⟨⟨h1, h2⟩, hlt⟩, rfl⟩
        show Complex.exp r ∈ annulus ∧ (Complex.exp r).arg = 0 ∧ s * Real.log ‖Complex.exp r‖ < 0
        rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos r).le,
          Real.log_exp]
        refine ⟨?_, Complex.arg_ofReal_of_nonneg (Real.exp_pos r).le, hlt⟩
        rw [annulus, mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos r).le]
        exact ⟨Real.exp_lt_exp.2 h1, Real.exp_lt_exp.2 h2⟩
    have hconv : Convex ℝ {r : ℝ | r ∈ Ioo (-1 : ℝ) 1 ∧ s * r < 0} :=
      (convex_Ioo _ _).inter (convex_halfSpace_lt ⟨fun x y => mul_add s x y,
        fun a x => by rw [smul_eq_mul, smul_eq_mul]; ring⟩ 0)
    have h1 : IsPreconnected
        (M.neck.band '' {W ∈ annulus | W.arg = 0 ∧ s * Real.log ‖W‖ < 0}) := by
      refine IsPreconnected.image ?_ _ (M.neck.contMDiffOn_band.continuousOn.mono fun W hW => hW.1)
      rw [hray]
      exact hconv.isPreconnected.image _
        (Complex.continuous_exp.comp Complex.continuous_ofReal).continuousOn
    have h2 : IsPreconnected (M.neck.chart.symm '' halfBall s (4 / M.neck.scale)) :=
      (isOpen_halfBall _ _).2.image _ (M.neck.chart.continuousOn_symm.mono fun u hu =>
        M.neck.ball_subset_target (mem_ball_zero_iff.2 hu.1))
    set t : ℝ := s * (2 / M.neck.scale) with ht
    have htn : ‖(t : ℂ)‖ = 2 / M.neck.scale := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      rcases hs with rfl | rfl <;> simp [ht, abs_of_pos hpos]
    obtain ⟨hta, htb⟩ := M.neck.band_cayley (u := (t : ℂ)) (by rw [htn]; exact h24)
    have hne := one_add_ne_zero (show ‖(t : ℂ)‖ < 1 by rw [htn]; linarith)
    obtain ⟨i1, -, i3⟩ := norm_cayley_lt_one_iff hne
    refine IsPreconnected.union (M.neck.sidePoint s) ⟨cayley t, ⟨hta, ?_, ?_⟩, htb⟩
      ⟨_, ⟨by rw [htn]; exact h24, ?_⟩, rfl⟩ h1 h2
    · rw [cayley, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add,
        ← Complex.ofReal_div]
      have htabs : |t| < 1 := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, htn]; linarith
      exact Complex.arg_ofReal_of_nonneg
        (div_nonneg (by linarith [(abs_lt.1 htabs).2]) (by linarith [(abs_lt.1 htabs).1]))
    · have h0 := (abs_log_lt_of_mem_annulus hta).1
      rcases hs with rfl | rfl
      · rw [one_mul]
        exact Real.log_neg (norm_pos_iff.2 h0) (i1.2 (by simp [ht, hl]))
      · rw [neg_one_mul, neg_lt_zero]
        exact Real.log_pos (i3.2 (by simp [ht, hl]))
    · rw [Complex.ofReal_re]
      rcases hs with rfl | rfl <;> linarith
  · rintro _ ⟨W, ⟨hW, ha, hlt⟩, rfl⟩ (((h | h) | h) | h)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      have h1 : M.neck.band 1 = M.neck.chart.symm 0 := by
        simpa using (M.neck.band_eq 0 (by simpa using hl)).2
      refine M.chart_source _ (M.neck.chart.map_target M.neck.zero_mem_target)
        (mem_iUnion.2 ⟨k, h1 ▸ (M.band_radial k W 1 hW (mem_annulus_of_norm_eq_one norm_one)
          (by rw [ha, Complex.arg_one])).1 hk⟩)
    · exact M.bandHalf_subset s ⟨W, ⟨hW, hlt⟩, rfl⟩ h
    · exact (M.band_avoid W hW).2.1 h
    · exact (M.band_avoid W hW).2.2 h
  · rintro _ ⟨u, hu, rfl⟩ (((h | h) | h) | h)
    · exact M.chart_source _ (M.neck.chart.map_target
        (M.neck.ball_subset_target (mem_ball_zero_iff.2 hu.1))) h
    · exact M.bandHalf_subset s (M.neck.chart_symm_halfBall_subset hs ⟨u, hu, rfl⟩) h
    all_goals
      obtain ⟨hua, hub⟩ := M.neck.band_cayley hu.1
      rw [← hub] at h
    exacts [(M.band_avoid _ hua).2.1 h, (M.band_avoid _ hua).2.2 h]

/-- **Regions near the centre.**  Off the circles and marked points every point near the centre is
in the region of one of the two points that the pushes carry to the centre. -/
theorem eventually_mem_component :
    ∀ᶠ x in 𝓝 (M.neck.chart.symm 0),
      x ∉ (⋃ k, range (D.lower k)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪ z →
      x ∈ connectedComponentIn
          ((⋃ k, range (D.lower k)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪ z)ᶜ
          ((M.shift (Or.inr rfl : _ ∨ Real.exp (-(1 / 2)) = _)).symm (M.neck.chart.symm 0)) ∪
        connectedComponentIn
          ((⋃ k, range (D.lower k)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪ z)ᶜ
          ((M.shift (Or.inl rfl : Real.exp (1 / 2) = _ ∨ _)).symm (M.neck.chart.symm 0)) := by
  set F := (⋃ k, range (D.lower k)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪ z
  have key : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ (c : ℝ) (hc : _ ∨ c = _), s * Real.log c > 0 →
      ∀ x, M.straighten x ∈ M.sideStar s →
        x ∈ connectedComponentIn Fᶜ ((M.shift hc).symm (M.neck.chart.symm 0)) := by
    intro s hs c hc hsc x hx
    obtain ⟨hcon, hsub⟩ := M.sideStar_spec hs
    obtain ⟨W, hW, ha, hlt, hWe⟩ := (M.shift_spec hc).2.2.2.2.2.2.2
    have hp : M.straighten ((M.shift hc).symm (M.neck.chart.symm 0)) ∈ M.sideStar s := by
      rw [hWe]
      refine Or.inl ⟨W, ⟨hW, ha, ?_⟩, rfl⟩
      rcases hs with rfl | rfl <;> nlinarith
    have himg : M.straighten.symm '' M.sideStar s ⊆ Fᶜ := by
      rintro _ ⟨y, hy, rfl⟩ h
      have := (M.straighten_mem_avoided_iff _).2 h
      rw [M.straighten.apply_symm_apply] at this
      exact hsub hy this
    exact (hcon.image _ M.straighten.symm.continuous.continuousOn).subset_connectedComponentIn
      ⟨_, hp, M.straighten.symm_apply_apply _⟩ himg ⟨_, hx, M.straighten.symm_apply_apply x⟩
  have hnhds : M.straighten ⁻¹' (M.neck.coords.coord 0).source ∈ 𝓝 (M.neck.chart.symm 0) := by
    refine (M.straighten.continuous.continuousAt).preimage_mem_nhds ?_
    rw [M.straighten_centre]
    exact (M.neck.coords.coord 0).open_source.mem_nhds (M.neck.coords.point_mem 0)
  filter_upwards [hnhds] with x hx hxF
  obtain ⟨u, hu, hxu⟩ := M.neck.mem_coords_source.1 hx
  obtain ⟨hua, hub⟩ := M.neck.band_cayley hu
  obtain ⟨-, -, h4, -⟩ := M.neck.radius_bounds
  have hre : u.re ≠ 0 := fun h0 => hxF ((M.straighten_mem_avoided_iff x).1
    (Or.inl (Or.inl (Or.inr (M.mem_upperSet_iff.2 (Or.inr ⟨cayley u, mem_sphere_zero_iff_norm.2
      ((norm_cayley_lt_one_iff (one_add_ne_zero (by linarith))).2.1.2 h0), hub.trans hxu.symm⟩))))))
  rcases hre.lt_or_gt with h | h
  · refine Or.inl (key (-1) (Or.inr rfl) _ _ (by rw [Real.log_exp]; norm_num) x
      (Or.inr ⟨u, ⟨hu, by linarith⟩, hxu.symm⟩))
  · refine Or.inr (key 1 (Or.inl rfl) _ _ (by rw [Real.log_exp]; norm_num) x
      (Or.inr ⟨u, ⟨hu, by linarith⟩, hxu.symm⟩))

end MoveData

/-- **Moving the point of a connected sum.**  At a point `q` of an upper circle off the lower
circles there are two points, whose regions are the only ones near `q`, with stabilisations that
differ by two handleslides through an admissible diagram. -/
theorem exists_movePoint (D : PointedDiagram) (z : Finset D.Surface)
    (hz : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) (hD : D.IsAdmissible)
    {q : D.Surface} (hq : q ∈ Manifold3.circleSet D.upper)
    (hqa : q ∉ Manifold3.circleSet D.lower) :
    ∃ (p p' : D.Surface) (D₀ D₁ D₂ : PointedDiagram) (z₀ : Finset D₀.Surface)
      (z₁ : Finset D₁.Surface) (z₂ : Finset D₂.Surface),
      PointedDiagram.IsStabilisationAt D (z : Set D.Surface) D₀ (z₀ : Set D₀.Surface) p ∧
      PointedDiagram.IsStabilisationAt D (z : Set D.Surface) D₂ (z₂ : Set D₂.Surface) p' ∧
      D₁.IsAdmissible ∧
      (∀ x ∈ z₀, ∀ i, x ∉ range (D₀.lower i) ∪ range (D₀.upper i)) ∧
      (∀ x ∈ z₁, ∀ i, x ∉ range (D₁.lower i) ∪ range (D₁.upper i)) ∧
      D₀.IsHandleslide (z₀ : Set D₀.Surface) D₁ (z₁ : Set D₁.Surface) ∧
      D₁.IsHandleslide (z₁ : Set D₁.Surface) D₂ (z₂ : Set D₂.Surface) ∧
      ∀ᶠ x in 𝓝 q,
        x ∉ (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪
          (z : Set D.Surface) →
        x ∈ connectedComponentIn ((⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪
              range D.w ∪ (z : Set D.Surface))ᶜ p ∪
          connectedComponentIn ((⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪
              range D.w ∪ (z : Set D.Surface))ᶜ p' := by
  classical
  obtain ⟨j, hj⟩ := mem_iUnion.1 hq
  obtain ⟨M, -, rfl⟩ := exists_moveData z.finite_toSet j
    (Set.disjoint_right.2 fun x hx hxj => hz x hx j (Or.inr hxj)) hj hqa
  set zm : Finset (ModelSurface M.neck.coords) := z.image (oldMap M.neck.coords)
  have hzm : (zm : Set (ModelSurface M.neck.coords)) =
      oldMap M.neck.coords '' (z : Set D.Surface) := Finset.coe_image
  have hout : ∀ y ∈ zm, ∃ x ∈ (z : Set D.Surface), oldMap M.neck.coords x = y := fun y hy =>
    Finset.mem_image.1 hy
  refine ⟨_, _, M.shifted (Or.inr rfl), M.middleDiagram, M.shifted (Or.inl rfl), zm, zm, zm,
    hzm ▸ M.isStabilisationAt_shifted (Or.inr rfl), hzm ▸ M.isStabilisationAt_shifted (Or.inl rfl),
    M.isAdmissible_middleDiagram hD, fun y hy => ?_, fun y hy => ?_,
    hzm ▸ M.isHandleslide_shifted (Or.inr rfl),
    hzm ▸ MOV.isHandleslide_symm (M.isHandleslide_shifted (Or.inl rfl)),
    M.eventually_mem_component⟩
  · obtain ⟨x, hx, rfl⟩ := hout y hy
    exact (M.notMem_circles (Or.inr rfl) hz hx).1
  · obtain ⟨x, hx, rfl⟩ := hout y hy
    exact (M.notMem_circles (Or.inr rfl) hz hx).2

end FloerAnalysis.Stab

end

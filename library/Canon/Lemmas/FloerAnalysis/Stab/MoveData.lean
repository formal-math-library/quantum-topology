/-
The data for moving the point of a connected sum across an upper circle.
-/
import Canon.Lemmas.FloerAnalysis.BP.FreeStabilisation
import Canon.Lemmas.FloerAnalysis.Stab.NeckModel
import Canon.Lemmas.FloerAnalysis.Stab.PushDiagram

/-!
# Data for moving the point of a connected sum

Near a point of an upper circle `b` off the lower circles, `b` is straightened to the unit circle
of a band that has a neck there.  Shifting the band radially by `exp (±1/2)` pushes `b` off the
disc of the connected sum to either side.

## Main definitions

* `FloerAnalysis.Stab.MoveData`: the straightening and the neck.

## Main results

* `FloerAnalysis.Stab.exists_moveData`: they exist at every such point.
* `FloerAnalysis.Stab.MoveData.exists_shift`: the pushed circles.
-/

open Set Metric Topology Function
open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

variable {D : PointedDiagram} {z : Set D.Surface}

/-- A straightening of an upper circle to the circle of a band with a neck. -/
structure MoveData (D : PointedDiagram) (z : Set D.Surface) where
  /-- The index of the circle. -/
  index : Fin D.d
  /-- The straightening. -/
  straighten : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface
  /-- The band and its neck. -/
  neck : Neck D.Surface
  straighten_orientation : IsOrientationPreservingOn straighten univ
  straighten_eq_self : ∀ x, (x ∈ ⋃ k, range (D.lower k)) ∨
    (∃ l, l ≠ index ∧ x ∈ range (D.upper l)) ∨ x ∈ range D.w ∨ x ∈ z → straighten x = x
  band_image : neck.band '' sphere 0 1 = straighten '' range (D.upper index)
  band_avoid : ∀ W ∈ annulus, (∀ l, l ≠ index → neck.band W ∉ range (D.upper l)) ∧
    neck.band W ∉ range D.w ∧ neck.band W ∉ z
  band_radial : ∀ k W W', W ∈ annulus → W' ∈ annulus → W.arg = W'.arg →
    (neck.band W ∈ range (D.lower k) ↔ neck.band W' ∈ range (D.lower k))
  chart_source : ∀ x ∈ neck.chart.source, x ∉ ⋃ k, range (D.lower k)
  straighten_centre : straighten (neck.chart.symm 0) = neck.chart.symm 0

/-- **Straightening at a point.**  Every point of an upper circle off the lower circles is the
centre of the neck of such data. -/
theorem exists_moveData (hz : z.Finite) (j : Fin D.d) (hjz : Disjoint (range (D.upper j)) z)
    {q : D.Surface} (hq : q ∈ range (D.upper j)) (hqa : q ∉ ⋃ k, range (D.lower k)) :
    ∃ M : MoveData D z, M.index = j ∧ M.neck.chart.symm 0 = q := by
  obtain ⟨g, Γ, e, ρ, hg, hgq, hfix, hΓ, hΓd, hΓi, hcirc, havoid, hrad, hmax, hρ, hball, he0, hsrc,
    hband⟩ := exists_bandNormalForm D hz j hjz hq hqa
  obtain ⟨ε, Θ, hε, hε', hΘ0, hΘ⟩ := exists_torusBend
  set l : ℝ := max 40 (8 / ρ) with hl
  have hl0 : (40 : ℝ) ≤ l := le_max_left _ _
  have hlρ : 4 / l ≤ ρ / 2 := by
    have h8 : 8 / ρ ≤ l := le_max_right _ _
    rw [div_le_iff₀ hρ] at h8
    rw [div_le_div_iff₀ (by linarith) two_pos]
    linarith
  exact ⟨{ index := j
           straighten := g
           neck :=
            { band := Γ
              chart := e
              scale := l
              slope := ε
              bend := Θ
              contMDiffOn_band := hΓ
              injective_mfderiv_band := hΓd
              injOn_band := hΓi
              chart_mem := hmax
              forty_le_scale := hl0
              closedBall_subset_target :=
                (closedBall_subset_ball (by linarith)).trans hball
              band_eq := fun u hu => hband u (by linarith)
              slope_pos := hε
              slope_le := hε'
              bend_eq_self := hΘ0
              bend_stripMap := hΘ }
           straighten_orientation := hg
           straighten_eq_self := hfix
           band_image := hcirc
           band_avoid := havoid
           band_radial := hrad
           chart_source := hsrc
           straighten_centre := by rw [he0]; exact hgq }, rfl, he0⟩

namespace MoveData

variable (M : MoveData D z)

/-- The straightening keeps every set it fixes pointwise. -/
theorem straighten_mem_iff {A : Set D.Surface} (hA : ∀ x ∈ A, M.straighten x = x) (x : D.Surface) :
    M.straighten x ∈ A ↔ x ∈ A :=
  ⟨fun h => M.straighten.injective (hA _ h) ▸ h, fun h => (hA x h).symm ▸ h⟩

/-- The disc of the connected sum lies in the band. -/
theorem exists_band_of_mem_source {x : D.Surface} (hx : x ∈ (M.neck.coords.coord 0).source) :
    ∃ W ∈ annulus, x = M.neck.band W := by
  obtain ⟨u, hu, rfl⟩ := M.neck.mem_coords_source.1 hx
  exact ⟨_, (M.neck.band_eq u hu).1, (M.neck.band_eq u hu).2.symm⟩

/-- The disc of the connected sum avoids the lower circles, the other upper circles, the
basepoints and the further points. -/
theorem notMem_coords_source :
    (∀ k t, D.lower k t ∉ (M.neck.coords.coord 0).source) ∧
    (∀ l, l ≠ M.index → ∀ t, D.upper l t ∉ (M.neck.coords.coord 0).source) ∧
    (∀ m, D.w m ∉ (M.neck.coords.coord 0).source) ∧
    ∀ x ∈ z, x ∉ (M.neck.coords.coord 0).source := by
  refine ⟨fun k t h => ?_, fun l hl t h => ?_, fun m h => ?_, fun x hx h => ?_⟩
  · obtain ⟨u, hu, he⟩ := M.neck.mem_coords_source.1 h
    exact M.chart_source _ (he ▸ M.neck.chart.map_target
      (M.neck.ball_subset_target (mem_ball_zero_iff.2 hu))) (mem_iUnion.2 ⟨k, t, rfl⟩)
  · obtain ⟨W, hW, he⟩ := M.exists_band_of_mem_source h
    exact (M.band_avoid W hW).1 l hl ⟨t, he⟩
  · obtain ⟨W, hW, he⟩ := M.exists_band_of_mem_source h
    exact (M.band_avoid W hW).2.1 ⟨m, he⟩
  · obtain ⟨W, hW, rfl⟩ := M.exists_band_of_mem_source h
    exact (M.band_avoid W hW).2.2 hx

/-- **The pushed circles.**  An orientation preserving diffeomorphism keeps the lower circles, the
other upper circles and all marked points, carries the circle of the data to the parallel of
radius `c`, off the disc of the connected sum, and carries to the centre a point of the band on
the other side of the circle, after the straightening. -/
theorem exists_shift {c : ℝ} (hc : c = Real.exp (1 / 2) ∨ c = Real.exp (-(1 / 2))) :
    ∃ h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface, IsOrientationPreservingOn h univ ∧
      (∀ k, h '' range (D.lower k) = range (D.lower k)) ∧ (∀ m, h (D.w m) = D.w m) ∧
      (∀ x ∈ z, h x = x) ∧ (∀ l, l ≠ M.index → ∀ t, h (D.upper l t) = D.upper l t) ∧
      h '' range (D.upper M.index) = M.neck.band '' sphere 0 c ∧
      (∀ t, h (D.upper M.index t) ∉ (M.neck.coords.coord 0).source) ∧
      ∃ W ∈ annulus, W.arg = 0 ∧ Real.log c * Real.log ‖W‖ < 0 ∧
        M.straighten (h.symm (M.neck.chart.symm 0)) = M.neck.band W := by
  have := SmoothEmbedding.isManifold_real D.Surface
  obtain ⟨k, hk, hkid, hkcirc, hkrad, W, hW, hWarg, hWside, hkW⟩ :=
    exists_radialShift M.neck.contMDiffOn_band M.neck.injective_mfderiv_band M.neck.injOn_band hc
  set g := M.straighten
  have hgfix := M.straighten_eq_self
  have hkavoid : ∀ x, (∃ l, l ≠ M.index ∧ x ∈ range (D.upper l)) ∨ x ∈ range D.w ∨ x ∈ z →
      k x = x := fun x hx => hkid x fun ⟨V, hV, he⟩ => by
    subst he
    obtain ⟨h1, h2, h3⟩ := M.band_avoid V hV
    rcases hx with ⟨l, hl, h⟩ | h | h
    exacts [h1 l hl h, h2 h, h3 h]
  have hfix : ∀ x, (∃ l, l ≠ M.index ∧ x ∈ range (D.upper l)) ∨ x ∈ range D.w ∨ x ∈ z →
      (g.trans k) x = x := fun x hx => by
    show k (g x) = x
    rw [hgfix x (Or.inr hx), hkavoid x hx]
  have hcirc : (g.trans k) '' range (D.upper M.index) = M.neck.band '' sphere 0 c := by
    show (k ∘ g) '' _ = _
    rw [image_comp, ← M.band_image, hkcirc]
  refine ⟨g.trans k, fun x _ => ?_, fun i => ?_, fun m => hfix _ (Or.inr (Or.inl ⟨m, rfl⟩)),
    fun x hx => hfix x (Or.inr (Or.inr hx)), fun l hl t => hfix _ (Or.inl ⟨l, hl, t, rfl⟩),
    hcirc, fun t ht => ?_, W, hW, hWarg, hWside, ?_⟩
  · exact BP.det_mfderiv_comp_pos (f := g) (g := k) (g.contMDiff.mdifferentiable (by simp) x)
      (k.contMDiff.mdifferentiable (by simp) _) (M.straighten_orientation x trivial)
      (hk _ trivial)
  · show (k ∘ g) '' _ = _
    rw [image_comp, show g '' range (D.lower i) = range (D.lower i) from
      (EqOn.image_eq fun x hx => hgfix x (Or.inl (mem_iUnion.2 ⟨i, hx⟩))).trans (image_id _),
      hkrad _ fun V V' hV hV' h => M.band_radial i V V' hV hV' h]
  · obtain ⟨u, hu, he⟩ := M.neck.mem_coords_source.1 ht
    obtain ⟨V, hV, hVe⟩ : (g.trans k) (D.upper M.index t) ∈ M.neck.band '' sphere 0 c :=
      hcirc ▸ mem_image_of_mem _ (mem_range_self t)
    rw [mem_sphere_zero_iff_norm] at hV
    obtain ⟨hua, hub⟩ := M.neck.band_eq u hu
    have hVA : V ∈ annulus := by
      rcases hc with rfl | rfl <;> exact ⟨hV ▸ Real.exp_lt_exp.2 (by norm_num),
        hV ▸ Real.exp_lt_exp.2 (by norm_num)⟩
    have hVu : V = (1 - u) / (1 + u) := M.neck.injOn_band hVA hua (by rw [hVe, he, hub])
    have hu10 : ‖u‖ < 1 / 10 := hu.trans_le
      (by rw [div_le_div_iff₀ M.neck.scale_pos (by norm_num)]; linarith [M.neck.forty_le_scale])
    have h1 : ‖1 - u‖ ≤ 11 / 10 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    have h2 : ‖1 + u‖ ≤ 11 / 10 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have h3 : 9 / 10 ≤ ‖1 + u‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-u)
      rw [norm_one, norm_neg, sub_neg_eq_add] at this; linarith
    have h4 : 9 / 10 ≤ ‖1 - u‖ := by
      have := norm_sub_norm_le (1 : ℂ) u
      rw [norm_one] at this; linarith
    rw [hVu, norm_div, div_eq_iff (by linarith)] at hV
    have e1 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have e2 : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    rcases hc with rfl | rfl
    · nlinarith
    · nlinarith [Real.exp_pos (-(1 / 2) : ℝ)]
  · have h1 : M.neck.band 1 = M.neck.chart.symm 0 := by
      simpa using (M.neck.band_eq 0 (by simpa using M.neck.scale_pos)).2
    show g (g.symm (k.symm (M.neck.chart.symm 0))) = _
    rw [g.apply_symm_apply, ← h1, ← hkW, k.symm_apply_apply]

end MoveData

end FloerAnalysis.Stab

end

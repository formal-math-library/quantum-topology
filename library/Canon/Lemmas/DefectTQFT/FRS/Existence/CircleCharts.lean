/-
Charts in which the circle of a disc is a straight line.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.SegmentExistence
import Canon.Lemmas.DefectTQFT.FRS.Net.Union
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Straightened circles

A chart of a surface composed with a diffeomorphism of open sets of the open half plane is a
chart.  In the radius and a transversal coordinate the circle of a disc is a line near each of
its interior points.

## Main results

* `DefectTQFT.Net.exists_chart_comp`: charts composed with diffeomorphisms of the plane.
* `DefectTQFT.Net.Disc.exists_straight_rim`: circles are straight at their interior points.
-/

open Set Metric Topology Filter Real
open scoped Manifold ContDiff RealInnerProductSpace

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X]

/-- **A chart composed with a diffeomorphism between parts of the open half plane is a chart.** -/
theorem exists_chart_comp {φ : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X) (g : OpenPartialHomeomorph Plane Plane)
    (hg : ContDiffOn ℝ ∞ g g.source) (hg' : ContDiffOn ℝ ∞ g.symm g.target)
    (hsrc : g.source ⊆ upper) (htgt : g.target ⊆ upper) :
    ∃ ψ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X,
      ψ.source = φ.source ∩ φ.extend (𝓡∂ 2) ⁻¹' g.source ∧
      ∀ x, φ.extend (𝓡∂ 2) x ∈ g.source → ψ.extend (𝓡∂ 2) x = g (φ.extend (𝓡∂ 2) x) := by
  have hs : g.source ⊆ range (𝓡∂ 2) := range_model ▸ hsrc
  have ht : g.target ⊆ range (𝓡∂ 2) := range_model ▸ htgt
  let h : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2) :=
    { toFun := fun y => (𝓡∂ 2).symm (g ((𝓡∂ 2) y))
      invFun := fun y => (𝓡∂ 2).symm (g.symm ((𝓡∂ 2) y))
      source := (𝓡∂ 2) ⁻¹' g.source
      target := (𝓡∂ 2) ⁻¹' g.target
      map_source' := fun y hy => by
        rw [mem_preimage, (𝓡∂ 2).right_inv (ht (g.map_source hy))]
        exact g.map_source hy
      map_target' := fun y hy => by
        rw [mem_preimage, (𝓡∂ 2).right_inv (hs (g.map_target hy))]
        exact g.map_target hy
      left_inv' := fun y hy => by
        rw [(𝓡∂ 2).right_inv (ht (g.map_source hy)), g.left_inv hy, (𝓡∂ 2).left_inv]
      right_inv' := fun y hy => by
        rw [(𝓡∂ 2).right_inv (hs (g.map_target hy)), g.right_inv hy, (𝓡∂ 2).left_inv]
      open_source := g.open_source.preimage (𝓡∂ 2).continuous
      open_target := g.open_target.preimage (𝓡∂ 2).continuous
      continuousOn_toFun := (𝓡∂ 2).continuous_symm.comp_continuousOn
        (g.continuousOn.comp (𝓡∂ 2).continuous.continuousOn fun _ hy => hy)
      continuousOn_invFun := (𝓡∂ 2).continuous_symm.comp_continuousOn
        (g.symm.continuousOn.comp (𝓡∂ 2).continuous.continuousOn fun _ hy => hy) }
  refine ⟨φ ≫ₕ h, ?_, rfl, fun x hx => (𝓡∂ 2).right_inv (ht (g.map_source hx))⟩
  refine (φ ≫ₕ h).mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · exact (𝓡∂ 2).contMDiffOn_symm.comp (hg.contMDiffOn.comp
      ((φ.contMDiffOn_extend hφ).mono inter_subset_left) fun x hx => hx.2)
      fun x hx => ht (g.map_source hx.2)
  · refine (contMDiffOn_symm_of_mem_maximalAtlas hφ).comp ((𝓡∂ 2).contMDiffOn_symm.comp
      ((hg'.contMDiffOn.comp (ModelWithCorners.contMDiff (𝓡∂ 2)).contMDiffOn fun y hy => hy.1)) ?_)
      fun y hy => hy.2
    exact fun y hy => hs (g.map_target hy.1)

/-- **A circle is straight at its interior points.** -/
theorem Disc.exists_straight_rim (D : Disc X) {x : X} (hx : x ∈ D.rim)
    (hxi : ¬ (𝓡∂ 2).IsBoundaryPoint x) :
    ∃ (W : Disc X) (t : ℝ), W.centrePt = x ∧
      IsStar D.rim W ![fun _ => t, fun _ => t + π] := by
  set c := D.centre with hc
  set R := D.radius with hR
  obtain ⟨a, ha⟩ := exists_polar_eq c (D.coord x)
  rw [mem_sphere.1 hx.2, ← hR] at ha
  set e := dir a with he
  set f := dir (a + π / 2) with hf
  have hRpos : 0 < R := D.radius_pos
  have hex : ∀ z : Plane, z = ⟪z, e⟫ • e + ⟪z, f⟫ • f := fun z => by
    have h := Real.sin_sq_add_cos_sq a
    ext i
    fin_cases i <;> simp [he, hf, PiLp.inner_apply, Fin.sum_univ_two, cos_add_pi_div_two,
      sin_add_pi_div_two]
    · linear_combination -(z 0) * h
    · linear_combination -(z 1) * h
  have hie : ∀ u v : ℝ, ⟪u • e + v • f, e⟫ = u ∧ ⟪u • e + v • f, f⟫ = v := fun u v => by
    have h := Real.sin_sq_add_cos_sq a
    simp only [he, hf, PiLp.inner_apply, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply,
      dir_zero_apply, dir_one_apply, cos_add_pi_div_two, sin_add_pi_div_two, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    constructor
    · linear_combination u * h
    · linear_combination v * h
  have hnorm : ∀ z : Plane, ‖z‖ ^ 2 = ⟪z, e⟫ ^ 2 + ⟪z, f⟫ ^ 2 := fun z => by
    rw [← real_inner_self_eq_norm_sq]
    have h := congrArg (fun w => ⟪z, w⟫) (hex z)
    simp only [inner_add_right, real_inner_smul_right] at h
    linear_combination h
  -- the radius and a transversal coordinate
  set back : Plane → Plane := fun w =>
    c + (√((w 0 + R - 1) ^ 2 - w 1 ^ 2) • e + w 1 • f) with hback
  have hback_c : Continuous back := by fun_prop
  let g : OpenPartialHomeomorph Plane Plane :=
    { toFun := fun z => !₂[‖z - c‖ - R + 1, ⟪z - c, f⟫]
      invFun := back
      source := {z | 0 < ⟪z - c, e⟫ ∧ R - 1 < ‖z - c‖ ∧ 0 < z 0}
      target := {w | |w 1| < w 0 + R - 1 ∧ 0 < w 0 ∧ 0 < back w 0}
      map_source' := fun z hz => by
        have hn := hnorm (z - c)
        have hd : √(((‖z - c‖ - R + 1) + R - 1) ^ 2 - ⟪z - c, f⟫ ^ 2) = ⟪z - c, e⟫ := by
          rw [show ((‖z - c‖ - R + 1) + R - 1) ^ 2 - ⟪z - c, f⟫ ^ 2 = ⟪z - c, e⟫ ^ 2 by
            rw [show (‖z - c‖ - R + 1) + R - 1 = ‖z - c‖ by ring, hn]; ring]
          exact Real.sqrt_sq hz.1.le
        refine ⟨?_, ?_, ?_⟩
        · show |⟪z - c, f⟫| < ‖z - c‖ - R + 1 + R - 1
          rw [show ‖z - c‖ - R + 1 + R - 1 = ‖z - c‖ by ring]
          refine abs_lt_of_sq_lt_sq ?_ (norm_nonneg _)
          rw [hn]
          nlinarith [hz.1]
        · show 0 < ‖z - c‖ - R + 1
          linarith [hz.2.1]
        · show 0 < back !₂[‖z - c‖ - R + 1, ⟪z - c, f⟫] 0
          simp only [hback, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hd, ← hex, add_sub_cancel]
          exact hz.2.2
      map_target' := fun w hw => by
        have hpos : 0 < (w 0 + R - 1) ^ 2 - w 1 ^ 2 := by
          nlinarith [sq_abs (w 1), abs_nonneg (w 1), hw.1]
        refine ⟨?_, ?_, hw.2.2⟩
        · rw [hback, add_sub_cancel_left, (hie _ _).1]
          exact Real.sqrt_pos.2 hpos
        · rw [hback, add_sub_cancel_left, ← Real.sqrt_sq (norm_nonneg _), hnorm, (hie _ _).1,
            (hie _ _).2, Real.sq_sqrt hpos.le, sub_add_cancel,
            Real.sqrt_sq (by linarith [hw.1, abs_nonneg (w 1)])]
          linarith [hw.2.1]
      left_inv' := fun z hz => by
        have hn := hnorm (z - c)
        simp only [hback, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show ((‖z - c‖ - R + 1) + R - 1) ^ 2 - ⟪z - c, f⟫ ^ 2 = ⟪z - c, e⟫ ^ 2 by
            rw [show (‖z - c‖ - R + 1) + R - 1 = ‖z - c‖ by ring, hn]; ring,
          Real.sqrt_sq hz.1.le, ← hex, add_sub_cancel]
      right_inv' := fun w hw => by
        have hpos : 0 ≤ (w 0 + R - 1) ^ 2 - w 1 ^ 2 := by
          nlinarith [sq_abs (w 1), abs_nonneg (w 1), hw.1]
        have hn : ‖back w - c‖ = w 0 + R - 1 := by
          rw [← Real.sqrt_sq (norm_nonneg _), hnorm, hback, add_sub_cancel_left, (hie _ _).1,
            (hie _ _).2, Real.sq_sqrt hpos, sub_add_cancel,
            Real.sqrt_sq (by linarith [hw.1, abs_nonneg (w 1)])]
        have hv : ⟪back w - c, f⟫ = w 1 := by rw [hback, add_sub_cancel_left, (hie _ _).2]
        rw [hn, hv]
        ext i
        fin_cases i
        · show w 0 + R - 1 - R + 1 = w 0
          ring
        · rfl
      open_source := by
        simp only [Set.ofPred_and]
        exact (isOpen_lt continuous_const (by fun_prop)).inter
          ((isOpen_lt continuous_const (by fun_prop)).inter
            (isOpen_lt continuous_const (by fun_prop)))
      open_target := by
        simp only [Set.ofPred_and]
        exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
          ((isOpen_lt continuous_const (by fun_prop)).inter
            (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp hback_c)))
      continuousOn_toFun := by fun_prop
      continuousOn_invFun := hback_c.continuousOn }
  have hg : ContDiffOn ℝ ∞ g g.source := by
    intro z hz
    refine ContDiffAt.contDiffWithinAt ?_
    have hne : z - c ≠ 0 := fun h => by
      have h1 : 0 < ⟪z - c, e⟫ := hz.1
      rw [h, inner_zero_left] at h1
      exact lt_irrefl _ h1
    refine (contDiffAt_piLp 2).2 fun i => ?_
    fin_cases i
    · exact (((contDiffAt_id.sub contDiffAt_const).norm ℝ hne).sub contDiffAt_const).add
        contDiffAt_const
    · exact (contDiffAt_id.sub contDiffAt_const).inner ℝ contDiffAt_const
  have hg' : ContDiffOn ℝ ∞ g.symm g.target := by
    intro w hw
    refine ContDiffAt.contDiffWithinAt ?_
    have hpos : (w 0 + R - 1) ^ 2 - w 1 ^ 2 ≠ 0 := by
      nlinarith [sq_abs (w 1), abs_nonneg (w 1), hw.1]
    have h0 : ∀ i, ContDiffAt ℝ ∞ (fun w : Plane => w i) w := fun i =>
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.contDiffAt
    exact contDiffAt_const.add ((((((h0 0).add contDiffAt_const).sub contDiffAt_const).pow 2).sub
      ((h0 1).pow 2) |>.sqrt hpos |>.smul contDiffAt_const).add ((h0 1).smul contDiffAt_const))
  obtain ⟨ψ, hψ, hψs, hψe⟩ := exists_chart_comp D.chart_mem g hg hg'
    (fun z hz => le_of_lt (α := ℝ) hz.2.2) (fun w hw => le_of_lt (α := ℝ) hw.2.1)
  -- a small disc around the point
  have hxe : D.coord x - c = R • e := by rw [← ha, polar, add_sub_cancel_left]
  have hxn : ‖D.coord x - c‖ = R := by
    rw [hxe, norm_smul, norm_dir, mul_one, Real.norm_eq_abs, abs_of_pos hRpos]
  have hxg : D.coord x ∈ g.source := by
    refine ⟨?_, by rw [hxn]; linarith, lt_of_le_of_ne (α := ℝ) (D.coord_nonneg hx.1) fun h =>
      hxi ((isBoundaryPoint_iff_zero D.chart hx.1).2 h.symm)⟩
    rw [hxe, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_dir]
    simpa using hRpos
  have hxψ : x ∈ ψ.source := hψs ▸ ⟨hx.1, hxg⟩
  obtain ⟨W, hWc, hWcen, hWx⟩ := Disc.exists_centred hψ hxψ
  have hWe : ∀ y ∈ W.carrier, D.coord y ∈ g.source ∧
      W.coord y = !₂[‖D.coord y - c‖ - R + 1, ⟪D.coord y - c, f⟫] := fun y hy => by
    have hy' : y ∈ ψ.source := hWc ▸ hy.1
    rw [hψs] at hy'
    exact ⟨hy'.2, by rw [Disc.coord, hWc]; exact hψe y hy'.2⟩
  have hW0 : W.centre = !₂[1, 0] := by
    rw [hWcen, hψe x hxg]
    show !₂[‖D.coord x - c‖ - R + 1, ⟪D.coord x - c, f⟫] = _
    rw [hxn, hxe, real_inner_smul_left, show ⟪e, f⟫ = 0 by
      simpa using (hie 1 0).2]
    simp
  refine ⟨W, π / 2, hWx, ⟨two_pos, fun j => ?_, fun j => ?_, ?_, ?_⟩⟩
  · fin_cases j <;> exact continuous_const
  · fin_cases j <;> exact contDiffOn_const
  · intro ρ _ i j hij
    have h0 := congrArg (fun z : Plane => z 1) hij
    fin_cases i <;> fin_cases j <;> simp [Real.sin_add_pi] at h0 ⊢ <;> linarith
  · rw [rays_straight W.radius_pos.le, hW0]
    ext z
    constructor
    · rintro ⟨y, ⟨hyr, hy⟩, rfl⟩
      obtain ⟨-, hye⟩ := hWe y hy
      have hn : ‖D.coord y - c‖ = R := by rw [← dist_eq_norm]; exact mem_sphere.1 hyr.2
      have hd := mem_closedBall.1 hy.2
      rw [hW0, hye, hn, dist_eq_norm] at hd
      refine ⟨⟪D.coord y - c, f⟫, abs_le.1 (le_of_le_of_eq ?_ rfl), ?_⟩
      · refine le_trans (le_of_eq ?_) hd
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
      · rw [hye, hn]
        ext i
        fin_cases i <;> simp
    · rintro ⟨u, hu, rfl⟩
      have hz : (!₂[1, 0] : Plane) + u • dir (π / 2) = !₂[1, u] := by
        ext i
        fin_cases i <;> simp
      show (!₂[1, 0] : Plane) + u • dir (π / 2) ∈ _
      rw [hz]
      have hball : (!₂[1, u] : Plane) ∈ closedBall W.centre W.radius := by
        rw [hW0, mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
        simpa [Fin.sum_univ_two, Real.sqrt_sq_eq_abs] using abs_le.2 hu
      have ht := W.mem_target hball (show (0 : ℝ) ≤ (1 : ℝ) from zero_le_one)
      set y := W.coord.symm !₂[1, u]
      have hye' : W.coord y = !₂[1, u] := W.coord.right_inv ht
      have hy : y ∈ W.carrier := ⟨W.coord_source ▸ W.coord.map_target ht, by
        rw [mem_preimage, hye']; exact hball⟩
      refine ⟨y, ⟨⟨?_, ?_⟩, hy⟩, hye'⟩
      · have := hy.1
        rw [hWc, hψs] at this
        exact this.1
      · obtain ⟨-, hye⟩ := hWe y hy
        rw [hye'] at hye
        have h0 := congrArg (fun z : Plane => z 0) hye
        simp only [Matrix.cons_val_zero] at h0
        show dist (D.coord y) c = R
        rw [dist_eq_norm]
        linarith

end

end DefectTQFT.Net

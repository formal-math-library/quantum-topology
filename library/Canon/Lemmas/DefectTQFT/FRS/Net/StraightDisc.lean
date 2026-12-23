/-
Regular curves and the boundary are straight lines in suitable discs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.SegmentExistence
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.HalfSpaceAffineChart
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Straightening

Near an inner point through which it runs as a regular curve, and near a boundary point around
which it is the boundary, a set is a straight line in some disc.

## Main results

* `DefectTQFT.Net.exists_interior_chart`: charts changed by a local diffeomorphism of the plane.
* `DefectTQFT.Net.exists_straight_of_curve`: straight lines along regular curves.
* `DefectTQFT.Net.exists_straight_of_boundary`: straight lines along the boundary.
-/

open Set Filter Metric Topology Real
open scoped Manifold ContDiff

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- A chart followed by a local diffeomorphism of the plane, where both take values off the
boundary line, is a chart. -/
theorem exists_interior_chart {φ : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X) (g : OpenPartialHomeomorph Plane Plane)
    (hg : ContDiffOn ℝ ∞ g g.source) (hg' : ContDiffOn ℝ ∞ g.symm g.target) :
    ∃ ψ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X,
      ψ.source = {y | y ∈ φ.source ∧ 0 < φ.extend (𝓡∂ 2) y 0 ∧ φ.extend (𝓡∂ 2) y ∈ g.source ∧
        0 < g (φ.extend (𝓡∂ 2) y) 0} ∧
      ∀ y ∈ ψ.source, ψ.extend (𝓡∂ 2) y = g (φ.extend (𝓡∂ 2) y) := by
  have hrange : ∀ z : Plane, 0 < z 0 → z ∈ range (𝓡∂ 2) := fun z hz => range_model ▸ hz.le
  have hopen : ∀ (f : OpenPartialHomeomorph Plane Plane),
      IsOpen {z : Plane | z ∈ f.source ∧ 0 < f z 0} := fun f => by
    exact f.isOpen_inter_preimage
      (isOpen_lt continuous_const (by fun_prop : Continuous fun z : Plane => z 0))
  have hpos : IsOpen {z : Plane | 0 < z 0} := isOpen_lt continuous_const (by fun_prop)
  set S : Set Plane := {z | 0 < z 0} ∩ {z | z ∈ g.source ∧ 0 < g z 0}
  set T : Set Plane := {z | 0 < z 0} ∩ {z | z ∈ g.target ∧ 0 < g.symm z 0}
  let e : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2) :=
    { toFun := fun w => (𝓡∂ 2).symm (g ((𝓡∂ 2) w))
      invFun := fun w => (𝓡∂ 2).symm (g.symm ((𝓡∂ 2) w))
      source := (𝓡∂ 2) ⁻¹' S
      target := (𝓡∂ 2) ⁻¹' T
      map_source' := fun w hw => by
        show (𝓡∂ 2) ((𝓡∂ 2).symm (g ((𝓡∂ 2) w))) ∈ T
        rw [(𝓡∂ 2).right_inv (hrange _ hw.2.2)]
        exact ⟨hw.2.2, g.map_source hw.2.1, by rw [g.left_inv hw.2.1]; exact hw.1⟩
      map_target' := fun w hw => by
        show (𝓡∂ 2) ((𝓡∂ 2).symm (g.symm ((𝓡∂ 2) w))) ∈ S
        rw [(𝓡∂ 2).right_inv (hrange _ hw.2.2)]
        exact ⟨hw.2.2, g.map_target hw.2.1, by rw [g.right_inv hw.2.1]; exact hw.1⟩
      left_inv' := fun w hw => by
        show (𝓡∂ 2).symm (g.symm ((𝓡∂ 2) ((𝓡∂ 2).symm (g ((𝓡∂ 2) w))))) = w
        rw [(𝓡∂ 2).right_inv (hrange _ hw.2.2), g.left_inv hw.2.1, (𝓡∂ 2).left_inv]
      right_inv' := fun w hw => by
        show (𝓡∂ 2).symm (g ((𝓡∂ 2) ((𝓡∂ 2).symm (g.symm ((𝓡∂ 2) w))))) = w
        rw [(𝓡∂ 2).right_inv (hrange _ hw.2.2), g.right_inv hw.2.1, (𝓡∂ 2).left_inv]
      open_source := (hpos.inter (hopen g)).preimage (𝓡∂ 2).continuous
      open_target := (hpos.inter (hopen g.symm)).preimage (𝓡∂ 2).continuous
      continuousOn_toFun := (𝓡∂ 2).continuous_symm.comp_continuousOn
        (g.continuousOn.comp (𝓡∂ 2).continuous.continuousOn fun w hw => hw.2.1)
      continuousOn_invFun := (𝓡∂ 2).continuous_symm.comp_continuousOn
        (g.continuousOn_symm.comp (𝓡∂ 2).continuous.continuousOn fun w hw => hw.2.1) }
  have he : e ∈ contDiffGroupoid ∞ (𝓡∂ 2) := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    refine ⟨(hg.mono fun z hz => ?_).congr fun z hz => ?_,
      (hg'.mono fun z hz => ?_).congr fun z hz => ?_⟩
    · have h : (𝓡∂ 2) ((𝓡∂ 2).symm z) ∈ S := hz.1
      rw [(𝓡∂ 2).right_inv hz.2] at h
      exact h.2.1
    · have h : (𝓡∂ 2) ((𝓡∂ 2).symm z) ∈ S := hz.1
      rw [(𝓡∂ 2).right_inv hz.2] at h
      show (𝓡∂ 2) ((𝓡∂ 2).symm (g ((𝓡∂ 2) ((𝓡∂ 2).symm z)))) = g z
      rw [(𝓡∂ 2).right_inv hz.2, (𝓡∂ 2).right_inv (hrange _ h.2.2)]
    · have h : (𝓡∂ 2) ((𝓡∂ 2).symm z) ∈ T := hz.1
      rw [(𝓡∂ 2).right_inv hz.2] at h
      exact h.2.1
    · have h : (𝓡∂ 2) ((𝓡∂ 2).symm z) ∈ T := hz.1
      rw [(𝓡∂ 2).right_inv hz.2] at h
      show (𝓡∂ 2) ((𝓡∂ 2).symm (g.symm ((𝓡∂ 2) ((𝓡∂ 2).symm z)))) = g.symm z
      rw [(𝓡∂ 2).right_inv hz.2, (𝓡∂ 2).right_inv (hrange _ h.2.2)]
  exact ⟨φ.trans e, Manifold.trans_mem_maximalAtlas_of_mem_groupoid hφ he, rfl,
    fun y hy => (𝓡∂ 2).right_inv (hrange _ hy.2.2.2)⟩

/-- **A regular curve is a straight line.** If near the inner point `c s₀` the set `G` consists of
the points of the curve `c` near that time, it is a straight line in a disc around this point. -/
theorem exists_straight_of_curve [IsManifold (𝓡∂ 2) ∞ X] {G : Set X} {c : ℝ → X} {s₀ : ℝ}
    (hi : (𝓡∂ 2).IsInteriorPoint (c s₀))
    (hcev : ∀ᶠ s in 𝓝 s₀, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c s)
    (hv : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) c s₀ (1 : ℝ) ≠ 0)
    (hG : ∀ᶠ s in 𝓝 s₀, c s ∈ G) (hback : ∀ J ∈ 𝓝 s₀, ∀ᶠ y in 𝓝 (c s₀), y ∈ G → y ∈ c '' J) :
    ∃ (W : Disc X) (t : ℝ), W.centrePt = c s₀ ∧
      IsStar G W ![fun _ => t, fun _ => t + π] := by
  have hc := hcev.self_of_nhds
  set φ := chartAt (EuclideanHalfSpace 2) (c s₀)
  set e := φ.extend (𝓡∂ 2) with he
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X := IsManifold.chart_mem_maximalAtlas _
  have hx : c s₀ ∈ φ.source := mem_chart_source _ _
  have h0 : 0 < e (c s₀) 0 := by
    refine lt_of_le_of_ne (extend_target_subset φ (e.map_source (by rwa [φ.extend_source]))) ?_
    intro h
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hi
      ((isBoundaryPoint_iff_zero φ hx).2 h.symm)
  set γ : ℝ → Plane := fun s => e (c s) with hγ
  have hγat : ContDiffAt ℝ ∞ γ s₀ :=
    ((φ.contMDiffAt_extend hφ hx).comp s₀ hc).contDiffAt
  obtain ⟨v, hvd⟩ : ∃ v, HasDerivAt γ v s₀ := ⟨_, (hγat.differentiableAt (by simp)).hasDerivAt⟩
  have hv0 : v ≠ 0 := by
    intro h
    have hder : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) γ s₀ (1 : ℝ) = (0 : Plane) := by
      rw [mfderiv_eq_fderiv]
      show fderiv ℝ γ s₀ 1 = 0
      rw [hvd.hasFDerivAt.fderiv, h]
      simp
    exact hv ((isInvertible_mfderiv_extChartAt (mem_extChartAt_source (c s₀))).injective
      (((mfderiv_comp_apply s₀ ((φ.contMDiffAt_extend hφ hx).mdifferentiableAt (by simp))
        (hc.mdifferentiableAt (by simp)) (1 : ℝ)).symm.trans hder).trans (map_zero _).symm))
  obtain ⟨J, hJsub, hJo, hJ₀⟩ := _root_.mem_nhds_iff.1 (hcev.and
    (hG.and (hc.continuousAt.eventually_mem (φ.open_source.mem_nhds hx))))
  have hγJ : ContDiffOn ℝ ∞ γ J := fun s hs =>
    ((φ.contMDiffAt_extend hφ (hJsub hs).2.2).comp s (hJsub hs).1).contDiffAt.contDiffWithinAt
  set n : Plane := !₂[-v 1, v 0]
  set F : Plane → Plane := fun z => γ (s₀ + z 1) + z 0 • n with hF
  set V : Set Plane := {z | s₀ + z 1 ∈ J}
  have hVo : IsOpen V := hJo.preimage (by fun_prop)
  have hV0 : (0 : Plane) ∈ V := by simpa [V] using hJ₀
  set A₀ : Plane →L[ℝ] Plane := (EuclideanSpace.proj (1 : Fin 2)).smulRight v +
    (EuclideanSpace.proj (0 : Fin 2)).smulRight n with hA₀
  have hinj : Function.Injective A₀ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have h₀ := congrArg (fun w : Plane => w 0) hz
    have h₁ := congrArg (fun w : Plane => w 1) hz
    simp [hA₀, n] at h₀ h₁
    have hn : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := fun h => hv0 (by
      ext i
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])
    have e1 : z 1 * (v 0 ^ 2 + v 1 ^ 2) = 0 := by linear_combination v 0 * h₀ + v 1 * h₁
    have e0 : z 0 * (v 0 ^ 2 + v 1 ^ 2) = 0 := by linear_combination v 0 * h₁ - v 1 * h₀
    ext i
    fin_cases i
    · exact (mul_eq_zero.1 e0).resolve_right hn
    · exact (mul_eq_zero.1 e1).resolve_right hn
  set A : Plane ≃L[ℝ] Plane :=
    (LinearEquiv.ofInjectiveEndo A₀.toLinearMap hinj).toContinuousLinearEquiv
  have hFA : HasFDerivAt F (A : Plane →L[ℝ] Plane) 0 := by
    have h1 : HasFDerivAt (fun z : Plane => s₀ + z 1)
        (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ) 0 :=
      (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.const_add s₀
    have h2 : HasFDerivAt (fun z : Plane => z 0 • n)
        ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).smulRight n) 0 :=
      ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).smulRight n).hasFDerivAt
    have hvd' : HasDerivAt γ v (s₀ + (0 : Plane) 1) := by simpa using hvd
    refine ((hvd'.hasFDerivAt.comp (0 : Plane) h1).add h2).congr_fderiv ?_
    ext z
    rfl
  have hFs : ContDiffOn ℝ ∞ F V := by
    exact (hγJ.comp (contDiffOn_const.add
      (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.contDiffOn) fun z hz => hz).add
      ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).smulRight n).contDiff.contDiffOn
  obtain ⟨Γ, hΓ0, hΓV, hΓF, hΓ, hΓ'⟩ :=
    Manifold.exists_openPartialHomeomorph_contDiffOn hVo hV0 hFs hFA
  -- the chart in which the curve is the line of first coordinate `1`
  set one : Plane := !₂[1, 0] with hone
  let g : OpenPartialHomeomorph Plane Plane :=
    Γ.symm.trans (Homeomorph.addRight one).toOpenPartialHomeomorph
  obtain ⟨ψ, hψ, hψsrc, hψe⟩ := exists_interior_chart hφ g
    ((hΓ'.mono fun z hz => hz.1).add contDiffOn_const)
    (hΓ.comp (contDiffOn_id.add contDiffOn_const) fun z hz => hz.2)
  have hline : ∀ u : ℝ, s₀ + u ∈ J → F !₂[0, u] = γ (s₀ + u) := fun u _ => by simp [hF]
  have hF0 : F 0 = e (c s₀) := by simp [hF, hγ]
  have hxψ : c s₀ ∈ ψ.source := by
    rw [hψsrc]
    refine ⟨hx, h0, ⟨hF0 ▸ hΓF 0 ▸ Γ.map_source hΓ0, mem_univ _⟩, ?_⟩
    show 0 < (Γ.symm (e (c s₀)) + one) 0
    rw [← hF0, ← hΓF, Γ.left_inv hΓ0]
    simp [hone]
  have hcentre : ψ.extend (𝓡∂ 2) (c s₀) = one := by
    rw [hψe _ hxψ]
    show Γ.symm (e (c s₀)) + one = one
    rw [← hF0, ← hΓF, Γ.left_inv hΓ0, zero_add]
  obtain ⟨D, hDc, hDce, hDp⟩ := Disc.exists_centred hψ hxψ
  obtain ⟨δ, hδ, hδsub⟩ : ∃ δ > 0, ∀ u : ℝ, |u| < δ → !₂[0, u] ∈ Γ.source := by
    have hcont : Continuous fun u : ℝ => (!₂[0, u] : Plane) := by fun_prop
    obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 (Γ.open_source.preimage hcont) 0 (by
      show (!₂[0, 0] : Plane) ∈ Γ.source
      rwa [show (!₂[0, 0] : Plane) = 0 by ext i; fin_cases i <;> simp])
    exact ⟨δ, hδ, fun u hu => h (by simpa using hu)⟩
  have hJδ : Ioo (s₀ - δ) (s₀ + δ) ∩ J ∈ 𝓝 s₀ :=
    inter_mem (Ioo_mem_nhds (by linarith) (by linarith)) (hJo.mem_nhds hJ₀)
  obtain ⟨r₀, hr₀, hr₀D, hsmall⟩ := D.exists_shrink_subset
    (U := {y | y ∈ G → y ∈ c '' (Ioo (s₀ - δ) (s₀ + δ) ∩ J)}) (hDp ▸ hback _ hJδ)
  refine ⟨D.shrink r₀ hr₀ hr₀D, π / 2, ?_, ?_⟩
  · exact hDp
  have hcoord : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ) ∩ J, c s ∈ ψ.source →
      ψ.extend (𝓡∂ 2) (c s) = !₂[1, s - s₀] := by
    intro s hs hsrc
    have hu : !₂[0, s - s₀] ∈ Γ.source :=
      hδsub _ (abs_lt.2 ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩)
    rw [hψe _ hsrc]
    show Γ.symm (e (c s)) + one = _
    rw [show e (c s) = Γ !₂[0, s - s₀] by
      rw [hΓF, hline _ (by rw [add_sub_cancel]; exact hs.2), add_sub_cancel], Γ.left_inv hu]
    ext i
    fin_cases i <;> simp [hone]
  have hDcoord : D.coord = ψ.extend (𝓡∂ 2) := by rw [Disc.coord, hDc]
  have hpolar : ∀ u : ℝ, polar D.centre u (π / 2) = !₂[1, u] := fun u => by
    rw [hDce, hcentre]
    ext i
    fin_cases i <;> simp [polar, hone]
  refine ⟨by norm_num, fun j => ?_, fun j => ?_, ?_, ?_⟩
  · fin_cases j <;> exact continuous_const
  · fin_cases j <;> exact contDiffOn_const
  · intro ρ _ i j hij
    fin_cases i <;> fin_cases j <;> simp [dir] at hij ⊢
    all_goals linarith
  show D.coord '' (G ∩ (D.shrink r₀ hr₀ hr₀D).carrier) =
    rays D.centre ![fun _ => π / 2, fun _ => π / 2 + π] r₀
  rw [rays_straight hr₀.le]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, ⟨hyG, hy⟩, rfl⟩
    obtain ⟨s, hs, rfl⟩ := hsmall r₀ hr₀ hr₀D le_rfl hy hyG
    have hsrc : c s ∈ ψ.source := hDc ▸ hy.1
    refine ⟨s - s₀, ?_, ?_⟩
    · have hd : dist (D.coord (c s)) D.centre ≤ r₀ := hy.2
      rw [hDcoord, hcoord s hs hsrc, ← hpolar, dist_polar] at hd
      exact abs_le.1 hd
    · show polar D.centre (s - s₀) (π / 2) = _
      rw [hpolar, hDcoord, hcoord s hs hsrc]
  · rintro _ ⟨u, hu, rfl⟩
    show polar D.centre u (π / 2) ∈ _
    have hz : polar D.centre u (π / 2) ∈ closedBall D.centre r₀ := by
      rw [mem_closedBall, dist_polar]
      exact abs_le.2 hu
    have hup : polar D.centre u (π / 2) ∈ upper := by rw [hpolar]; simp [upper]
    have hw := D.mem_target (closedBall_subset_closedBall hr₀D hz) hup
    set y := D.coord.symm (polar D.centre u (π / 2)) with hy
    have hyc : y ∈ (D.shrink r₀ hr₀ hr₀D).carrier :=
      ⟨D.coord_source ▸ D.coord.map_target hw, show D.coord y ∈ closedBall D.centre r₀ by
        rw [hy, D.coord.right_inv hw]; exact hz⟩
    refine ⟨y, ⟨?_, hyc⟩, D.coord.right_inv hw⟩
    have hsrc : y ∈ ψ.source := hDc ▸ hyc.1
    have heq : g (e y) = polar D.centre u (π / 2) := by
      rw [← hψe y hsrc, ← hDcoord, hy, D.coord.right_inv hw]
    rw [hψsrc] at hsrc
    have hΓy : Γ.symm (e y) = !₂[0, u] := by
      have h' : Γ.symm (e y) + one = polar D.centre u (π / 2) := heq
      rw [hpolar, ← eq_sub_iff_add_eq] at h'
      rw [h']
      ext i
      fin_cases i <;> simp [hone]
    have huV : s₀ + u ∈ J := by
      have := hΓV (Γ.map_target hsrc.2.2.1.1)
      rw [hΓy] at this
      simpa [V] using this
    have hey : e y = γ (s₀ + u) := by
      rw [← hline u huV, ← hΓy, ← hΓF, Γ.right_inv hsrc.2.2.1.1]
    rw [e.injOn (by rw [φ.extend_source]; exact hsrc.1)
      (by rw [φ.extend_source]; exact (hJsub huV).2.2) hey]
    exact (hJsub huV).2.1

/-- **The boundary is a straight line.** If near a boundary point the set `G` is the boundary, it
is a straight line in a disc around this point. -/
theorem exists_straight_of_boundary [IsManifold (𝓡∂ 2) ∞ X] {G : Set X} {x : X}
    (hx : (𝓡∂ 2).IsBoundaryPoint x) (hG : ∀ᶠ y in 𝓝 x, y ∈ G ↔ (𝓡∂ 2).IsBoundaryPoint y) :
    ∃ (W : Disc X) (t : ℝ), W.centrePt = x ∧
      IsStar G W ![fun _ => t, fun _ => t + π] := by
  obtain ⟨D, hDc, -, hDp⟩ := Disc.exists_centred
    (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 2) (n := ∞) x)
    (mem_chart_source (EuclideanHalfSpace 2) x)
  have h0 : D.centre 0 = 0 := D.isBoundaryPoint_centrePt_iff.1 (hDp.symm ▸ hx)
  obtain ⟨r₀, hr₀, hr₀D, hsmall⟩ := D.exists_shrink_subset (hDp.symm ▸ hG)
  refine ⟨D.shrink r₀ hr₀ hr₀D, π / 2, hDp, by norm_num, fun j => ?_, fun j => ?_, ?_, ?_⟩
  · fin_cases j <;> exact continuous_const
  · fin_cases j <;> exact contDiffOn_const
  · intro ρ _ i j hij
    fin_cases i <;> fin_cases j <;> simp [dir] at hij ⊢
    all_goals linarith
  show D.coord '' (G ∩ (D.shrink r₀ hr₀ hr₀D).carrier) =
    rays D.centre ![fun _ => π / 2, fun _ => π / 2 + π] r₀
  rw [rays_straight hr₀.le]
  have hline : ∀ u : ℝ, D.centre + u • dir (π / 2) = !₂[0, D.centre 1 + u] := fun u => by
    ext i
    fin_cases i <;> simp [dir, h0]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, ⟨hyG, hy⟩, rfl⟩
    have hb := (isBoundaryPoint_iff_zero D.chart hy.1).1
      (((hsmall r₀ hr₀ hr₀D le_rfl hy)).1 hyG)
    refine ⟨D.coord y 1 - D.centre 1, ?_, ?_⟩
    · have h1 := PiLp.dist_apply_le (p := 2) (D.coord y) D.centre 1
      rw [Real.dist_eq] at h1
      exact abs_le.1 (h1.trans hy.2)
    · show D.centre + (D.coord y 1 - D.centre 1) • dir (π / 2) = D.coord y
      rw [hline]
      ext i
      fin_cases i
      · exact hb.symm
      · simp
  · rintro _ ⟨u, hu, rfl⟩
    have hz : D.centre + u • dir (π / 2) ∈ closedBall D.centre r₀ := by
      rw [mem_closedBall, show D.centre + u • dir (π / 2) = polar D.centre u (π / 2) from rfl,
        dist_polar]
      exact abs_le.2 hu
    have hup : D.centre + u • dir (π / 2) ∈ upper := by rw [hline]; simp [upper]
    have hw := D.mem_target (closedBall_subset_closedBall hr₀D hz) hup
    have hy : D.coord.symm (D.centre + u • dir (π / 2)) ∈ (D.shrink r₀ hr₀ hr₀D).carrier :=
      ⟨D.coord_source ▸ D.coord.map_target hw,
        show D.coord (D.coord.symm _) ∈ closedBall D.centre r₀ by
          rw [D.coord.right_inv hw]; exact hz⟩
    refine ⟨_, ⟨(hsmall r₀ hr₀ hr₀D le_rfl hy).2 ((isBoundaryPoint_iff_zero D.chart hy.1).2 ?_),
      hy⟩, D.coord.right_inv hw⟩
    show D.coord (D.coord.symm _) 0 = 0
    rw [D.coord.right_inv hw, hline]
    simp

end

end DefectTQFT.Net

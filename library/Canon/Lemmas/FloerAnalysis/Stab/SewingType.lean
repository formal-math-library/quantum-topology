/-
The genus of the conformal sewing of two closed Riemann surfaces.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Geometry.Manifold.RiemannSurface.ConformalSewing
import Canon.Lemmas.RiemannSurface.Sewing.Hausdorff
import Canon.Lemmas.Surface.ClosedTypes.Boundary
import Canon.Lemmas.Surface.TypeUnion

/-!
# The genus of a conformal sewing

The conformal sewing of two closed Riemann surfaces along coordinate discs is the union of the
two surfaces with the open discs removed, along the common boundary circle.  So its genus is the
sum of the two genera.

## Main results

* `FloerAnalysis.Stab.isOfType_discCompl`: a closed surface without a coordinate disc has one
  boundary circle, the parametrised one.
* `FloerAnalysis.Stab.isOfType_conformalSewing`: the genus of the sewing.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

open BoundaryCoordinates

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] {n m : ℕ}

/-- The inverse of a point of the circle has norm one. -/
theorem norm_inv_circle (ζ : Circle) : ‖(ζ : ℂ)⁻¹‖ = 1 := by
  rw [norm_inv, Circle.norm_coe, inv_one]

/-- Every point of a space with charts in the complex plane is planar. -/
theorem isPlanarAt_of_chartedSpace (x : X) : Surface.IsPlanarAt x :=
  ⟨(chartAt ℂ x).transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph,
    mem_chart_source ℂ x⟩

/-- A coordinate disc extends to an open embedding of the plane that sends the open and the closed
unit disc onto the open and the closed coordinate disc, and the unit circle onto its rim. -/
theorem exists_planeChart (c : BoundaryCoordinates X n) (i : Fin n) :
    ∃ D : EuclideanSpace ℝ (Fin 2) → X, IsOpenEmbedding D ∧
      D '' ball 0 1 = (c.coord i).symm '' ball 0 1 ∧
      D '' sphere 0 1 = (c.coord i).symm '' sphere 0 1 := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
    (c.coord i).open_target (c.closedBall_subset i)
  set R : ℝ := 1 + δ with hR
  have hR1 : 1 < R := by linarith
  have hball : ball (0 : ℂ) R ⊆ (c.coord i).target := by
    refine fun w hw => hsub ?_
    rw [cthickening_closedBall hδ.le zero_le_one, mem_closedBall_zero_iff]
    rw [mem_ball_zero_iff, hR] at hw
    linarith
  set L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr with hL
  set r : ℝ := (Real.sqrt (R ^ 2 - 1))⁻¹ with hr
  have hpos : 0 < R ^ 2 - 1 := by nlinarith
  have hr0 : 0 < r := inv_pos.2 (Real.sqrt_pos.2 hpos)
  have hrsq : r ^ 2 * (R ^ 2 - 1) = 1 := by
    rw [hr, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  set g : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun v => R • (Homeomorph.unitBall (r • L.symm v) : ℂ) with hg
  have hgR : ∀ v, g v ∈ ball (0 : ℂ) R := by
    intro v
    rw [hg, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ R)]
    have := mem_ball_zero_iff.1 (Homeomorph.unitBall (r • L.symm v)).2
    nlinarith
  have hge : IsOpenEmbedding g :=
    ((Homeomorph.smulOfNeZero R (by linarith : R ≠ 0)).isOpenEmbedding.comp
      isOpen_ball.isOpenEmbedding_subtypeVal).comp
      (Homeomorph.unitBall.isOpenEmbedding.comp
        ((Homeomorph.smulOfNeZero r hr0.ne').isOpenEmbedding.comp
          L.symm.toHomeomorph.isOpenEmbedding))
  have hnorm : ∀ v, ‖g v‖ = R * r * ‖v‖ / Real.sqrt (1 + (r * ‖v‖) ^ 2) := by
    intro v
    rw [hg]
    simp only [Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply,
      norm_smul, norm_inv, Real.norm_eq_abs, LinearIsometryEquiv.norm_map]
    rw [abs_of_pos (by linarith : 0 < R), abs_of_pos hr0,
      abs_of_pos (Real.sqrt_pos.2 (by positivity))]
    ring
  have hcmp : ∀ v, (‖g v‖ < 1 ↔ ‖v‖ < 1) ∧ (‖g v‖ = 1 ↔ ‖v‖ = 1) := by
    intro v
    have hs : 0 < Real.sqrt (1 + (r * ‖v‖) ^ 2) := Real.sqrt_pos.2 (by positivity)
    have h0 : 0 ≤ R * r * ‖v‖ := by positivity
    have hkey : (R * r * ‖v‖) ^ 2 - Real.sqrt (1 + (r * ‖v‖) ^ 2) ^ 2 = ‖v‖ ^ 2 - 1 := by
      rw [Real.sq_sqrt (by positivity)]
      linear_combination ‖v‖ ^ 2 * hrsq
    have hn := norm_nonneg v
    refine ⟨?_, ?_⟩
    · rw [hnorm, div_lt_one hs]
      constructor <;> intro h <;> nlinarith
    · rw [hnorm, div_eq_one_iff_eq hs.ne']
      constructor <;> intro h <;> nlinarith
  have hrange : ∀ w ∈ ball (0 : ℂ) R, ∃ v, g v = w := by
    intro w hw
    have hw' : R⁻¹ • w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at hw ⊢
      rwa [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ R), inv_mul_lt_iff₀
        (by linarith), mul_one]
    refine ⟨L (r⁻¹ • Homeomorph.unitBall.symm ⟨R⁻¹ • w, hw'⟩), ?_⟩
    rw [hg]
    simp only [LinearIsometryEquiv.symm_apply_apply, smul_inv_smul₀ hr0.ne',
      Homeomorph.apply_symm_apply]
    exact smul_inv_smul₀ (by linarith : R ≠ 0) w
  refine ⟨fun v => (c.coord i).symm (g v), ?_, ?_, ?_⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((c.coord i).continuousOn_symm.comp_continuous hge.continuous fun v => hball (hgR v))
      (fun v v' h => hge.injective ((c.coord i).symm.injOn (hball (hgR v)) (hball (hgR v')) h))
      fun O hO => ?_
    rw [← image_image (c.coord i).symm g O]
    exact (c.coord i).isOpen_image_symm_of_subset_target (hge.isOpenMap O hO)
      (image_subset_iff.2 fun v _ => hball (hgR v))
  · rw [← image_image (c.coord i).symm g]
    congr 1
    ext w
    refine ⟨?_, fun hw => ?_⟩
    · rintro ⟨v, hv, rfl⟩
      exact mem_ball_zero_iff.2 ((hcmp v).1.2 (mem_ball_zero_iff.1 hv))
    · obtain ⟨v, rfl⟩ := hrange w (ball_subset_ball hR1.le hw)
      exact ⟨v, mem_ball_zero_iff.2 ((hcmp v).1.1 (mem_ball_zero_iff.1 hw)), rfl⟩
  · rw [← image_image (c.coord i).symm g]
    congr 1
    ext w
    refine ⟨?_, fun hw => ?_⟩
    · rintro ⟨v, hv, rfl⟩
      exact mem_sphere_zero_iff_norm.2 ((hcmp v).2.2 (mem_sphere_zero_iff_norm.1 hv))
    · obtain ⟨v, rfl⟩ := hrange w (mem_ball_zero_iff.2 (by
        rw [mem_sphere_zero_iff_norm.1 hw]; exact hR1))
      exact ⟨v, mem_sphere_zero_iff_norm.2 ((hcmp v).2.1 (mem_sphere_zero_iff_norm.1 hw)), rfl⟩

/-- A closed surface without a coordinate disc has one boundary circle. -/
theorem isOfType_discCompl {g : ℕ} (h : Surface.IsOfType X g 0 0)
    (c : BoundaryCoordinates X n) (i : Fin n) : Surface.IsOfType ↥(c.discCompl i) g 1 0 := by
  obtain ⟨D, hD, hball, -⟩ := exists_planeChart c i
  have := h.compl_image_ball hD fun v => isPlanarAt_of_chartedSpace (D v)
  rwa [hball] at this

/-- The points of the boundary circle of the surface without a coordinate disc are not planar
there. -/
theorem not_isPlanarAt_boundaryParam [T2Space X] (c : BoundaryCoordinates X n) (i : Fin n)
    (ζ : Circle) :
    ¬ Surface.IsPlanarAt
      (⟨_, c.boundaryParam_mem_discCompl i ζ⟩ : ↥(c.discCompl i)) := by
  obtain ⟨D, hD, hball, hsphere⟩ := exists_planeChart c i
  have he : ((⋃ _ : Fin 1, D '' ball 0 1) ∪ (∅ : Set X))ᶜ = c.discCompl i := by
    rw [iUnion_const, union_empty, hball, BoundaryCoordinates.discCompl]
  intro hp
  have hp' := (Surface.isPlanarAt_homeomorph_iff (Homeomorph.setCongr he.symm)).2 hp
  refine (Surface.not_isPlanarAt_compl_discs_iff (fun _ => D) ∅ isPlanarAt_of_chartedSpace
    (fun _ => hD.continuous) finite_empty _).2 ?_ hp'
  rw [iUnion_const, hsphere]
  exact ⟨(ζ : ℂ)⁻¹, mem_sphere_zero_iff_norm.2 (norm_inv_circle ζ), rfl⟩

/-- The conformal sewing of closed surfaces of genus `g` and `h` has genus `g + h`. -/
theorem isOfType_conformalSewing [T2Space X] [T2Space Y] {g h : ℕ}
    (hX : Surface.IsOfType X g 0 0) (hY : Surface.IsOfType Y h 0 0)
    (c : BoundaryCoordinates X n) (i : Fin n) (d : BoundaryCoordinates Y m) (j : Fin m) :
    Surface.IsOfType (ConformalSewing c i d j) (g + h) 0 0 := by
  open ConformalSewing in
  have : T2Space (ConformalSewing c i d j) := ConformalSewing.t2Space c i d j
  have hA := isOfType_discCompl hX c i
  have hB := isOfType_discCompl hY d j
  have := hA.compactSpace
  have := hB.compactSpace
  let eA := (ConformalSewing.continuous_inl.isClosedEmbedding
    (ConformalSewing.inl_injective (c := c) (i := i) (d := d) (j := j))).isEmbedding.toHomeomorph
  let eB := (ConformalSewing.continuous_inr.isClosedEmbedding
    (ConformalSewing.inr_injective (c := c) (i := i) (d := d) (j := j))).isEmbedding.toHomeomorph
  set γ : Circle → ConformalSewing c i d j :=
    fun ζ => ConformalSewing.inl ⟨_, c.boundaryParam_mem_discCompl i ζ⟩ with hγ
  have hrim : ∀ ζ : Circle, γ ζ =
      ConformalSewing.inr ⟨_, d.boundaryParam_mem_discCompl j ζ⁻¹⟩ := by
    intro ζ
    refine ConformalSewing.inl_eq_inr_iff.2 ⟨(ζ : ℂ)⁻¹, norm_inv_circle ζ, rfl, ?_⟩
    show (d.coord j).symm (((ζ⁻¹ : Circle) : ℂ)⁻¹) = (d.coord j).symm (sewingRule (ζ : ℂ)⁻¹)
    rw [Circle.coe_inv, sewingRule, inv_inv]
  have hparam : Continuous fun ζ : Circle => c.boundaryParam i ζ :=
    (c.coord i).continuousOn_symm.comp_continuous
      (continuous_subtype_val.inv₀ fun ζ => Circle.coe_ne_zero ζ)
      fun ζ => c.mem_target_of_norm_le_one i (norm_inv_circle ζ).le
  have hinj : Function.Injective fun ζ : Circle => c.boundaryParam i ζ := by
    intro ζ ζ' h
    have := (c.coord i).symm.injOn (c.mem_target_of_norm_le_one i (norm_inv_circle ζ).le)
      (c.mem_target_of_norm_le_one i (norm_inv_circle ζ').le) h
    exact Circle.ext (inv_injective this)
  have hU := Surface.IsOfType.union_of_inter_eq_range (n₁ := 0) (n₂ := 0)
    (A := range (ConformalSewing.inl : c.discCompl i → ConformalSewing c i d j))
    (B := range (ConformalSewing.inr : d.discCompl j → ConformalSewing c i d j))
    (hA.of_homeomorph eA) (hB.of_homeomorph eB) (γ := γ)
    (ConformalSewing.continuous_inl.comp (hparam.subtype_mk _))
    (fun ζ ζ' h => hinj (congrArg Subtype.val (ConformalSewing.inl_injective h)))
    (by
      ext z
      constructor
      · rintro ⟨⟨x, rfl⟩, y, hy⟩
        obtain ⟨w, hw, hx, -⟩ := ConformalSewing.inl_eq_inr_iff.1 hy.symm
        refine ⟨⟨w⁻¹, mem_sphere_zero_iff_norm.2 (by rw [norm_inv, hw, inv_one])⟩, ?_⟩
        rw [hγ]
        refine congrArg ConformalSewing.inl (Subtype.ext ?_)
        show (c.coord i).symm ((w⁻¹)⁻¹) = x.1
        rw [inv_inv, hx]
      · rintro ⟨ζ, rfl⟩
        exact ⟨⟨_, rfl⟩, ⟨_, (hrim ζ).symm⟩⟩)
    (by
      rintro ⟨_, _⟩ ⟨ζ, rfl⟩
      exact fun hp => not_isPlanarAt_boundaryParam c i ζ
        ((Surface.isPlanarAt_homeomorph_iff eA).1 hp))
    (by
      rintro ⟨z, hz⟩ ⟨ζ, hζ⟩
      subst hζ
      intro hp
      refine not_isPlanarAt_boundaryParam d j ζ⁻¹
        ((Surface.isPlanarAt_homeomorph_iff eB).1 ?_)
      convert hp using 1
      exact Subtype.ext (hrim ζ).symm)
  refine hU.of_homeomorph ((Homeomorph.setCongr ?_).trans (Homeomorph.Set.univ _))
  refine eq_univ_of_forall fun z => Quot.inductionOn z ?_
  rintro (x | y)
  exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨y, rfl⟩]

end FloerAnalysis.Stab

/-
A one-holed torus cut out of the product of two circles by a smooth inequality.
-/
import Canon.Lemmas.Manifold.SublevelOfLevelSet
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Surface.ESurface
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A one-holed torus in the torus

The points `(u, w)` of the product of two unit circles with `13 Re u + 38 Re w ≤ 39` form a
compact surface with boundary, the torus less an open disc about `(1, 1)`.  The inclusion is
smooth, and the orientation is that pulled back from the torus.

## Main definitions

* `BordismPresentation.OneHoledTorus.Body`: the surface.
* `BordismPresentation.OneHoledTorus.toTorus`: its inclusion in the torus.
* `BordismPresentation.OneHoledTorus.orientation`: its orientation.

## Main results

* `BordismPresentation.OneHoledTorus.contMDiffAt_of_toTorus`: smoothness of maps into it.
* `BordismPresentation.OneHoledTorus.boundary_eq`: its boundary.
-/

open Set Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismPresentation.OneHoledTorus

/-- The function which is nonnegative on the surface and zero on its boundary. -/
def level (x : ℂ × ℂ) : ℝ :=
  39 - 13 * x.1.re - 38 * x.2.re

/-- The equations of the torus. -/
def torusEqn (x : ℂ × ℂ) : ℝ × ℝ :=
  (‖x.1‖ ^ 2 - 1, ‖x.2‖ ^ 2 - 1)

/-- The one-holed torus as a subset of `ℂ²`. -/
def bodySet : Set (ℂ × ℂ) :=
  {x | torusEqn x = 0 ∧ 0 ≤ level x}

/-- The one-holed torus. -/
abbrev Body : Type :=
  bodySet

theorem continuous_level : Continuous level := by
  unfold level
  fun_prop

theorem continuous_torusEqn : Continuous torusEqn := by
  unfold torusEqn
  fun_prop

theorem torusEqn_eq_zero {x : ℂ × ℂ} : torusEqn x = 0 ↔ ‖x.1‖ = 1 ∧ ‖x.2‖ = 1 := by
  simp only [torusEqn, Prod.mk_eq_zero, sub_eq_zero]
  refine and_congr ?_ ?_ <;>
    exact ⟨fun h => (sq_eq_one_iff.1 h).resolve_right fun h' => by
      linarith [norm_nonneg x.1, norm_nonneg x.2], fun h => by rw [h, one_pow]⟩

theorem contDiff_torusEqn : ContDiff ℝ ∞ torusEqn :=
  ((contDiff_fst.norm_sq ℝ).sub contDiff_const).prodMk
    ((contDiff_snd.norm_sq ℝ).sub contDiff_const)

theorem contDiff_level : ContDiff ℝ ∞ level := by
  unfold level
  exact (contDiff_const.sub (contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_fst))).sub
    (contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_snd))

theorem hasFDerivAt_torusEqn (x : ℂ × ℂ) : HasFDerivAt torusEqn
    (((2 : ℕ) • (innerSL ℝ x.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
      ((2 : ℕ) • (innerSL ℝ x.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) x := by
  have h1 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.norm_sq (x := x)
  have h2 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.norm_sq (x := x)
  exact HasFDerivAt.prodMk (by simpa using h1.sub_const 1) (by simpa using h2.sub_const 1)

theorem hasFDerivAt_level (x : ℂ × ℂ) : HasFDerivAt level
    (-((13 : ℝ) • Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) -
      (38 : ℝ) • Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) x := by
  have h1 : HasFDerivAt (fun y : ℂ × ℂ => 13 * y.1.re)
      ((13 : ℝ) • Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) x :=
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt.const_mul 13
  have h2 : HasFDerivAt (fun y : ℂ × ℂ => 38 * y.2.re)
      ((38 : ℝ) • Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) x :=
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.const_mul 38
  exact (h1.const_sub 39).sub h2

theorem sq_add_sq {z : ℂ} (h : ‖z‖ = 1) : z.re * z.re + z.im * z.im = 1 := by
  rw [← Complex.normSq_apply, ← Complex.sq_norm, h, one_pow]

theorem surjective_fderiv_torusEqn (x : ℂ × ℂ) (hx : torusEqn x = 0) :
    Surjective (fderiv ℝ torusEqn x) := by
  obtain ⟨h1, h2⟩ := torusEqn_eq_zero.1 hx
  intro r
  refine ⟨((r.1 / 2) • x.1, (r.2 / 2) • x.2), ?_⟩
  rw [(hasFDerivAt_torusEqn x).fderiv]
  ext <;> simp
  · linear_combination r.1 * sq_add_sq h1
  · linear_combination r.2 * sq_add_sq h2

/-- At the common zeros the inequality is transverse to the torus: at one of the two points of
the circles the tangent is not vertical. -/
theorem surjective_fderiv_eqns (x : ℂ × ℂ) (hx : torusEqn x = 0) (hl : level x = 0) :
    Surjective (fderiv ℝ (fun y => (torusEqn y, level y)) x) := by
  obtain ⟨h1, h2⟩ := torusEqn_eq_zero.1 hx
  have n1 := sq_add_sq h1
  have n2 := sq_add_sq h2
  have hne : x.1.im ≠ 0 ∨ x.2.im ≠ 0 := by
    by_contra h
    simp only [ne_eq, not_or, not_not] at h
    rw [h.1] at n1
    rw [h.2] at n2
    have a1 : (x.1.re - 1) * (x.1.re + 1) = 0 := by linear_combination n1
    have a2 : (x.2.re - 1) * (x.2.re + 1) = 0 := by linear_combination n2
    unfold level at hl
    rcases mul_eq_zero.1 a1 with e1 | e1 <;> rcases mul_eq_zero.1 a2 with e2 | e2 <;> linarith
  rintro ⟨r, s⟩
  rw [((hasFDerivAt_torusEqn x).prodMk (hasFDerivAt_level x)).fderiv]
  -- a radial part fixes the two equations, a tangential one the inequality
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, 13 * (a * x.1.im) + 38 * (b * x.2.im) =
      s + 13 * (r.1 / 2 * x.1.re) + 38 * (r.2 / 2 * x.2.re) := by
    rcases hne with h | h
    · exact ⟨(s + 13 * (r.1 / 2 * x.1.re) + 38 * (r.2 / 2 * x.2.re)) / (13 * x.1.im), 0, by
        field_simp; ring⟩
    · exact ⟨0, (s + 13 * (r.1 / 2 * x.1.re) + 38 * (r.2 / 2 * x.2.re)) / (38 * x.2.im), by
        field_simp; ring⟩
  refine ⟨((r.1 / 2) • x.1 + a • (Complex.I * x.1), (r.2 / 2) • x.2 + b • (Complex.I * x.2)), ?_⟩
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp [inner_add_right, Complex.inner]
    linear_combination r.1 * n1
  · simp [inner_add_right, Complex.inner]
    linear_combination r.2 * n2
  · simp
    linear_combination hab

theorem mem_bodySet {x : ℂ × ℂ} : x ∈ bodySet ↔ torusEqn x = 0 ∧ 0 ≤ level x :=
  Iff.rfl

theorem finrank_eq : finrank ℝ (ℂ × ℂ) = 1 + 1 + finrank ℝ (ℝ × ℝ) := by
  simp [finrank_prod, Complex.finrank_real_complex]

theorem exists_chart (x : bodySet) : ∃ c : Manifold.DomainChart (𝓡∂ 2) bodySet,
    (x : ℂ × ℂ) ∈ c.source ∧ (0 < c.coord x 0 ↔ 0 < level x) :=
  Manifold.exists_domainChart_sublevel contDiff_torusEqn surjective_fderiv_torusEqn contDiff_level
    (fun _ => mem_bodySet) surjective_fderiv_eqns finrank_eq x

theorem exists_chart_source (x : bodySet) :
    ∃ c : Manifold.DomainChart (𝓡∂ 2) bodySet, (x : ℂ × ℂ) ∈ c.source :=
  ⟨_, (exists_chart x).choose_spec.1⟩

/-- The charts of the one-holed torus. -/
instance chartedSpace : ChartedSpace (EuclideanHalfSpace 2) Body :=
  Manifold.DomainChart.chartedSpace exists_chart_source

/-- The one-holed torus is a smooth surface with boundary. -/
instance isManifold : IsManifold (𝓡∂ 2) ∞ Body :=
  Manifold.DomainChart.isManifold exists_chart_source

theorem isClosed_bodySet : IsClosed bodySet :=
  (isClosed_eq continuous_torusEqn continuous_const).inter
    (isClosed_le continuous_const continuous_level)

theorem isCompact_bodySet : IsCompact bodySet :=
  (isCompact_closedBall (0 : ℂ × ℂ) 1).of_isClosed_subset isClosed_bodySet fun x hx => by
    obtain ⟨h1, h2⟩ := torusEqn_eq_zero.1 hx.1
    rw [mem_closedBall_zero_iff, Prod.norm_def, h1, h2, max_self]

instance compactSpace : CompactSpace Body :=
  isCompact_iff_compactSpace.1 isCompact_bodySet

/-- The boundary is where the inequality is an equality. -/
theorem boundary_eq : (𝓡∂ 2).boundary Body = {x : Body | level (x : ℂ × ℂ) = 0} := by
  refine Set.ext fun x : Body => ?_
  obtain ⟨c, hc, hpos⟩ := exists_chart x
  show (𝓡∂ 2).IsBoundaryPoint x ↔ _
  rw [(𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint,
    Manifold.DomainChart.isInteriorPoint_iff exists_chart_source c x hc,
    interior_range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq, mem_ofPred_eq, hpos]
  exact ⟨fun h => le_antisymm (not_lt.1 h) x.2.2, fun h => not_lt.2 (le_of_eq h)⟩

/-- The inclusion in the torus. -/
def toTorus (x : Body) : Circle × Circle :=
  (⟨(x : ℂ × ℂ).1, mem_sphere_zero_iff_norm.2 (torusEqn_eq_zero.1 x.2.1).1⟩,
    ⟨(x : ℂ × ℂ).2, mem_sphere_zero_iff_norm.2 (torusEqn_eq_zero.1 x.2.1).2⟩)

theorem coe_toTorus_fst (x : Body) : ((toTorus x).1 : ℂ) = (x : ℂ × ℂ).1 := rfl

theorem coe_toTorus_snd (x : Body) : ((toTorus x).2 : ℂ) = (x : ℂ × ℂ).2 := rfl

theorem injective_toTorus : Injective toTorus := fun _ _ h =>
  Subtype.ext (Prod.ext (congrArg (fun p : Circle × Circle => (p.1 : ℂ)) h)
    (congrArg (fun p : Circle × Circle => (p.2 : ℂ)) h))

/-- The pair of coordinates in `ℂ²` of a point of the torus. -/
def coords (p : Circle × Circle) : ℂ × ℂ :=
  ((p.1 : ℂ), (p.2 : ℂ))

theorem contMDiff_coords : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞ coords :=
  (Manifold.contMDiff_circle_coe.comp contMDiff_fst).prodMk_space
    (Manifold.contMDiff_circle_coe.comp contMDiff_snd)

theorem coords_toTorus (x : Body) : coords (toTorus x) = x := rfl

theorem continuous_coords : Continuous coords :=
  contMDiff_coords.continuous

theorem contMDiff_toTorus : ContMDiff (𝓡∂ 2) ((𝓡 1).prod (𝓡 1)) ∞ toTorus := by
  have := finrank_real_complex_fact'
  have hv := Manifold.DomainChart.contMDiff_val exists_chart_source
  exact ((contDiff_fst.contMDiff.comp hv).codRestrict_sphere _).prodMk
    ((contDiff_snd.contMDiff.comp hv).codRestrict_sphere _)

theorem isEmbedding_toTorus : Topology.IsEmbedding toTorus :=
  (contMDiff_toTorus.continuous.isClosedEmbedding injective_toTorus).isEmbedding

/-- A map into the one-holed torus is smooth where it is so as a map into the torus. -/
theorem contMDiffAt_of_toTorus {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {Y : Type}
    [TopologicalSpace Y] [ChartedSpace H' Y] {f : Y → Body} {y : Y}
    (hf : ContMDiffAt J ((𝓡 1).prod (𝓡 1)) ∞ (toTorus ∘ f) y) :
    ContMDiffAt J (𝓡∂ 2) ∞ f y :=
  Manifold.DomainChart.contMDiffAt_of_comp_val exists_chart_source J f y
    (ContMDiffAt.comp (f := toTorus ∘ f) (g := coords) y (contMDiff_coords _) hf)

theorem bijective_mfderiv_toTorus (x : Body) :
    Bijective (mfderiv (𝓡∂ 2) ((𝓡 1).prod (𝓡 1)) toTorus x) := by
  have h := Manifold.DomainChart.injective_mfderiv_val exists_chart_source x
  have hc := mfderiv_comp x ((contMDiff_coords _).mdifferentiableAt (by simp))
    ((contMDiff_toTorus x).mdifferentiableAt (by simp))
  rw [show coords ∘ toTorus = (Subtype.val : Body → ℂ × ℂ) from funext coords_toTorus] at hc
  rw [hc] at h
  have hi : Injective (mfderiv (𝓡∂ 2) ((𝓡 1).prod (𝓡 1)) toTorus x) :=
    Injective.of_comp (f := mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) coords (toTorus x)) h
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    (mfderiv (𝓡∂ 2) ((𝓡 1).prod (𝓡 1)) toTorus x).toLinearMap
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L)
    (by simp [finrank_prod])).1 hi⟩

/-- The orientation pulled back from the torus. -/
def orientation : Manifold.Orientation (𝓡∂ 2) Body :=
  Surface.torusOrientation.comap toTorus (contMDiff_toTorus.of_le (by simp))
    bijective_mfderiv_toTorus

theorem preserves_toTorus : orientation.Preserves Surface.torusOrientation toTorus :=
  Manifold.Orientation.preserves_comap _ _ _ _

/-- A map into the one-holed torus preserves orientation where its composite with the inclusion
does. -/
theorem preservesAt_of_toTorus {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {Y : Type}
    [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J 1 Y] {o : Manifold.Orientation J Y}
    {f : Y → Body} {y : Y} (hd : MDifferentiableAt J (𝓡∂ 2) f y)
    (h : o.PreservesAt Surface.torusOrientation (toTorus ∘ f) y) :
    o.PreservesAt orientation f y :=
  Manifold.Orientation.PreservesAt.of_comp_left (preserves_toTorus (f y)) h
    ((contMDiff_toTorus _).mdifferentiableAt (by simp)) hd

end BordismPresentation.OneHoledTorus

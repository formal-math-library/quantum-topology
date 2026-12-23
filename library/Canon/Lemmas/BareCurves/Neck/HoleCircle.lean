/-
The neck of a curve with a hole and its boundary circle.
-/
import Canon.Lemmas.BareCurves.BoundaryDirection
import Canon.Lemmas.BareCurves.Linear.HalfPlaneDirections
import Canon.Lemmas.BareCurves.Neck.CommonPart
import Canon.Lemmas.BareCurves.Neck.HoleDiscs
import Canon.Lemmas.BareCurves.Neck.MapInverse
import Canon.Lemmas.BareCurves.Neck.Model

/-!
# The neck of a curve with a hole

A curve with a hole is made of a part of the limit curve and a neck, which is bounded by a small
circle.

## Main definitions

* `BareCurves.Hole.neckPoint B ε s`: the points of the neck; `s` has norm one at the new boundary
  circle.
* `BareCurves.Hole.neck B ρ r`: the neck of `B.curve r`.
* `BareCurves.Hole.neckCoord B ε`: the parameter `s` of the points.

## Main results

* `BareCurves.Hole.exists_chartVector_boundary`: the direction of the new circle.
* `BareCurves.Hole.exists_curveDeriv_eq`: the direction of the boundary off the new circle.
* `BareCurves.Hole.Turns.exists_isCommonPart`: the common part of the limit curve and the curves
  with a hole.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The parameter of the points of the neck as a linear form on the coordinates. -/
private def neckForm (ε : ℝ) : (Fin 3 → ℂ) →L[ℂ] ℂ :=
  (2 * ε : ℂ)⁻¹ • (ContinuousLinearMap.proj 0 + Complex.I • ContinuousLinearMap.proj 1)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {i : M → X} {J' : ℝ → EndoField E X} {t₀ : ℝ}
  {u : BareMap (range i)}

namespace Hole

/-- The points of the neck of the curve with a hole.  The parameters of its boundary circle have
norm one. -/
def neckPoint (B : Hole J' i t₀ u) (ε : ℝ) (s : ℂ) : (B.curve (ε ^ 2)).carrier :=
  B.map (ε ^ 2) (B.disc (ε * s))

/-- The parameter of the points of the neck. -/
def neckCoord (B : Hole J' i t₀ u) (ε : ℝ) (q : (B.curve (ε ^ 2)).carrier) : ℂ :=
  let z := B.chart (ε ^ 2) ((B.curve (ε ^ 2)).toFun q)
  (2 * ε : ℂ)⁻¹ * (z 0 + Complex.I * z 1)

/-- The points of the curve with a hole that do not come from points off the disc. -/
def neck (B : Hole J' i t₀ u) (ρ r : ℝ) : Set (B.curve r).carrier :=
  (B.map r '' (B.disc '' ball 0 ρ)ᶜ)ᶜ

section Neck

variable {B : Hole J' i t₀ u} {ε ρ : ℝ} (hε : ε ∈ Ioo 0 ρ) (hρ : ρ ≤ B.radius)
include hε

private theorem norm_mul_eq (s : ℂ) : ‖(ε * s : ℂ)‖ = ε * ‖s‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]

private theorem image_subset {δ : ℝ} (hδ : ε ≤ δ) :
    B.disc '' {a | ‖a‖ ^ 2 < ε ^ 2} ⊆ B.disc '' ball 0 δ :=
  image_mono fun _ ha => mem_ball_zero_iff.2 ((lt_of_pow_lt_pow_left₀ 2 hε.1.le ha).trans_le hδ)

include hρ

private theorem sq_mem : ε ^ 2 ∈ Ioo 0 (B.radius ^ 2) :=
  ⟨pow_pos hε.1 2, pow_lt_pow_left₀ (hε.2.trans_le hρ) hε.1.le two_ne_zero⟩

/-- The points of the common part. -/
theorem curve_map_eq {δ : ℝ} (hδ : ε ≤ δ) {x : u.carrier} (hx : x ∈ (B.disc '' ball 0 δ)ᶜ) :
    (B.curve (ε ^ 2)).toFun (B.map (ε ^ 2) x) = B.path (ε ^ 2) x :=
  B.curve_map _ (sq_mem hε hρ) x fun h => hx (image_subset hε hδ h)

section Points

variable {s : ℂ} (hs : 1 ≤ ‖s‖) (hs' : ε * ‖s‖ < ρ)
include hs hs'

private theorem disc_notMem' : B.disc (ε * s) ∉ B.disc '' {a | ‖a‖ ^ 2 < ε ^ 2} := by
  refine B.disc_notMem (sq_mem hε hρ) ((norm_mul_eq hε s).trans_lt (hs'.trans_le hρ)) ?_
  rw [norm_mul_eq hε]
  exact pow_le_pow_left₀ hε.1.le (le_mul_of_one_le_right hε.1.le hs) 2

/-- The coordinates of the points of the neck. -/
theorem chart_neckPoint :
    B.path (ε ^ 2) (B.disc (ε * s)) = (B.curve (ε ^ 2)).toFun (B.neckPoint ε s) ∧
    (ε ^ 2, (B.curve (ε ^ 2)).toFun (B.neckPoint ε s)) ∈ B.region ∧
      B.chart (ε ^ 2) ((B.curve (ε ^ 2)).toFun (B.neckPoint ε s)) =
        ![ε * (s + s⁻¹), -Complex.I * (ε * (s - s⁻¹)), 0] := by
  have h1 : ε ^ 2 ≤ ‖(ε * s : ℂ)‖ ^ 2 := by
    rw [norm_mul_eq hε]
    exact pow_le_pow_left₀ hε.1.le (le_mul_of_one_le_right hε.1.le hs) 2
  obtain ⟨h2, h3, h4⟩ := B.chart_curve (sq_mem hε hρ)
    ((norm_mul_eq hε s).trans_lt (hs'.trans_le hρ)) h1
  refine ⟨h2, h3, h4.trans ?_⟩
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.1.ne'
  have hs0 : s ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hs)
  have h5 : ((ε ^ 2 : ℝ) : ℂ) / (ε * s) = ε * s⁻¹ := by
    push_cast
    field_simp
  rw [h5, ← mul_add, ← mul_sub]

theorem neckCoord_neckPoint : B.neckCoord ε (B.neckPoint ε s) = s := by
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.1.ne'
  rw [neckCoord, (chart_neckPoint hε hρ hs hs').2.2]
  change (2 * ε : ℂ)⁻¹ *
    (ε * (s + s⁻¹) + Complex.I * (-Complex.I * (ε * (s - s⁻¹)))) = s
  generalize s⁻¹ = c
  field_simp
  linear_combination -(s - c) * Complex.I_mul_I

/-- The boundary of the neck. -/
theorem neckPoint_mem_boundary_iff :
    B.neckPoint ε s ∈ (𝓡∂ 2).boundary (B.curve (ε ^ 2)).carrier ↔ ‖s‖ = 1 := by
  have h1 := norm_mul_eq hε s
  have h2 : (ε * s : ℂ) ∈ ball 0 B.radius := mem_ball_zero_iff.2 (h1.trans_lt (hs'.trans_le hρ))
  have h3 : {a : ℂ | ‖a‖ ^ 2 = ε ^ 2} ⊆ ball 0 B.radius := fun a ha =>
    mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 B.radius_pos.le
      ((show ‖a‖ ^ 2 = ε ^ 2 from ha).trans_lt (sq_mem hε hρ).2))
  have h4 : B.disc (ε * s) ∉ (𝓡∂ 2).boundary u.carrier := fun h =>
    (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 (B.disc_mem_interior _ h2) h
  refine (B.map_mem_boundary_iff _ (sq_mem hε hρ) _ (disc_notMem' hε hρ hs hs')).trans
    ((or_iff_right h4).trans ((B.disc_mem_image_iff h3 h2).trans ?_))
  change ‖(ε * s : ℂ)‖ ^ 2 = ε ^ 2 ↔ _
  rw [h1, pow_left_inj₀ (mul_nonneg hε.1.le (norm_nonneg s)) hε.1.le two_ne_zero,
    mul_eq_left₀ hε.1.ne']

end Points

/-- The points of the neck depend continuously on the parameter. -/
theorem continuousOn_neckPoint :
    ContinuousOn (B.neckPoint ε) {s | 1 ≤ ‖s‖ ∧ ε * ‖s‖ < ρ} := by
  have h1 : ContinuousOn (fun s : ℂ => B.disc (ε * s)) {s | 1 ≤ ‖s‖ ∧ ε * ‖s‖ < ρ} :=
    B.contMDiffOn_disc.continuousOn.comp (by fun_prop) fun s hs => mem_ball_zero_iff.2
      ((norm_mul_eq hε s).trans_lt (hs.2.trans_le hρ))
  exact (B.contMDiffOn_map _ (sq_mem hε hρ)).continuousOn.comp h1 fun s hs =>
    disc_notMem' hε hρ hs.1 hs.2

/-- The points of the neck. -/
theorem mem_neck_iff {q : (B.curve (ε ^ 2)).carrier} :
    q ∈ B.neck ρ (ε ^ 2) ↔ ∃ s : ℂ, 1 ≤ ‖s‖ ∧ ε * ‖s‖ < ρ ∧ B.neckPoint ε s = q := by
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.1.ne'
  constructor
  · intro hq
    obtain ⟨a, h1, h2, rfl⟩ := (B.eventually_exists_eq (pow_pos hε.1 2)
      (pow_lt_pow_left₀ hε.2 hε.1.le two_ne_zero) ⟨hε.1.trans hε.2, hρ⟩ hq).self_of_nhds
    have h3 : ε ≤ ‖a‖ := (pow_le_pow_iff_left₀ hε.1.le (norm_nonneg a) two_ne_zero).1 h1
    have h4 : ‖a / ε‖ = ‖a‖ / ε := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
    refine ⟨a / ε, ?_, ?_, ?_⟩
    · rwa [h4, one_le_div hε.1]
    · rwa [h4, mul_div_cancel₀ _ hε.1.ne']
    · rw [neckPoint, mul_div_cancel₀ _ hε0]
  · rintro ⟨s, hs, hs', rfl⟩ ⟨x, hx, hxs⟩
    rw [(B.bijOn_map _ (sq_mem hε hρ)).injOn (fun h => hx (image_subset hε hε.2.le h))
      (disc_notMem' hε hρ hs hs') hxs] at hx
    exact hx ⟨_, mem_ball_zero_iff.2 ((norm_mul_eq hε s).trans_lt hs'), rfl⟩

/-- The points of the neck in terms of their parameters. -/
theorem neckPoint_neckCoord {q : (B.curve (ε ^ 2)).carrier} (hq : q ∈ B.neck ρ (ε ^ 2)) :
    1 ≤ ‖B.neckCoord ε q‖ ∧ ε * ‖B.neckCoord ε q‖ < ρ ∧ B.neckPoint ε (B.neckCoord ε q) = q := by
  obtain ⟨s, hs, hs', rfl⟩ := (mem_neck_iff hε hρ).1 hq
  rw [neckCoord_neckPoint hε hρ hs hs']
  exact ⟨hs, hs', rfl⟩

/-- The parameters of the new boundary circle have norm one. -/
theorem norm_neckCoord {q : (B.curve (ε ^ 2)).carrier} (hq : q ∈ B.neck ρ (ε ^ 2))
    (hqS : q ∈ (𝓡∂ 2).boundary (B.curve (ε ^ 2)).carrier) : ‖B.neckCoord ε q‖ = 1 := by
  obtain ⟨h1, h2, h3⟩ := neckPoint_neckCoord hε hρ hq
  exact (neckPoint_mem_boundary_iff hε hρ h1 h2).1 (h3.symm ▸ hqS)

/-- The neck is open. -/
theorem isOpen_neck : IsOpen (B.neck ρ (ε ^ 2)) := by
  have := (B.curve (ε ^ 2)).borderedRiemannSurface.toT2Space
  exact ((B.isOpen_image_disc isOpen_ball
    (ball_subset_ball hρ)).isClosed_compl.isCompact.image_of_continuousOn
      ((B.contMDiffOn_map _ (sq_mem hε hρ)).continuousOn.mono
        (compl_subset_compl.2 (image_subset hε hε.2.le)))).isClosed.isOpen_compl

section CommonPart

variable {δ : ℝ} {x : u.carrier}

omit hε in
private theorem mem_interior (hδ : δ < ρ) (hx : x ∉ B.disc '' ball 0 ρ) :
    x ∈ interior (B.disc '' ball 0 δ)ᶜ :=
  interior_maximal (compl_subset_compl.2 (image_mono ball_subset_closedBall))
    (B.isClosed_image_disc (hδ.trans_le hρ)).isOpen_compl fun h =>
      hx (image_mono (closedBall_subset_ball hδ) h)

omit hε in
/-- Off the neck the curve consists of inner points of the common part. -/
theorem exists_map_eq_of_notMem_neck (hδ : δ < ρ) {q : (B.curve (ε ^ 2)).carrier}
    (hq : q ∉ B.neck ρ (ε ^ 2)) :
    ∃ x ∈ interior (B.disc '' ball 0 δ)ᶜ, B.map (ε ^ 2) x = q := by
  obtain ⟨x, hx, rfl⟩ := not_not.1 hq
  exact ⟨x, mem_interior hρ hδ hx, rfl⟩

variable (hδ : ε ≤ δ) (hx : x ∈ (B.disc '' ball 0 δ)ᶜ)
include hδ hx

/-- The points of the common part that belong to the neck. -/
theorem exists_disc_eq (hxA : B.map (ε ^ 2) x ∈ B.neck ρ (ε ^ 2)) :
    ∃ s : ℂ, 1 ≤ ‖s‖ ∧ δ ≤ ε * ‖s‖ ∧ ε * ‖s‖ < ρ ∧ B.disc (ε * s) = x := by
  obtain ⟨s, hs, hs', hsx⟩ := (mem_neck_iff hε hρ).1 hxA
  have h1 := (B.bijOn_map _ (sq_mem hε hρ)).injOn (disc_notMem' hε hρ hs hs')
    (fun h => hx (image_subset hε hδ h)) hsx
  exact ⟨s, hs, not_lt.1 fun h2 =>
    hx ⟨_, mem_ball_zero_iff.2 ((norm_mul_eq hε s).trans_lt h2), h1⟩, hs', h1⟩

/-- The boundary of the limit curve does not belong to the neck. -/
theorem notMem_neck (hxS : x ∈ (𝓡∂ 2).boundary u.carrier) : B.map (ε ^ 2) x ∉ B.neck ρ (ε ^ 2) :=
  fun hxA => by
    obtain ⟨s, -, -, hs, rfl⟩ := exists_disc_eq hε hρ hδ hx hxA
    exact (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 (B.disc_mem_interior _
      (mem_ball_zero_iff.2 ((norm_mul_eq hε s).trans_lt (hs.trans_le hρ)))) hxS

/-- The points of the common part are inner points or belong to the neck. -/
theorem mem_interior_or_mem_neck (hδρ : δ < ρ) :
    x ∈ interior (B.disc '' ball 0 δ)ᶜ ∨ B.map (ε ^ 2) x ∈ B.neck ρ (ε ^ 2) := by
  refine or_iff_not_imp_left.2 fun h => ?_
  have h1 := not_not.1 fun h' => h (mem_interior hρ hδρ h')
  rintro ⟨y, hy, hyx⟩
  exact hy ((B.bijOn_map _ (sq_mem hε hρ)).injOn (fun h => hy (image_subset hε hε.2.le h))
    (fun h => hx (image_subset hε hδ h)) hyx ▸ h1)

end CommonPart

/-- The parameter depends smoothly on the point. -/
theorem contMDiffAt_neckCoord (hB : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (B.curve (ε ^ 2)).toFun)
    {q : (B.curve (ε ^ 2)).carrier} (hq : q ∈ B.neck ρ (ε ^ 2)) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (B.neckCoord ε) q := by
  obtain ⟨s, hs, hs', rfl⟩ := (mem_neck_iff hε hρ).1 hq
  exact ((neckForm ε).restrictScalars ℝ).contMDiff.contMDiffAt.comp
    (f := fun q => B.chart (ε ^ 2) ((B.curve (ε ^ 2)).toFun q)) _
      ((B.isFlatChart.contMDiffAt (chart_neckPoint hε hρ hs hs').2.1).comp _ (hB _))

/-- The neck is connected to the new boundary circle. -/
theorem not_disjoint_of_mem_neck {q : (B.curve (ε ^ 2)).carrier} (hq : q ∈ B.neck ρ (ε ^ 2)) :
    ¬ Disjoint (connectedComponent q) ((𝓡∂ 2).boundary (B.curve (ε ^ 2)).carrier) := by
  obtain ⟨s, hs, hs', rfl⟩ := (mem_neck_iff hε hρ).1 hq
  have hs0 : 0 < ‖s‖ := one_pos.trans_le hs
  let g (t : ℝ) : ℂ := (t / ‖s‖ : ℝ) * s
  have hg {t : ℝ} (ht : t ∈ Icc 1 ‖s‖) : ‖g t‖ = t := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (zero_le_one.trans ht.1)
      hs0.le), div_mul_cancel₀ _ hs0.ne']
  have h1 : IsPreconnected ((fun t => B.neckPoint ε (g t)) '' Icc 1 ‖s‖) := by
    refine isPreconnected_Icc.image _ ((continuousOn_neckPoint hε hρ).comp
      (by fun_prop) fun t ht => ?_)
    rw [mem_ofPred_eq, hg ht]
    exact ⟨ht.1, (mul_le_mul_of_nonneg_left ht.2 hε.1.le).trans_lt hs'⟩
  have h2 : B.neckPoint ε (g ‖s‖) = B.neckPoint ε s := by
    simp [g, hs0.ne']
  have h3 : ‖g 1‖ = 1 := hg ⟨le_rfl, hs⟩
  refine not_disjoint_iff.2 ⟨B.neckPoint ε (g 1), h1.subset_connectedComponent ⟨‖s‖, ⟨hs, le_rfl⟩,
    h2⟩ ⟨1, ⟨le_rfl, hs⟩, rfl⟩, (neckPoint_mem_boundary_iff hε hρ h3.ge ?_).2 h3⟩
  rw [h3, mul_one]
  exact hε.2

/-- Off the new circle the boundary has the direction of the one of the limit curve. -/
theorem exists_curveDeriv_eq (hB : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (B.curve (ε ^ 2)).toFun)
    {x : u.carrier} (hx : x ∈ (B.disc '' ball 0 ρ)ᶜ) (hxS : x ∈ (𝓡∂ 2).boundary u.carrier) {r : ℝ}
    (hr : 0 < r) : ∃ r' > 0, curveDeriv (E := E) (B.path (ε ^ 2)) x (EuclideanSpace.single 1 r) =
      curveDeriv (B.curve (ε ^ 2)).toFun (B.map (ε ^ 2) x) (EuclideanSpace.single 1 r') := by
  have := u.borderedRiemannSurface.toT2Space
  have hO : (B.disc '' closedBall 0 ε)ᶜ ∈ 𝓝 x :=
    (B.isClosed_image_disc (hε.2.trans_le hρ)).isOpen_compl.mem_nhds fun h =>
      hx (image_mono (closedBall_subset_ball hε.2) h)
  have hsub : (B.disc '' closedBall 0 ε)ᶜ ⊆ (B.disc '' {a | ‖a‖ ^ 2 < ε ^ 2})ᶜ :=
    compl_subset_compl.2 ((image_subset hε le_rfl).trans (image_mono ball_subset_closedBall))
  have h2 := (((B.contMDiffOn_map _ (sq_mem hε hρ)).mono hsub).contMDiffAt hO).mdifferentiableAt
    (by simp)
  obtain ⟨-, -, -, c, hc, -, h3⟩ := exists_mfderiv_boundary h2
    (B.preservesAt_map _ (sq_mem hε hρ) x fun h => hx (image_mono (fun a ha =>
      mem_ball_zero_iff.2 ((pow_le_pow_iff_left₀ (norm_nonneg a) hε.1.le two_ne_zero).1
        ha |>.trans_lt hε.2)) h))
    ((B.map_mem_boundary_iff _ (sq_mem hε hρ) x (hsub (mem_of_mem_nhds hO))).2 (.inl hxS))
  have h4 : B.path (ε ^ 2) =ᶠ[𝓝 x] (B.curve (ε ^ 2)).toFun ∘ B.map (ε ^ 2) := by
    filter_upwards [hO] with y hy using (B.curve_map _ (sq_mem hε hρ) y (hsub hy)).symm
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (B.map (ε ^ 2)) x
  have h5 : curveDeriv (E := E) (B.path (ε ^ 2)) x =
      (curveDeriv (B.curve (ε ^ 2)).toFun (B.map (ε ^ 2) x)).comp D :=
    h4.mfderiv_eq.trans (mfderiv_comp x (hB.mdifferentiableAt (by simp)) h2)
  have h6 : (EuclideanSpace.single 1 r : EuclideanSpace ℝ (Fin 2)) =
      r • EuclideanSpace.single 1 1 := by
    ext k
    fin_cases k <;> simp
  refine ⟨r * c, mul_pos hr hc, ?_⟩
  rw [h5, ContinuousLinearMap.comp_apply, h6, map_smul]
  refine congrArg _ ((congrArg (r • ·) h3).trans ?_)
  ext k
  fin_cases k <;> simp

variable [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  (hB : IsBorderedCurve (J' (B.time (ε ^ 2))) i (B.curve (ε ^ 2)).toFun)
include hB

/-- **The direction of the new boundary circle.** -/
theorem exists_chartVector_boundary {p : (B.curve (ε ^ 2)).carrier} (hp : p ∈ B.neck ρ (ε ^ 2))
    (hpS : p ∈ (𝓡∂ 2).boundary (B.curve (ε ^ 2)).carrier)
    (hT : ∀ v, ∃ c : ℂ, chartVector (E := E) (B.chart (ε ^ 2)) ((B.curve (ε ^ 2)).toFun p)
      (curveDeriv (B.curve (ε ^ 2)).toFun p v) = c • holeTangent (B.neckCoord ε p)) :
    ∃ b > (0 : ℝ), chartVector (E := E) (B.chart (ε ^ 2)) ((B.curve (ε ^ 2)).toFun p)
      (curveDeriv (B.curve (ε ^ 2)).toFun p (EuclideanSpace.single 1 1)) =
        (b : ℂ) • ![((B.neckCoord ε p).im : ℂ), -(B.neckCoord ε p).re, 0] := by
  have hs := norm_neckCoord hε hρ hp hpS
  have h1 := (neckPoint_neckCoord hε hρ hp).2.2
  have h2 := (chart_neckPoint hε hρ hs.ge (by rw [hs, mul_one]; exact hε.2)).2.1
  rw [h1] at h2
  set s := B.neckCoord ε p with hsp
  let v := (B.curve (ε ^ 2)).toFun
  have hs0 : s ≠ 0 := norm_pos_iff.1 (one_pos.trans_eq hs.symm)
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.1.ne'
  obtain ⟨h4, h5⟩ := B.isFlatChart.hasMFDerivAt_comp hB h2 (neckForm ε)
  set κ' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := ((neckForm ε).restrictScalars ℝ).comp
    ((chartVector (B.chart (ε ^ 2)) (v p)).comp (curveDeriv (E := E) v p))
  -- a function with values in the upper half plane
  let g (z : ℂ) : ℂ := Complex.I * (1 - s / z)
  let κ (q : (B.curve (ε ^ 2)).carrier) : ℂ := g (B.neckCoord ε q)
  have hg : HasDerivAt g (Complex.I / s) s := by
    have h6 : HasDerivAt g (Complex.I * -(s * -(s ^ 2)⁻¹)) s :=
      (((hasDerivAt_inv hs0).const_mul s).const_sub 1).const_mul Complex.I
    have h7 : Complex.I * -(s * -(s ^ 2)⁻¹) = Complex.I / s := by
      field_simp
    rwa [h7] at h6
  have h6 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) κ p
      (((ContinuousLinearMap.toSpanSingleton ℂ (Complex.I / s)).restrictScalars ℝ).comp κ') := by
    have h7 : HasFDerivAt g ((ContinuousLinearMap.toSpanSingleton ℂ
        (Complex.I / s)).restrictScalars ℝ) (B.neckCoord ε p) := hg.hasFDerivAt.restrictScalars ℝ
    exact HasMFDerivAt.comp (g := g) (f := B.neckCoord ε) p h7.hasMFDerivAt h4
  have h7 (a : EuclideanSpace ℝ (Fin 2)) : mvfderiv (𝓡∂ 2) κ p a = κ' a * (Complex.I / s) :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ => L a) h6.mfderiv
  obtain ⟨c, hc, h8⟩ := exists_mvfderiv_eq_of_im_nonneg h6.mdifferentiableAt (by
    change (g s).im = 0
    simp [g, hs0]) (by
    filter_upwards [(isOpen_neck hε hρ).mem_nhds hp] with q hq
    have h9 : (s / B.neckCoord ε q).re ≤ 1 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_div, hs]
      exact div_le_one_of_le₀ (neckPoint_neckCoord hε hρ hq).1 (norm_nonneg _)
    simpa [κ, g] using h9) (fun a => by rw [h7, h7, h5, mul_assoc]) zero_le_one
  rw [h7] at h8
  have h9 : κ' (EuclideanSpace.single 1 1) = -Complex.I * s * c := by
    rw [← h8]
    field_simp
    linear_combination κ' (EuclideanSpace.single 1 1) * Complex.I_mul_I
  obtain ⟨k, hk⟩ := hT (EuclideanSpace.single 1 1)
  have h10 : k = ε * (-Complex.I * s * c) := by
    have h11 : neckForm ε (k • holeTangent s) = κ' (EuclideanSpace.single 1 1) :=
      congrArg (neckForm ε) hk.symm
    rw [← h9, ← h11, map_smul, smul_eq_mul]
    have h12 : neckForm ε (holeTangent s) = (ε : ℂ)⁻¹ := by
      change (2 * ε : ℂ)⁻¹ * (1 - (s ^ 2)⁻¹ + Complex.I * (-Complex.I * (1 + (s ^ 2)⁻¹))) = _
      field_simp
      linear_combination -(s ^ 2 + 1) * Complex.I_mul_I
    rw [h12, mul_comm k, mul_inv_cancel_left₀ hε0]
  have h11 : s⁻¹ = s.re - s.im * Complex.I := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hs]
    simp [Complex.ext_iff]
  refine ⟨2 * ε * c, mul_pos (mul_pos two_pos hε.1) (hc.lt_of_ne fun h12 => ?_), hk.trans ?_⟩
  · rw [h10, ← h12, Complex.ofReal_zero, mul_zero, mul_zero, zero_smul] at hk
    have h13 := hB.injective p ((B.isFlatChart.injective_mfderiv _ h2 (hk.trans
      (map_zero _).symm)).trans (map_zero _).symm)
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h13
  · have h12 : s = s.re + s.im * Complex.I := (Complex.re_add_im s).symm
    have h13 : s * (s ^ 2)⁻¹ = s⁻¹ := by
      field_simp
    rw [h10]
    ext j
    fin_cases j
    · change ε * (-Complex.I * s * c) * (1 - (s ^ 2)⁻¹) = ((2 * ε * c : ℝ) : ℂ) * s.im
      push_cast
      linear_combination (ε * Complex.I * c) * h13 + (ε * Complex.I * c) * h11 -
        (ε * Complex.I * c) * h12 - 2 * ε * c * s.im * Complex.I_mul_I
    · change ε * (-Complex.I * s * c) * (-Complex.I * (1 + (s ^ 2)⁻¹)) =
        ((2 * ε * c : ℝ) : ℂ) * -s.re
      push_cast
      linear_combination (ε * c * s * (1 + (s ^ 2)⁻¹)) * Complex.I_mul_I -
        (ε * c) * h13 - (ε * c) * h11 - (ε * c) * h12
    · change ε * (-Complex.I * s * c) * 0 = ((2 * ε * c : ℝ) : ℂ) * 0
      rw [mul_zero, mul_zero]

end Neck

variable [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {B : Hole J' i t₀ u} {N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)}

/-- Off small discs the limit curve and the curves with a hole have **a common part**. -/
theorem Turns.exists_isCommonPart [FiniteDimensional ℝ E] (T : B.Turns N W)
    (hu : IsBorderedCurve (J' t₀) i u.toFun)
    (hB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsBorderedCurve (J' (B.time (ε ^ 2))) i (B.curve (ε ^ 2)).toFun)
    {δ : ℝ} (hδ : δ ∈ Ioo 0 B.radius) : ∃ ψ : ∀ r, (B.curve r).carrier → u.carrier,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsCommonPart (J' t₀) (J' (B.time (ε ^ 2))) i u.toFun
        (B.curve (ε ^ 2)).toFun (B.disc '' ball 0 δ)ᶜ (B.map (ε ^ 2)) (ψ (ε ^ 2)) (T.transport ε)
          (T.transportInv ε) T.limit (T.turn ε) := by
  have := u.borderedRiemannSurface.toT2Space
  have hK {x : u.carrier} (hx : x ∈ (B.disc '' ball 0 δ)ᶜ) (a : ℂ) (ha : a ∈ ball 0 δ) :
      x ≠ B.disc a := fun h => hx ⟨a, ha, h.symm⟩
  obtain ⟨ψ, hψ⟩ := B.exists_inverse (δ := δ / 2) ⟨by linarith [hδ.1], by linarith [hδ.1, hδ.2]⟩
  have h1 := ((T.isTransport δ hδ.1).mono fun _ => hK).eventually_isCommonPart
    (B.isOpen_image_disc isOpen_ball (ball_subset_ball hδ.2.le)).isClosed_compl.isCompact
    (v := fun e => B.curve (e ^ 2)) (φ := fun e => B.map (e ^ 2)) (ψ := fun e => ψ (e ^ 2))
    (I := T.limit) (I' := T.turn)
    (by simpa [B.path_zero] using hu.contMDiff) (hB.mono fun r hr => hr.contMDiff) (by
      filter_upwards [tendsto_sq_nhdsGT (Ioo_mem_nhdsGT (pow_pos (half_pos hδ.1) 2))] with e he p hp
      exact hψ _ he p fun h => hp (image_mono (closedBall_subset_ball (half_lt_self hδ.1)) h))
    ((T.turn_map δ hδ.1).mono fun e he p hp => (he p (hK hp)).1)
  refine ⟨ψ, ?_⟩
  simpa [B.path_zero, B.time_zero] using h1

end Hole

end BareCurves

/-
The discs about merged punctures in a model of the maps near a curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsFactor
import Canon.Lemmas.BorderedFloer.Strips.East.SheetLog
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Model

/-!
# Discs about merged punctures

About a puncture at east infinity of the centre of a model there is a half disc in one chart, as
small as wanted, on which that chart alone carries the cut-off functions, nothing is deformed and
the centre is in the chart at the puncture the exponential of a holomorphic function times a power
of the coordinate.  There the levels of a collision are separated.

## Main definitions

* `BorderedFloer.Strips.East.mergeRegion`: the half disc.
* `BorderedFloer.Strips.East.IsMergeDisc`: what holds there.

## Main results

* `BorderedFloer.Strips.East.eventually_isMergeDisc`: these discs exist.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer StripCover StableMappingClass.Moduli

noncomputable section

namespace BorderedFloer.Strips.East

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

/-- The half disc of radius `R` about `1 + i t₀`. -/
def mergeRegion (t₀ R : ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ≤ 1 ∧ ‖edgeCoord t₀ x‖ < R}

/-- A point of the plane from its coordinate. -/
theorem toC_eq_eastPoint (t₀ : ℝ) (x : ℝ × ℝ) : toC x = eastPoint t₀ (edgeCoord t₀ x) := by
  apply Complex.ext <;> simp [toC, eastPoint, edgeCoord, Complex.equivRealProdCLM_symm_apply]

/-- The coordinate from a point of the plane. -/
theorem edgeCoord_eastPoint (t₀ : ℝ) (z : ℂ) :
    edgeCoord t₀ (Complex.equivRealProdCLM (eastPoint t₀ z)) = z := by
  apply Complex.ext <;> simp [eastPoint, edgeCoord]

/-- A small half disc lies in the strip. -/
theorem mem_strip_of_mem_mergeRegion {t₀ R : ℝ} (hR : R ≤ 1) {x : ℝ × ℝ}
    (hx : x ∈ mergeRegion t₀ R) : x ∈ strip := by
  have h := eastPoint_mem_strip t₀ (hx.2.le.trans hR) (edgeCoord_im_nonneg hx.1)
  rw [← toC_eq_eastPoint] at h
  simpa [strip, toC, Complex.equivRealProdCLM_symm_apply] using h

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The half disc of radius `R` about the merged puncture `q` in the chart `i` of the model: the
centre there is `exp (i θ + g)` times the power `a` of the coordinate. -/
structure IsMergeDisc (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) (t₀ : ℝ) (q : X)
    (i : Fin M.cover.size) (R θ a : ℝ) (g : ℂ → ℂ) : Prop where
  /-- The puncture is in the chart. -/
  puncture : q ∈ E ∧ q ∈ M.cover.nbhd i ∧ v q = 1 + t₀ * Complex.I
  /-- The radius is small. -/
  radius : 0 < R ∧ R ≤ 1
  /-- The chart covers the half disc, by the projection. -/
  part : ∀ x ∈ mergeRegion t₀ R, x ∈ chartPart (M.cover.chart i) ∧
    v (chartPoint (M.cover.chart i) x) = toC x
  /-- The cut-offs of the chart are one there. -/
  one : ∀ x ∈ mergeRegion t₀ R, M.cover.psi i (chartPoint (M.cover.chart i) x) = 1 ∧
    M.cover.plateau i (chartPoint (M.cover.chart i) x) = 1 ∧ M.cutoff i x = 1
  /-- Those of the other charts vanish. -/
  others : ∀ x ∈ mergeRegion t₀ R, ∀ j ≠ i, M.cover.psi j (chartPoint (M.cover.chart i) x) = 0 ∧
    M.cover.plateau j (chartPoint (M.cover.chart i) x) = 0
  /-- The centre of the disc is the puncture. -/
  east : ∀ x ∈ mergeRegion t₀ R, (chartPoint (M.cover.chart i) x ∈ E ↔ edgeCoord t₀ x = 0) ∧
    (edgeCoord t₀ x = 0 → chartPoint (M.cover.chart i) x = q)
  /-- Nothing is deformed. -/
  undeformed : ∀ x ∈ mergeRegion t₀ R, ∀ b ∈ M.params,
    wirtingerBar (chartModel M.data M.disc M.scale i b) (toC x) = 0
  /-- The exponent is positive. -/
  exponent_pos : 0 < a
  /-- The function is holomorphic and real on the axis. -/
  holomorphic : DifferentiableOn ℂ g (ball 0 R) ∧ ∀ z ∈ ball (0 : ℂ) R, z.im = 0 → (g z).im = 0
  /-- The centre. -/
  value : ∀ x ∈ mergeRegion t₀ R, H.endChart (M.centre (chartPoint (M.cover.chart i) x)) =
    Complex.exp ((θ : ℂ) * Complex.I + g (edgeCoord t₀ x)) * upperPower a (edgeCoord t₀ x)

variable [BorderedRiemannSurface X] {Js : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- **The discs exist**, as small as wanted, with the angle of the final point of the chord and
its exponent. -/
theorem eventually_isMergeDisc (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)
    (h : IsSimpleCurve H Js x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {t₀ : ℝ} {q : X}
    (hq : q ∈ E) (hvq : v q = 1 + t₀ * Complex.I) {c : Fin (4 * k) × Fin (4 * k)}
    (hc : H.HasChord u q c) :
    ∃ (i : Fin M.cover.size) (g : ℂ → ℂ), q ∈ M.cover.nbhd i ∧
      ∀ᶠ R in 𝓝[>] (0 : ℝ), IsMergeDisc M t₀ q i R (H.angle c.2) (exponent H c) g := by
  have hqP : q ∉ Pm ∪ Pp := fun hh => disjoint_left.1 h.punctures.2.2.2 hh hq
  obtain ⟨i, hqn⟩ : ∃ i, q ∈ M.cover.nbhd i := mem_iUnion.1 (M.cover.covers ▸ mem_univ q)
  have hqi : q ∈ (M.cover.chart i).source := (M.cover.source_eq i).symm.subset ⟨hqn, hqP⟩
  have hqb : q ∈ (𝓡∂ 2).boundary X := h.punctures.2.1 (.inr hq)
  have hieast : ¬ Disjoint (M.cover.nbhd i) E := not_disjoint_iff.2 ⟨q, hqn, hq⟩
  set C := M.cover.chart i with hC
  have hcoord : EqOn C.toFun v C.source := M.cover.coord_eq i ⟨q, hqn, hqb⟩
  set σ : ℂ → X := fun z => C.invFun (eastPoint t₀ z) with hσdef
  have h0 : C.toFun q = eastPoint t₀ 0 := by simp [hcoord hqi, hvq, eastPoint]
  have hσ0 : σ 0 = q := by
    show C.invFun (eastPoint t₀ 0) = q
    rw [← h0]
    exact C.left_inv' hqi
  have hreg : C.toFun q ∈ C.region := (C.mem_region hqi).1
  obtain ⟨r₁, hr₁, hr₁s⟩ := Metric.eventually_nhds_iff.1 ((continuous_eastPoint t₀).continuousAt
    |>.eventually_mem (x := (0 : ℂ)) (C.open_region.mem_nhds (h0 ▸ hreg)))
  set R₁ := min r₁ 1
  have hR₁ : 0 < R₁ := lt_min hr₁ one_pos
  set D : Set ℂ := ball (0 : ℂ) R₁ ∩ {z | 0 ≤ z.im}
  have hDt : ∀ z ∈ D, eastPoint t₀ z ∈ C.target := fun z hz => C.target_eq.symm.subset
    ⟨hr₁s (lt_of_lt_of_le hz.1 (min_le_left _ _)),
      eastPoint_mem_strip t₀ ((mem_ball_zero_iff.1 hz.1).le.trans (min_le_right _ _)) hz.2⟩
  have hσs : ∀ z ∈ D, σ z ∈ C.source ∧ v (σ z) = eastPoint t₀ z := fun z hz => by
    have hs : σ z ∈ C.source := C.map_target' (hDt z hz)
    exact ⟨hs, (hcoord hs).symm.trans (C.right_inv' (hDt z hz))⟩
  have hσc : ContinuousOn σ D :=
    C.continuousOn_invFun.comp (continuous_eastPoint t₀).continuousOn hDt
  have hsheet : IsSheet Pm Pp v t₀ R₁ σ := by
    refine ⟨hσc, fun z hz => ⟨disjoint_left.1 (M.cover.disjoint_source i) (hσs z hz).1,
      (hσs z hz).2⟩, fun z hz => ?_⟩
    filter_upwards [C.open_source.mem_nhds (hσs z hz).1] with p hp z' hz' hv'
    rw [hσdef]
    simp only [← hv', ← hcoord hp]
    exact C.left_inv' hp
  obtain ⟨r₂, hr₂, hr₂R, g, hgd, hgr, hgv⟩ :=
    hsheet.exists_log_at h.toIsCurveData hR₁ (min_le_right _ _) hV
    (fun s hs b hb w => (hJ.2 s hs).2 b hb w) (by rw [hσ0]; exact hq) (c := c)
    (by rw [hσ0]; exact hc)
  -- what holds near the puncture in the source
  have hev : ∀ᶠ p in 𝓝 q, M.cover.psi i p = 1 ∧ M.cover.plateau i p = 1 ∧
      p ∈ tsupport (M.cover.plateau i) ∧ (p ∈ E → p = q) ∧
      ∀ j ≠ i, M.cover.psi j p = 0 ∧ M.cover.plateau j p = 0 := by
    have h1 := M.cover.eventually_psi_eq_one (.inr hq) hqn
    have h2 : q ∈ tsupport (M.cover.psi i) :=
      subset_tsupport _ (show M.cover.psi i q ≠ 0 by rw [h1.self_of_nhds]; exact one_ne_zero)
    have h3 := eventually_nhdsSet_iff_forall.1 (M.cover.plateau_one i) q h2
    refine h1.and (h3.and ((h3.mono fun p hp => subset_tsupport _
      (show M.cover.plateau i p ≠ 0 by rw [hp]; exact one_ne_zero)).and ?_))
    refine (((h.punctures.1.subset (sdiff_subset.trans subset_union_right) : (E \ {q}).Finite)
      ).isClosed.isOpen_compl.eventually_mem fun hh => hh.2 rfl).and ?_ |>.mono
        fun p hp => ⟨fun hpE => by_contra fun hne => hp.1 ⟨hpE, hne⟩, hp.2⟩
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = i
    · exact .of_forall fun p hne => absurd hj hne
    have hqj : q ∉ M.cover.nbhd j := fun hh => hj (M.cover.puncture_unique q (.inr hq) j i hh hqn)
    filter_upwards [(isClosed_tsupport (M.cover.psi j)).isOpen_compl.mem_nhds
        fun hh => hqj (M.cover.psi_subset j hh),
      (isClosed_tsupport (M.cover.plateau j)).isOpen_compl.mem_nhds
        fun hh => hqj (M.cover.plateau_subset j hh)] with p h4 h5 _
    exact ⟨image_eq_zero_of_notMem_tsupport h4, image_eq_zero_of_notMem_tsupport h5⟩
  obtain ⟨r₃, hr₃, hr₃s⟩ := Metric.mem_nhdsWithin_iff.1
    ((hσc 0 ⟨mem_ball_self hR₁, le_refl (0 : ℝ)⟩).eventually (hσ0.symm ▸ hev))
  -- the projection is not deformed near the puncture
  set x₀ : ℝ × ℝ := Complex.equivRealProdCLM (C.toFun q)
  have hx₀ : x₀ ∈ strip ∩ chartPart C := M.coord_mem hqi
  have hA0 : H.endChart (M.centre (chartPoint C x₀)) = 0 := by
    rw [show chartPoint C x₀ = q from M.chartPoint_coord hqi, (M.isCentre.eq_puncture_iff q).2 hq,
      H.endChart_spec.2.1]
  have hnd := (M.east_data i hieast).near_zero x₀ hx₀ hA0
  obtain ⟨r₄, hr₄, hr₄s⟩ := Metric.mem_nhdsWithin_iff.1 hnd
  have hfun : ∀ z : ℂ, ‖Complex.equivRealProdCLM (eastPoint t₀ z) - x₀‖ ≤ ‖z‖ := fun z => by
    have e : eastPoint t₀ z - C.toFun q = Complex.I * z := by rw [h0]; simp [eastPoint]
    show ‖Complex.equivRealProdCLM (eastPoint t₀ z) - Complex.equivRealProdCLM (C.toFun q)‖ ≤ ‖z‖
    rw [← map_sub, e, Prod.norm_def, Complex.equivRealProdCLM_apply, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact max_le ((Complex.abs_re_le_norm _).trans (by simp))
      ((Complex.abs_im_le_norm _).trans (by simp))
  refine ⟨i, g, hqn, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_le_nhds hr₂),
    nhdsWithin_le_nhds (eventually_le_nhds hr₃), nhdsWithin_le_nhds (eventually_le_nhds hr₄)]
    with R hR hR2 hR3 hR4
  have hRle : R ≤ R₁ := hR2.trans hr₂R
  have hz : ∀ p ∈ mergeRegion t₀ R, edgeCoord t₀ p ∈ D ∧ toC p = eastPoint t₀ (edgeCoord t₀ p) ∧
      chartPoint C p = σ (edgeCoord t₀ p) := fun p hp =>
    ⟨⟨mem_ball_zero_iff.2 (hp.2.trans_le hRle), edgeCoord_im_nonneg hp.1⟩, toC_eq_eastPoint t₀ p,
      congrArg C.invFun (toC_eq_eastPoint t₀ p)⟩
  have hnear : ∀ p ∈ mergeRegion t₀ R, _ := fun p hp =>
    hr₃s ⟨mem_ball_zero_iff.2 (hp.2.trans_le hR3), (hz p hp).1⟩
  have hpart : ∀ p ∈ mergeRegion t₀ R, p ∈ chartPart C := fun p hp => by
    show toC p ∈ C.region
    rw [(hz p hp).2.1]
    exact hr₁s ((hp.2.trans_le hRle).trans_le (min_le_left _ _) |> mem_ball_zero_iff.2)
  refine ⟨⟨hq, hqn, hvq⟩, ⟨hR, hRle.trans (min_le_right _ _)⟩, fun p hp => ⟨hpart p hp, ?_⟩,
    fun p hp => ?_, fun p hp j hj => ?_, fun p hp => ?_, fun p hp b hb => ?_, ?_,
    ⟨hgd.mono (ball_subset_ball hR2), fun z hzb => hgr z (ball_subset_ball hR2 hzb)⟩, fun p hp =>
      ?_⟩
  · rw [(hz p hp).2.2, (hz p hp).2.1]
    exact (hσs _ (hz p hp).1).2
  · obtain ⟨e1, e2, e3, -⟩ := hnear p hp
    rw [← (hz p hp).2.2] at e1 e2 e3
    refine ⟨e1, e2, ?_⟩
    have hs : chartPoint C p ∈ C.source := (hz p hp).2.2 ▸ (hσs _ (hz p hp).1).1
    have hT : C.toFun (chartPoint C p) = toC p := C.right_inv'
      (mem_target_of_mem_chartPart _ ⟨mem_strip_of_mem_mergeRegion
        (hRle.trans (min_le_right _ _)) hp, hpart p hp⟩)
    have := M.cutoff_one i _ hs e3
    rwa [hT, ContinuousLinearEquiv.apply_symm_apply] at this
  · obtain ⟨-, -, -, -, e5⟩ := hnear p hp
    rw [← (hz p hp).2.2] at e5
    exact e5 j hj
  · obtain ⟨-, -, -, e4, -⟩ := hnear p hp
    rw [(hz p hp).2.2]
    refine ⟨⟨fun hE => ?_, fun e => by rw [e, hσ0]; exact hq⟩, fun e => by rw [e, hσ0]⟩
    exact eastPoint_injective t₀ (((hσs _ (hz p hp).1).2.symm.trans (congrArg v (e4 hE))).trans
      (by simp [eastPoint, hσ0, hvq]))
  · refine (hr₄s ⟨?_, mem_strip_of_mem_mergeRegion (hRle.trans (min_le_right _ _)) hp,
      hpart p hp⟩).1 b hb
    have e : p = Complex.equivRealProdCLM (eastPoint t₀ (edgeCoord t₀ p)) := by
      rw [← toC_eq_eastPoint, toC, ContinuousLinearEquiv.apply_symm_apply]
    rw [mem_ball, dist_eq_norm, e]
    exact (hfun _).trans_lt (hp.2.trans_le hR4)
  · exact div_pos (sub_pos.2 (H.angle_spec.1 hc.1)) Real.pi_pos
  · obtain ⟨hz1, hz2⟩ : edgeCoord t₀ p ∈ ball (0 : ℂ) r₂ ∧ 0 ≤ (edgeCoord t₀ p).im :=
      ⟨mem_ball_zero_iff.2 (hp.2.trans_le hR2), (hz p hp).1.2⟩
    obtain ⟨-, hv'⟩ := hgv _ ⟨hz1, hz2⟩
    rw [(hz p hp).2.2, M.isCentre.eqOn_east i (not_disjoint_iff_nonempty_inter.1 hieast)
      (M.cover.mem_nbhd (hσs _ (hz p hp).1).1)]
    rcases eq_or_ne (edgeCoord t₀ p) 0 with e | e
    · rw [e, hσ0, (h.eq_puncture_iff q).2 hq, H.endChart_spec.2.1, upperPower_eq_zero_iff.2 ⟨?_,
        rfl⟩, mul_zero]
      exact (div_pos (sub_pos.2 (H.angle_spec.1 hc.1)) Real.pi_pos).ne'
    · rw [hv' e, upperPower_of_ne _ e, ← Complex.exp_add]
      ring_nf

end BorderedFloer.Strips.East

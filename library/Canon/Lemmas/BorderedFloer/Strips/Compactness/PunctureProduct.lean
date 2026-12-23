/-
The product of the end coordinates of the points of a tuple near the puncture.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Entries
import Canon.Lemmas.HeegaardFloer.ModuliTransport
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Canon.Lemmas.SymmetricProduct.Topology
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The product at the puncture

For tuples none of whose points lies on a small circle about the puncture the product of the end
coordinates of the points inside the circle is continuous and vanishes exactly when the puncture
is one of the points.  Along the tautological map of a curve it is holomorphic on the open strip,
as the structures are split near the puncture, and has no zeros there.

## Main definitions

* `BorderedFloer.Strips.nearPuncture`: the tuples without points on the circle.
* `BorderedFloer.Strips.punctureProd`: the product.

## Main results

* `BorderedFloer.Strips.punctureProd_eq_zero_iff`: the zeros.
* `BorderedFloer.Strips.IsCurveMap.differentiableOn_punctureProd`: holomorphy along curves.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis BorderedRiemannSurface CauchyTransform

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The closed disc of radius `ε` in the chart at the puncture. -/
def endDisc (ε : ℝ) : Set H.Surface :=
  H.endChart.symm '' closedBall 0 ε

/-- The end coordinate on the disc about the puncture, one outside. -/
def endValue (ε : ℝ) (a : H.Surface) : ℂ :=
  open Classical in if a ∈ endDisc H ε then H.endChart a else 1

/-- The tuples none of whose points lies on the circle of radius `ε` about the puncture. -/
def nearPuncture (ε : ℝ) : Set (SymmetricProductSpace H.Surface H.genus) :=
  {s | ∀ a ∈ SymmetricProductSpace.points s,
    a ∈ H.endChart.symm '' ball 0 ε ∪ (endDisc H ε)ᶜ}

/-- The product of the end coordinates of the points inside the circle. -/
def punctureProd (ε : ℝ) (s : SymmetricProductSpace H.Surface H.genus) : ℂ :=
  ((SymmetricProductSpace.points s).map (endValue H ε)).prod

variable {H} {ε : ℝ}

theorem closedBall_subset_target (hε : ε < 1) : closedBall (0 : ℂ) ε ⊆ H.endChart.target := by
  rw [H.endChart_spec.2.2.1]
  exact closedBall_subset_ball hε

/-- The inside and the outside of the circle are open. -/
theorem isOpen_inside_union_outside (hε : ε < 1) :
    IsOpen (H.endChart.symm '' ball 0 ε) ∧ IsOpen ((endDisc H ε)ᶜ) :=
  ⟨H.endChart.symm.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans (closedBall_subset_target hε)),
    ((isCompact_closedBall (0 : ℂ) ε).image_of_continuousOn
      (H.endChart.continuousOn_symm.mono (closedBall_subset_target hε))).isClosed.isOpen_compl⟩

/-- Inside the circle the value is the end coordinate. -/
theorem endValue_eq_of_mem_inside (hε : ε < 1) {a : H.Surface}
    (ha : a ∈ H.endChart.symm '' ball 0 ε) :
    a ∈ H.endChart.source ∧ endValue H ε a = H.endChart a := by
  obtain ⟨z, hz, rfl⟩ := ha
  exact ⟨H.endChart.map_target (closedBall_subset_target hε (ball_subset_closedBall hz)),
    if_pos ⟨z, ball_subset_closedBall hz, rfl⟩⟩

/-- The value vanishes only at the puncture. -/
theorem endValue_eq_zero_iff (hε0 : 0 ≤ ε) (hε : ε < 1) {a : H.Surface} :
    endValue H ε a = 0 ↔ a = H.puncture := by
  by_cases ha : a ∈ endDisc H ε
  · rw [endValue, if_pos ha]
    obtain ⟨z, hz, rfl⟩ := ha
    rw [H.endChart.right_inv (closedBall_subset_target hε hz)]
    constructor
    · rintro rfl
      rw [← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]
    · intro e
      rw [← H.endChart.right_inv (closedBall_subset_target hε hz), e, H.endChart_spec.2.1]
  · rw [endValue, if_neg ha, eq_false one_ne_zero, false_iff]
    rintro rfl
    exact ha ⟨0, mem_closedBall_self hε0, by
      rw [← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]⟩

/-- The product vanishes exactly when the puncture is one of the points. -/
theorem punctureProd_eq_zero_iff (hε0 : 0 ≤ ε) (hε : ε < 1)
    {s : SymmetricProductSpace H.Surface H.genus} :
    punctureProd H ε s = 0 ↔ H.puncture ∈ SymmetricProductSpace.points s := by
  simp [punctureProd, Multiset.prod_eq_zero_iff, endValue_eq_zero_iff hε0 hε]

/-- The product of an ordered tuple. -/
theorem punctureProd_mk (P : Fin H.genus → H.Surface) :
    punctureProd H ε (SymmetricProductSpace.mk P) = ∏ i, endValue H ε (P i) := by
  rw [punctureProd, SymmetricProductSpace.points_mk, Multiset.map_coe, Multiset.prod_coe,
    List.map_ofFn, List.prod_ofFn]
  rfl

/-- The tuples without points on the circle form an open set. -/
theorem isOpen_nearPuncture (hε : ε < 1) : IsOpen (nearPuncture H ε) :=
  SymmetricProductSpace.isOpen_setOf_forall_mem
    ((isOpen_inside_union_outside hε).1.union (isOpen_inside_union_outside hε).2)

/-- The value is continuous off the circle. -/
theorem continuousAt_endValue (hε : ε < 1) {a : H.Surface}
    (ha : a ∈ H.endChart.symm '' ball 0 ε ∪ (endDisc H ε)ᶜ) :
    ContinuousAt (endValue H ε) a := by
  obtain ⟨hin, hout⟩ := isOpen_inside_union_outside (H := H) hε
  rcases ha with ha | ha
  · exact (H.endChart.continuousAt (endValue_eq_of_mem_inside hε ha).1).congr
      (eventually_of_mem (hin.mem_nhds ha) fun b hb => (endValue_eq_of_mem_inside hε hb).2.symm)
  · exact continuousAt_const.congr
      (eventually_of_mem (hout.mem_nhds ha) fun b hb => (if_neg hb).symm)

/-- The product is continuous on the tuples without points on the circle. -/
theorem continuousOn_punctureProd (hε : ε < 1) :
    ContinuousOn (punctureProd H ε) (nearPuncture H ε) := by
  refine fun s hs => ContinuousAt.continuousWithinAt ?_
  obtain ⟨P, rfl⟩ := SymmetricProductSpace.mk_surjective s
  rw [ContinuousAt, ← SymmetricProductSpace.isOpenQuotientMap_mk.map_nhds_eq P, tendsto_map'_iff,
    punctureProd_mk]
  simp only [Function.comp_def, punctureProd_mk]
  exact tendsto_finsetProd _ fun i _ => (continuousAt_endValue hε
    (hs _ (SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩))).tendsto.comp
      ((continuous_apply i).tendsto P)

/-- There are arbitrarily small circles that miss a given tuple. -/
theorem exists_mem_nearPuncture (s : SymmetricProductSpace H.Surface H.genus) {δ : ℝ}
    (hδ : 0 < δ) : ∃ ε ∈ Ioo (0 : ℝ) δ, ε < 1 ∧ s ∈ nearPuncture H ε := by
  classical
  have hδ1 : 0 < min δ 1 := lt_min hδ one_pos
  obtain ⟨ε, hε, hεs⟩ := ((Ioo_infinite hδ1).sdiff
    ((SymmetricProductSpace.points s).map fun a => ‖H.endChart a‖).toFinset.finite_toSet).nonempty
  have hε1 : ε < 1 := hε.2.trans_le (min_le_right _ _)
  refine ⟨ε, ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩, hε1, fun a ha => ?_⟩
  by_cases h : a ∈ endDisc H ε
  · obtain ⟨z, hz, rfl⟩ := h
    refine .inl ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun e => hεs ?_),
      rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_map]
    exact ⟨_, ha, by rw [H.endChart.right_inv (closedBall_subset_target hε1 hz), e]⟩
  · exact .inr h

variable {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {M : ℕ}
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- Off finitely many points of the open strip the tuples of a curve are of distinct points. -/
theorem IsCurveMap.exists_finite_nodup (hw : IsCurveMap H J x y ρs M w) :
    ∃ B : Set ℂ, B.Finite ∧ ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → z ∉ B →
      (SymmetricProductSpace.points (atPoint H w z)).Nodup := by
  obtain ⟨X, _, _, Pm, Pp, E, u, v, n, h, -, -, B, hB, hfib⟩ := hw
  refine ⟨(fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * Complex.I) '' B, hB.image _, fun z hz hzB => ?_⟩
  obtain ⟨s, hs, hsw⟩ := hfib (z.re, z.im) (fun h' => hzB ⟨_, h', Complex.re_add_im z⟩) hz
  show (SymmetricProductSpace.points (stripForm w (z.re, z.im))).Nodup
  rw [hsw]
  refine (Finset.nodup _).map_on fun a ha b hb hab => ?_
  obtain ⟨ha1, ha2⟩ := (hs a).1 ha
  obtain ⟨hb1, hb2⟩ := (hs b).1 hb
  have hE : ∀ r, r ∉ Pm ∪ Pp → v r = z.re + z.im * Complex.I → r ∈ (Pm ∪ Pp ∪ E)ᶜ :=
    fun r hr hvr hmem => hmem.elim hr fun hmem => by
      have h1 := CurveProjection.re_east h hmem
      rw [hvr, Complex.re_add_im] at h1
      exact hz.2.ne h1
  exact h.embedded (hE a ha1 ha2) (hE b hb1 hb2) (Prod.ext hab (ha2.trans hb2.symm))

/-- Over the open strip and over the β-edge a curve does not meet the puncture. -/
theorem IsCurveMap.puncture_notMem (hw : IsCurveMap H J x y ρs M w) {z : ℂ}
    (hz : z.re ∈ Ico (0 : ℝ) 1) :
    H.puncture ∉ SymmetricProductSpace.points (atPoint H w z) := by
  obtain ⟨X, _, _, Pm, Pp, E, u, v, n, h, -, -, hT⟩ := hw
  obtain ⟨w', hw', hpts, -⟩ := (isSimpleCurve_of_isCurve h).exists_isTautological
  show H.puncture ∉ SymmetricProductSpace.points (stripForm w (z.re, z.im))
  rw [hT.unique hw', hpts (z.re, z.im) (Ico_subset_Icc_self hz)]
  rintro ⟨q, -, hv, hu⟩
  have h1 := CurveProjection.re_east h ((h.eq_puncture_iff q).1 hu)
  rw [hv, Complex.re_add_im] at h1
  exact hz.2.ne h1

/-- **Holomorphy along curves.**  Where the structures are split over the disc, the product is
holomorphic along the tautological map of a curve over the open strip. -/
theorem IsCurveMap.differentiableOn_punctureProd (hw : IsCurveMap H J x y ρs M w)
    {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hε : ε < 1)
    (hεV : endDisc H ε ⊆ V) {U : Set ℂ} (hU : IsOpen U)
    (hUs : U ⊆ {z | z.re ∈ Ioo (0 : ℝ) 1}) (hUnear : ∀ z ∈ U, atPoint H w z ∈ nearPuncture H ε) :
    DifferentiableOn ℂ (fun z => punctureProd H ε (atPoint H w z)) U := by
  obtain ⟨B, hB, hnd⟩ := hw.exists_finite_nodup
  set G := fun z => punctureProd H ε (atPoint H w z)
  have hGc : ContinuousOn G U := (continuousOn_punctureProd hε).comp
    ((continuousOn_atPoint w).mono fun z hz => Ioo_subset_Icc_self (hUs hz)) hUnear
  have hgood : ∀ z ∈ U, z ∉ B → DifferentiableAt ℂ G z := fun z hz hzB => by
    obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 (hU.sdiff hB.isClosed) z ⟨hz, hzB⟩
    obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective (atPoint H w z)
    obtain ⟨T, hT, -, hmk⟩ := SymmetricProductSpace.exists_continuousOn_ordering (convex_ball z ρ)
      ((continuousOn_atPoint w).mono fun a ha => Ioo_subset_Icc_self (hUs (hρU ha).1))
      (fun a ha => hnd a (hUs (hρU ha).1) (hρU ha).2) (mem_ball_self hρ) hq
    have hcurve := fun i => hw.isSurfaceCurveOn_entry hJ isOpen_ball
      (fun a ha => hUs (hρU ha).1) hT hmk (fun a ha => SymmetricProductSpace.nodup_points_mk.1
        ((hmk a ha).symm ▸ hnd a (hUs (hρU ha).1) (hρU ha).2)) i
    have heq : G =ᶠ[𝓝 z] fun a => ∏ i, endValue H ε (T a i) :=
      eventually_of_mem (ball_mem_nhds z hρ) fun a ha => by
        show punctureProd H ε (atPoint H w a) = _
        rw [← hmk a ha, punctureProd_mk]
    refine (DifferentiableAt.congr_of_eventuallyEq ?_ heq)
    refine DifferentiableAt.fun_finsetProd fun i _ => ?_
    have hTi : ContinuousAt (fun a => T a i) z :=
      ((continuous_apply i).comp_continuousOn hT).continuousAt (ball_mem_nhds z hρ)
    have hTz := hUnear z hz (T z i) (by
      rw [← hmk z (mem_ball_self hρ)]
      exact SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩)
    obtain ⟨hin, hout⟩ := isOpen_inside_union_outside (H := H) hε
    rcases hTz with hTz | hTz
    swap
    · exact (differentiableAt_const (1 : ℂ)).congr_of_eventuallyEq
        ((hTi.eventually_mem (hout.mem_nhds hTz)).mono fun a ha => if_neg ha)
    refine DifferentiableAt.congr_of_eventuallyEq ?_
      ((hTi.eventually_mem (hin.mem_nhds hTz)).mono fun a ha =>
        (endValue_eq_of_mem_inside hε ha).2)
    -- in the chart at the puncture the entry solves the Cauchy–Riemann equation
    set U₁ := fun a => T a i
    set a₀ := U₁ z
    have hsrc : a₀ ∈ H.endChart.source := (endValue_eq_of_mem_inside hε hTz).1
    have hcd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H.endChart a₀ :=
      H.endChart_spec.2.2.2.1.mdifferentiableAt (H.endChart.open_source.mem_nhds hsrc)
    have hUd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U₁ z :=
      (((hcurve i).smooth z (mem_ball_self hρ)).contMDiffAt (ball_mem_nhds z hρ)).mdifferentiableAt
        (by simp)
    have hCd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) H.endChart a₀ :=
      (((StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn H.endChart.open_source
        H.endChart_spec.2.2.2.1) a₀ hsrc).contMDiffAt
        (H.endChart.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
    set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) H.endChart a₀
    set dU : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U₁ z
    have hfd : fderiv ℝ (fun a => H.endChart (U₁ a)) z = D.comp dU := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp z hCd hUd
    have hI : ∀ e : ℂ, D (Complex.I * e) = Complex.I * D e := fun e =>
      HeegaardFloer.ModuliTransport.mfderiv_real_smul_I hcd e
    have hJI : dU Complex.I = Complex.I * dU 1 := by
      refine ((hcurve i).equation z (mem_ball_self hρ)).trans ?_
      exact (hJ.2 z.re (Ioo_subset_Icc_self (hUs hz))).2 a₀
        (hεV (image_mono ball_subset_closedBall hTz)) (dU 1)
    refine differentiableAt_complex_iff_differentiableAt_real.2
      ⟨mdifferentiableAt_iff_differentiableAt.1 (hCd.comp z hUd), ?_⟩
    rw [hfd]
    show D (dU Complex.I) = Complex.I • D (dU 1)
    rw [hJI, hI, smul_eq_mul]
  intro z hz
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1
    (hU.sdiff (hB.subset (sdiff_subset (t := {z}))).isClosed) z ⟨hz, fun h' => h'.2 rfl⟩
  refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    (hGc.continuousAt (hU.mem_nhds hz))).differentiableAt.differentiableWithinAt
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds z hρ), self_mem_nhdsWithin] with a ha hne
  exact hgood a (hρU ha).1 fun hB' => (hρU ha).2 ⟨hB', hne⟩

end BorderedFloer.Strips

end

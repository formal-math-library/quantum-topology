/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.StateSum.FourManifold.Existence.Smooth.Basic
import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Main
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Maps of class `C¹` on simplices

A map into a manifold is of class `C¹` on a finite point set when it is continuously
differentiable on the convex hull and its differentials are injective on the directions of the
hull.  Such maps compose with injective affine maps.  Over interior points of the manifold this
agrees with regularity in the interior charts, the condition of `Canon.IsC1Complex`.

## Main definitions

* `Canon.IsC1On`

## Main results

* `Canon.IsC1On.comp_affine`
* `Canon.IsC1On.exists_strictWithin`, `Canon.IsC1Complex.isC1On`
* `Canon.IsSmoothComplexIn.isC1Complex`
-/

open Set Filter Geometry Metric Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E E₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f g : E → M} {s : Finset E}

variable (I) in
/-- The map is continuously differentiable on the hull of the finite set, with differentials
injective on its directions. -/
def IsC1On (f : E → M) (s : Finset E) : Prop :=
  ContMDiffOn 𝓘(ℝ, E) I 1 f (convexHull ℝ (s : Set E)) ∧
    ∀ x ∈ convexHull ℝ (s : Set E), ∀ L,
      HasMFDerivWithinAt 𝓘(ℝ, E) I f (convexHull ℝ (s : Set E)) x L →
        ∀ w ∈ vectorSpan ℝ (s : Set E), L w = 0 → w = 0

/-- A vector in the directions of a finite set is a multiple of a difference of points of the
hull. -/
theorem exists_smul_sub_of_mem_vectorSpan' {w : E} (hw : w ∈ vectorSpan ℝ (s : Set E)) :
    w = 0 ∨ ∃ (c : ℝ) (p q : E), p ∈ convexHull ℝ (s : Set E) ∧ q ∈ convexHull ℝ (s : Set E) ∧
      w = c • (p - q) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact .inl (by simpa using hw)
  · exact .inr (exists_smul_sub_of_mem_vectorSpan hs hw)

/-- Two differentials of a map within the hull of a finite set agree on its directions. -/
theorem HasMFDerivWithinAt.eq_of_mem_vectorSpan {x : E} (hx : x ∈ convexHull ℝ (s : Set E))
    {L L' : E →L[ℝ] F} (hL : HasMFDerivWithinAt 𝓘(ℝ, E) I f (convexHull ℝ (s : Set E)) x L)
    (hL' : HasMFDerivWithinAt 𝓘(ℝ, E) I f (convexHull ℝ (s : Set E)) x L') {w : E}
    (hw : w ∈ vectorSpan ℝ (s : Set E)) : L w = L' w := by
  have h1 := hL.2
  have h2 := hL'.2
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq,
    preimage_id_eq, modelWithCornersSelf_coe, range_id, inter_univ] at h1 h2
  have h1' : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, E) I x f) (L : E →L[ℝ] F)
    (convexHull ℝ (s : Set E)) x := h1
  have h2' : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, E) I x f) (L' : E →L[ℝ] F)
    (convexHull ℝ (s : Set E)) x := h2
  have hdir : ∀ z ∈ convexHull ℝ (s : Set E), L (z - x) = L' (z - x) := fun z hz =>
    h1'.unique_on h2'
      (mem_tangentConeAt_of_segment_subset ((convex_convexHull ℝ _).segment_subset hx hz))
  rcases exists_smul_sub_of_mem_vectorSpan' hw with rfl | ⟨c, p, q, hp, hq, rfl⟩
  · simp
  · rw [← sub_sub_sub_cancel_right p q x, map_smul, map_smul, map_sub L, map_sub L', hdir p hp,
      hdir q hq]

namespace IsC1On

/-- The condition depends only on the values on the hull. -/
theorem congr (h : IsC1On I f s) (hgf : EqOn g f (convexHull ℝ (s : Set E))) : IsC1On I g s :=
  ⟨h.1.congr hgf, fun x hx L hL => h.2 x hx L
    (hL.congr_of_eventuallyEq (eventually_of_mem self_mem_nhdsWithin fun _ hy => (hgf hy).symm)
      (hgf hx).symm)⟩

/-- Composed with an affine map which carries a hull injectively into that of the set, the map
is of class `C¹` on the smaller set. -/
theorem comp_affine (h : IsC1On I f s) {s₁ : Finset E₁} (a : E₁ →ᴬ[ℝ] E)
    (hmaps : MapsTo a (convexHull ℝ (s₁ : Set E₁)) (convexHull ℝ (s : Set E)))
    (hinj : InjOn a (convexHull ℝ (s₁ : Set E₁))) : IsC1On I (f ∘ a) s₁ := by
  have ha : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E) 1 a := (a.contDiff).contMDiff
  refine ⟨h.1.comp ha.contMDiffOn hmaps, fun x hx L hL w hw h0 => ?_⟩
  have hf := ((h.1 _ (hmaps hx)).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have had : HasFDerivAt (a : E₁ → E) a.contLinear x := by
    rw [a.decomp]
    exact a.contLinear.hasFDerivAt.add_const _
  have hc := hf.comp x had.hasMFDerivAt.hasMFDerivWithinAt fun y hy => hmaps hy
  have hLw := HasMFDerivWithinAt.eq_of_mem_vectorSpan hx hL hc hw
  rcases exists_smul_sub_of_mem_vectorSpan' hw with rfl | ⟨c, p, q, hp, hq, rfl⟩
  · rfl
  have hlin : a.contLinear (p - q) = a p - a q := ((a : E₁ →ᵃ[ℝ] E).linearMap_vsub p q)
  have hmem : a.contLinear (c • (p - q)) ∈ vectorSpan ℝ (s : Set E) := by
    rw [map_smul, hlin, ← vectorSpan_convexHull]
    exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (hmaps hp) (hmaps hq))
  have := h.2 _ (hmaps hx) _ hf _ hmem (hLw.symm.trans h0)
  rw [map_smul, hlin, smul_eq_zero, sub_eq_zero] at this
  rcases this with hc0 | hpq
  · rw [hc0, zero_smul]
  · rw [hinj hp hq hpq, sub_self, smul_zero]

/-- The condition passes to a set inside the hull. -/
theorem mono (h : IsC1On I f s) {t : Finset E} (ht : (t : Set E) ⊆ convexHull ℝ (s : Set E)) :
    IsC1On I f t :=
  h.comp_affine (ContinuousAffineMap.id ℝ E) (convexHull_min ht (convex_convexHull ℝ _))
    injective_id.injOn

/-- Over an interior chart a map of class `C¹` on a set is strictly differentiable within the
hull, with differential injective on its directions. -/
theorem exists_strictWithin [IsManifold I 1 M] (h : IsC1On I f s) {p : M} {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) (hxp : f x ∈ (interiorExtChart I p).source) :
    ∃ A : E →L[ℝ] F, StrictWithin (fun y => interiorExtChart I p (f y)) A
        (convexHull ℝ (s : Set E)) x ∧ ∀ w ∈ vectorSpan ℝ (s : Set E), A w = 0 → w = 0 := by
  have hsrc : f x ∈ (chartAt H p).source := extChartAt_source I p ▸ hxp.1
  have hcd : ContDiffWithinAt ℝ 1 (fun y => extChartAt I p (f y)) (convexHull ℝ (s : Set E)) x :=
    contMDiffWithinAt_iff_contDiffWithinAt.1
      ((contMDiffAt_extChartAt' hsrc).comp_contMDiffWithinAt x (h.1 x hx))
  obtain ⟨A, hA, hAd⟩ := StrictWithin.of_contDiffWithinAt (convex_convexHull ℝ _) hx hcd
  refine ⟨A, hA, fun w hw h0 => ?_⟩
  have hf := ((h.1 x hx).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have hc := (mdifferentiableAt_extChartAt hsrc).hasMFDerivAt.comp_hasMFDerivWithinAt x hf
  have heq := HasMFDerivWithinAt.eq_of_mem_vectorSpan (I := 𝓘(ℝ, F)) hx
    (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 hAd) hc hw
  exact h.2 x hx _ hf w hw ((isInvertible_mfderiv_extChartAt hxp.1).injective
    ((heq.symm.trans h0).trans
      (map_zero (mfderiv I 𝓘(ℝ, F) (extChartAt I p) (f x))).symm))

end IsC1On

/-- A map which is strictly differentiable within a hull at each point near a point is
continuously differentiable there. -/
theorem contDiffWithinAt_one_of_strictWithin [FiniteDimensional ℝ E] {u : E → F} {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E))
    (h : ∀ᶠ y in 𝓝[convexHull ℝ (s : Set E)] x,
      ∃ A : E →L[ℝ] F, StrictWithin u A (convexHull ℝ (s : Set E)) y) :
    ContDiffWithinAt ℝ 1 u (convexHull ℝ (s : Set E)) x := by
  classical
  set C := convexHull ℝ (s : Set E)
  have hC : Convex ℝ C := convex_convexHull ℝ _
  choose! A hA using fun y (hy : ∃ A : E →L[ℝ] F, StrictWithin u A C y) => hy
  obtain ⟨r₀, hr₀, hball⟩ := mem_nhdsWithin_iff.1 h
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional (vectorSpan ℝ (s : Set E))
  let π : E →L[ℝ] E := (vectorSpan ℝ (s : Set E)).subtypeL.comp P
  have hπ : ∀ w ∈ vectorSpan ℝ (s : Set E), π w = w := fun w hw =>
    congrArg Subtype.val (hP ⟨w, hw⟩)
  set U := C ∩ ball x r₀
  have hU : ∀ y ∈ U, StrictWithin u (A y) C y := fun y hy => hA y (hball ⟨hy.2, hy.1⟩)
  have hd : ∀ y ∈ U, HasFDerivWithinAt u (A y) C y := fun y hy =>
    HasFDerivAtFilter.mono (hU y hy) (prod_mono le_rfl (pure_le_nhdsWithin hy.1))
  refine (contDiffWithinAt_succ_iff_hasFDerivWithinAt (n := 0) (by simp)).2
    ⟨U, ?_, fun h => absurd h (by simp), fun y => (A y).comp π, fun y hy => ?_, ?_⟩
  · rw [insert_eq_of_mem hx]
    exact inter_mem_nhdsWithin _ (ball_mem_nhds x hr₀)
  · have hyC : y ∈ C := hy.1
    refine HasFDerivWithinAt.of_isLittleO (((hd y hy).mono inter_subset_left).isLittleO.congr'
      ?_ EventuallyEq.rfl)
    filter_upwards [self_mem_nhdsWithin] with a ha
    simp only [ContinuousLinearMap.coe_comp, comp_apply]
    rw [hπ (a - y) (sub_mem_vectorSpan_of_mem_convexHull ha.1 hyC)]
  · -- along a segment the differentials at nearby points differ little
    have hkey : ∀ p ∈ C, ∀ z ∈ U, ContinuousWithinAt (fun y => A y (p - y)) U z := by
      intro p hp z hz
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      set D : ℝ := ‖p - z‖ + 1
      have hD : 0 < D := by positivity
      obtain ⟨r, hr, happ⟩ := (hU z hz).approx (η := ε / (2 * D)) (by positivity)
      obtain ⟨r₁, hr₁, hr₁'⟩ := Metric.continuous_iff.1 (A z).continuous 0 (ε / 2) (by positivity)
      refine ⟨min 1 (min r r₁), lt_min one_pos (lt_min hr hr₁), fun {y} hy hyz => ?_⟩
      rw [lt_min_iff, lt_min_iff] at hyz
      rw [dist_eq_norm]
      have h1 : ‖A y (p - y) - A z (p - y)‖ ≤ ε / (2 * D) * ‖p - y‖ := by
        have hline : HasDerivWithinAt (fun τ : ℝ => u (y + τ • (p - y)) - τ • A z (p - y))
            (A y (p - y) - A z (p - y)) (Icc 0 1) 0 := by
          have hl : HasDerivWithinAt (fun τ : ℝ => y + τ • (p - y)) (p - y) (Icc 0 1) 0 := by
            simpa using ((hasDerivWithinAt_id (0 : ℝ) _).smul_const (p - y)).const_add y
          refine HasDerivWithinAt.sub ((hd y hy).comp_hasDerivWithinAt_of_eq 0 hl
            (fun τ hτ => hC.add_smul_sub_mem hy.1 hp hτ) (by simp)) ?_
          simpa using (hasDerivWithinAt_id (0 : ℝ) _).smul_const (A z (p - y))
        have hlim := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioc (0 : ℝ) 1) (by simp)).1
          (hline.mono Ioc_subset_Icc_self)
        have : (𝓝[Ioc (0 : ℝ) 1] (0 : ℝ)).NeBot := by
          rw [nhdsWithin_Ioc_eq_nhdsGT one_pos]
          infer_instance
        refine le_of_tendsto hlim.norm ?_
        have hev : ∀ᶠ τ in 𝓝[Ioc (0 : ℝ) 1] (0 : ℝ), y + τ • (p - y) ∈ ball z r :=
          ((continuous_const.add (continuous_id.smul continuous_const)).continuousWithinAt
            (x := (0 : ℝ))).preimage_mem_nhdsWithin
            (isOpen_ball.mem_nhds (by simpa using hyz.2.1))
        filter_upwards [hev, self_mem_nhdsWithin] with τ hτ hτI
        have hmem : y + τ • (p - y) ∈ C ∩ ball z r :=
          ⟨hC.add_smul_sub_mem hy.1 hp ⟨hτI.1.le, hτI.2⟩, hτ⟩
        have hb := happ _ hmem y ⟨hy.1, hyz.2.1⟩
        rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg hτI.1.le] at hb
        rw [slope_def_module, norm_smul, sub_zero, norm_inv, Real.norm_of_nonneg hτI.1.le,
          inv_mul_le_iff₀ hτI.1]
        simp only [zero_smul, add_zero, sub_zero]
        rw [sub_right_comm]
        exact hb.trans_eq (by ring)
      have h2 : ‖A z (p - y) - A z (p - z)‖ < ε / 2 := by
        have h := hr₁' (z - y) (by simpa [dist_eq_norm, norm_sub_rev] using hyz.2.2)
        simpa [dist_eq_norm, ← map_sub] using h
      have h3 : ε / (2 * D) * ‖p - y‖ ≤ ε / 2 := by
        have h4 : ‖p - y‖ ≤ D := by
          have h5 : ‖z - y‖ < 1 := by simpa [dist_eq_norm, norm_sub_rev] using hyz.1
          have h6 := norm_sub_le_norm_sub_add_norm_sub p z y
          simp only [D]
          linarith
        calc ε / (2 * D) * ‖p - y‖ ≤ ε / (2 * D) * D :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = ε / 2 := by field_simp
      calc ‖A y (p - y) - A z (p - z)‖ ≤ ‖A y (p - y) - A z (p - y)‖ +
            ‖A z (p - y) - A z (p - z)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε := by linarith
    refine contDiffWithinAt_zero (f := fun y => (A y).comp π)
      (show x ∈ U from ⟨hx, mem_ball_self hr₀⟩) |>.2 ⟨U, self_mem_nhdsWithin, ?_⟩
    rw [inter_self]
    refine continuousOn_clm_apply.2 fun w z hz => ?_
    rcases exists_smul_sub_of_mem_vectorSpan' (s := s) (w := π w) (P w).2 with
      hw | ⟨c, p, q, hp, hq, hw⟩
    · simpa [hw] using continuousWithinAt_const
    · refine (((hkey p hp z hz).sub (hkey q hq z hz)).const_smul c).congr (fun y _ => ?_) ?_ <;>
        simp [hw, ← map_sub, sub_sub_sub_cancel_right]

/-- On a face over interior points a complex of class `C¹` in the interior charts is of class
`C¹` on the face. -/
theorem IsC1Complex.isC1On [IsManifold I 1 M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {K : SimplicialComplex ℝ E}
    (hh : IsC1Complex (range (interiorExtChart I : M → OpenPartialHomeomorph M F)) K f)
    (hs : s ∈ K.faces) (hint : ∀ x ∈ convexHull ℝ (s : Set E), I.IsInteriorPoint (f x)) :
    IsC1On I f s := by
  classical
  set C := convexHull ℝ (s : Set E)
  have hf : ContinuousOn f C := hh.continuousOn.mono (K.convexHull_subset_space hs)
  have hsrc : ∀ x ∈ C, f x ∈ (interiorExtChart I (f x)).source := fun x hx =>
    ⟨mem_extChartAt_source (f x), hint x hx⟩
  have hsmooth : ContMDiffOn 𝓘(ℝ, E) I 1 f C := by
    intro x hx
    set φ := interiorExtChart I (f x) with hφ
    obtain ⟨U, hU, hUeq⟩ := continuousOn_iff'.1 hf φ.source φ.open_source
    have hxU : x ∈ U := (hUeq.subset ⟨hsrc x hx, hx⟩).1
    have hev : ∀ᶠ y in 𝓝[C] x, y ∈ C ∧ f y ∈ φ.source := by
      filter_upwards [inter_mem_nhdsWithin C (hU.mem_nhds hxU)] with y hy
      exact ⟨hy.1, (hUeq.superset ⟨hy.2, hy.1⟩).1⟩
    have hcd : ContDiffWithinAt ℝ 1 (fun y => φ (f y)) C x :=
      contDiffWithinAt_one_of_strictWithin hx (hev.mono fun y hy =>
        (hh.strict φ (mem_range_self _) s hs y hy.1 hy.2).imp fun A hA => hA.1)
    have hsymm : ContMDiffAt 𝓘(ℝ, F) I 1 (extChartAt I (f x)).symm (φ (f x)) :=
      (contMDiffOn_extChartAt_symm (f x)).contMDiffAt
        (mem_of_superset (φ.open_target.mem_nhds (φ.map_source (hsrc x hx))) inter_subset_left)
    refine (hsymm.comp_contMDiffWithinAt x hcd.contMDiffWithinAt).congr_of_eventuallyEq
      (hev.mono fun y hy => ?_) ?_
    · exact ((extChartAt I (f x)).left_inv hy.2.1).symm
    · exact ((extChartAt I (f x)).left_inv (hsrc x hx).1).symm
  refine ⟨hsmooth, fun x hx L hL w hw h0 => ?_⟩
  obtain ⟨A, hA, hinj⟩ := hh.strict _ (mem_range_self (f x)) s hs x hx (hsrc x hx)
  have hc := (mdifferentiableAt_extChartAt (mem_chart_source H (f x))).hasMFDerivAt.comp_hasMFDerivWithinAt
    x hL
  have hAd : HasFDerivWithinAt (fun y => extChartAt I (f x) (f y)) A C x :=
    HasFDerivAtFilter.mono hA (prod_mono le_rfl (pure_le_nhdsWithin hx))
  have heq := HasMFDerivWithinAt.eq_of_mem_vectorSpan (I := 𝓘(ℝ, F)) hx
    (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 hAd) hc hw
  refine hinj w hw (heq.trans ?_)
  exact (congrArg (mfderiv I 𝓘(ℝ, F) (extChartAt I (f x)) (f x)) h0).trans (map_zero _)

/-- A smooth complex is a complex of class `C¹` in the interior charts. -/
theorem IsSmoothComplexIn.isC1Complex [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    {K : SimplicialComplex ℝ E} (hh : IsSmoothComplexIn I K f) :
    IsC1Complex (range (interiorExtChart I : M → OpenPartialHomeomorph M F)) K f := by
  refine ⟨hh.finite, hh.injOn, hh.continuousOn, ?_⟩
  rintro _ ⟨p, rfl⟩ s hs x hx hxp
  obtain ⟨g, O, hO, hsO, hg, heq, hinj⟩ := hh.smooth s hs
  have hC1 : IsC1On I f s := by
    refine ⟨((hg.of_le (by simp)).mono hsO).congr heq, fun y hy L hL w hw h0 => hinj y hy w hw ?_⟩
    have hgd := ((hg.contMDiffAt (hO.mem_nhds (hsO hy))).mdifferentiableAt (by simp)).hasMFDerivAt
    have hL' : HasMFDerivWithinAt 𝓘(ℝ, E) I g (convexHull ℝ (s : Set E)) y L :=
      hL.congr_of_eventuallyEq (eventually_of_mem self_mem_nhdsWithin fun z hz => (heq hz).symm) (heq hy).symm
    exact (HasMFDerivWithinAt.eq_of_mem_vectorSpan hy hgd.hasMFDerivWithinAt hL' hw).trans h0
  exact hC1.exists_strictWithin hx hxp

end Canon

/-
Tests for families of embeddings of thickened surfaces.
-/
import Canon.Homfly.SkeinPush
import Canon.Lemmas.Homfly.AnnulusStack
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tests for families of embeddings of thickened surfaces

An inclusion of surfaces, a smooth shear and the two halves of the annulus are such families,
composites of families are families and act on framed links as the composite. A mirror image, two
copies of the identity, a folding map, a map without a second derivative, a map that leaves the
target and one that fills a puncture of it are not.
-/

namespace Homfly.SkeinPushSanity

noncomputable section

open Set Manifold
open scoped ContDiff

/-- The inclusion of a surface in a larger one, with all heights kept, is an embedding family of
one map. -/
theorem inclusion {F F' : Set ℂ} (h : F ⊆ F') : IsEmbeddingFamily (fun _ => F) F' ![id] := by
  refine ⟨fun i => ?_, fun i p _ => ?_, fun i j p _ q _ e => ?_, fun i => ?_⟩
  · fin_cases i
    exact contDiffOn_id
  · fin_cases i
    exact Manifold.Orientation.preservesAt_id _ _
  · fin_cases i
    fin_cases j
    exact ⟨rfl, e⟩
  · fin_cases i
    exact fun p hp => interior_mono h hp

/-- The outer and the inner half of the annulus are two embeddings with disjoint images. -/
theorem halves :
    IsEmbeddingFamily (fun _ => Annulus.region) Annulus.region
      ![Annulus.outerHalf, Annulus.innerHalf] :=
  Annulus.isEmbeddingFamily_halves

/-- A disc and an annulus around it, two different surfaces, sit together in the plane. -/
theorem two_surfaces :
    IsEmbeddingFamily ![Metric.ball (0 : ℂ) (1 / 2), Annulus.region] univ ![id, id] := by
  have key : ∀ p, p ∈ thickening (Metric.ball (0 : ℂ) (1 / 2)) →
      p ∉ thickening Annulus.region := fun p hp hp' => by
    have h1 : ‖shadow p‖ < 1 / 2 := mem_ball_zero_iff.1 (interior_subset hp)
    linarith [(Annulus.mem_thickening_region.1 hp').1]
  refine ⟨fun i => ?_, fun i p _ => ?_, fun i j p hp q hq e => ?_, fun i => ?_⟩
  · fin_cases i <;> exact contDiffOn_id
  · fin_cases i <;> exact Manifold.Orientation.preservesAt_id _ _
  · fin_cases i <;> fin_cases j
    · exact ⟨rfl, e⟩
    · obtain rfl : p = q := e
      exact absurd hq (key p hp)
    · obtain rfl : p = q := e
      exact absurd hp (key p hq)
    · exact ⟨rfl, e⟩
  · fin_cases i <;> exact fun p _ => by simp [thickening]

/-- The empty family is one. -/
theorem empty (F F' : Set ℂ) : IsEmbeddingFamily (fun _ => F) F' (k := 0) ![] :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

lemma hasDerivAt_mul_abs (t : ℝ) : HasDerivAt (fun t => t * |t|) (2 * |t|) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [hasDerivAt_iff_tendsto_slope, abs_zero, mul_zero]
    refine (show Filter.Tendsto (fun s : ℝ => |s|) (nhdsWithin 0 {0}ᶜ) (nhds 0) from
      tendsto_nhdsWithin_of_tendsto_nhds (continuous_abs.tendsto' 0 0 abs_zero)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp [slope_def_field, mul_div_cancel_left₀ _ (show s ≠ 0 from hs)]
  · refine ((hasDerivAt_id t).mul (hasDerivAt_abs ht)).congr_deriv ?_
    rw [id_eq, mul_comm t, sign_mul_self]
    ring

/-- A bijection of three-space with positive Jacobian that has only one derivative is none: the
maps are smooth. -/
theorem not_smooth : ¬ IsEmbeddingFamily (fun _ => univ) univ
    ![fun p => p + (p 0 * |p 0|) • EuclideanSpace.single 0 (1 : ℝ)] := by
  intro h
  have h0 := h.contDiffOn 0
  simp only [Matrix.cons_val_zero, thickening, interior_univ, preimage_univ,
    contDiffOn_univ] at h0
  have h1 : ContDiff ℝ ∞ fun t : ℝ => t + t * |t| := by
    have := contDiff_euclidean.1
      (h0.comp ((contDiff_id (𝕜 := ℝ) (E := ℝ)).smul
        (contDiff_const (c := (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))))) 0
    simpa [Function.comp_def] using this
  have h2 : Differentiable ℝ (deriv fun t : ℝ => t + t * |t|) :=
    (contDiff_infty_iff_deriv.1 h1).2.differentiable (by simp)
  have e : deriv (fun t : ℝ => t + t * |t|) = fun t => 1 + 2 * |t| :=
    funext fun t => ((hasDerivAt_id' t).add (hasDerivAt_mul_abs t)).deriv
  rw [e] at h2
  refine not_differentiableAt_abs_zero ?_
  exact (((h2 0).sub_const 1).div_const 2).congr_of_eventuallyEq
    (.of_forall fun t => by simp)

/-- The shear that moves the half-space of positive first coordinate along the second axis, by
`exp (-1 / t)` at first coordinate `t`, and keeps the other points is one: the maps are smooth,
they need not be analytic. -/
theorem smooth_shear : IsEmbeddingFamily (fun _ => univ) univ
    ![fun p => p + expNegInvGlue (p 0) • EuclideanSpace.single 1 (1 : ℝ)] := by
  refine ⟨fun i => ?_, fun i p _ => ?_, fun i j p _ q _ e => ?_, fun i => ?_⟩
  · fin_cases i
    exact (contDiff_id.add ((expNegInvGlue.contDiff.comp (contDiff_euclidean.1 contDiff_id 0)).smul
      contDiff_const)).contDiffOn
  · fin_cases i
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
    have h1 := ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) (p 0)).hasDerivAt
    have h2 := (h1.comp_hasFDerivAt p
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt).smul_const
        (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))
    have h3 := (hasFDerivAt_id (𝕜 := ℝ) p).add h2
    change 0 < Module.Basis.det _ fun j => fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) =>
      p + expNegInvGlue (p 0) • EuclideanSpace.single 1 (1 : ℝ)) p _
    rw [show fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) =>
      p + expNegInvGlue (p 0) • EuclideanSpace.single 1 (1 : ℝ)) p = _ from h3.fderiv]
    simp [Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply]
  · fin_cases i
    fin_cases j
    have e' : p + expNegInvGlue (p 0) • EuclideanSpace.single 1 (1 : ℝ) =
      q + expNegInvGlue (q 0) • EuclideanSpace.single 1 (1 : ℝ) := e
    have h0 : p 0 = q 0 := by simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) e'
    rw [h0] at e'
    exact ⟨rfl, add_right_cancel e'⟩
  · exact fun p _ => by simp [thickening]

/-- The reflection in the plane reverses the orientation, so it is none. -/
theorem not_mirror : ¬ IsEmbeddingFamily (fun _ => univ) univ ![⇑Knot.mirrorMap] := by
  intro h
  have h0 := h.preservesAt 0 0 (by simp [thickening])
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos] at h0
  simp [ContinuousLinearEquiv.fderiv, Module.Basis.det_apply, Matrix.det_fin_three,
    Module.Basis.toMatrix_apply, Knot.mirrorMap_apply] at h0
  norm_num at h0

/-- The cube of the first coordinate gives a smooth bijection of three-space with vanishing
differential determinant on a plane: it is none, since the maps are embeddings. -/
theorem not_cubic : ¬ IsEmbeddingFamily (fun _ => univ) univ
    ![fun p => p + ((p 0) ^ 3 - p 0) • EuclideanSpace.single 0 (1 : ℝ)] := by
  intro h
  have h0 := h.preservesAt 0 0 (by simp [thickening])
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos] at h0
  have h1 := ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
    (x := (0 : EuclideanSpace ℝ (Fin 3)))).pow 3).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt)).smul_const
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))
  have h2 := (hasFDerivAt_id (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin 3))).add h1
  simp only [Matrix.cons_val_zero] at h0
  change 0 < Module.Basis.det _ fun j => fderiv ℝ
    (fun p : EuclideanSpace ℝ (Fin 3) => p + _) 0 _ at h0
  rw [show fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) =>
    p + ((p 0) ^ 3 - p 0) • EuclideanSpace.single 0 (1 : ℝ)) 0 = _ from h2.fderiv] at h0
  simp [Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply] at h0

/-- A map that mirrors one of two half-planes and keeps the other is none. -/
theorem not_half_mirror : ¬ IsEmbeddingFamily (fun _ => {w : ℂ | w.re ≠ 0}) univ
    ![fun p => if p 0 < 0 then Knot.mirrorMap p else p] := by
  intro h
  have hF : interior {w : ℂ | w.re ≠ 0} = {w : ℂ | w.re ≠ 0} :=
    (isOpen_ne_fun Complex.continuous_re continuous_const).interior_eq
  set q : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (-1 : ℝ) with hq
  have h0 := h.preservesAt 0 q (show _ ∈ interior _ by rw [hF]; simp [shadow, hq])
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos] at h0
  have he : (fun p : EuclideanSpace ℝ (Fin 3) => if p 0 < 0 then Knot.mirrorMap p else p) =ᶠ[nhds q]
      ⇑Knot.mirrorMap := by
    filter_upwards [(isOpen_lt (PiLp.continuous_apply 2 _ (0 : Fin 3)) continuous_const).mem_nhds
      (show q 0 < 0 by simp [hq])] with p hp
    exact if_pos hp
  simp only [Matrix.cons_val_zero] at h0
  rw [he.fderiv_eq] at h0
  simp [ContinuousLinearEquiv.fderiv, Module.Basis.det_apply, Matrix.det_fin_three,
    Module.Basis.toMatrix_apply, Knot.mirrorMap_apply] at h0
  norm_num at h0

/-- The union has as many closed curves as the links together, and no arcs. -/
theorem numbers {k : ℕ} (E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (D : Fin k → FramedCurves) :
    (pushUnion E D).1 = 0 ∧ (pushUnion E D).2.1 = ∑ i, (D i).2.1 := ⟨rfl, rfl⟩

/-- Two copies of the identity meet, so they are none. -/
theorem not_pair : ¬ IsEmbeddingFamily (fun _ => univ) univ ![id, id] := fun h =>
  absurd (h.eq_imp 0 1 0 (by simp [thickening]) 0 (by simp [thickening]) rfl).1 (by decide)

/-- A map that folds two half-planes over each other is none, although it moves each of them by a
translation. -/
theorem not_fold : ¬ IsEmbeddingFamily (fun _ => {w : ℂ | w.re ≠ 3 / 2}) univ
    ![fun p => if p 0 < 3 / 2 then p else p - EuclideanSpace.single 0 (3 : ℝ)] := by
  intro h
  have hF : interior {w : ℂ | w.re ≠ 3 / 2} = {w : ℂ | w.re ≠ 3 / 2} :=
    (isOpen_ne_fun Complex.continuous_re continuous_const).interior_eq
  have e := (h.eq_imp 0 0 (0 : EuclideanSpace ℝ (Fin 3))
    (show _ ∈ interior _ by rw [hF]; simp [shadow]; norm_num)
    (EuclideanSpace.single 0 (3 : ℝ))
    (show _ ∈ interior _ by rw [hF]; simp [shadow]; norm_num)
    (by simp)).2
  have := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) e
  norm_num at this

/-- The identity does not carry the plane into a disc, so it is no family from the plane to it. -/
theorem not_mapsTo : ¬ IsEmbeddingFamily (fun _ => univ) (Metric.ball 0 1) ![id] := by
  intro h
  have h1 := h.mapsTo 0 (x := EuclideanSpace.single 0 (2 : ℝ)) (by simp [thickening])
  have h2 : shadow (EuclideanSpace.single 0 (2 : ℝ)) = 2 := by
    apply Complex.ext <;> simp [shadow]
  simp [thickening, Metric.isOpen_ball.interior_eq, h2] at h1

/-- The union of the images of framed links under such a family is a framed link, and its framed
points are the images of theirs. -/
theorem union {F F' : Set ℂ} {k : ℕ}
    {E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsEmbeddingFamily (fun _ => F) F' E) (D : Fin k → ClosedLink F) :
    IsSurfaceTangle F' ∅ ∅ (pushUnion E fun i => (D i).1) ∧
      (pushUnion E fun i => (D i).1).points = ⋃ i, pushPoints (E i) '' (D i).1.points :=
  ⟨hE.isSurfaceTangle_pushUnion fun i => (D i).2, hE.points_pushUnion fun i => (D i).2⟩

/-- The identity does not embed the plane over the punctured plane, although that is dense. -/
theorem not_puncture : ¬ IsEmbeddingFamily (fun _ => univ) ({0}ᶜ : Set ℂ) ![id] := by
  intro h
  have h1 := h.mapsTo 0 (x := 0) (by simp [thickening])
  have h2 : shadow 0 = 0 := by apply Complex.ext <;> simp [shadow]
  simp [thickening, isClosed_singleton.isOpen_compl.interior_eq, h2] at h1

/-- A family followed by an embedding is a family. -/
theorem composite {k : ℕ} {F : Fin k → Set ℂ} {G F' : Set ℂ}
    {E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsEmbeddingFamily F G E) (hg : IsEmbeddingFamily (fun _ => G) F' fun _ : Fin 1 => g) :
    IsEmbeddingFamily F F' fun i => g ∘ E i where
  contDiffOn i := (hg.contDiffOn 0).comp (hE.contDiffOn i) (hE.mapsTo i)
  preservesAt i p hp := (hg.preservesAt 0 _ (hE.mapsTo i hp)).comp (hE.preservesAt i p hp)
    (mdifferentiableAt_iff_differentiableAt.2 (hg.differentiableAt 0 (hE.mapsTo i hp)))
    (mdifferentiableAt_iff_differentiableAt.2 (hE.differentiableAt i hp))
  eq_imp i j p hp q hq e :=
    hE.eq_imp i j p hp q hq (hg.eq_imp 0 0 _ (hE.mapsTo i hp) _ (hE.mapsTo j hq) e).2
  mapsTo i := (hg.mapsTo 0).comp (hE.mapsTo i)

/-- Single embeddings followed by a family form a family. -/
theorem composite_inner {k : ℕ} {F G : Fin k → Set ℂ} {F' : Set ℂ}
    {E e : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (he : ∀ i, IsEmbeddingFamily (fun _ => F i) (G i) fun _ : Fin 1 => e i)
    (hE : IsEmbeddingFamily G F' E) : IsEmbeddingFamily F F' fun i => E i ∘ e i where
  contDiffOn i := (hE.contDiffOn i).comp ((he i).contDiffOn 0) ((he i).mapsTo 0)
  preservesAt i p hp :=
    (hE.preservesAt i _ ((he i).mapsTo 0 hp)).comp ((he i).preservesAt 0 p hp)
      (mdifferentiableAt_iff_differentiableAt.2 (hE.differentiableAt i ((he i).mapsTo 0 hp)))
      (mdifferentiableAt_iff_differentiableAt.2 ((he i).differentiableAt 0 hp))
  eq_imp i j p hp q hq h := by
    obtain ⟨rfl, h'⟩ := hE.eq_imp i j _ ((he i).mapsTo 0 hp) _ ((he j).mapsTo 0 hq) h
    exact ⟨rfl, ((he i).eq_imp 0 0 p hp q hq h').2⟩
  mapsTo i := (hE.mapsTo i).comp ((he i).mapsTo 0)

/-- Functoriality: a composite moves framed points as the two maps do in turn. -/
theorem pushPoints_comp {k : ℕ} {F : Fin k → Set ℂ} {G F' : Set ℂ}
    {E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsEmbeddingFamily F G E) (hg : IsEmbeddingFamily (fun _ => G) F' fun _ : Fin 1 => g)
    (i : Fin k) {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : q.1 ∈ thickening (F i)) :
    pushPoints (g ∘ E i) q = pushPoints g (pushPoints (E i) q) := by
  simp [pushPoints, fderiv_comp q.1 (hg.differentiableAt 0 (hE.mapsTo i hq))
    (hE.differentiableAt i hq)]

/-- The identity moves no framed point. -/
theorem pushPoints_id
    (q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    pushPoints id q = q := by
  simp [pushPoints]

/-- Functoriality on links: the union under composite maps is the image under the second map of
the union under the first ones. -/
theorem union_comp {k : ℕ} {F : Fin k → Set ℂ} {G F' : Set ℂ}
    {E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsEmbeddingFamily F G E) (hg : IsEmbeddingFamily (fun _ => G) F' fun _ : Fin 1 => g)
    (D : ∀ i, ClosedLink (F i)) :
    (pushUnion (fun i => g ∘ E i) fun i => (D i).1).points =
      pushPoints g '' (pushUnion E fun i => (D i).1).points := by
  rw [(composite hE hg).points_pushUnion fun i => (D i).2,
    hE.points_pushUnion fun i => (D i).2, image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [image_image]
  exact image_congr fun q hq =>
    pushPoints_comp hE hg i (IsEmbeddingFamily.fst_mem_thickening (D i).2 hq)

end

end Homfly.SkeinPushSanity

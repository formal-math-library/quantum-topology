/-
A diagram on the Riemann sphere and its stabilisation on the torus of two angles.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Lemmas.RiemannSurface.AngleTorusSurface
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.FloerAnalysis.Diagram.PlaneCircles
import Canon.Lemmas.FloerAnalysis.Diagram.SphereDiagrams
import Canon.Lemmas.FloerAnalysis.Diagram.StabilisedSphere
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# A stabilised diagram

The sphere with the unit circles about `-1 / 2` and `1 / 2` and the basepoints `0` and `4` is a
pointed diagram.  Replacing the point `∞` by a torus with two circles that meet once gives the
diagram on the torus of two angles made of the images of the two circles under
`StabilisedSphere.planeMap` and the two coordinate circles at angle `π`.

## Main definitions and results

* `FloerAnalysis.StabilisedSphere.baseDiagram`, `stabilisedDiagram`: the two diagrams.
-/

open scoped Manifold ContDiff Real
open Set Filter Topology HeegaardFloer
open Canon.Models.RiemannSphereOnePoint
open FloerAnalysis.PlaneCircles

noncomputable section

namespace FloerAnalysis.StabilisedSphere

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- When the complement of a set falls into two disjoint connected open sets, each holding
one of two points, every component holds exactly one of them. -/
theorem existsUnique_component {X : Type*} [TopologicalSpace X] {K U V : Set X} {w : Fin 2 → X}
    (hU : IsOpen U) (hV : IsOpen V) (hUc : IsPreconnected U) (hVc : IsPreconnected V)
    (hUV : Disjoint U V) (hK : Kᶜ = U ∪ V) (h0 : w 0 ∈ U) (h1 : w 1 ∈ V) {p : X} (hp : p ∉ K) :
    ∃! m, w m ∈ connectedComponentIn Kᶜ p := by
  refine Manifold3.SphereSlide.existsUnique_mem_connectedComponentIn ![U, V] ![U, V]
    (Fin.forall_fin_two.2 ⟨hU, hV⟩) (fun i j hij => ?_) (fun x hx => ?_)
    (Fin.forall_fin_two.2 ⟨hUc, hVc⟩) (fun _ => inter_subset_right)
    (Fin.forall_fin_two.2 ⟨hK ▸ subset_union_left, hK ▸ subset_union_right⟩)
    (Fin.forall_fin_two.2 ⟨h0, h1⟩) (Fin.forall_fin_two.2 ⟨h0, h1⟩) p hp
  · fin_cases i <;> fin_cases j <;> simp_all [hUV.inter_eq]
  · rw [hK] at hx
    exact hx.elim (fun h => mem_iUnion.2 ⟨0, h⟩) fun h => mem_iUnion.2 ⟨1, h⟩

/-- The two centres. -/
def centre : Bool → ℂ := fun b => if b then 1 / 2 else -(1 / 2)

/-- A centre has norm one half. -/
theorem norm_centre (b : Bool) : ‖centre b‖ = 1 / 2 := by
  cases b <;> simp [centre]

/-- The point `0` is inside both circles. -/
theorem norm_zero_sub_centre_lt (b : Bool) : ‖(0 : ℂ) - centre b‖ < 1 := by
  rw [zero_sub, norm_neg, norm_centre]
  norm_num

/-- The point `4` is outside both circles. -/
theorem one_lt_norm_four_sub_centre (b : Bool) : 1 < ‖(4 : ℂ) - centre b‖ := by
  have := norm_sub_norm_le (4 : ℂ) (centre b)
  rw [norm_centre, show ‖(4 : ℂ)‖ = 4 by norm_num] at this
  linarith

/-- The centres have distance one, so that the two unit circles are not tangent. -/
theorem norm_centre_sub : ‖centre true - centre false‖ = 1 := by
  norm_num [centre]

/-- Each circle separates `0` from `4`. -/
theorem separates_centre (b : Bool) : SphereDiagrams.Separates (centre b) 1 0 4 :=
  Or.inl ⟨norm_zero_sub_centre_lt b, one_lt_norm_four_sub_centre b⟩

/-- The diagram on the sphere. -/
def baseDiagram : PointedDiagram :=
  SphereDiagrams.twoPointed (centre false) (centre true) 1 1 0 4 one_pos one_pos
    (by rw [norm_centre_sub]; norm_num) (by rw [norm_centre_sub]; norm_num)
    (separates_centre false) (separates_centre true)

/-- The derivative of the plane map at a point, in the chart at its image. -/
def scale (z : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((2 / (1 + z.re ^ 2)) • Complex.reCLM) +
    Complex.I • Complex.ofRealCLM.comp ((2 / (1 + z.im ^ 2)) • Complex.imCLM)

/-- The coordinates of the scaled vector. -/
theorem scale_apply (z v : ℂ) :
    (scale z v).re = 2 / (1 + z.re ^ 2) * v.re ∧ (scale z v).im = 2 / (1 + z.im ^ 2) * v.im := by
  constructor <;>
    simp only [scale, _root_.add_apply, ContinuousLinearMap.comp_apply,
      _root_.smul_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] <;>
    ring

/-- A round circle carried into the torus. -/
def torusCircle (c : ℂ) (u : Circle) : AngleTorus := planeMap (c + u)

/-- The velocity of a carried circle is the scaled velocity of the round circle. -/
theorem velocity_torusCircle (c : ℂ) (u : Circle) :
    velocity (torusCircle c) u = scale (c + u) ((u : ℂ) * Complex.I) := by
  have hp : HasDerivAt (fun θ : ℝ => c + (u : ℂ) * Complex.exp (θ * Complex.I))
      ((u : ℂ) * (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (1 * Complex.I))) 0 :=
    ((HasDerivAt.cexp ((HasDerivAt.ofReal_comp (hasDerivAt_id 0)).mul_const Complex.I)).const_mul
      _).const_add c
  have h0 : c + (u : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = c + u := by simp
  have hz : HasFDerivAt squeeze (scale (c + u))
      (c + (u : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by
    rw [h0]; exact hasFDerivAt_squeeze _
  have h := AngleTorus.deriv_chartAt_of_eq_proj (c := torusCircle c) (s := u)
    (φ := fun θ : ℝ => squeeze (c + (u : ℂ) * Complex.exp (θ * Complex.I)))
    (φ' := scale (c + u) ((u : ℂ) * (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (1 * Complex.I))))
    (fun θ => by simp [torusCircle, planeMap, Circle.coe_mul, Circle.coe_exp])
    (HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (f := fun θ : ℝ => c + (u : ℂ) * Complex.exp (θ * Complex.I)) hz hp)
  rw [velocity, h]
  simp

/-- A carried circle is smoothly embedded. -/
theorem isSmoothEmbedding_torusCircle (c : ℂ) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (torusCircle c) := by
  refine SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact Function.injective_id) (fun _ => rfl)
    (fun u v h => Circle.ext (add_left_cancel (injective_planeMap h))) ?_ fun u => ?_
  · refine contMDiff_planeMap.comp (f := fun θ : ℝ => c + (Circle.exp θ : ℂ)) ?_
    refine ContDiff.contMDiff (contDiff_const.add ?_)
    simp_rw [Circle.coe_exp]
    exact ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const)
  · change velocity (torusCircle c) u ≠ 0
    rw [velocity_torusCircle]
    intro h
    obtain ⟨h1, h2⟩ := scale_apply (c + u) ((u : ℂ) * Complex.I)
    rw [h, Complex.zero_re, eq_comm, mul_eq_zero] at h1
    rw [h, Complex.zero_im, eq_comm, mul_eq_zero] at h2
    have e1 := h1.resolve_left (by positivity)
    have e2 := h2.resolve_left (by positivity)
    exact mul_ne_zero (Circle.coe_ne_zero u) Complex.I_ne_zero (Complex.ext e1 e2)

/-- The new circles are smoothly embedded, with velocities `1` and `i`. -/
theorem isSmoothEmbedding_newCircles :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ firstCircle ∧
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ secondCircle := by
  constructor
  · refine SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
      (fun x => by rw [mfderiv_id]; exact Function.injective_id) (fun _ => rfl)
      (fun u v h => congrArg Prod.fst h) (AngleTorus.contMDiff_fst _) fun u => ?_
    rw [AngleTorus.deriv_chartAt_fst]
    exact one_ne_zero
  · refine SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
      (fun x => by rw [mfderiv_id]; exact Function.injective_id) (fun _ => rfl)
      (fun u v h => congrArg Prod.snd h) (AngleTorus.contMDiff_snd _) fun u => ?_
    rw [AngleTorus.deriv_chartAt_snd]
    exact Complex.I_ne_zero

/-- The carried circle is the image of the round circle. -/
theorem range_torusCircle (c : ℂ) : range (torusCircle c) = planeMap '' Metric.sphere c 1 := by
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨c + u, by simp [Circle.norm_coe], rfl⟩
  · rintro ⟨z, hz, rfl⟩
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    exact ⟨⟨z - c, mem_sphere_zero_iff_norm.2 hz⟩, congrArg planeMap (add_sub_cancel _ _)⟩

/-- The basepoints of the stabilised diagram. -/
def torusW : Fin 2 → AngleTorus := ![planeMap 0, planeMap 4]

/-- The plane without a closed unit disc is connected. -/
theorem isPreconnected_compl_closedBall (c : ℂ) : IsPreconnected (Metric.closedBall c 1)ᶜ := by
  convert SphereDiagrams.isPreconnected_outside c zero_le_one using 1
  ext z
  simp [dist_eq_norm]

/-- The torus without a carried circle and a new circle has one component for each basepoint. -/
theorem existsUnique_component_torus (b : Bool) {K : Set AngleTorus} (hKc : IsClosed K)
    (hK : Disjoint (range planeMap) K)
    (hconn : ∀ {A : Set ℂ} {r : ℝ}, A ⊆ Metric.closedBall 0 r → IsPreconnected Aᶜ →
      IsPreconnected (planeMap '' A ∪ K)ᶜ)
    {p : AngleTorus} (hp : p ∉ range (torusCircle (centre b)) ∪ K) :
    ∃! m, torusW m ∈ connectedComponentIn (range (torusCircle (centre b)) ∪ K)ᶜ p := by
  have hc : Continuous planeMap := contMDiff_planeMap.continuous
  have hopen : IsOpen (planeMap '' Metric.ball (centre b) 1) := by
    have hop : IsOpenMap squeeze := by
      refine isOpenMap_iff_nhds_le.2 fun z => ?_
      have hs : HasStrictFDerivAt squeeze (fderiv ℝ squeeze z) z :=
        (contDiff_squeeze.contDiffAt).hasStrictFDerivAt (by simp)
      refine (hs.map_nhds_eq_of_surj ?_).ge
      refine LinearMap.range_eq_top.2 (LinearMap.surjective_of_injective ?_)
      have hu : IsUnit (LinearMap.det (fderiv ℝ squeeze z).toLinearMap) :=
        (det_fderiv_squeeze_pos z).ne'.isUnit
      exact (LinearMap.equivOfDetNeZero _ hu.ne_zero).injective
    have hproj : IsOpenMap AngleTorus.proj := by
      have h := isLocalHomeomorph_circleExp.isOpenMap
      exact (h.prodMap h).comp Complex.equivRealProdCLM.toHomeomorph.isOpenMap
    exact (hproj.comp hop) _ Metric.isOpen_ball
  refine existsUnique_component (U := planeMap '' Metric.ball (centre b) 1)
    (V := (planeMap '' Metric.closedBall (centre b) 1 ∪ K)ᶜ) hopen
    (((isCompact_closedBall _ _).image hc).isClosed.union hKc).isOpen_compl
    ((convex_ball _ _).isPreconnected.image _ hc.continuousOn)
    (hconn (r := 2) (fun z hz => ?_) (isPreconnected_compl_closedBall _)) ?_ ?_ ?_ ?_ hp
  · rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    rw [sub_zero]
    have := norm_le_norm_sub_add z (centre b)
    rw [norm_centre] at this
    linarith
  · exact disjoint_compl_right.mono_left
      ((image_mono Metric.ball_subset_closedBall).trans subset_union_left)
  · ext q
    simp only [mem_compl_iff, mem_union, range_torusCircle, not_or]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : q ∈ planeMap '' Metric.closedBall (centre b) 1
      · obtain ⟨z, hz, rfl⟩ := h
        refine Or.inl ⟨z, lt_of_le_of_ne hz fun e => h1 ⟨z, e, rfl⟩, rfl⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨z, hz, rfl⟩ | ⟨h1, h2⟩)
      · refine ⟨fun ⟨z', hz', e⟩ => ?_, fun h => disjoint_left.1 hK ⟨z, rfl⟩ h⟩
        rw [injective_planeMap e, Metric.mem_sphere] at hz'
        exact (Metric.mem_ball.1 hz).ne hz'
      · exact ⟨fun h => h1 (image_mono Metric.sphere_subset_closedBall h), h2⟩
  · exact ⟨0, by simpa [dist_eq_norm] using norm_zero_sub_centre_lt b, rfl⟩
  · rintro (h | h)
    · simp only [torusW, Matrix.cons_val_one, Matrix.cons_val_zero,
        injective_planeMap.mem_set_image, Metric.mem_closedBall, dist_eq_norm] at h
      linarith [one_lt_norm_four_sub_centre b]
    · exact disjoint_left.1 hK ⟨4, rfl⟩ h

/-- Two carried circles cross transversally. -/
theorem im_conj_velocity_torusCircle_ne_zero {s t : Circle}
    (h : torusCircle (centre false) s = torusCircle (centre true) t) :
    ((starRingEnd ℂ) (velocity (torusCircle (centre false)) s) *
      velocity (torusCircle (centre true)) t).im ≠ 0 := by
  have h' : centre false + (s : ℂ) = centre true + t := injective_planeMap h
  have h0 : planeCircle (centre false) 1 s = planeCircle (centre true) 1 t := by
    simp [planeCircle_apply, h']
  have hne := SphereDiagrams.velocity_independent one_pos one_pos
    (by rw [norm_centre_sub]; norm_num) (by rw [norm_centre_sub]; norm_num) _ _ h0
  rw [velocity_planeCircle, velocity_planeCircle] at hne
  rw [velocity_torusCircle, velocity_torusCircle, h']
  obtain ⟨a1, a2⟩ := scale_apply (centre true + t) ((s : ℂ) * Complex.I)
  obtain ⟨b1, b2⟩ := scale_apply (centre true + t) ((t : ℂ) * Complex.I)
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, a1, a2, b1, b2]
  simp [Complex.mul_im] at hne
  intro e
  apply hne
  have hA : 0 < 2 / (1 + (centre true + (t : ℂ)).re ^ 2) * (2 / (1 + (centre true + t).im ^ 2)) := by
    positivity
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_sub, add_zero] at e
  refine (mul_eq_zero.1 (?_ : _ * _ = (0 : ℝ))).resolve_left hA.ne'
  linear_combination e

/-- The stabilised diagram on the torus. -/
def stabilisedDiagram : PointedDiagram where
  topology := (inferInstance : TopologicalSpace AngleTorus)
  chartedSpace := (inferInstance : ChartedSpace ℂ AngleTorus)
  riemannSurface := (inferInstance : RiemannSurface AngleTorus)
  genus := 1
  k := 2
  d := 2
  d_add_one := rfl
  d_pos := two_pos
  Surface := AngleTorus
  isOfType := (_root_.Surface.isOfType_torus : _root_.Surface.IsOfType AngleTorus 1 0 0)
  lower := ![torusCircle (centre false), firstCircle]
  upper := ![torusCircle (centre true), secondCircle]
  w := torusW
  lower_isSmoothEmbedding i := by
    fin_cases i
    exacts [isSmoothEmbedding_torusCircle _, isSmoothEmbedding_newCircles.1]
  upper_isSmoothEmbedding i := by
    fin_cases i
    exacts [isSmoothEmbedding_torusCircle _, isSmoothEmbedding_newCircles.2]
  lower_disjoint i j h := by
    have key : Disjoint (range (torusCircle (centre false))) (range firstCircle) :=
      disjoint_left.2 fun p ⟨u, hu⟩ hp => planeMap_notMem _ (Or.inl (hu.symm ▸ hp))
    fin_cases i <;> fin_cases j
    exacts [absurd rfl h, key, key.symm, absurd rfl h]
  upper_disjoint i j h := by
    have key : Disjoint (range (torusCircle (centre true))) (range secondCircle) :=
      disjoint_left.2 fun p ⟨u, hu⟩ hp => planeMap_notMem _ (Or.inr (hu.symm ▸ hp))
    fin_cases i <;> fin_cases j
    exacts [absurd rfl h, key, key.symm, absurd rfl h]
  transverse i j s t h := by
    fin_cases i <;> fin_cases j
    · exact im_conj_velocity_torusCircle_ne_zero h
    · exact absurd (Or.inr ⟨t, h.symm⟩) (planeMap_notMem _)
    · exact absurd (Or.inl ⟨s, h⟩) (planeMap_notMem _)
    · have e1 : velocity firstCircle s = 1 := AngleTorus.deriv_chartAt_fst _ s
      have e2 : velocity secondCircle t = Complex.I := AngleTorus.deriv_chartAt_snd _ t
      change ((starRingEnd ℂ) (velocity firstCircle s) * velocity secondCircle t).im ≠ 0
      simp [e1, e2]
  w_injective i j h := by
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | (have e := injective_planeMap h; norm_num at e)
  w_notMem m := by
    have h1 := norm_zero_sub_centre_lt
    have h2 := one_lt_norm_four_sub_centre
    have key : ∀ b : Bool, torusW m ∉ range (torusCircle (centre b)) := fun b h => by
      rw [range_torusCircle] at h
      fin_cases m <;> simp only [torusW, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, injective_planeMap.mem_set_image, Metric.mem_sphere,
        dist_eq_norm] at h
      · exact (h1 b).ne h
      · exact (h2 b).ne' h
    have hnew : torusW m ∈ range planeMap := by fin_cases m <;> exact ⟨_, rfl⟩
    obtain ⟨z, hz⟩ := hnew
    simp only [mem_union, mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, not_or]
    refine ⟨⟨key false, fun h => planeMap_notMem z (hz ▸ Or.inl h)⟩,
      ⟨key true, fun h => planeMap_notMem z (hz ▸ Or.inr h)⟩⟩
  lower_component p hp := by
    have e : (⋃ i, range (![torusCircle (centre false), firstCircle] i)) =
        range (torusCircle (centre false)) ∪ range firstCircle := by
      ext; simp [Fin.exists_fin_two]
    rw [e] at hp ⊢
    exact existsUnique_component_torus false
      (isCompact_range (AngleTorus.continuous_mk continuous_id continuous_const)).isClosed
      (range_planeMap ▸ disjoint_compl_left.mono_right subset_union_left)
      isPreconnected_compl_firstCircle hp
  upper_component p hp := by
    have e : (⋃ i, range (![torusCircle (centre true), secondCircle] i)) =
        range (torusCircle (centre true)) ∪ range secondCircle := by
      ext; simp [Fin.exists_fin_two]
    rw [e] at hp ⊢
    exact existsUnique_component_torus true
      (isCompact_range (AngleTorus.continuous_mk continuous_const continuous_id)).isClosed
      (range_planeMap ▸ disjoint_compl_left.mono_right subset_union_right)
      isPreconnected_compl_secondCircle hp

/-- The inverse of `squeeze` on the open square of angles. -/
def unsqueeze (q : AngleTorus) : ℂ :=
  ⟨Real.tan ((q.1 : ℂ).arg / 2), Real.tan ((q.2 : ℂ).arg / 2)⟩

/-- `unsqueeze` inverts the plane map. -/
theorem unsqueeze_planeMap (z : ℂ) : unsqueeze (planeMap z) = z := by
  have h : ∀ x : ℝ,
      Real.tan ((Circle.exp (2 * Real.arctan x) : ℂ).arg / 2) = x := fun x => by
    rw [arg_exp_two_mul_arctan, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.tan_arctan]
  refine Complex.ext ?_ ?_ <;> simp only [unsqueeze, planeMap, AngleTorus.proj, AngleTorus.mk,
    squeeze_re, squeeze_im] <;> exact h _

/-- On the complement of the new circles the plane map inverts `unsqueeze`. -/
theorem planeMap_unsqueeze {q : AngleTorus} (hq : q ∈ (range firstCircle ∪ range secondCircle)ᶜ) :
    planeMap (unsqueeze q) = q := by
  rw [← range_planeMap] at hq
  obtain ⟨z, rfl⟩ := hq
  rw [unsqueeze_planeMap]

/-- Off the new circles both coordinates lie in the slit plane. -/
theorem mem_slitPlane_of_notMem {q : AngleTorus}
    (hq : q ∈ (range firstCircle ∪ range secondCircle)ᶜ) :
    (q.1 : ℂ) ∈ Complex.slitPlane ∧ (q.2 : ℂ) ∈ Complex.slitPlane := by
  have key : ∀ u : Circle, u ≠ Circle.exp π → (u : ℂ) ∈ Complex.slitPlane := fun u hu => by
    rw [Complex.mem_slitPlane_iff_arg]
    exact ⟨fun h => hu (by rw [← h, Circle.exp_arg]), Circle.coe_ne_zero u⟩
  refine ⟨key _ fun h => hq (Or.inr ⟨q.2, ?_⟩), key _ fun h => hq (Or.inl ⟨q.1, ?_⟩)⟩ <;>
    simp [firstCircle, secondCircle, AngleTorus.mk, ← h] <;> rfl

/-- `unsqueeze` is smooth off the new circles. -/
theorem contMDiffOn_unsqueeze :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ unsqueeze (range firstCircle ∪ range secondCircle)ᶜ := by
  intro q hq
  refine ContMDiffAt.contMDiffWithinAt ?_
  obtain ⟨hs₁, hs₂⟩ := mem_slitPlane_of_notMem hq
  rw [contMDiffAt_iff]
  refine ⟨?_, ?_⟩
  · have hc : ∀ {f : AngleTorus → Circle}, Continuous f → (f q : ℂ) ∈ Complex.slitPlane →
        ContinuousAt (fun p => Real.tan ((f p : ℂ).arg / 2)) q := fun {f} hf h => by
      have harg : ContinuousAt (fun p => ((f p : Circle) : ℂ).arg) q :=
        (Complex.continuousAt_arg h).comp (f := fun p => ((f p : Circle) : ℂ))
          (continuous_subtype_val.comp hf).continuousAt
      have hcos : Real.cos ((f q : ℂ).arg / 2) ≠ 0 := by
        refine (Real.cos_pos_of_mem_Ioo ?_).ne'
        have h1 := Complex.neg_pi_lt_arg (f q : ℂ)
        have h2 := (Complex.mem_slitPlane_iff_arg.1 h).1
        have h3 := lt_of_le_of_ne (Complex.arg_le_pi (f q : ℂ)) h2
        exact ⟨by linarith, by linarith⟩
      exact (Real.continuousAt_tan.2 hcos).comp (f := fun p => ((f p : Circle) : ℂ).arg / 2)
        (harg.div_const 2)
    have : unsqueeze = fun p => ((Real.tan ((p.1 : ℂ).arg / 2) : ℝ) : ℂ) +
        ((Real.tan ((p.2 : ℂ).arg / 2) : ℝ) : ℂ) * Complex.I :=
      funext fun p => Complex.mk_eq_add_mul_I _ _
    rw [this]
    exact ((Complex.continuous_ofReal.continuousAt.comp (hc AngleTorus.continuous_fst hs₁)).add
      ((Complex.continuous_ofReal.continuousAt.comp (hc AngleTorus.continuous_snd hs₂)).mul_const _))
  · simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
      modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
    have hsymm : (unsqueeze ∘ (extChartAt 𝓘(ℝ, ℂ) q).symm) = fun ζ : ℂ =>
        ((Real.tan (((q.1 : ℂ) * Complex.exp ((ζ.re : ℂ) * Complex.I)).arg / 2) : ℝ) : ℂ) +
        ((Real.tan (((q.2 : ℂ) * Complex.exp ((ζ.im : ℂ) * Complex.I)).arg / 2) : ℝ) : ℂ) *
          Complex.I := by
      funext ζ
      exact Complex.mk_eq_add_mul_I _ _
    rw [hsymm]
    have h0 : extChartAt 𝓘(ℝ, ℂ) q q = 0 := by
      change chartAt ℂ q q = 0
      change AngleTorus.chart q q = 0
      rw [AngleTorus.chart_apply]
      simp [AngleTorus.angleChart_apply]
    rw [h0]
    have hd : ∀ {u : Circle} (L : ℂ →L[ℝ] ℝ), (u : ℂ) ∈ Complex.slitPlane →
        ContDiffAt ℝ ∞ (fun ζ : ℂ =>
          Real.tan (((u : ℂ) * Complex.exp ((L ζ : ℂ) * Complex.I)).arg / 2)) 0 := fun {u} L h => by
      have hexp : ContDiff ℝ ∞ fun ζ : ℂ => (u : ℂ) * Complex.exp ((L ζ : ℂ) * Complex.I) :=
        contDiff_const.mul (((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
          ((Complex.ofRealCLM.contDiff.comp L.contDiff).mul contDiff_const))
      have hlog : ContDiffAt ℝ ∞ Complex.log ((u : ℂ) * Complex.exp ((L 0 : ℂ) * Complex.I)) := by
        simpa using ((Complex.contDiffAt_log h (n := ∞)).restrict_scalars ℝ)
      have harg : ContDiffAt ℝ ∞
          (fun ζ : ℂ => ((u : ℂ) * Complex.exp ((L ζ : ℂ) * Complex.I)).arg) 0 := by
        refine (((Complex.imCLM.contDiff.contDiffAt).comp (0 : ℂ)
          (hlog.comp (0 : ℂ) hexp.contDiffAt)).congr_of_eventuallyEq ?_)
        exact Eventually.of_forall fun ζ => (Complex.log_im _).symm
      refine (Real.contDiffAt_tan.2 ?_).comp (0 : ℂ) (harg.div_const 2)
      refine (Real.cos_pos_of_mem_Ioo ?_).ne'
      have h1 := Complex.neg_pi_lt_arg (u : ℂ)
      have h3 := lt_of_le_of_ne (Complex.arg_le_pi (u : ℂ)) (Complex.mem_slitPlane_iff_arg.1 h).1
      simp only [map_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      exact ⟨by linarith, by linarith⟩
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hd Complex.reCLM hs₁)).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hd Complex.imCLM hs₂)).mul contDiffAt_const)

/-- The plane map as a chart of the sphere without `∞` onto the torus without the new circles. -/
def sumMap : OpenPartialHomeomorph (OnePoint ℂ) AngleTorus where
  toFun x := planeMap (finiteValue x)
  invFun q := ((unsqueeze q : ℂ) : OnePoint ℂ)
  source := {OnePoint.infty}ᶜ
  target := (range firstCircle ∪ range secondCircle)ᶜ
  map_source' x _ := range_planeMap ▸ mem_range_self (finiteValue x)
  map_target' q _ := OnePoint.coe_ne_infty _
  left_inv' x hx := by
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
    exact congrArg _ (unsqueeze_planeMap z)
  right_inv' q hq := planeMap_unsqueeze hq
  open_source := isClosed_singleton.isOpen_compl
  open_target := range_planeMap ▸ isOpen_range_planeMap
  continuousOn_toFun := by
    refine contMDiff_planeMap.continuous.comp_continuousOn fun x hx => ?_
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
    exact ((OnePoint.continuousAt_coe (f := finiteValue)).2
      (continuousAt_id (x := z))).continuousWithinAt
  continuousOn_invFun :=
    OnePoint.continuous_coe.comp_continuousOn contMDiffOn_unsqueeze.continuousOn

/-- The sum map is smooth away from the point of the sum. -/
theorem contMDiffOn_sumMap : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ sumMap sumMap.source := by
  let _ := sphereChartedSpace
  intro x hx
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [contMDiffAt_iff]
  refine ⟨sumMap.continuousAt (OnePoint.coe_ne_infty z), ?_⟩
  have h := (contMDiffAt_iff.1 (contMDiff_planeMap z)).2
  simp at h ⊢
  change ContDiffWithinAt ℝ ∞ (fun w => chartAt ℂ (planeMap z)
    (sumMap (chartZero.symm w))) univ (chartZero (z : OnePoint ℂ))
  rw [chartZero_coe]
  exact h

/-- The inverse of the sum map is smooth. -/
theorem contMDiffOn_sumMap_symm :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ sumMap.symm sumMap.target :=
  (contMDiff_coe.comp_contMDiffOn contMDiffOn_unsqueeze : _)

/-- At a finite point the derivative of a map into the torus that is smooth there has the
determinant of its derivative in the standard coordinate and the chart at the image. -/
theorem det_mfderiv_coe {f : OnePoint ℂ → AngleTorus} {z : ℂ}
    (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f (z : OnePoint ℂ)) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (z : OnePoint ℂ) : ℂ →L[ℝ] ℂ).det =
      (fderiv ℝ (fun w : ℂ => chartAt ℂ (f z) (f w)) z).det := by
  rw [(hf.mdifferentiableAt (by simp)).mfderiv]
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
    range_id, fderivWithin_univ]
  change (fderiv ℝ (fun w => chartAt ℂ (f z) (f (chartZero.symm w)))
    (chartZero (z : OnePoint ℂ))).det = _
  rw [chartZero_coe]
  rfl

/-- The sum map keeps the orientation. -/
theorem det_mfderiv_sumMap_pos {x : OnePoint ℂ} (hx : x ∈ sumMap.source) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (sumMap : OnePoint ℂ → AngleTorus) x : ℂ →L[ℝ] ℂ).det := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
  rw [det_mfderiv_coe (contMDiffOn_sumMap.contMDiffAt (sumMap.open_source.mem_nhds hx))]
  exact det_fderiv_chartAt_planeMap_pos z

/-- The sum map carries a round unit circle to its copy on the torus. -/
theorem range_sumMap_comp (c : ℂ) : range (sumMap ∘ planeCircle c 1) = range (torusCircle c) :=
  congrArg range <| funext fun u => by
    show planeMap (c + ((1 : ℝ) : ℂ) * u) = planeMap (c + u)
    simp

/-- The lower circles on the torus are those carried over and the first new circle. -/
theorem range_lower_stabilisedDiagram :
    range (range ∘ stabilisedDiagram.lower) = insert (range firstCircle)
      (range fun i => range (sumMap ∘ baseDiagram.lower i)) := by
  change range (range ∘ ![torusCircle (centre false), firstCircle]) = insert (range firstCircle)
    (range fun _ : Fin 1 => range (sumMap ∘ planeCircle (centre false) 1))
  rw [range_sumMap_comp, range_const]
  ext s
  simp [Fin.exists_fin_two, eq_comm, or_comm]

/-- The upper circles on the torus are those carried over and the second new circle. -/
theorem range_upper_stabilisedDiagram :
    range (range ∘ stabilisedDiagram.upper) = insert (range secondCircle)
      (range fun i => range (sumMap ∘ baseDiagram.upper i)) := by
  change range (range ∘ ![torusCircle (centre true), secondCircle]) = insert (range secondCircle)
    (range fun _ : Fin 1 => range (sumMap ∘ planeCircle (centre true) 1))
  rw [range_sumMap_comp, range_const]
  ext s
  simp [Fin.exists_fin_two, eq_comm, or_comm]

/-- The sum map carries the basepoints over. -/
theorem image_sumMap_w : sumMap '' range baseDiagram.w = range stabilisedDiagram.w := by
  change sumMap '' range (fun m => ((![0, 4] m : ℂ) : OnePoint ℂ)) = range torusW
  rw [← range_comp]
  congr 1
  funext m
  fin_cases m <;> rfl

/-- The point `∞` is off the circles and basepoints of the diagram on the sphere. -/
theorem infty_notMem_baseDiagram : (OnePoint.infty : OnePoint ℂ) ∉
    (⋃ i, range (baseDiagram.lower i)) ∪ (⋃ j, range (baseDiagram.upper j)) ∪
      range baseDiagram.w := by
  rintro ((h | h) | ⟨m, hm⟩)
  · obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
    exact OnePoint.coe_ne_infty _ hu
  · obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
    exact OnePoint.coe_ne_infty _ hu
  · exact OnePoint.coe_ne_infty _ hm

/-- The height `√3 / 2` of the common points of the two circles. -/
def height : ℝ := Real.sqrt 3 / 2

/-- The height squares to three quarters. -/
theorem height_sq : height ^ 2 = 3 / 4 := by
  rw [height, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The height is positive. -/
theorem height_pos : 0 < height := by
  rw [height]
  positivity

/-- A short horizontal segment through the common point of the two circles at height `σ √3 / 2`,
as a set of further points of the sphere. -/
def segmentAt (σ : ℝ) : Set (OnePoint ℂ) :=
  ((↑) : ℂ → OnePoint ℂ) '' {z | z.im = σ * height ∧ |z.re| ≤ 1 / 4}

/-- The point `∞` is off every segment. -/
theorem infty_notMem_segmentAt (σ : ℝ) : (OnePoint.infty : OnePoint ℂ) ∉ segmentAt σ :=
  fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz

/-- A smooth map that carries both circles to themselves and the segment at height `√3 / 2` into
the one at height `σ √3 / 2` has there the orientation `σ`: it keeps three lines through the
common point, so its derivative is a multiple of the identity followed by the reflection `σ`. -/
theorem sign_det_nonneg {g : ℂ → ℂ} {σ : ℝ} (hσ : σ * σ = 1)
    (hg : DifferentiableAt ℝ g ⟨0, height⟩)
    (hcirc : ∀ (b : Bool) (z : ℂ), ‖z - centre b‖ = 1 → ‖g z - centre b‖ = 1)
    (hseg : ∀ z : ℂ, z.im = height ∧ |z.re| ≤ 1 / 4 →
      (g z).im = σ * height ∧ |(g z).re| ≤ 1 / 4) :
    0 ≤ σ * (fderiv ℝ g ⟨0, height⟩).det := by
  set q : ℂ := ⟨0, height⟩
  set L := fderiv ℝ g q with hL
  have hqc : ∀ b : Bool, ‖q - centre b‖ = 1 := fun b => by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
      Complex.normSq_apply]
    cases b <;> simp [centre, q] <;> linarith [height_sq]
  have hgq : (g q).re = 0 ∧ (g q).im = σ * height := by
    obtain ⟨hi, -⟩ := hseg q ⟨rfl, by norm_num [q]⟩
    refine ⟨?_, hi⟩
    have hq : ∀ b, ‖g q - centre b‖ ^ 2 = 1 := fun b => by
      rw [hcirc b q (hqc b), one_pow]
    have h1 := hq false
    have h2 := hq true
    simp [centre, Complex.sq_norm, Complex.normSq_apply] at h1 h2
    linarith
  have hline : (L 1).im = 0 := by
    have hd : HasDerivAt (fun t : ℝ => (g (q + t)).im) (L 1).im 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add q
      have h0 : q + ((0 : ℝ) : ℂ) = q := by simp
      have hw := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 h h0.symm
      rw [Complex.ofReal_one] at hw
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hw
    refine hd.unique ((hasDerivAt_const (0 : ℝ) (σ * height)).congr_of_eventuallyEq ?_)
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
    refine (hseg _ ⟨by simp [q], ?_⟩).1
    simpa [q, Real.norm_eq_abs] using ht
  have htan : ∀ b : Bool, ((g q).re - (centre b).re) * (L ((q - centre b) * Complex.I)).re +
      (g q).im * (L ((q - centre b) * Complex.I)).im = 0 := by
    intro b
    have hq : ‖q - centre b‖ = 1 := hqc b
    set γ : ℝ → ℂ := fun t => centre b + (q - centre b) * Complex.exp (t * Complex.I) with hγ
    have h0 : γ 0 = q := by simp [γ]
    have hγd : HasDerivAt γ ((q - centre b) * Complex.I) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp.const_mul
        (q - centre b)).const_add (centre b)
      simpa [hγ] using h
    have hw : HasDerivAt (g ∘ γ) (L ((q - centre b) * Complex.I)) 0 :=
      hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγd h0.symm
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hw
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hw
    have hd := (((hre.sub_const (centre b).re).pow 2).add (him.pow 2))
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).unique
      (hd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    · simp [h0] at h
      linarith
    · have ht : ‖γ t - centre b‖ = 1 := by
        simp [γ, hq, Complex.norm_exp_ofReal_mul_I]
      have h := congrArg (· ^ 2) (hcirc b (γ t) ht)
      cases b <;> simp [centre, Complex.sq_norm, Complex.normSq_apply] at h ⊢ <;> linarith
  have hF := htan false
  have hT := htan true
  rw [hgq.1, hgq.2] at hF hT
  have hv : ∀ b : Bool, L ((q - centre b) * Complex.I) =
      (-height) • L 1 + (-(centre b).re) • L Complex.I := fun b => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    cases b <;> simp [q, centre, Complex.ext_iff]
  rw [hv] at hF hT
  simp [centre, hline] at hF hT
  have hβ : (L Complex.I).re = 0 := by linarith
  have hδ : (L Complex.I).im = σ * (L 1).re := by
    rw [hβ] at hF
    have h : height * (σ * (L Complex.I).im - (L 1).re) = 0 := by linear_combination 2 * hF
    have e := (mul_eq_zero.1 h).resolve_left height_pos.ne'
    linear_combination σ * e - (L Complex.I).im * hσ
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, hline, hδ]
  nlinarith [mul_self_nonneg (L 1).re]

/-- The circles of the torus diagram that meet exactly once are the two new ones. -/
theorem eq_one_of_inter_eq {a b : Fin 2} {c : AngleTorus}
    (h : range (stabilisedDiagram.lower a) ∩ range (stabilisedDiagram.upper b) = {c}) :
    a = 1 ∧ b = 1 := by
  have hc : c ∈ range (stabilisedDiagram.lower a) ∩ range (stabilisedDiagram.upper b) :=
    h.symm ▸ mem_singleton c
  obtain ⟨⟨s, hs⟩, t, ht⟩ := hc
  fin_cases a <;> fin_cases b
  · exfalso
    have hmem : ∀ b : Bool, ∀ e : ℝ, e * e = 1 →
        planeMap ⟨0, e * height⟩ ∈ range (torusCircle (centre b)) := fun b e he => by
      rw [range_torusCircle]
      refine mem_image_of_mem _ ?_
      rw [Metric.mem_sphere, dist_eq_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
        Complex.sq_norm, Complex.normSq_apply]
      cases b <;> simp [centre] <;> linear_combination height_sq + height ^ 2 * he
    have h1 : planeMap ⟨0, 1 * height⟩ = c := h.subset
      ⟨hmem false 1 (one_mul 1), hmem true 1 (one_mul 1)⟩
    have h2 : planeMap ⟨0, -1 * height⟩ = c := h.subset
      ⟨hmem false (-1) (by norm_num), hmem true (-1) (by norm_num)⟩
    have e := congrArg Complex.im (injective_planeMap (h1.trans h2.symm))
    simp at e
    linarith [height_pos]
  · exact absurd (Or.inr ⟨t, ht.trans hs.symm⟩) (planeMap_notMem _)
  · exact absurd (Or.inl ⟨s, hs.trans ht.symm⟩) (planeMap_notMem _)
  · exact ⟨rfl, rfl⟩

/-- A map that has all the properties of a stabilisation map from the diagram on the sphere to
the one on the torus, except perhaps the orientation, and carries the segment at height `√3 / 2`
onto the one at height `σ √3 / 2`, has the orientation `σ` at the middle of the segment. -/
theorem exists_sign_det_nonneg {σ : ℝ} (hσ : σ * σ = 1) {p : OnePoint ℂ} {a b : Fin 2}
    {c : AngleTorus} {f : OpenPartialHomeomorph (OnePoint ℂ) AngleTorus}
    (hp : p ∉ segmentAt 1)
    (hpc : p ∉ (⋃ i, range (baseDiagram.lower i)) ∪ ⋃ j, range (baseDiagram.upper j))
    (hab : range (stabilisedDiagram.lower a) ∩ range (stabilisedDiagram.upper b) = {c})
    (hs : f.source = {p}ᶜ)
    (ht : f.target = (range (stabilisedDiagram.lower a) ∪ range (stabilisedDiagram.upper b))ᶜ)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source)
    (hl : range (range ∘ stabilisedDiagram.lower) = insert (range (stabilisedDiagram.lower a))
      (range fun i => range (f ∘ baseDiagram.lower i)))
    (hu : range (range ∘ stabilisedDiagram.upper) = insert (range (stabilisedDiagram.upper b))
      (range fun i => range (f ∘ baseDiagram.upper i)))
    (hz : f '' segmentAt 1 = sumMap '' segmentAt σ) :
    ∃ x ∈ f.source, 0 ≤ σ * (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det := by
  obtain ⟨rfl, rfl⟩ := eq_one_of_inter_eq hab
  have htar : f.target = range planeMap := ht.trans range_planeMap.symm
  set g : ℂ → ℂ := fun z => unsqueeze (f z) with hgdef
  have hsrc : ∀ z : ℂ, (z : OnePoint ℂ) ≠ p → (z : OnePoint ℂ) ∈ f.source := fun z h => by
    rw [hs]; exact h
  have hfg : ∀ z : ℂ, (z : OnePoint ℂ) ≠ p → planeMap (g z) = f z := fun z h => by
    have := f.map_source (hsrc z h)
    rw [htar, range_planeMap] at this
    exact planeMap_unsqueeze this
  have hcirc : ∀ (b : Bool) (z : ℂ), ‖z - centre b‖ = 1 → ‖g z - centre b‖ = 1 := by
    intro b z hzb
    have hzc : (z : OnePoint ℂ) ∈ range (planeCircle (centre b) 1) :=
      (coe_mem_range_planeCircle one_pos).2 hzb
    obtain ⟨u, hu'⟩ := hzc
    have hne : (z : OnePoint ℂ) ≠ p := by
      rintro rfl
      cases b
      · exact hpc (Or.inl (mem_iUnion.2 ⟨(0 : Fin 1), ⟨u, hu'⟩⟩))
      · exact hpc (Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), ⟨u, hu'⟩⟩))
    have himg : f z ∈ range (torusCircle (centre b)) := by
      have hout := f.map_source (hsrc z hne)
      rw [htar, range_planeMap] at hout
      cases b
      · have hm : range (f ∘ baseDiagram.lower (0 : Fin 1)) ∈
            range (range ∘ stabilisedDiagram.lower) := hl ▸ Or.inr (mem_range_self _)
        obtain ⟨i, hi⟩ := hm
        have hfz : f z ∈ range (stabilisedDiagram.lower i) :=
          (Set.ext_iff.1 hi _).2 ⟨u, congrArg f hu'⟩
        revert hfz
        fin_cases i
        · exact id
        · exact fun h => absurd (Or.inl h) hout
      · have hm : range (f ∘ baseDiagram.upper (0 : Fin 1)) ∈
            range (range ∘ stabilisedDiagram.upper) := hu ▸ Or.inr (mem_range_self _)
        obtain ⟨i, hi⟩ := hm
        have hfz : f z ∈ range (stabilisedDiagram.upper i) :=
          (Set.ext_iff.1 hi _).2 ⟨u, congrArg f hu'⟩
        revert hfz
        fin_cases i
        · exact id
        · exact fun h => absurd (Or.inr h) hout
    rw [range_torusCircle, ← hfg z hne, injective_planeMap.mem_set_image] at himg
    simpa [dist_eq_norm] using himg
  have hseg : ∀ z : ℂ, z.im = height ∧ |z.re| ≤ 1 / 4 →
      (g z).im = σ * height ∧ |(g z).re| ≤ 1 / 4 := by
    intro z hz1
    have hmem : (z : OnePoint ℂ) ∈ segmentAt 1 := ⟨z, ⟨by rw [one_mul]; exact hz1.1, hz1.2⟩, rfl⟩
    obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ := hz.subset (mem_image_of_mem f hmem)
    have hne : (z : OnePoint ℂ) ≠ p := fun h => hp (h ▸ hmem)
    have e : planeMap w = planeMap (g z) := he.trans (hfg z hne).symm
    exact injective_planeMap e ▸ hw
  set q : ℂ := ⟨0, height⟩
  have hqp : (q : OnePoint ℂ) ≠ p := fun h =>
    hp (h ▸ ⟨q, ⟨(one_mul height).symm, by norm_num [q]⟩, rfl⟩)
  have hfq : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f (q : OnePoint ℂ) :=
    hf.contMDiffAt (f.open_source.mem_nhds (hsrc q hqp))
  have hout : f q ∈ (range firstCircle ∪ range secondCircle)ᶜ := by
    rw [← range_planeMap, ← htar]
    exact f.map_source (hsrc q hqp)
  have hg : DifferentiableAt ℝ g q := by
    have h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g q :=
      (contMDiffOn_unsqueeze.contMDiffAt
        ((range_planeMap ▸ isOpen_range_planeMap).mem_nhds hout)).comp q
        (hfq.comp q contMDiff_coe.contMDiffAt)
    exact h.contDiffAt.differentiableAt (by simp)
  refine ⟨q, hsrc q hqp, ?_⟩
  rw [det_mfderiv_coe hfq]
  have hev : (fun w : ℂ => chartAt ℂ (f q) (f w)) =ᶠ[𝓝 q]
      (fun w : ℂ => chartAt ℂ (planeMap (g q)) (planeMap w)) ∘ g := by
    filter_upwards [OnePoint.continuous_coe.continuousAt.eventually_ne hqp] with w hw
    simp only [Function.comp_apply, hfg w hw, hfg q hqp]
  have hK := det_fderiv_chartAt_planeMap_pos (g q)
  have hd : DifferentiableAt ℝ (fun w : ℂ => chartAt ℂ (planeMap (g q)) (planeMap w)) (g q) := by
    by_contra hn
    simp [fderiv_zero_of_not_differentiableAt hn, ContinuousLinearMap.det] at hK
  rw [hev.fderiv_eq, fderiv_comp q hd hg, ContinuousLinearMap.det,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  calc (0 : ℝ) ≤ (fderiv ℝ (fun w : ℂ => chartAt ℂ (planeMap (g q)) (planeMap w)) (g q)).det *
        (σ * (fderiv ℝ g q).det) := mul_nonneg hK.le (sign_det_nonneg hσ hg hcirc hseg)
    _ = _ := mul_left_comm _ _ _

end FloerAnalysis.StabilisedSphere

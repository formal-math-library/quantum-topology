/-
Operators along a curve between those that commute with a rotation and with the twisted rotation.
-/
import Canon.Lemmas.BareCurves.Linear.TwistedRotation

/-!
# Operators for a twist

A path of Cauchy-Riemann operators on the normal planes of a curve begins with one that commutes
with a rotation and ends with one that commutes with the twisted rotation.

## Main definitions

* `BareCurves.PointTwist.spread`: the form of a twist, times a pair of functions.
* `BareCurves.PointTwist.term`: the terms of order zero of the path.

## Main results

* `BareCurves.PointTwist.exists_flat`: the first operator.
* `BareCurves.PointTwist.bundleOperator_turned`: the last operator.
-/

open Manifold SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.PointTwist

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {I : S → E →L[ℝ] E} (T : PointTwist J u I) {p : S}

omit [FiniteDimensional ℝ E] [BorderedRiemannSurface S] in
/-- The fields of the frame are normal. -/
theorem normal_frame (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I) (k : Fin 2)
    (p : S) : I p (I p (T.frame k p)) = -T.frame k p := by
  obtain ⟨h0, h1⟩ := T.turn_frame p
  have hJ := structureAt_structureAt hu.isAlmostComplexStructure (x := u p)
  fin_cases k
  · exact (congrArg _ h0).trans (((hI.2 p _).2.2.trans (congrArg _ h0)).trans (hJ _))
  · change I p (I p (T.frame 1 p)) = -T.frame 1 p
    rw [h1, map_neg, (hI.2 p _).2.2, h1, map_neg, hJ, neg_neg]

omit [FiniteDimensional ℝ E] [BorderedRiemannSurface S] in
theorem normal_pairMap (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I) (p : S)
    (z : Fin 2 → ℂ) :
    I p (I p (pairMap J u T.frame p z)) = -pairMap J u T.frame p z := by
  simp only [pairMap_apply, map_add, map_smul, (hI.2 p _).2.2, T.normal_frame hu hI, map_neg]
  module

/-- An operator that commutes with the rotation and is the Cauchy-Riemann operator on the
coefficients near the point. -/
theorem exists_flat (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I) :
    ∃ A ∈ bundlePotentials J u fun p => -(I p).comp (I p), ∀ w, IsSmoothAlong u w →
      (∀ p, I p (I p (w p)) = -w p) →
        (∀ p, bundleOperator J u (fun p => -(I p).comp (I p)) A (fun q => I q (w q)) p =
          (I p).comp (bundleOperator J u (fun p => -(I p).comp (I p)) A w p)) ∧
        ∀ p ∈ T.part, ∀ v, bundleOperator J u (fun p => -(I p).comp (I p)) A w p v =
          pairMap J u T.frame p (dbar (fun q => T.coeff q (w q)) p v) := by
  obtain ⟨A, hA, hA1, -⟩ := exists_normalPotential hu hI
  have hπ := (isSubbundle_normal hu hI).1
  set D := bundleOperator J u (fun p => -(I p).comp (I p)) A with hD
  have hDn (w) (hw : IsSmoothAlong u w) : D w = normalOperator J u I 1 w := by
    funext p
    rw [hD, bundleOperator, hA1 w hw p, normalOperator]
    ext v
    simp only [add_apply, ContinuousLinearMap.comp_apply, neg_apply, smul_apply, sub_apply, map_sub,
      map_add, map_smul]
    module
  have hDI (w) (hw : IsSmoothAlong u w) (hn : ∀ p, I p (I p (w p)) = -w p) (p) :
      D (fun q => I q (w q)) p = (I p).comp (D w p) := by
    rw [hDn w hw, hDn _ (hI.1 w hw)]
    exact normalOperator_one_rotate hI hn p
  have hneg (w) (hw : IsSmoothAlong u w) (p) : D (-w) p = -D w p := by
    have h1 := linearisedEquation_smul (J := J) hw (-1) p
    simp only [neg_smul, one_smul] at h1
    rw [hD, bundleOperator, h1, bundleOperator, Pi.neg_apply, map_neg, ContinuousLinearMap.comp_neg,
      neg_add]
  have hJ (p) := structureAt_structureAt hu.isAlmostComplexStructure (x := u p)
  have hs := T.isSmoothAlong_frame
  have hn := T.normal_frame hu hI
  have hs' (k) := isSmoothAlong_structureAt hu (hs k)
  have hn' (k) (p) : I p (I p (structureAt J (u p) (T.frame k p))) =
      -structureAt J (u p) (T.frame k p) := by
    rw [(hI.2 p _).2.2, (hI.2 p _).2.2, hn, map_neg]
  -- the images of the frame under the operator
  have e0 (p) : (I p).comp (D (T.frame 0) p) =
      D (fun q => structureAt J (u q) (T.frame 0 q)) p := by
    rw [← hDI _ (hs 0) (hn 0)]
    exact congrArg (D · p) (funext fun q => (T.turn_frame q).1)
  have e0' (p) : (I p).comp (D (fun q => structureAt J (u q) (T.frame 0 q)) p) =
      -D (T.frame 0) p := by
    rw [← hDI _ (hs' 0) (hn' 0), ← hneg _ (hs 0)]
    exact congrArg (D · p) (funext fun q => by
      rw [(hI.2 q _).2.2, (T.turn_frame q).1, hJ, Pi.neg_apply])
  have e1 (p) : (I p).comp (D (T.frame 1) p) =
      -D (fun q => structureAt J (u q) (T.frame 1 q)) p := by
    rw [← hDI _ (hs 1) (hn 1), ← hneg _ (hs' 1)]
    exact congrArg (D · p) (funext fun q => (T.turn_frame q).2)
  have e1' (p) : (I p).comp (D (fun q => structureAt J (u q) (T.frame 1 q)) p) =
      D (T.frame 1) p := by
    rw [← hDI _ (hs' 1) (hn' 1)]
    exact congrArg (D · p) (funext fun q => by
      rw [(hI.2 q _).2.2, (T.turn_frame q).2, map_neg, hJ, neg_neg])
  let F (k : Fin 2) : formSpace hu fun p => -(I p).comp (I p) :=
    ⟨D (T.frame k), bundleOperator_mem hu hπ hA (T.isSmoothAlong_frame k)⟩
  let F' (k : Fin 2) : formSpace hu fun p => -(I p).comp (I p) :=
    ⟨D fun q => structureAt J (u q) (T.frame k q), bundleOperator_mem hu hπ hA
      (isSmoothAlong_structureAt hu (T.isSmoothAlong_frame k))⟩
  let B (p : S) : E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
    -∑ k, ((Complex.reCLM.comp ((ContinuousLinearMap.proj k).comp (T.coeff p))).smulRight
      ((F k).1 p) + (Complex.imCLM.comp ((ContinuousLinearMap.proj k).comp (T.coeff p))).smulRight
        ((F' k).1 p))
  have hB (p v) : B p v = -(((T.coeff p v 0).re • D (T.frame 0) p +
      (T.coeff p v 0).im • D (fun q => structureAt J (u q) (T.frame 0 q)) p) +
        ((T.coeff p v 1).re • D (T.frame 1) p +
          (T.coeff p v 1).im • D (fun q => structureAt J (u q) (T.frame 1 q)) p)) := by
    simp [B, F, F', Fin.sum_univ_two]
  have hAB (w) (p) : bundleOperator J u (fun p => -(I p).comp (I p)) (A + B) w p =
      D w p + B p (w p) := (add_assoc _ _ _).symm
  refine ⟨A + B, fun w hw => ?_, fun w hw hwn => ⟨fun p => ?_, fun p hp v => ?_⟩⟩
  · have h1 (k) := contMDiff_pi_space.1 (T.contMDiff_coeff w hw) k
    let G : formSpace hu fun p => -(I p).comp (I p) :=
      -∑ k, (mulForm hu (Complex.reCLM.contDiff.contMDiff.comp (h1 k)) (F k) +
        mulForm hu (Complex.imCLM.contDiff.contMDiff.comp (h1 k)) (F' k))
    have h2 : (fun p => B p (w p)) = G.1 := funext fun p => by
      rw [hB]
      simp [G, F, F', mulForm]
    exact (formSpace hu _).add_mem (x := fun p => A p (w p)) (hA w hw) (h2 ▸ G.2)
  · rw [hAB, hAB, hDI w hw hwn, hB, hB, T.coeff_turn]
    simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.comp_smul, e0, e0', e1, e1']
    simp
    module
  · have h1 : w =ᶠ[𝓝 p] fun q => pairMap J u T.frame q (T.coeff q (w q)) := by
      filter_upwards [T.isOpen_part.mem_nhds hp] with q hq
      rw [T.pairMap_coeff q hq, hwn, neg_neg]
    rw [bundleOperator_congr h1]
    refine bundleOperator_pairMap hu hπ hs (fun k => ?_) (.inr fun k => ?_)
      ((T.contMDiff_coeff w hw).mdifferentiable (by simp) p) v
    · rw [neg_apply, ContinuousLinearMap.comp_apply, hn, neg_neg]
    · have h2 : T.coeff p (T.frame k p) = Pi.single k 1 := by
        rw [← T.coeff_pairMap p hp (Pi.single k 1), pairMap_apply]
        fin_cases k <;> simp
      have h3 : T.coeff p (structureAt J (u p) (T.frame k p)) = Pi.single k Complex.I := by
        rw [← T.coeff_pairMap p hp (Pi.single k Complex.I), pairMap_apply]
        fin_cases k <;> simp
      rw [hAB, hAB, hB, hB, h2, h3]
      fin_cases k <;> simp

omit [FiniteDimensional ℝ E] in
theorem contMDiff_form : ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, ℂ) ∞
    fun v : TangentBundle (𝓡∂ 2) S => T.form v.1 v.2 := fun v => by
  by_cases hv : T.coord v.1 = 0
  · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    obtain ⟨c, hc⟩ : ∃ c, ∀ᶠ q in 𝓝 v.1, T.cut q = c := by
      by_cases h : v.1 ∈ tsupport T.cut
      · exact ⟨1, (T.coord_eq_zero_iff _ (T.tsupport_cut h)).1 hv ▸ T.cut_eq_one⟩
      · exact ⟨0, notMem_tsupport_iff_eventuallyEq.1 h⟩
    filter_upwards [contMDiff_tangentProj.continuous.continuousAt.preimage_mem_nhds
      hc.eventually_nhds] with w hw
    have h1 : antiPart (fun q => (T.cut q : ℂ)) w.1 = 0 := by
      rw [antiPart_congr (g := fun _ => (c : ℂ)), antiPart_const]
      filter_upwards [hw] with q hq
      simp [hq]
    have h2 : T.form w.1 = 0 := by
      ext a
      simp [form, h1]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ => L w.2) h2
  · exact Manifold.contMDiffAt_complex_mul (Manifold.contMDiffAt_complex_inv
      (ContMDiffAt.comp v (T.contMDiff_coord v.1) contMDiff_tangentProj.contMDiffAt)
        hv).neg (contMDiff_antiPart T.contMDiff_cut_complex v)

omit [FiniteDimensional ℝ E] in
/-- The products of the form with functions. -/
theorem smulRight_mem {y : S → Fin 2 → ℂ} (hy : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ y) :
    (fun p => (T.form p).smulRight (y p)) ∈ antilinearForms S 2 := by
  refine ⟨contMDiff_pi_space.2 fun k v => Manifold.contMDiffAt_complex_mul (T.contMDiff_form v)
    ((contMDiff_pi_space.1 hy k).comp contMDiff_tangentProj v), fun p v => ?_⟩
  have h : T.form p (turn v) = -Complex.I * T.form p v := by
    simp only [form, smul_apply, smul_eq_mul, antiPart_turn]
    ring
  rw [ContinuousLinearMap.smulRight_apply, h, ContinuousLinearMap.smulRight_apply, mul_smul]

/-- The products of the form with functions, as forms with values in the normal planes. -/
def spread (y : S → Fin 2 → ℂ) (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
  (pairMap J u T.frame p).comp ((T.form p).smulRight (y p))

omit [FiniteDimensional ℝ E] [BorderedRiemannSurface S] in
theorem spread_eq_zero (y : S → Fin 2 → ℂ) (hp : p ∉ tsupport T.cut) : T.spread y p = 0 := by
  ext v
  rw [spread, ContinuousLinearMap.comp_apply, T.form_eq_zero hp,
    ContinuousLinearMap.smulRight_apply, zero_apply, zero_smul, map_zero, zero_apply]

theorem spread_mem (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I) {y : S → Fin 2 → ℂ}
    (hy : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ y) :
    T.spread y ∈ bundleForms J u fun p => -(I p).comp (I p) :=
  (pairForm hu (isSubbundle_normal hu hI).1 T.isSmoothAlong_frame (fun k p => by
    rw [neg_apply, ContinuousLinearMap.comp_apply, T.normal_frame hu hI, neg_neg])
      ⟨_, T.smulRight_mem hy⟩).2

theorem continuous_spread (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I) {Θ : Type}
    [TopologicalSpace Θ] {y : Θ → S → Fin 2 → ℂ}
    (hy : ∀ t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ (y t))
    (hc : Continuous fun q : Θ × S => y q.1 q.2) :
    Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S =>
      (⟨u q.2.1, T.spread (y q.1) q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X) :=
  continuous_pairForm hu (isSubbundle_normal hu hI).1 T.isSmoothAlong_frame (fun k p => by
    rw [neg_apply, ContinuousLinearMap.comp_apply, T.normal_frame hu hI, neg_neg])
      (g := fun t => ⟨_, T.smulRight_mem (hy t)⟩) ((T.contMDiff_form.continuous.comp
        continuous_snd).smul (hc.comp (continuous_fst.prodMk
          (contMDiff_tangentProj.continuous.comp continuous_snd))))

omit [FiniteDimensional ℝ E] [BorderedRiemannSurface S] in
theorem contMDiff_source (t : ℝ) (β : ℂ) {x : S → Fin 2 → ℂ}
    (hx : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ x) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ fun p => T.source t β (x p) p := by
  have hm {f f' : S → ℂ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f)
      (hf' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f') : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun q => f q * f' q :=
    fun p => Manifold.contMDiffAt_complex_mul (hf p) (hf' p)
  have hc (c : ℂ) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun _ : S => c := contMDiff_const
  have hxk := contMDiff_pi_space.1 hx
  have hr : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun q => 1 - (t : ℂ) ^ 2 * (1 - T.cut q) :=
    (hc 1).sub (hm (hc _) ((hc 1).sub T.contMDiff_cut_complex))
  have hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun q =>
      t * (t * T.coord q * x q 0 + (1 - t ^ 2 * (1 - T.cut q)) * x q 1) + β :=
    (hm (hc _) ((hm (hm (hc _) T.contMDiff_coord) (hxk 0)).add (hm hr (hxk 1)))).add (hc β)
  refine contMDiff_pi_space.2 fun k => ?_
  fin_cases k
  · exact (hm (hc _) (hxk 1)).add (hm hr hs)
  · exact (hm (hm (hc _) T.contMDiff_coord) hs).neg

omit [FiniteDimensional ℝ E] [BorderedRiemannSurface S] in
theorem continuous_source {Θ : Type} [TopologicalSpace Θ] {t : Θ → ℝ} {β : Θ → ℂ}
    (ht : Continuous t) (hβ : Continuous β) {x : S → Fin 2 → ℂ} (hx : Continuous x) :
    Continuous fun q : Θ × S => T.source (t q.1) (β q.1) (x q.2) q.2 := by
  have h1 := T.contMDiff_cut.continuous
  have h2 := T.contMDiff_coord.continuous
  refine continuous_pi fun k => ?_
  fin_cases k <;> simp only [source, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one] <;> fun_prop

/-- The terms of order zero that connect the operators for both rotations. -/
def term (t : ℝ) (p : S) : E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
  { toFun := fun v => T.spread (T.source t 0 (T.coeff p v)) p
    map_add' := fun v w => by
      have h : T.source t 0 (T.coeff p (v + w)) p =
          T.source t 0 (T.coeff p v) p + T.source t 0 (T.coeff p w) p := by
        funext k
        fin_cases k <;> simp [source] <;> ring
      simp only [spread, h]
      ext a
      simp
    map_smul' := fun a v => by
      have h : T.source t 0 (T.coeff p (a • v)) p = a • T.source t 0 (T.coeff p v) p := by
        funext k
        fin_cases k <;> simp [source] <;> ring
      simp only [spread, h]
      refine ContinuousLinearMap.ext fun b => (congrArg (pairMap J u T.frame p) ?_).trans
        (map_smul (pairMap J u T.frame p) a _)
      exact smul_comm _ _ _ }

omit [BorderedRiemannSurface S] in
theorem term_zero : T.term 0 = 0 := by
  funext p
  ext v a
  have h : T.source 0 0 (T.coeff p v) p = 0 := by
    funext k
    fin_cases k <;> simp [source]
  change pairMap J u T.frame p (T.form p a • T.source 0 0 (T.coeff p v) p) = 0
  rw [h, smul_zero, map_zero]

theorem term_mem (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I) (t : ℝ) :
    T.term t ∈ bundlePotentials J u fun p => -(I p).comp (I p) := fun w hw =>
  T.spread_mem hu hI (T.contMDiff_source t 0 (T.contMDiff_coeff w hw))

theorem continuous_term (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I) {w : S → E}
    (hw : IsSmoothAlong u w) : Continuous fun q : ℝ × TangentBundle (𝓡∂ 2) S =>
      (⟨u q.2.1, T.term q.1 q.2.1 (w q.2.1) q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X) := by
  refine T.continuous_spread hu hI (y := fun t p => T.source t 0 (T.coeff p (w p)) p)
    (fun t => T.contMDiff_source t 0 (T.contMDiff_coeff w hw)) ?_
  exact T.continuous_source continuous_id continuous_const (T.contMDiff_coeff w hw).continuous

omit [BorderedRiemannSurface S] in
/-- **The last operator commutes with the twisted rotation.** -/
theorem bundleOperator_turned (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hA : ∀ w, IsSmoothAlong u w → (∀ p, I p (I p (w p)) = -w p) →
      (∀ p, bundleOperator J u (fun p => -(I p).comp (I p)) A (fun q => I q (w q)) p =
        (I p).comp (bundleOperator J u (fun p => -(I p).comp (I p)) A w p)) ∧
      ∀ p ∈ T.part, ∀ v, bundleOperator J u (fun p => -(I p).comp (I p)) A w p v =
        pairMap J u T.frame p (dbar (fun q => T.coeff q (w q)) p v))
    {w : S → E} (hw : IsSmoothAlong u w) (hwn : ∀ p, I p (I p (w p)) = -w p) (p : S) :
    bundleOperator J u (fun p => -(I p).comp (I p)) (A - T.term 1) (fun q => T.turned q (w q)) p =
      (T.turned p).comp
        (bundleOperator J u (fun p => -(I p).comp (I p)) (A - T.term 1) w p) := by
  have hI' := T.isNormalRotation_turned hu hI
  have h1 (w) : bundleOperator J u (fun p => -(I p).comp (I p)) (A - T.term 1) w p =
      bundleOperator J u (fun p => -(I p).comp (I p)) A w p - T.term 1 p (w p) :=
    (add_sub_assoc _ _ _).symm
  obtain ⟨h2, h3⟩ := hA w hw hwn
  obtain ⟨-, h4⟩ := hA _ (hI'.1 w hw) fun p => by
    rw [← T.turned_turned hI, (hI'.2 p _).2.1]
  rw [h1, h1]
  by_cases hp : p ∈ tsupport T.cut
  · have hp := T.tsupport_cut hp
    let x (q : S) : Fin 2 → ℂ := T.coeff q (w q)
    have hx : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ x := T.contMDiff_coeff w hw
    have h5 : (fun q => T.coeff q (T.turned q (w q))) =ᶠ[𝓝 p] fun q => T.turnCoeff (x q) q := by
      filter_upwards [T.isOpen_part.mem_nhds hp] with q hq
      rw [T.turned_of_mem hI hq, T.coeff_pairMap q hq]
    have h6 : dbar (fun q => T.coeff q (T.turned q (w q))) p =
        dbar (fun q => T.turnCoeff (x q) q) p :=
      congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℂ) => L + Complex.I • L.comp turn)
        h5.mfderiv_eq
    have key (v) : dbar (fun q => T.turnCoeff (x q) q) p v -
        T.form p v • T.source 1 0 (T.turnCoeff (x p) p) p =
          T.turnCoeff (dbar x p v - T.form p v • T.source 1 0 (x p) p) p := by
      have hχ := T.hasAntiPartAt_cut hp v
      have hg := T.hasAntiPartAt_coord hp v
      have hP := T.hasAntiPartAt_inv hp v
      have hc (c : ℂ) : HasAntiPartAt (fun _ => c) p v 0 := .const c
      have hxk (k : Fin 2) : HasAntiPartAt (fun q => x q k) p v (dbar x p v k) := by
        rw [dbar_apply (hx.mdifferentiable (by simp) p)]
        exact .of_contMDiffAt (contMDiff_pi_space.1 hx k p)
      have h7 := T.coord_mul_inv hp
      funext k
      rw [Pi.sub_apply, dbar_apply ((T.contMDiff_turnCoeff hx).mdifferentiable (by simp) p)]
      fin_cases k
      · have h8 : (fun q => T.turnCoeff (x q) q 0) = fun q =>
            Complex.I * ((1 + -2 * (T.cut q * T.cut q)) * x q 0 +
              2 * (T.inv q * (T.cut q * (1 + T.cut q))) * x q 1) := funext fun q => by
          simp only [turnCoeff, Matrix.cons_val_zero]
          ring
        have h9 := ((hc Complex.I).mul ((((hc 1).add ((hc (-2)).mul (hχ.mul hχ))).mul (hxk 0)).add
          (((hc 2).mul (hP.mul (hχ.mul ((hc 1).add hχ)))).mul (hxk 1)))).2
        rw [← h8] at h9
        refine (congrArg (· - _) h9).trans ?_
        simp [source, turnCoeff]
        linear_combination -Complex.I * T.form p v *
          (2 * T.coord p * T.cut p * (1 + T.cut p) * x p 0 +
            (2 * (1 + 2 * T.cut p) + 4 * T.cut p ^ 2 * (1 + T.cut p)) * x p 1) * h7
      · have h8 : (fun q => T.turnCoeff (x q) q 1) = fun q =>
            Complex.I * (2 * (T.coord q * T.cut q) * x q 0 +
              (-1 + 2 * (T.cut q * T.cut q)) * x q 1) := funext fun q => by
          simp only [turnCoeff, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring
        have h9 := ((hc Complex.I).mul ((((hc 2).mul (hg.mul hχ)).mul (hxk 0)).add
          (((hc (-1)).add ((hc 2).mul (hχ.mul hχ))).mul (hxk 1)))).2
        rw [← h8] at h9
        refine (congrArg (· - _) h9).trans ?_
        simp [source, turnCoeff]
        linear_combination Complex.I * T.form p v *
          (2 * T.coord p * T.cut p * (1 + T.cut p) * x p 1) * h7
    ext v
    have h7 (y : Fin 2 → ℂ) (z : E) (hz : T.coeff p z = y) :
        T.term 1 p z v = pairMap J u T.frame p (T.form p v • T.source 1 0 y p) := by
      rw [← hz]
      rfl
    rw [sub_apply, h4 p hp, h6, h7 _ _ h5.self_of_nhds, ← map_sub, key,
      ContinuousLinearMap.comp_apply, sub_apply, h3 p hp, h7 _ _ rfl, ← map_sub,
      T.turned_of_mem hI hp, T.coeff_pairMap p hp]
  · have h5 (v) : T.term 1 p v = 0 := T.spread_eq_zero _ hp
    have h6 : (fun q => T.turned q (w q)) =ᶠ[𝓝 p] fun q => I q (w q) := by
      filter_upwards [(isClosed_tsupport T.cut).isOpen_compl.mem_nhds hp] with q hq
      rw [T.turned_of_notMem hq]
    rw [bundleOperator_congr h6, h2, h5, h5, sub_zero, sub_zero, T.turned_of_notMem hp]

end BareCurves.PointTwist

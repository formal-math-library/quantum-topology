/-
Integrals of one-forms along segments and the radial gauge.
-/
import Canon.Lemmas.Analysis.AffineSimplex
import Canon.Lemmas.Analysis.StarConvexPrimitive
import Canon.Lemmas.ChernSimons.CircleLevel.AffineFace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The radial gauge

A real one-form `a` on a coordinate space has integrals along segments.  Less the differential of
the integral from a point `u` it is the radial gauge of `a` about `u`, which does not change when
an exact form is added to `a`.  Two radial gauges differ by the differential of the circulation
around triangles.

## Main definitions

* `CircleLevel.segInt`, `CircleLevel.circ`, `CircleLevel.radial`, `CircleLevel.curl`,
  `CircleLevel.pullForm`.

## Main results

* `CircleLevel.radial_eq_add`: the change of the centre.
* `CircleLevel.circ_congr`, `CircleLevel.radial_congr`, `CircleLevel.curl_congr`: independence of
  an exact form that is defined inside the simplex.
-/

open MeasureTheory Set Manifold
open scoped ContDiff Topology

noncomputable section

namespace CircleLevel

variable {m k : ℕ}

/-- A one-form on a coordinate space. -/
abbrev OneForm (k : ℕ) : Type := (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ

/-- The integral of a one-form along the segment from `u` to `v`. -/
def segInt (a : OneForm k) (u v : Fin k → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, a (u + t • (v - u)) (v - u)

/-- The circulation of a one-form around a triangle. -/
def circ (a : OneForm k) (u v w : Fin k → ℝ) : ℝ :=
  segInt a u v + segInt a v w - segInt a u w

/-- The radial gauge of a one-form about a point. -/
def radial (a : OneForm k) (u : Fin k → ℝ) : OneForm k := fun x =>
  a x - fderiv ℝ (segInt a u) x

/-- The exterior derivative of a one-form on two vectors. -/
def curl (a : OneForm k) (x v w : Fin k → ℝ) : ℝ :=
  fderiv ℝ a x v w - fderiv ℝ a x w v

/-- The pull-back of a one-form by the affine map of a map of vertices. -/
def pullForm (f : Fin (m + 1) → Fin (k + 1)) (a : OneForm k) : OneForm m := fun x =>
  (a (affMap f x)).comp (affLin f)

variable {a a' : OneForm k} (ha : ContDiff ℝ ∞ a)

include ha in
/-- The pull-back of a smooth one-form is smooth. -/
theorem contDiff_pullForm (f : Fin (m + 1) → Fin (k + 1)) : ContDiff ℝ ∞ (pullForm f a) :=
  (ha.comp (contDiff_affMap f)).clm_comp contDiff_const

include ha in
/-- The integral along segments is smooth in both ends. -/
theorem contDiff_segInt : ContDiff ℝ ∞ fun z : (Fin k → ℝ) × (Fin k → ℝ) => segInt a z.1 z.2 := by
  have hf : ContDiff ℝ ∞ fun y : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ =>
      a (y.1.1 + y.2 • (y.1.2 - y.1.1)) (y.1.2 - y.1.1) :=
    (ha.comp (by fun_prop)).clm_apply (by fun_prop)
  exact contDiffOn_univ.1 (StarConvexPrimitive.contDiffOn_parametric_intervalIntegral isOpen_univ
    isOpen_univ (fun _ _ _ _ => mem_univ _) hf.contDiffOn)

include ha in
/-- The integral from a fixed point is smooth in the end. -/
theorem contDiff_segInt_right (u : Fin k → ℝ) : ContDiff ℝ ∞ (segInt a u) :=
  (contDiff_segInt ha).comp (contDiff_const.prodMk contDiff_id)

include ha in
/-- The circulation is smooth in the last vertex. -/
theorem contDiff_circ (u v : Fin k → ℝ) : ContDiff ℝ ∞ (circ a u v) :=
  ((contDiff_const.add (contDiff_segInt_right ha v)).sub (contDiff_segInt_right ha u))

include ha in
/-- The radial gauge is smooth. -/
theorem contDiff_radial (u : Fin k → ℝ) : ContDiff ℝ ∞ (radial a u) :=
  ha.sub ((contDiff_segInt_right ha u).fderiv_right (by simp))

include ha in
/-- The exterior derivative on fixed vectors is smooth. -/
theorem contDiff_curl (v w : Fin k → ℝ) : ContDiff ℝ ∞ fun x => curl a x v w := by
  have h := ha.fderiv_right (m := ∞) (by simp)
  exact ((h.clm_apply contDiff_const).clm_apply contDiff_const).sub
    ((h.clm_apply contDiff_const).clm_apply contDiff_const)

/-- Integrals along segments are natural in affine maps. -/
theorem segInt_pullForm (f : Fin (m + 1) → Fin (k + 1)) (u v : Fin m → ℝ) :
    segInt (pullForm f a) u v = segInt a (affMap f u) (affMap f v) := by
  refine intervalIntegral.integral_congr fun t _ => ?_
  show a (affMap f (u + t • (v - u))) (affLin f (v - u)) = _
  have h1 : affLin f (v - u) = affMap f v - affMap f u := by
    rw [map_sub, affMap_eq f v, affMap_eq f u]
    abel
  have h2 : affMap f (u + t • (v - u)) = affMap f u + t • (affMap f v - affMap f u) := by
    rw [← h1, affMap_eq f (u + t • (v - u)), affMap_eq f u, map_add, map_smul]
    abel
  rw [h1, h2]

/-- Circulations are natural in affine maps. -/
theorem circ_pullForm (f : Fin (m + 1) → Fin (k + 1)) (u v w : Fin m → ℝ) :
    circ (pullForm f a) u v w = circ a (affMap f u) (affMap f v) (affMap f w) := by
  simp only [circ, segInt_pullForm]

include ha in
/-- The radial gauge is natural in affine maps. -/
theorem radial_pullForm (f : Fin (m + 1) → Fin (k + 1)) (u : Fin m → ℝ) :
    radial (pullForm f a) u = pullForm f (radial a (affMap f u)) := by
  funext x
  have h : fderiv ℝ (segInt (pullForm f a) u) x =
      (fderiv ℝ (segInt a (affMap f u)) (affMap f x)).comp (affLin f) := by
    rw [show segInt (pullForm f a) u = segInt a (affMap f u) ∘ affMap f from
      funext fun v => segInt_pullForm f u v]
    exact (((contDiff_segInt_right ha _).differentiable (by simp) _).hasFDerivAt.comp x
      (hasFDerivAt_affMap f x)).fderiv
  rw [radial, h, pullForm, pullForm, radial, ContinuousLinearMap.sub_comp]

include ha in
/-- The exterior derivative is natural in affine maps. -/
theorem curl_pullForm (f : Fin (m + 1) → Fin (k + 1)) (x v w : Fin m → ℝ) :
    curl (pullForm f a) x v w = curl a (affMap f x) (affLin f v) (affLin f w) := by
  have h : ∀ v w, fderiv ℝ (pullForm f a) x v w =
      fderiv ℝ a (affMap f x) (affLin f v) (affLin f w) := fun v w => by
    have h1 := ((ha.differentiable (by simp) _).hasFDerivAt.comp x
      (hasFDerivAt_affMap f x)).clm_comp (hasFDerivAt_const (affLin f) x)
    rw [show pullForm f a = fun y => (a ∘ affMap f) y |>.comp (affLin f) from rfl, h1.fderiv]
    simp
  simp only [curl, h]

include ha in
/-- The radial gauge has the exterior derivative of the form. -/
theorem curl_radial (u : Fin k → ℝ) (x v w : Fin k → ℝ) :
    curl (radial a u) x v w = curl a x v w := by
  have hg := contDiff_segInt_right ha u
  have h : fderiv ℝ (radial a u) x = fderiv ℝ a x - fderiv ℝ (fderiv ℝ (segInt a u)) x :=
    fderiv_fun_sub (ha.differentiable (by simp) x)
      ((hg.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.2 le_top)).differentiable
        one_ne_zero x)
  have hs : fderiv ℝ (fderiv ℝ (segInt a u)) x v w = fderiv ℝ (fderiv ℝ (segInt a u)) x w v :=
    hg.contDiffAt.isSymmSndFDerivAt
        (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) v w
  simp only [curl, h, sub_apply, hs]
  ring

include ha in
/-- The change of the centre of the radial gauge. -/
theorem radial_eq_add (u v : Fin k → ℝ) (x : Fin k → ℝ) :
    radial a u x = radial a v x + fderiv ℝ (circ a u v) x := by
  have hu := (contDiff_segInt_right ha u).differentiable (by simp) x
  have hv := (contDiff_segInt_right ha v).differentiable (by simp) x
  have h : fderiv ℝ (circ a u v) x =
      fderiv ℝ (segInt a v) x - fderiv ℝ (segInt a u) x :=
    ((hv.hasFDerivAt.const_add _).sub hu.hasFDerivAt).fderiv
  rw [radial, radial, h]
  abel

/-- The circulations around the faces of a tetrahedron balance. -/
theorem circ_add (a : OneForm k) (u v w x : Fin k → ℝ) :
    circ a u v x + circ a v w x - circ a u w x = circ a u v w := by
  simp only [circ]
  ring

/-- The simplex lies in the closure of its interior. -/
theorem subset_closure_interior : affineSimplex k ⊆ closure (interior (affineSimplex k)) := by
  have h := (AffineSimplex.convex k).closure_interior_eq_closure_of_nonempty_interior
    (AffineSimplex.interior_nonempty k)
  exact fun x hx => h ▸ subset_closure hx

variable {χ : (Fin k → ℝ) → ℝ} (ha' : ContDiff ℝ ∞ a') (hχ : ContinuousOn χ (affineSimplex k))
  (hd : ∀ x ∈ interior (affineSimplex k), HasFDerivAt χ (a' x - a x) x)

include ha ha' hχ hd in
/-- Adding an exact form changes the integral along a segment by the increment. -/
theorem segInt_congr {v w : Fin k → ℝ} (hv : v ∈ affineSimplex k) (hw : w ∈ affineSimplex k) :
    segInt a' v w = segInt a v w + (χ w - χ v) := by
  have hint : ∀ v ∈ interior (affineSimplex k), ∀ w ∈ interior (affineSimplex k),
      segInt a' v w = segInt a v w + (χ w - χ v) := by
    intro v hv w hw
    have hmem : ∀ t ∈ uIcc (0 : ℝ) 1, v + t • (w - v) ∈ interior (affineSimplex k) := fun t ht =>
      (AffineSimplex.convex k).interior.add_smul_sub_mem hv hw
        (by rwa [uIcc_of_le zero_le_one] at ht)
    have hc : ∀ b : OneForm k, ContDiff ℝ ∞ b →
        IntervalIntegrable (fun t : ℝ => b (v + t • (w - v)) (w - v)) volume 0 1 := fun b hb =>
      ((hb.continuous.comp (by fun_prop : Continuous fun t : ℝ => v + t • (w - v))).clm_apply
        continuous_const).intervalIntegrable _ _
    have key : ∫ t in (0 : ℝ)..1, (a' (v + t • (w - v)) (w - v) - a (v + t • (w - v)) (w - v)) =
        χ (v + (1 : ℝ) • (w - v)) - χ (v + (0 : ℝ) • (w - v)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => χ (v + t • (w - v)))
        (fun t ht => (HasFDerivAt.comp_hasDerivAt (l := χ) t (hd _ (hmem t ht))
          (((hasDerivAt_id' t).smul_const (w - v)).const_add v |>.congr_deriv (one_smul ℝ _))
            ).congr_deriv rfl)
        ((hc a' ha').sub (hc a ha))
    rw [intervalIntegral.integral_sub (hc a' ha') (hc a ha)] at key
    simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at key
    simp only [segInt]
    linarith
  have hc : ContinuousOn (fun z : (Fin k → ℝ) × (Fin k → ℝ) => segInt a z.1 z.2 + (χ z.2 - χ z.1))
      (affineSimplex k ×ˢ affineSimplex k) :=
    (contDiff_segInt ha).continuous.continuousOn.add
      ((hχ.comp continuousOn_snd fun z hz => hz.2).sub (hχ.comp continuousOn_fst fun z hz => hz.1))
  have he : EqOn (fun z : (Fin k → ℝ) × (Fin k → ℝ) => segInt a' z.1 z.2)
      (fun z => segInt a z.1 z.2 + (χ z.2 - χ z.1))
      (interior (affineSimplex k) ×ˢ interior (affineSimplex k)) := fun z hz =>
    hint z.1 hz.1 z.2 hz.2
  exact he.of_subset_closure (contDiff_segInt ha').continuous.continuousOn hc
    (prod_mono interior_subset interior_subset)
    (by rw [closure_prod_eq]; exact prod_mono subset_closure_interior subset_closure_interior)
    (show (v, w) ∈ affineSimplex k ×ˢ affineSimplex k from ⟨hv, hw⟩)

include ha ha' hχ hd in
/-- Circulations do not see an exact form. -/
theorem circ_congr {u v w : Fin k → ℝ} (hu : u ∈ affineSimplex k) (hv : v ∈ affineSimplex k)
    (hw : w ∈ affineSimplex k) : circ a' u v w = circ a u v w := by
  simp only [circ, segInt_congr ha ha' hχ hd hu hv, segInt_congr ha ha' hχ hd hv hw,
    segInt_congr ha ha' hχ hd hu hw]
  ring

include ha ha' hχ hd in
/-- The radial gauge does not see an exact form. -/
theorem radial_congr {u x : Fin k → ℝ} (hu : u ∈ affineSimplex k) (hx : x ∈ affineSimplex k) :
    radial a' u x = radial a u x := by
  have he : EqOn (radial a' u) (radial a u) (interior (affineSimplex k)) := fun x hx => by
    have hev : segInt a' u =ᶠ[𝓝 x] fun y => segInt a u y + (χ y - χ u) := by
      filter_upwards [isOpen_interior.mem_nhds hx] with y hy
      exact segInt_congr ha ha' hχ hd hu (interior_subset hy)
    have h := ((contDiff_segInt_right ha u).differentiable (by simp) x).hasFDerivAt.add
      ((hd x hx).sub_const (χ u))
    rw [radial, radial, hev.fderiv_eq, show fderiv ℝ (fun y => segInt a u y + (χ y - χ u)) x = _
      from h.fderiv]
    abel
  exact he.of_subset_closure (contDiff_radial ha' u).continuous.continuousOn
    (contDiff_radial ha u).continuous.continuousOn interior_subset subset_closure_interior hx

include ha ha' hχ hd in
/-- The exterior derivative does not see an exact form. -/
theorem curl_congr {x : Fin k → ℝ} (hx : x ∈ affineSimplex k) (v w : Fin k → ℝ) :
    curl a' x v w = curl a x v w := by
  have h0 : (0 : Fin k → ℝ) ∈ affineSimplex k := ⟨fun _ => le_rfl, by simp⟩
  have he : EqOn (fun x => curl a' x v w) (fun x => curl a x v w)
      (interior (affineSimplex k)) := fun x hx => by
    have hev : radial a' 0 =ᶠ[𝓝 x] radial a 0 := by
      filter_upwards [isOpen_interior.mem_nhds hx] with y hy
      exact radial_congr ha ha' hχ hd h0 (interior_subset hy)
    show curl a' x v w = curl a x v w
    rw [← curl_radial ha' 0, ← curl_radial ha 0, curl, curl, hev.fderiv_eq]
  exact he.of_subset_closure (contDiff_curl ha' v w).continuous.continuousOn
    (contDiff_curl ha v w).continuous.continuousOn interior_subset subset_closure_interior hx

end CircleLevel

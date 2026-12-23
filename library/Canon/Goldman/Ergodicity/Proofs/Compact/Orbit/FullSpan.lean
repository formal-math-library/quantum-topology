/-
Points at which the orbit directions of analytic flows fill the tangents of an invariant set.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.AnalyticZero
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.Propagation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Determinant

/-!
# Full points of analytic flows

Analytic flows `φ i` of a space `V` keep a set `H`, and a point of `H` is full when the vectors
that the flows carry to it span the velocities of all curves in `H` through it.  Near a point `H`
is a box `(u, m)` of an analytic chart, `m` being determined by an invariant `F` of some of the
flows.  Where these reach all `u`-directions their orbits fill open pieces of the slices of
constant `m`; by the identity theorem a slice with a full point has them densely, so a point
whose orbit meets such pieces nearby is full, as fullness is carried along the orbits.

## Main definitions

* `Goldman.CompactErgodicity.Orbit.carriedVelocity`: the vectors carried to a point.
* `Goldman.CompactErgodicity.Orbit.IsFullAt`
* `Goldman.CompactErgodicity.Orbit.IsBox`

## Main results

* `Goldman.CompactErgodicity.Orbit.exists_isFullAt_of_rates`: full points exist.
* `Goldman.CompactErgodicity.Orbit.measure_setOf_forall_not_isFullAt_eq_zero`: few bad slices.
* `Goldman.CompactErgodicity.Orbit.exists_isFullAt_slice_of_fibre`: fullness along fibres.
* `Goldman.CompactErgodicity.Orbit.isFullAt_of_detectors`: the criterion along an orbit.
-/

open Filter Function MeasureTheory Module Set
open scoped Topology

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} {φ : ι → ℝ → V → V}

/-- The velocity of a flow at the point that a word moves `x` to, brought back to `x`. -/
abbrev carriedVelocity (φ : ι → ℝ → V → V) (q : List (ι × ℝ) × ι) (x : V) : V :=
  fderiv ℝ (fun z => (q.1.reverse.map fun a => (a.1, -a.2)).foldr (fun q y => φ q.1 q.2 y) z)
    (q.1.foldr (fun q y => φ q.1 q.2 y) x)
    (deriv (fun t => φ q.2 t (q.1.foldr (fun q y => φ q.1 q.2 y) x)) 0)

variable (φ) in
/-- A point is full for flows and a set when the vectors that the flows carry to it span the
velocities there of the curves in the set. -/
def IsFullAt (H : Set V) (x : V) : Prop :=
  ∀ c : ℝ → V, c 0 = x → DifferentiableAt ℝ c 0 → (∀ᶠ t in 𝓝 0, c t ∈ H) →
    deriv c 0 ∈ Submodule.span ℝ (range fun q => carriedVelocity φ q x)

variable {U M : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup M]
  [NormedSpace ℝ M] {α : Type*}

/-- An analytic chart of a set by a box, in which an invariant determines the second
coordinate. -/
structure IsBox (H : Set V) (F : V → α) (τ : U × M → V) (χ : V → U × M) (W : Set V) (I : Set U)
    (J : Set M) : Prop where
  isOpen_fst : IsOpen I
  convex_fst : Convex ℝ I
  isOpen_snd : IsOpen J
  convex_snd : Convex ℝ J
  isOpen_source : IsOpen W
  analyticOn : AnalyticOnNhd ℝ τ (I ×ˢ J)
  analyticOn_symm : AnalyticOnNhd ℝ χ W
  mapsTo : MapsTo τ (I ×ˢ J) (H ∩ W)
  left_inv : ∀ z ∈ I ×ˢ J, χ (τ z) = z
  right_inv : ∀ x ∈ H ∩ W, χ x ∈ I ×ˢ J ∧ τ (χ x) = x
  snd_eq : ∀ x ∈ H ∩ W, ∀ y ∈ H ∩ W, F x = F y → (χ x).2 = (χ y).2
  eq_of_snd_eq : ∀ z ∈ I ×ˢ J, ∀ z' ∈ I ×ˢ J, z.2 = z'.2 → F (τ z) = F (τ z')

variable {H : Set V} {F : V → α} {τ : U × M → V} {χ : V → U × M} {W : Set V} {I : Set U}
  {J : Set M}

/-- A box is open. -/
theorem IsBox.isOpen_box (hb : IsBox H F τ χ W I J) : IsOpen (I ×ˢ J) :=
  hb.isOpen_fst.prod hb.isOpen_snd

/-- Near a point of a box a curve in the set is the image of its coordinates. -/
theorem IsBox.eventually_curve (hb : IsBox H F τ χ W I J) {x : V} (hx : x ∈ H ∩ W) {c : ℝ → V}
    (hc : ContinuousAt c 0) (h0 : c 0 = x) (hH : ∀ᶠ t in 𝓝 0, c t ∈ H) :
    ∀ᶠ t in 𝓝 0, c t ∈ H ∩ W ∧ τ (χ (c t)) = c t := by
  filter_upwards [hH, hc.preimage_mem_nhds (h0 ▸ hb.isOpen_source.mem_nhds hx.2)] with t ht ht'
  exact ⟨⟨ht, ht'⟩, (hb.right_inv _ ⟨ht, ht'⟩).2⟩

/-- The velocity of a curve in the set comes from that of its coordinates. -/
theorem IsBox.fderiv_fderiv_curve (hb : IsBox H F τ χ W I J) {x : V} (hx : x ∈ H ∩ W)
    {c : ℝ → V} (hc : DifferentiableAt ℝ c 0) (h0 : c 0 = x) (hH : ∀ᶠ t in 𝓝 0, c t ∈ H) :
    fderiv ℝ τ (χ x) (fderiv ℝ χ x (deriv c 0)) = deriv c 0 := by
  have h₁ : HasDerivAt (χ ∘ c) (fderiv ℝ χ x (deriv c 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt 0
      (by rw [h0]; exact (hb.analyticOn_symm x hx.2).differentiableAt.hasFDerivAt) hc.hasDerivAt
  have h₂ : HasDerivAt (τ ∘ χ ∘ c) (fderiv ℝ τ (χ x) (fderiv ℝ χ x (deriv c 0))) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (by
      rw [comp_apply, h0]
      exact (hb.analyticOn _ (hb.right_inv x hx).1).differentiableAt.hasFDerivAt) h₁
  exact (h₂.congr_of_eventuallyEq
    ((hb.eventually_curve hx hc.continuousAt h0 hH).mono fun t ht => ht.2.symm)).unique
      hc.hasDerivAt

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- A set kept by the flows is kept by their words. -/
theorem move_mem_of_forall (hH : ∀ i t, ∀ x ∈ H, φ i t x ∈ H) {x : V} (hx : x ∈ H) :
    ∀ w : List (ι × ℝ), w.foldr (fun q y => φ q.1 q.2 y) x ∈ H
  | [] => hx
  | _ :: w => hH _ _ _ (move_mem_of_forall hH hx w)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- An invariant of the flows is one of their words. -/
theorem move_invariant (hH : ∀ i t, ∀ x ∈ H, φ i t x ∈ H)
    (hF : ∀ i t, ∀ x ∈ H, F (φ i t x) = F x) {x : V} (hx : x ∈ H) :
    ∀ w : List (ι × ℝ), F (w.foldr (fun q y => φ q.1 q.2 y) x) = F x
  | [] => rfl
  | _ :: w => (hF _ _ _ (move_mem_of_forall hH hx w)).trans (move_invariant hH hF hx w)

variable (hφ : ∀ i, AnalyticOnNhd ℝ (fun q : ℝ × V => φ i q.1 q.2) univ)
  (h0 : ∀ i x, φ i 0 x = x) (hinv : ∀ i t x, φ i (-t) (φ i t x) = x)

include hφ in
/-- The move of a word is analytic. -/
theorem analyticOnNhd_move_word : ∀ w : List (ι × ℝ),
    AnalyticOnNhd ℝ (List.foldr (fun q y => φ q.1 q.2 y) · w) univ
  | [] => fun _ _ => analyticAt_id
  | q :: w => fun x _ =>
    (hφ q.1 _ (mem_univ _)).comp₂ analyticAt_const (analyticOnNhd_move_word w x (mem_univ _))

omit hφ in
/-- The derivative in the first variable is a value of the derivative. -/
theorem deriv_eq_fderiv_prod {f : ℝ × V → V} {y : V} (hf : DifferentiableAt ℝ f (0, y)) :
    deriv (fun t => f (t, y)) 0 = fderiv ℝ f (0, y) (1, 0) :=
  (hf.hasFDerivAt.comp (0 : ℝ) (hasFDerivAt_prodMk_left (0 : ℝ) y)).hasDerivAt.deriv.trans
    (by simp)

include hφ in
/-- The vectors carried along the words depend analytically on the point. -/
theorem analyticOnNhd_gen [CompleteSpace V] (q : List (ι × ℝ) × ι) :
    AnalyticOnNhd ℝ (carriedVelocity φ q) univ := fun x _ => by
  have hm := analyticOnNhd_move_word hφ q.1 x (mem_univ _)
  have hX : ∀ y, deriv (fun t => φ q.2 t y) 0 =
      fderiv ℝ (fun r : ℝ × V => φ q.2 r.1 r.2) (0, y) (1, 0) := fun y =>
    deriv_eq_fderiv_prod (hφ q.2 (0, y) (mem_univ _)).differentiableAt
  unfold carriedVelocity
  simp only [hX]
  have hv : AnalyticAt ℝ
      (fun x => fderiv ℝ (fun r : ℝ × V => φ q.2 r.1 r.2) (0, q.1.foldr (fun q y => φ q.1 q.2 y)
          x) (1, 0)) x :=
    ((ContinuousLinearMap.id ℝ (ℝ × V →L[ℝ] V)).analyticAt_bilinear _).comp₂
      (((hφ q.2).fderiv (0, q.1.foldr (fun q y => φ q.1 q.2 y) x) (mem_univ _)).comp₂
          analyticAt_const hm)
      analyticAt_const
  have hD : AnalyticAt ℝ (fun x => fderiv ℝ (List.foldr (fun q y => φ q.1 q.2 y) · (q.1.reverse.map
      fun a => (a.1, -a.2))) (q.1.foldr (fun q y => φ q.1 q.2 y) x)) x :=
    AnalyticAt.comp (g := fderiv ℝ (List.foldr (fun q y => φ q.1 q.2 y) · (q.1.reverse.map fun a =>
        (a.1, -a.2))))
      ((analyticOnNhd_move_word hφ (q.1.reverse.map fun a => (a.1, -a.2))).fderiv _ (mem_univ _)) hm
  exact ((ContinuousLinearMap.id ℝ (V →L[ℝ] V)).analyticAt_bilinear _).comp₂ hD hv

include hφ h0 hinv in
/-- A vector carried to a point is the velocity of a curve of moves of the point. -/
theorem hasDerivAt_segment (q : List (ι × ℝ) × ι) (x : V) :
    HasDerivAt (fun t => (q.1.reverse.map fun a => (a.1, -a.2)).foldr (fun q y => φ q.1 q.2 y)
        (φ q.2 t (q.1.foldr (fun q y => φ q.1 q.2 y) x))) (carriedVelocity φ q x) 0 ∧
      ((q.1.reverse.map fun a => (a.1, -a.2)).foldr (fun q y => φ q.1 q.2 y)
          (φ q.2 0 (q.1.foldr (fun q y => φ q.1 q.2 y) x))) = x ∧
      ∀ t, (q.1.reverse.map fun a => (a.1, -a.2)).foldr (fun q y => φ q.1 q.2 y)
          (φ q.2 t (q.1.foldr (fun q y => φ q.1 q.2 y) x)) =
          ((q.1.reverse.map fun a => (a.1, -a.2)) ++ (q.2, t) :: q.1).foldr (fun q y =>
          φ q.1 q.2 y) x := by
  have hb := move_back_move hinv q.1 x
  refine ⟨?_, by rw [h0]; exact hb, fun t => by simp [List.foldr_append]⟩
  have hd : HasDerivAt (fun t => φ q.2 t (q.1.foldr (fun q y => φ q.1 q.2 y) x))
      (deriv (fun t => φ q.2 t (q.1.foldr (fun q y => φ q.1 q.2 y) x)) 0) 0 :=
    (((hφ q.2 (0, q.1.foldr (fun q y => φ q.1 q.2 y) x) (mem_univ _)).comp₂ (f := fun t : ℝ => t)
      (g := fun _ => q.1.foldr (fun q y => φ q.1 q.2 y) x) analyticAt_id
          analyticAt_const).differentiableAt).hasDerivAt
  have hl : HasFDerivAt (List.foldr (fun q y => φ q.1 q.2 y) · (q.1.reverse.map fun a =>
      (a.1, -a.2))) (fderiv ℝ (List.foldr (fun q y => φ q.1 q.2 y) · (q.1.reverse.map fun a =>
      (a.1, -a.2))) (q.1.foldr (fun q y => φ q.1 q.2 y) x))
      (φ q.2 0 (q.1.foldr (fun q y => φ q.1 q.2 y) x)) := by
    rw [h0]
    exact (analyticOnNhd_move_word hφ _ _ (mem_univ _)).differentiableAt.hasFDerivAt
  exact hl.comp_hasDerivAt (0 : ℝ) hd

variable (hH : ∀ i t, ∀ x ∈ H, φ i t x ∈ H)

include hφ hinv hH in
/-- **Fullness is carried along the orbits.** -/
theorem isFullAt_of_isFullAt_move {x : V} {w : List (ι × ℝ)}
    (h : IsFullAt φ H (w.foldr (fun q y => φ q.1 q.2 y) x)) : IsFullAt φ H x := by
  intro c hc0 hc hcH
  have hb := move_back_move hinv w x
  have hd : HasDerivAt ((List.foldr (fun q y => φ q.1 q.2 y) · w) ∘ c)
      (fderiv ℝ (List.foldr (fun q y => φ q.1 q.2 y) · w) x (deriv c 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt 0
      (by rw [hc0]; exact (analyticOnNhd_move_word hφ w x
          (mem_univ _)).differentiableAt.hasFDerivAt)
      hc.hasDerivAt
  have hv := h ((List.foldr (fun q y => φ q.1 q.2 y) · w) ∘ c) (by rw [comp_apply, hc0])
      hd.differentiableAt
    (hcH.mono fun t ht => by simpa using move_mem_of_forall hH ht w)
  rw [hd.deriv] at hv
  have h' := fderiv_mem_span hφ hinv (fun i y => deriv (fun t => φ i t y) 0) w x hv
  have hid : (List.foldr (fun q y => φ q.1 q.2 y) · (w.reverse.map fun a => (a.1, -a.2))) ∘
      (List.foldr (fun q y => φ q.1 q.2 y) · w) = id := funext (move_back_move hinv w)
  have hcomp := fderiv_comp x (analyticOnNhd_move_word hφ (w.reverse.map fun a => (a.1, -a.2)) _
      (mem_univ _)).differentiableAt
    (analyticOnNhd_move_word hφ w x (mem_univ _)).differentiableAt
  rw [hid, fderiv_id] at hcomp
  rw [← ContinuousLinearMap.comp_apply, ← hcomp] at h'
  exact h'

section Chart

variable (hb : IsBox H F τ χ W I J)

include hφ h0 hinv hH hb in
/-- The carried vectors are velocities in the set. -/
theorem fderiv_fderiv_gen (q : List (ι × ℝ) × ι) {x : V} (hx : x ∈ H ∩ W) :
    fderiv ℝ τ (χ x) (fderiv ℝ χ x (carriedVelocity φ q x)) = carriedVelocity φ q x := by
  obtain ⟨hd, hx0, hmove⟩ := hasDerivAt_segment hφ h0 hinv q x
  have h := hb.fderiv_fderiv_curve hx hd.differentiableAt hx0
    (.of_forall fun t => hmove t ▸ move_mem_of_forall hH hx.1 _)
  rwa [hd.deriv] at h

include hφ h0 hinv hH hb in
/-- A point of a box is full when the coordinates of the carried vectors span. -/
theorem isFullAt_iff_span_eq_top {z : U × M} (hz : z ∈ I ×ˢ J) :
    IsFullAt φ H (τ z) ↔
      Submodule.span ℝ (range fun q => fderiv ℝ χ (τ z) (carriedVelocity φ q (τ z))) = ⊤ := by
  have hx := hb.mapsTo hz
  have hχ : HasFDerivAt χ (fderiv ℝ χ (τ z)) (τ z) :=
    (hb.analyticOn_symm _ hx.2).differentiableAt.hasFDerivAt
  have hspan : Submodule.span ℝ (range fun q => fderiv ℝ χ (τ z) (carriedVelocity φ q (τ z))) =
      (Submodule.span ℝ (range fun q => carriedVelocity φ q (τ z))).map
          (fderiv ℝ χ (τ z)).toLinearMap := by
    rw [Submodule.map_span, ← range_comp]
    rfl
  rw [hspan]
  refine ⟨fun h => eq_top_iff.2 fun v _ => ?_, fun h c hc0 hc hcH => ?_⟩
  · have hl : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hd : HasDerivAt (fun t : ℝ => τ (z + t • v)) (fderiv ℝ τ z v) 0 :=
      HasFDerivAt.comp_hasDerivAt 0
        (by simpa using (hb.analyticOn z hz).differentiableAt.hasFDerivAt) hl
    have hev : ∀ᶠ t : ℝ in 𝓝 0, z + t • v ∈ I ×ˢ J :=
      hl.continuousAt.preimage_mem_nhds (by simpa using hb.isOpen_box.mem_nhds hz)
    have hmem := h _ (by simp) hd.differentiableAt (hev.mono fun t ht => (hb.mapsTo ht).1)
    rw [hd.deriv] at hmem
    refine ⟨_, hmem, ?_⟩
    have h₁ : HasDerivAt (χ ∘ fun t : ℝ => τ (z + t • v))
        (fderiv ℝ χ (τ z) (fderiv ℝ τ z v)) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 (by simpa using hχ) hd
    exact (h₁.congr_of_eventuallyEq (hev.mono fun t ht => (hb.left_inv _ ht).symm)).unique hl
  · have hcd := hb.fderiv_fderiv_curve hx hc hc0 hcH
    obtain ⟨r, hr, hrv⟩ :=
      (h ▸ Submodule.mem_top : fderiv ℝ χ (τ z) (deriv c 0) ∈ Submodule.map _ _)
    have hr' : fderiv ℝ τ (χ (τ z)) (fderiv ℝ χ (τ z) r) = r := by
      clear hrv
      induction hr using Submodule.span_induction with
      | mem r hr =>
        obtain ⟨q, rfl⟩ := hr
        exact fderiv_fderiv_gen hφ h0 hinv hH hb q hx
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
      | smul t a _ ha => rw [map_smul, map_smul, ha]
    rw [ContinuousLinearMap.coe_coe] at hrv
    rwa [← hcd, ← hrv, hr']

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] [FiniteDimensional ℝ M]

include hφ h0 hinv hH hb in
/-- Full points of a box are detected by functions analytic on it. -/
theorem exists_analytic_detector {z : U × M} (hz : z ∈ I ×ˢ J) (hfull : IsFullAt φ H (τ z)) :
    ∃ D : U × M → ℝ, AnalyticOnNhd ℝ D (I ×ˢ J) ∧ D z ≠ 0 ∧
      ∀ y ∈ I ×ˢ J, D y ≠ 0 → IsFullAt φ H (τ y) := by
  obtain ⟨κ, a, -, hspan, hli⟩ :=
    exists_linearIndependent' ℝ fun q => fderiv ℝ χ (τ z) (carriedVelocity φ q (τ z))
  rw [(isFullAt_iff_span_eq_top hφ h0 hinv hH hb hz).1 hfull] at hspan
  let e := Basis.mk hli hspan.ge
  have : Fintype κ := FiniteDimensional.fintypeBasisIndex e
  classical
  refine ⟨fun y => e.det fun k => fderiv ℝ χ (τ y) (carriedVelocity φ (a k) (τ y)),
      fun y hy => ?_, ?_,
    fun y hy hne => (isFullAt_iff_span_eq_top hφ h0 hinv hH hb hy).2 <|
      eq_top_iff.2 fun v _ => ?_⟩
  · have hcol : ∀ k, AnalyticAt ℝ (fun y =>
      fderiv ℝ χ (τ y) (carriedVelocity φ (a k) (τ y))) y := fun k =>
      ((ContinuousLinearMap.id ℝ (V →L[ℝ] U × M)).analyticAt_bilinear _).comp₂
        ((hb.analyticOn_symm.fderiv _ (hb.mapsTo hy).2).comp (hb.analyticOn y hy))
        ((analyticOnNhd_gen hφ (a k) _ (mem_univ _)).comp (hb.analyticOn y hy))
    simp only [Basis.det_apply, Matrix.det_apply, Basis.toMatrix_apply]
    refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun k _ =>
      ((LinearMap.toContinuousLinearMap (e.coord (σ k))).analyticAt _).comp (hcol k))
  · have h : (fun k => fderiv ℝ χ (τ z) (carriedVelocity φ (a k) (τ z))) = ⇑e := by
      rw [Basis.coe_mk]
      rfl
    simp only [h]
    rw [e.det_self]
    exact one_ne_zero
  · refine Submodule.span_mono (s := range fun k =>
      fderiv ℝ χ (τ y) (carriedVelocity φ (a k) (τ y)))
      (by rintro _ ⟨k, rfl⟩; exact ⟨a k, rfl⟩) ?_
    rw [((Module.Basis.is_basis_iff_det e).2 (Ne.isUnit hne)).2]
    exact Submodule.mem_top

include hφ h0 hinv hH hb in
/-- The full points of a box form an open set. -/
theorem isOpen_setOf_isFullAt : IsOpen {z | z ∈ I ×ˢ J ∧ IsFullAt φ H (τ z)} := by
  refine isOpen_iff_mem_nhds.2 fun z ⟨hz, hfull⟩ => ?_
  obtain ⟨D, hD, hne, hDf⟩ := exists_analytic_detector hφ h0 hinv hH hb hz hfull
  filter_upwards [hb.isOpen_box.mem_nhds hz, (hD z hz).continuousAt.eventually_ne hne]
    with y hy hy'
  exact ⟨hy, hDf y hy hy'⟩

include hφ h0 hinv hH hb in
/-- A slice with a full point has them in each of its open pieces. -/
theorem exists_isFullAt_slice {m : M} (hm : m ∈ J) (hex : ∃ u ∈ I, IsFullAt φ H (τ (u, m)))
    {O : Set U} (hO : IsOpen O) (hne : (O ∩ I).Nonempty) :
    ∃ u ∈ O ∩ I, IsFullAt φ H (τ (u, m)) := by
  obtain ⟨u₁, hu₁, hfull⟩ := hex
  obtain ⟨D, hD, hne₁, hDf⟩ := exists_analytic_detector hφ h0 hinv hH hb ⟨hu₁, hm⟩ hfull
  obtain ⟨u₀, hu₀O, hu₀⟩ := hne
  by_contra! h
  have han : AnalyticOnNhd ℝ (fun u => D (u, m)) I := fun u hu =>
    (hD (u, m) ⟨hu, hm⟩).comp₂ analyticAt_id analyticAt_const
  refine hne₁ (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hb.convex_fst.isPreconnected
    hu₀ ?_ hu₁)
  filter_upwards [hO.mem_nhds hu₀O, hb.isOpen_fst.mem_nhds hu₀] with u huO hu
  exact not_not.1 fun hDu => h u ⟨huO, hu⟩ (hDf _ ⟨hu, hm⟩ hDu)

include hφ h0 hinv hH hb in
/-- The slices with full points have an open set of values. -/
theorem isOpen_setOf_exists_isFullAt_slice :
    IsOpen {m | m ∈ J ∧ ∃ u ∈ I, IsFullAt φ H (τ (u, m))} := by
  refine isOpen_iff_mem_nhds.2 fun m ⟨hm, u, hu, hfull⟩ => ?_
  have hc : Continuous fun m : M => (u, m) := continuous_const.prodMk continuous_id
  filter_upwards [((isOpen_setOf_isFullAt hφ h0 hinv hH hb).preimage hc).mem_nhds
    (x := m) ⟨⟨hu, hm⟩, hfull⟩] with m' hm'
  exact ⟨hm'.1.2, u, hu, hm'.2⟩

include hφ h0 hinv hH hb in
/-- **Few bad slices.**  In a box with a full point the values of the slices without full points
form a null set. -/
theorem measure_setOf_forall_not_isFullAt_eq_zero [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [SFinite μ] [μ.IsAddLeftInvariant]
    (hex : ∃ z ∈ I ×ˢ J, IsFullAt φ H (τ z)) :
    μ {m | m ∈ J ∧ ∀ u ∈ I, ¬IsFullAt φ H (τ (u, m))} = 0 := by
  obtain ⟨⟨u₁, m₁⟩, hz, hfull⟩ := hex
  obtain ⟨D, hD, hne, hDf⟩ := exists_analytic_detector hφ h0 hinv hH hb hz hfull
  refine measure_mono_null (t := {m | m ∈ J ∧ D (u₁, m) = 0}) (fun m hm => ⟨hm.1, ?_⟩)
    (measure_setOf_mem_eq_zero_of_analyticOnNhd μ hb.isOpen_snd hb.convex_snd
      (f := fun m => D (u₁, m)) (fun m hm => (hD (u₁, m) ⟨hz.1, hm⟩).comp₂ analyticAt_const
        analyticAt_id) ⟨m₁, hz.2, hne⟩)
  exact not_not.1 fun h => hm.2 u₁ hz.1 (hDf _ ⟨hz.1, hm.1⟩ h)

omit [FiniteDimensional ℝ V] in
include hφ h0 hinv hH hb in
/-- **Spanning motions.**  At a full point finitely many moves have velocities that span the
coordinates of the box. -/
theorem exists_finite_spanning {z : U × M} (hz : z ∈ I ×ˢ J) (hfull : IsFullAt φ H (τ z)) :
    ∃ (n : ℕ) (q : Fin n → List (ι × ℝ) × ι),
      Submodule.span ℝ (range fun k => fderiv ℝ χ (τ z)
        (deriv (fun t => ((((q k).1).reverse.map fun a => (a.1, -a.2)) ++ ((q k).2,
            t) :: (q k).1).foldr (fun q y => φ q.1 q.2 y) (τ z)) 0)) = ⊤ := by
  obtain ⟨κ, a, -, hspan, hli⟩ :=
    exists_linearIndependent' ℝ fun q => fderiv ℝ χ (τ z) (carriedVelocity φ q (τ z))
  rw [(isFullAt_iff_span_eq_top hφ h0 hinv hH hb hz).1 hfull] at hspan
  have : Fintype κ := FiniteDimensional.fintypeBasisIndex (Basis.mk hli hspan.ge)
  refine ⟨_, a ∘ (Fintype.equivFin κ).symm, ?_⟩
  refine eq_top_iff.2 (hspan ▸ Submodule.span_mono ?_)
  rintro _ ⟨k, rfl⟩
  refine ⟨Fintype.equivFin κ k, ?_⟩
  obtain ⟨hd, -, hmove⟩ := hasDerivAt_segment hφ h0 hinv (a k) (τ z)
  simp only [hmove] at hd
  simp only [comp_apply, Equiv.symm_apply_apply, hd.deriv]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] [FiniteDimensional ℝ M] in
/-- A property that spreads in open pieces covering a preconnected set spreads over the set: if
one of its points is in the closure of the property, all are. -/
theorem subset_closure_of_isPreconnected {P S : Set V} (hS : IsPreconnected S)
    (hloc : ∀ x ∈ S, ∃ O, IsOpen O ∧ x ∈ O ∧ ((P ∩ O).Nonempty → S ∩ O ⊆ closure P))
    (hne : (S ∩ closure P).Nonempty) : S ⊆ closure P := by
  intro x hx
  by_contra hxP
  let O₁ : Set V := ⋃₀ {O | IsOpen O ∧ (P ∩ O).Nonempty ∧ S ∩ O ⊆ closure P}
  have hcov : S ⊆ O₁ ∪ (closure P)ᶜ := fun y hy => by
    by_cases hyP : y ∈ closure P
    · obtain ⟨O, hO, hyO, h⟩ := hloc y hy
      obtain ⟨p, hpO, hp⟩ := mem_closure_iff_nhds.1 hyP O (hO.mem_nhds hyO)
      exact Or.inl ⟨O, ⟨hO, ⟨p, hp, hpO⟩, h ⟨p, hp, hpO⟩⟩, hyO⟩
    · exact Or.inr hyP
  obtain ⟨z, hz⟩ := hne
  obtain ⟨y, hyS, ⟨O, ⟨-, -, hOP⟩, hyO⟩, hyP⟩ := hS O₁ _
    (isOpen_sUnion fun O hO => hO.1) isClosed_closure.isOpen_compl hcov
    ⟨z, hz.1, (hcov hz.1).resolve_right (not_not.2 hz.2)⟩ ⟨x, hx, hxP⟩
  exact hyP (hOP ⟨hyS, hyO⟩)

end Chart

section Fibre

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] [FiniteDimensional ℝ M] {M₀ : α}
  (hboxes : ∀ x ∈ H, F x = M₀ → ∃ (τ : U × M → V) (χ : V → U × M) (W : Set V) (I : Set U)
    (J : Set M), x ∈ W ∧ IsBox H F τ χ W I J)
  (hconn : IsPreconnected {x | x ∈ H ∧ F x = M₀})

include hφ h0 hinv hH hboxes hconn in
/-- **Fullness along a fibre.**  If a connected fibre of the invariant, with a box at each of its
points, has a full point, then so has its slice in every box that it meets. -/
theorem exists_isFullAt_slice_of_fibre (hne : ∃ x ∈ H, F x = M₀ ∧ IsFullAt φ H x)
    (hb : IsBox H F τ χ W I J) {z : U × M} (hz : z ∈ I ×ˢ J) (hzF : F (τ z) = M₀) :
    ∃ u ∈ I, IsFullAt φ H (τ (u, z.2)) := by
  set P : Set V := {x | x ∈ H ∧ F x = M₀ ∧ IsFullAt φ H x}
  have hsub : {x | x ∈ H ∧ F x = M₀} ⊆ closure P := by
    refine subset_closure_of_isPreconnected hconn (fun x hx => ?_) ?_
    · obtain ⟨τ', χ', W', I', J', hxW, hb'⟩ := hboxes x hx.1 hx.2
      refine ⟨W', hb'.isOpen_source, hxW, fun ⟨p, ⟨hpH, hpF, hp⟩, hpW⟩ y hy =>
        mem_closure_iff_nhds.2 fun N hN => ?_⟩
      obtain ⟨hzp, hτp⟩ := hb'.right_inv _ ⟨hpH, hpW⟩
      obtain ⟨hzy, hτy⟩ := hb'.right_inv _ ⟨hy.1.1, hy.2⟩
      have hsnd : (χ' p).2 = (χ' y).2 :=
        hb'.snd_eq _ ⟨hpH, hpW⟩ _ ⟨hy.1.1, hy.2⟩ (hpF.trans hy.1.2.symm)
      have hc : ContinuousAt (fun u => τ' (u, (χ' y).2)) (χ' y).1 :=
        ((hb'.analyticOn _ hzy).continuousAt).comp_of_eq
          (continuousAt_id.prodMk continuousAt_const) rfl
      have hpre : (fun u => τ' (u, (χ' y).2)) ⁻¹' N ∈ 𝓝 (χ' y).1 :=
        hc.preimage_mem_nhds (by simpa [hτy] using hN)
      obtain ⟨u, ⟨huN, hu⟩, hfull⟩ := exists_isFullAt_slice hφ h0 hinv hH hb' hzy.2
        ⟨(χ' p).1, hzp.1, by rw [← hsnd, Prod.mk.eta, hτp]; exact hp⟩ isOpen_interior
        ⟨_, mem_interior_iff_mem_nhds.2 hpre, hzy.1⟩
      refine ⟨τ' (u, (χ' y).2),
        (interior_subset huN : u ∈ (fun u => τ' (u, (χ' y).2)) ⁻¹' N),
        (hb'.mapsTo (show (u, (χ' y).2) ∈ I' ×ˢ J' from ⟨hu, hzy.2⟩)).1, ?_, hfull⟩
      rw [hb'.eq_of_snd_eq (u, (χ' y).2) ⟨hu, hzy.2⟩ (χ' y) hzy rfl, hτy]
      exact hy.1.2
    · obtain ⟨x, hx, hxF, hfull⟩ := hne
      exact ⟨x, ⟨hx, hxF⟩, subset_closure ⟨hx, hxF, hfull⟩⟩
  have hx := hb.mapsTo hz
  obtain ⟨p, hpW, hpH, hpF, hp⟩ := mem_closure_iff_nhds.1 (hsub ⟨hx.1, hzF⟩) W
    (hb.isOpen_source.mem_nhds hx.2)
  obtain ⟨hzp, hτp⟩ := hb.right_inv _ ⟨hpH, hpW⟩
  have hsnd : (χ p).2 = z.2 := by
    rw [hb.snd_eq _ ⟨hpH, hpW⟩ _ hx (hpF.trans hzF.symm), hb.left_inv z hz]
  exact ⟨(χ p).1, hzp.1, by rw [← hsnd, Prod.mk.eta, hτp]; exact hp⟩

end Fibre

section Slice

variable {κ : Type*} (j : κ → ι) (hF : ∀ k t, ∀ x ∈ H, F (φ (j k) t x) = F x)
  (hb : IsBox H F τ χ W I J) [FiniteDimensional ℝ V] [FiniteDimensional ℝ U]

omit [FiniteDimensional ℝ V] in
include hφ h0 hinv hH hF hb in
/-- **The orbit of a good point fills its slice.**  Where the flows keeping the invariant carry
all the directions of the slice, the orbit of these flows contains all nearby points of it. -/
theorem eventually_exists_move_slice {z : U × M} (hz : z ∈ I ×ˢ J)
    (hgood : ∀ v : U,
      fderiv ℝ τ z (v, 0) ∈ Submodule.span ℝ (range fun q => carriedVelocity (fun k =>
          φ (j k)) q (τ z))) :
    ∀ᶠ u in 𝓝 z.1, u ∈ I ∧ ∃ w : List (κ × ℝ),
      τ (u, z.2) = w.foldr (fun a y => φ (j a.1) a.2 y) (τ z) := by
  set x := τ z with hxdef
  have hx := hb.mapsTo hz
  let P : V →L[ℝ] U := (ContinuousLinearMap.fst ℝ U M).comp (fderiv ℝ χ x)
  have hPτ : ∀ v, P (fderiv ℝ τ z (v, 0)) = v := fun v => by
    have h₁ : fderiv ℝ (χ ∘ τ) z = fderiv ℝ id z := Filter.EventuallyEq.fderiv_eq
      (eventually_of_mem (hb.isOpen_box.mem_nhds hz) hb.left_inv)
    rw [fderiv_comp z (hb.analyticOn_symm x hx.2).differentiableAt
      (hb.analyticOn z hz).differentiableAt, fderiv_id] at h₁
    exact congrArg Prod.fst (DFunLike.congr_fun h₁ (v, 0))
  obtain ⟨σ, a, -, hspan, hli⟩ := exists_linearIndependent' ℝ fun q =>
      P (carriedVelocity (fun k => φ (j k)) q x)
  have htop : Submodule.span ℝ (range fun q => P (carriedVelocity (fun k => φ (j k)) q x)) = ⊤ :=
    eq_top_iff.2 fun v _ => by
      rw [show (range fun q => P (carriedVelocity (fun k => φ (j k)) q x)) = P '' range (fun q =>
          carriedVelocity (fun k => φ (j k)) q x) from
        range_comp P _, ← ContinuousLinearMap.coe_coe, ← Submodule.map_span]
      exact ⟨_, hgood v, hPτ v⟩
  rw [htop] at hspan
  let e := Basis.mk hli hspan.ge
  have : Fintype σ := FiniteDimensional.fintypeBasisIndex e
  let b : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  -- a composite of segments through `x`
  have key : ∀ n (q : Fin n → List (κ × ℝ) × κ), ∃ Ψ : (Fin n → ℝ) → V,
      AnalyticOnNhd ℝ Ψ univ ∧ Ψ 0 = x ∧
      (∀ s, ∃ w : List (κ × ℝ), Ψ s = w.foldr (fun a y => φ (j a.1) a.2 y) x) ∧
      ∀ s, fderiv ℝ Ψ 0 s = ∑ i, s i • (carriedVelocity (fun k => φ (j k)) (q i) x) := by
    intro n
    induction n with
    | zero => exact fun q => ⟨fun _ => x, fun _ _ => analyticAt_const, rfl, fun _ => ⟨[], rfl⟩,
        fun s => by simp⟩
    | succ n ih =>
      intro q
      obtain ⟨Ψ, hΨa, hΨ0, hΨw, hΨd⟩ := ih fun i => q i.succ
      obtain ⟨⟨l, i⟩, hq⟩ : ∃ y, q 0 = y := ⟨_, rfl⟩
      let seg : ℝ × V → V := fun r => (l.reverse.map fun a => (a.1, -a.2)).foldr
        (fun a y => φ (j a.1) a.2 y) (φ (j i) r.1 (l.foldr (fun a y => φ (j a.1) a.2 y) r.2))
      have hw := analyticOnNhd_move_word (φ := fun k => φ (j k)) fun k => hφ (j k)
      have hsega : AnalyticOnNhd ℝ seg univ := fun r _ => by
        have h₁ : AnalyticAt ℝ (fun r : ℝ × V =>
            φ (j i) r.1 (l.foldr (fun a y => φ (j a.1) a.2 y) r.2)) r :=
          (hφ (j i) _ (mem_univ _)).comp₂ analyticAt_fst
            ((hw l r.2 (mem_univ _)).comp analyticAt_snd)
        exact (hw (l.reverse.map fun a => (a.1, -a.2)) _ (mem_univ _)).comp h₁
      have hseg0 : ∀ y, seg (0, y) = y := fun y => by
        simp only [seg, h0]
        exact move_back_move (φ := fun k => φ (j k)) (fun k => hinv (j k)) l y
      have hsd := (hsega (0, x) (mem_univ _)).differentiableAt.hasFDerivAt
      let pr : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
        ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj k.succ
      let Φ : (Fin (n + 1) → ℝ) → V := fun s => seg (s 0, Ψ (pr s))
      have hΦa : AnalyticOnNhd ℝ Φ univ := fun s _ => (hsega _ (mem_univ _)).comp₂
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).analyticAt s)
        ((hΨa _ (mem_univ _)).comp (pr.analyticAt s))
      refine ⟨Φ, hΦa, by simp [Φ, hΨ0, hseg0], fun s => ?_, fun s => ?_⟩
      · obtain ⟨w, hw'⟩ := hΨw (pr s)
        exact ⟨(l.reverse.map fun a => (a.1, -a.2)) ++ (i, s 0) :: l ++ w, by
          simp [Φ, seg, hw', List.foldr_append]⟩
      · have h₁ : HasFDerivAt (fun s : Fin (n + 1) → ℝ => (s 0, Ψ (pr s)))
            ((ContinuousLinearMap.proj 0).prod ((fderiv ℝ Ψ 0).comp pr)) 0 :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).hasFDerivAt.prodMk
            (HasFDerivAt.comp (g := Ψ) 0
              (by rw [map_zero]; exact (hΨa 0 (mem_univ _)).differentiableAt.hasFDerivAt)
              pr.hasFDerivAt)
        have h₂ : ∀ c : ℝ, ∀ v, fderiv ℝ seg (0, x) (c, v) =
            c • (carriedVelocity (fun k => φ (j k)) (l, i) x) + v := fun c v => by
          have hv : fderiv ℝ seg (0, x) (0, v) = v := by
            have h' := (hsd.comp x (hasFDerivAt_prodMk_right (0 : ℝ) x)).congr_of_eventuallyEq
              (.of_forall fun y => (hseg0 y).symm)
            exact DFunLike.congr_fun (h'.unique (hasFDerivAt_id x)) v
          have ht : fderiv ℝ seg (0, x) (1, 0) = carriedVelocity (fun k => φ (j k)) (l, i) x :=
            (deriv_eq_fderiv_prod hsd.differentiableAt).symm.trans
              (hasDerivAt_segment (φ := fun k => φ (j k)) (fun k => hφ (j k))
                (fun k => h0 (j k)) (fun k => hinv (j k)) (l, i) x).1.deriv
          rw [show ((c, v) : ℝ × V) = c • (1, 0) + (0, v) by simp, map_add, map_smul, ht, hv]
        have h₃ : HasFDerivAt seg (fderiv ℝ seg (0, x)) ((0 : Fin (n + 1) → ℝ) 0, Ψ (pr 0)) := by
          simpa [hΨ0] using hsd
        rw [show fderiv ℝ Φ 0 = _ from
          (HasFDerivAt.comp (f := fun s => (s 0, Ψ (pr s))) 0 h₃ h₁).fderiv,
          ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, h₂, hΨd,
          Fin.sum_univ_succ]
        simp [pr, hq]
  obtain ⟨Ψ, hΨa, hΨ0, hΨw, hΨd⟩ := key _ fun i => a (b i)
  have hW : Ψ 0 ∈ W := hΨ0 ▸ hx.2
  have hG : AnalyticAt ℝ (fun s => (χ (Ψ s)).1) 0 :=
    analyticAt_fst.comp ((hb.analyticOn_symm _ hW).comp (hΨa 0 (mem_univ _)))
  have hGd : fderiv ℝ (fun s => (χ (Ψ s)).1) 0 = P.comp (fderiv ℝ Ψ 0) := by
    refine (HasFDerivAt.comp (g := fun y => (χ y).1) 0 ?_
      (hΨa 0 (mem_univ _)).differentiableAt.hasFDerivAt).fderiv
    rw [hΨ0]
    exact (hb.analyticOn_symm x hx.2).differentiableAt.hasFDerivAt.fst
  have hsurj : (fderiv ℝ (fun s => (χ (Ψ s)).1) 0).range = ⊤ := by
    refine eq_top_iff.2 fun v _ => ⟨fun i => e.repr v (b i), ?_⟩
    change fderiv ℝ (fun s => (χ (Ψ s)).1) 0 _ = v
    rw [hGd, ContinuousLinearMap.comp_apply, hΨd, map_sum]
    simp only [map_smul]
    rw [b.sum_comp fun k => e.repr v k • P (carriedVelocity (fun k => φ (j k)) (a k) x)]
    conv_rhs => rw [← e.sum_repr v]
    simp [e, Basis.coe_mk]
  have hmap := (hG.contDiffAt (n := 1)).hasStrictFDerivAt one_ne_zero |>.map_nhds_eq_of_surj hsurj
  have hz1 : (χ (Ψ 0)).1 = z.1 := by rw [hΨ0, hxdef, hb.left_inv z hz]
  have hev : ∀ᶠ s in 𝓝 (0 : Fin (Fintype.card σ) → ℝ), Ψ s ∈ W :=
    (hΨa 0 (mem_univ _)).continuousAt.preimage_mem_nhds (hb.isOpen_source.mem_nhds hW)
  rw [← hz1, ← hmap, eventually_map]
  filter_upwards [hev] with s hs
  obtain ⟨w, hw⟩ := hΨw s
  have hsH : Ψ s ∈ H ∩ W :=
    ⟨hw ▸ move_mem_of_forall (φ := fun k => φ (j k)) (fun k => hH (j k)) hx.1 w, hs⟩
  have h2 : (χ (Ψ s)).2 = z.2 := by
    rw [hb.snd_eq _ hsH _ hx ((congrArg F hw).trans
      (move_invariant (φ := fun k => φ (j k)) (fun k => hH (j k)) hF hx.1 w))]
    exact congrArg Prod.snd (hb.left_inv z hz)
  obtain ⟨hbox, hright⟩ := hb.right_inv _ hsH
  refine ⟨hbox.1, w, ?_⟩
  rw [← hw, ← h2]
  exact hright

variable [FiniteDimensional ℝ M]

include hφ h0 hinv hH hF hb in
/-- **The criterion along an orbit.**  If the slice of a point of a box has a full point and
finitely many analytic detectors, each non-zero somewhere on the orbit of the point, together
make the slice directions good, then the point is full. -/
theorem isFullAt_of_detectors {z : U × M} (hz : z ∈ I ×ˢ J)
    (hex : ∃ u ∈ I, IsFullAt φ H (τ (u, z.2))) {σ : Type*} (d : Finset σ) {c : σ → V → ℝ}
    (hc : ∀ k ∈ d, AnalyticOnNhd ℝ (c k) univ)
    (hne : ∀ k ∈ d, ∃ w : List (ι × ℝ), c k (w.foldr (fun q y => φ q.1 q.2 y) (τ z)) ≠ 0)
    (hgood : ∀ y ∈ I ×ˢ J, (∀ k ∈ d, c k (τ y) ≠ 0) → ∀ v : U,
      fderiv ℝ τ y (v, 0) ∈ Submodule.span ℝ (range fun q => carriedVelocity (fun k =>
          φ (j k)) q (τ y))) :
    IsFullAt φ H (τ z) := by
  have hJo := isOpen_setOf_exists_isFullAt_slice hφ h0 hinv hH hb
  have hx := hb.mapsTo hz
  have hχc := (hb.analyticOn_symm _ hx.2).continuousAt
  have hm : ∀ᶠ y in 𝓝 (τ z), y ∈ W ∧ (χ y).2 ∈ {m | m ∈ J ∧ ∃ u ∈ I, IsFullAt φ H (τ (u, m))} :=
    Eventually.and (hb.isOpen_source.mem_nhds hx.2) <|
      (continuous_snd.continuousAt.comp hχc).preimage_mem_nhds <| hJo.mem_nhds
        (by rw [comp_apply, hb.left_inv z hz]; exact ⟨hz.2, hex⟩)
  obtain ⟨y, ⟨hyW, hym⟩, ⟨w, rfl⟩, hyc⟩ := mem_closure_iff_nhds.1
    (mem_closure_setOf_forall_ne_zero hφ h0 hinv d hc hne []) _ hm
  have hyH : (w.foldr (fun q y => φ q.1 q.2 y) (τ z)) ∈ H := move_mem_of_forall hH hx.1 w
  obtain ⟨hbox, hright⟩ := hb.right_inv _ ⟨hyH, hyW⟩
  have hev := eventually_exists_move_slice hφ h0 hinv hH j hF hb hbox
    (hgood _ hbox fun k hk => by rw [hright]; exact hyc k hk)
  obtain ⟨O, hOsub, hO, hOmem⟩ := mem_nhds_iff.1 hev
  obtain ⟨u, ⟨huO, -⟩, hu⟩ := exists_isFullAt_slice hφ h0 hinv hH hb hym.1 hym.2 hO
    ⟨_, hOmem, hbox.1⟩
  obtain ⟨-, w', hw'⟩ := hOsub huO
  rw [hw', hright] at hu
  refine isFullAt_of_isFullAt_move hφ hinv hH (w := w'.map (fun a => (j a.1, a.2)) ++ w) ?_
  simpa [List.foldr_append, List.foldr_map] using hu

include hφ h0 hinv hH hF hb in
/-- **Full points exist.**  If a good point of a box lies in a slice over which the rates at
which the flows move the second coordinate span, then it is full. -/
theorem exists_isFullAt_of_rates {z : U × M} (hz : z ∈ I ×ˢ J)
    (hgood : ∀ v : U,
      fderiv ℝ τ z (v, 0) ∈ Submodule.span ℝ (range fun q => carriedVelocity (fun k =>
          φ (j k)) q (τ z)))
    (hrate : Submodule.span ℝ (range fun r : I × ι =>
      (fderiv ℝ χ (τ (r.1.1, z.2)) (deriv (fun t => φ r.2 t (τ (r.1.1, z.2))) 0)).2) = ⊤) :
    IsFullAt φ H (τ z) := by
  set x := τ z with hxdef
  have hx := hb.mapsTo hz
  refine (isFullAt_iff_span_eq_top hφ h0 hinv hH hb hz).2 ?_
  set R := Submodule.span ℝ (range fun q => fderiv ℝ χ x (carriedVelocity φ q x)) with hR
  have hincl : ∀ r ∈ Submodule.span ℝ (range fun q => carriedVelocity (fun k => φ (j k)) q x),
      fderiv ℝ χ x r ∈ R := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨⟨l, k⟩, rfl⟩ := hr
      exact Submodule.subset_span ⟨(l.map fun a => (j a.1, a.2), j k), by
        simp [carriedVelocity, ← List.map_reverse, List.foldr_map, Function.comp_def]⟩
    | zero => simp
    | add a b _ _ ha hb => simpa using add_mem ha hb
    | smul t a _ ha => simpa using Submodule.smul_mem _ t ha
  have hU : ∀ v : U, (v, (0 : M)) ∈ R := fun v => by
    have h₁ : fderiv ℝ (χ ∘ τ) z = fderiv ℝ id z := Filter.EventuallyEq.fderiv_eq
      (eventually_of_mem (hb.isOpen_box.mem_nhds hz) hb.left_inv)
    rw [fderiv_comp z (hb.analyticOn_symm x hx.2).differentiableAt
      (hb.analyticOn z hz).differentiableAt, fderiv_id] at h₁
    have h₂ : fderiv ℝ χ x (fderiv ℝ τ z (v, 0)) = (v, 0) := DFunLike.congr_fun h₁ (v, 0)
    exact h₂ ▸ hincl _ (hgood v)
  let P : Submodule ℝ M := R.map (LinearMap.snd ℝ U M)
  have hP : ∀ r : I × ι,
      (fderiv ℝ χ (τ (r.1.1, z.2)) (deriv (fun t => φ r.2 t (τ (r.1.1, z.2))) 0)).2 ∈ P := by
    rintro ⟨⟨u₀, hu₀⟩, i⟩
    let f : U → M ⧸ P := fun u =>
      P.mkQ (fderiv ℝ χ (τ (u, z.2)) (deriv (fun t => φ i t (τ (u, z.2))) 0)).2
    have : IsClosed (P : Set M) := P.closed_of_finiteDimensional
    have hf : AnalyticOnNhd ℝ f I := fun u hu => by
      have hτu : AnalyticAt ℝ (fun u => τ (u, z.2)) u :=
        (hb.analyticOn (u, z.2) ⟨hu, hz.2⟩).comp₂ analyticAt_id analyticAt_const
      have hg := analyticOnNhd_gen hφ ([], i) (τ (u, z.2)) (mem_univ _)
      unfold carriedVelocity at hg
      simp only [List.reverse_nil, List.map_nil, List.foldr_nil, fderiv_fun_id,
        ContinuousLinearMap.id_apply] at hg
      have hd : AnalyticAt ℝ (fun u => fderiv ℝ χ (τ (u, z.2))) u :=
        AnalyticAt.comp (g := fderiv ℝ χ) (f := fun u => τ (u, z.2))
          (hb.analyticOn_symm.fderiv _ (hb.mapsTo (show (u, z.2) ∈ I ×ˢ J from ⟨hu, hz.2⟩)).2) hτu
      have hg' : AnalyticAt ℝ (fun u => deriv (fun t => φ i t (τ (u, z.2))) 0) u :=
        AnalyticAt.comp (g := fun x => deriv (fun t => φ i t x) 0) (f := fun u => τ (u, z.2)) hg hτu
      exact (((LinearMap.toContinuousLinearMap P.mkQ).comp
        (ContinuousLinearMap.snd ℝ U M)).analyticAt _).comp
          (((ContinuousLinearMap.id ℝ (V →L[ℝ] U × M)).analyticAt_bilinear _).comp₂ hd hg')
    refine (Submodule.Quotient.mk_eq_zero P).1 (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hb.convex_fst.isPreconnected hz.1 ?_ hu₀)
    filter_upwards [eventually_exists_move_slice hφ h0 hinv hH j hF hb hz hgood]
      with u ⟨hu, w, hw⟩
    refine (Submodule.Quotient.mk_eq_zero P).2 ?_
    set y := τ (u, z.2)
    have hy : y ∈ H ∩ W := hb.mapsTo (show (u, z.2) ∈ I ×ˢ J from ⟨hu, hz.2⟩)
    let w' : List (ι × ℝ) := w.map fun a => (j a.1, a.2)
    have hwy : w'.foldr (fun q y => φ q.1 q.2 y) x = y :=
      (List.foldr_map ..).trans hw.symm
    refine ⟨fderiv ℝ χ x (carriedVelocity φ (w', i) x), Submodule.subset_span ⟨(w', i), rfl⟩, ?_⟩
    obtain ⟨hd, hxe, hmove⟩ := hasDerivAt_segment hφ h0 hinv (w', i) x
    simp only [LinearMap.snd_apply, carriedVelocity] at hd hxe hmove ⊢
    rw [hwy] at hd hxe hmove ⊢
    have hd₂ : HasDerivAt (fun t => φ i t y) (deriv (fun t => φ i t y) 0) 0 :=
      DifferentiableAt.hasDerivAt
        ((hφ i _ (mem_univ _)).comp₂ analyticAt_id analyticAt_const).differentiableAt
    have e₁ : HasDerivAt (fun t => (χ ((w'.reverse.map fun a => (a.1, -a.2)).foldr (fun q y =>
        φ q.1 q.2 y) (φ i t y))).2)
        (fderiv ℝ χ x (fderiv ℝ (List.foldr (fun q y => φ q.1 q.2 y) · (w'.reverse.map fun a =>
            (a.1, -a.2))) y (deriv (fun t => φ i t y) 0))).2 0 :=
      HasFDerivAt.comp_hasDerivAt (l := fun v => (χ v).2)
        (l' := (ContinuousLinearMap.snd ℝ U M).comp (fderiv ℝ χ x)) 0
        (by rw [hxe]; exact (hb.analyticOn_symm x hx.2).differentiableAt.hasFDerivAt.snd) hd
    have e₂ : HasDerivAt (fun t => (χ (φ i t y)).2)
        (fderiv ℝ χ y (deriv (fun t => φ i t y) 0)).2 0 :=
      HasFDerivAt.comp_hasDerivAt (l := fun v => (χ v).2)
        (l' := (ContinuousLinearMap.snd ℝ U M).comp (fderiv ℝ χ y)) 0
        (by rw [h0]; exact (hb.analyticOn_symm y hy.2).differentiableAt.hasFDerivAt.snd) hd₂
    have hH₁ : ∀ᶠ t in 𝓝 (0 : ℝ), φ i t y ∈ H ∩ W :=
      Eventually.and (.of_forall fun t => hH i t y hy.1)
        (hd₂.continuousAt.preimage_mem_nhds
          (by rw [h0]; exact hb.isOpen_source.mem_nhds hy.2))
    have hH₂ : ∀ᶠ t in 𝓝 (0 : ℝ), (w'.reverse.map fun a => (a.1, -a.2)).foldr (fun q y =>
        φ q.1 q.2 y) (φ i t y) ∈ W :=
      hd.continuousAt.preimage_mem_nhds (by rw [hxe]; exact hb.isOpen_source.mem_nhds hx.2)
    refine (e₁.congr_of_eventuallyEq ((hH₁.and hH₂).mono fun t ⟨h1, h2⟩ => ?_)).unique e₂
    refine (hb.snd_eq _ h1 _ ⟨move_mem_of_forall hH h1.1 _, h2⟩ ?_).trans rfl
    have hb' : (w'.reverse.map fun a => (a.1, -a.2)) = (w.reverse.map fun a => (a.1, -a.2)).map
        (fun a => (j a.1, a.2)) := by
      simp [w', ← List.map_reverse, Function.comp_def]
    simp only [hb', List.foldr_map]
    have hinvF := move_invariant (φ := fun k => φ (j k)) (fun k => hH (j k)) hF h1.1
      (w.reverse.map fun a => (a.1, -a.2))
    simp only [List.foldr_map] at hinvF
    exact hinvF.symm
  have hPtop : P = ⊤ :=
    eq_top_iff.2 (hrate ▸ Submodule.span_le.2 (range_subset_iff.2 hP))
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨r, hr, hrv⟩ := (hPtop ▸ Submodule.mem_top : v.2 ∈ P)
  rw [show v = r + (v.1 - r.1, (0 : M)) from Prod.ext (by simp) (by simpa using hrv.symm)]
  exact add_mem hr (hU _)

end Slice

end Goldman.CompactErgodicity.Orbit

/-
Motions of the coordinates about the discs as maps of space.
-/
import Canon.Bridge.Proofs.Kirby.SlideHandlebody.Cylinder
import Canon.Lemmas.Kirby.SlideHandlebody.DiscPush

/-!
# Pushes in space

An isotopy of the coordinates about the discs, read through the tube of a window, gives a map of
space.  Off the part of the tube near the discs, and at the points of the coordinates that it
keeps far from the centre, it is an injective local diffeomorphism, and there it is what the push
across the discs of a handle does to the attaching region.

## Main definitions

* `Kirby.SlideHandlebody.SlideWindow.spacePush`, `Kirby.SlideHandlebody.SlideWindow.goodSet`.

## Main results

* `Kirby.SlideHandlebody.SlideWindow.contDiffAt_spacePush`, `injOn_spacePush`.
* `Kirby.SlideHandlebody.SlideWindow.push_of_mem`: the push across the discs.
-/

noncomputable section

open Set Function Filter Canon Canon.Skein.Slide Real
open scoped ContDiff Topology

namespace Kirby.SlideHandlebody

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The radius in its disc of a point of the coordinates. -/
def coordRadius (q : ℂ × ℝ) : ℝ := discRadius (q.1, q.2, 0)

/-- The radius is continuous. -/
theorem continuous_coordRadius : Continuous coordRadius :=
  (continuous_norm.comp continuous_fst).mul
    (continuous_const.add (continuous_snd.pow 2)).sqrt

/-- A point with positive radius is off `Z = 0`. -/
theorem ne_zero_of_coordRadius {q : ℂ × ℝ} (h : 0 < coordRadius q) : q.1 ≠ 0 := fun e => by
  simp [coordRadius, discRadius, e] at h

/-- The radius of the coordinates of a tube point is the norm of its disc coordinate. -/
theorem coordRadius_eq {q : ℂ × ℝ} : coordRadius q = ‖(cylParam q).2‖ := by
  have h1 : (cylParam q).2 = (‖q.1‖ : ℂ) * (1 + q.2 • Complex.I) := by
    apply Complex.ext <;> simp [cylParam]
  have h2 : ‖(1 : ℂ) + q.2 • Complex.I‖ = √(1 + q.2 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp
    ring
  rw [h1, norm_mul, Complex.norm_real, norm_norm, h2]
  rfl

namespace SlideWindow

variable {S : Set (EuclideanSpace ℝ (Fin 3))} {D : SlideData S} (C : SlideWindow D)
  (I : DiscIsotopy)

open Classical in
/-- The isotopy as a map of space. -/
def spacePush (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if h : ∃ q : ℂ × ℝ, q.1 ≠ 0 ∧ C.cyl q = p then C.cyl (I.toFun 1 h.choose) else p

/-- The coordinates at which the push is regular. -/
def goodCoords : Set (ℂ × ℝ) :=
  {q | 9 / 5 < coordRadius q ∧ 9 / 5 < coordRadius (I.toFun 1 q)}

/-- The points at which the push is regular, outside a radius `R`. -/
def goodSet (R : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (C.tube '' (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) R))ᶜ ∪ C.cyl '' goodCoords I

variable {I}

/-- A radius beyond the support. -/
theorem exists_radius : ∃ R : ℝ, 2 ≤ R ∧ ∀ q ∈ I.support, coordRadius q < R := by
  obtain ⟨R, hR⟩ := (I.isCompact_support.image continuous_coordRadius).bddAbove
  exact ⟨max 2 (R + 1), le_max_left _ _, fun q hq =>
    lt_of_lt_of_le (by linarith [hR (mem_image_of_mem coordRadius hq)]) (le_max_right _ _)⟩

/-- In the coordinates the map is the last stage of the isotopy. -/
theorem spacePush_cyl {q : ℂ × ℝ} (hq : q.1 ≠ 0) :
    C.spacePush I (C.cyl q) = C.cyl (I.toFun 1 q) := by
  classical
  have h : ∃ q' : ℂ × ℝ, q'.1 ≠ 0 ∧ C.cyl q' = C.cyl q := ⟨q, hq, rfl⟩
  rw [spacePush, dif_pos h, C.cyl_injective h.choose_spec.1 hq h.choose_spec.2]

/-- Off the coordinates nothing moves. -/
theorem spacePush_of_notMem {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ∀ q : ℂ × ℝ, q.1 ≠ 0 → C.cyl q ≠ p) : C.spacePush I p = p := by
  classical
  exact dif_neg fun ⟨q, hq, e⟩ => hp q hq e

/-- Points of the tube with disc coordinate of norm at most `R` lie in the compact piece. -/
theorem tube_mem_image {R : ℝ} {p : ℝ × ℂ} (h : ‖p.2‖ ≤ R) :
    C.tube p ∈ C.tube '' (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) R) := by
  refine ⟨(Int.fract p.1, p.2),
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, mem_closedBall_zero_iff.2 h⟩, ?_⟩
  have := (show Periodic (fun t => C.tube (t, p.2)) 1 from
    fun t => C.isSmoothTubeMap_tube.periodic t p.2).int_mul ⌊p.1⌋ (Int.fract p.1)
  simp only [mul_one, Int.fract_add_floor] at this
  exact this.symm

variable {R : ℝ} (hR : ∀ q ∈ I.support, coordRadius q < R)

include hR

/-- Outside the compact piece nothing moves. -/
theorem spacePush_of_notMem_image {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∉ C.tube '' (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) R)) :
    C.spacePush I p = p := by
  by_cases h : ∃ q : ℂ × ℝ, q.1 ≠ 0 ∧ C.cyl q = p
  · obtain ⟨q, hq, rfl⟩ := h
    rw [C.spacePush_cyl hq, I.eq_self 1 q fun hs => hp ?_]
    exact C.tube_mem_image (coordRadius_eq (q := q) ▸ (hR q hs).le)
  · push Not at h
    exact C.spacePush_of_notMem h

omit hR in
/-- The coordinates of good points are regular. -/
theorem goodCoords_ne_zero {q : ℂ × ℝ} (hq : q ∈ goodCoords I) :
    q.1 ≠ 0 ∧ (I.toFun 1 q).1 ≠ 0 :=
  ⟨ne_zero_of_coordRadius (by linarith [hq.1]), ne_zero_of_coordRadius (by linarith [hq.2])⟩

omit hR in
/-- The compact piece is compact. -/
theorem isCompact_piece :
    IsCompact (C.tube '' (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) R)) :=
  (isCompact_Icc.prod (isCompact_closedBall _ _)).image C.isSmoothTubeMap_tube.smooth.continuous

omit hR in
/-- Near a good coordinate the coordinates have a smooth inverse. -/
theorem exists_inverse {q : ℂ × ℝ} (hq : q ∈ goodCoords I) :
    C.cyl '' goodCoords I ∈ 𝓝 (C.cyl q) ∧ ∃ Q : E3 → ℂ × ℝ, ContDiffAt ℝ ∞ Q (C.cyl q) ∧
      Q (C.cyl q) = q ∧ (∀ᶠ p in 𝓝 (C.cyl q), C.cyl (Q p) = p) ∧
      Bijective (fderiv ℝ Q (C.cyl q)) := by
  have h0 := (goodCoords_ne_zero hq).1
  have hc := C.contDiffAt_cyl h0
  set e := (LinearEquiv.ofBijective (fderiv ℝ C.cyl q).toLinearMap
    (C.bijective_fderiv_cyl h0)).toContinuousLinearEquiv
  have hd : HasFDerivAt C.cyl (e : ℂ × ℝ →L[ℝ] E3) q :=
    (hc.differentiableAt (by simp)).hasFDerivAt.congr_fderiv (by ext <;> rfl)
  have hstrict := hc.hasStrictFDerivAt' hd (by simp)
  have hgood : IsOpen (goodCoords I) :=
    (isOpen_lt continuous_const continuous_coordRadius).inter (isOpen_lt continuous_const
      (continuous_coordRadius.comp
        ((I.contDiff.comp (contDiff_const.prodMk contDiff_id)).continuous)))
  refine ⟨by rw [← hstrict.map_nhds_eq_of_equiv]; exact image_mem_map (hgood.mem_nhds hq),
    hc.localInverse hd (by simp), hc.to_localInverse hd (by simp),
    hstrict.localInverse_apply_image, hstrict.eventually_right_inverse, ?_⟩
  have := hstrict.to_localInverse.hasFDerivAt.fderiv
  rw [show fderiv ℝ (hc.localInverse hd (by simp)) (C.cyl q) = _ from this]
  exact e.symm.bijective

omit hR in
/-- **The good points form an open set.** -/
theorem isOpen_goodSet : IsOpen (C.goodSet I R) := by
  refine C.isCompact_piece.isClosed.isOpen_compl.union ?_
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨q, hq, rfl⟩
  exact (C.exists_inverse hq).1

/-- **The push is smooth at good points, with bijective differential.** -/
theorem contDiffAt_spacePush {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ C.goodSet I R) :
    ContDiffAt ℝ ∞ (C.spacePush I) p ∧ Bijective (fderiv ℝ (C.spacePush I) p) := by
  rcases hp with hp | ⟨q, hq, rfl⟩
  · have hev : C.spacePush I =ᶠ[𝓝 p] id := by
      filter_upwards [C.isCompact_piece.isClosed.isOpen_compl.mem_nhds hp] with x hx
      exact C.spacePush_of_notMem_image hR hx
    refine ⟨contDiffAt_id.congr_of_eventuallyEq hev, ?_⟩
    rw [hev.fderiv_eq, fderiv_id]
    exact bijective_id
  · obtain ⟨-, Q, hQ, hQq, hQr, hQd⟩ := C.exists_inverse hq
    obtain ⟨h0, h1⟩ := goodCoords_ne_zero hq
    have hI : ContDiff ℝ ∞ (I.toFun 1) := I.contDiff.comp (contDiff_const.prodMk contDiff_id)
    have hI' : ContDiff ℝ ∞ (I.invFun 1) := I.contDiff_inv.comp (contDiff_const.prodMk contDiff_id)
    have hev : C.spacePush I =ᶠ[𝓝 (C.cyl q)] fun x => C.cyl (I.toFun 1 (Q x)) := by
      filter_upwards [hQr, (continuous_fst.continuousAt.comp hQ.continuousAt).eventually
        (isOpen_ne.mem_nhds (show (Prod.fst ∘ Q) (C.cyl q) ≠ (0 : ℂ) by
          simpa [hQq] using h0))] with x hx hx0
      conv_lhs => rw [← hx]
      exact C.spacePush_cyl hx0
    have hout : ContDiffAt ℝ ∞ C.cyl (I.toFun 1 (Q (C.cyl q))) := by
      rw [hQq]; exact C.contDiffAt_cyl h1
    have hin : ContDiffAt ℝ ∞ (I.toFun 1 ∘ Q) (C.cyl q) := hI.contDiffAt.comp (C.cyl q) hQ
    refine ⟨(ContDiffAt.comp (g := C.cyl) (C.cyl q) hout hin).congr_of_eventuallyEq hev, ?_⟩
    rw [hev.fderiv_eq, show (fun x => C.cyl (I.toFun 1 (Q x))) = C.cyl ∘ (I.toFun 1 ∘ Q) from rfl,
      fderiv_comp (C.cyl q) (hout.differentiableAt (by simp)) (hin.differentiableAt (by simp)),
      fderiv_comp (C.cyl q) (hI.differentiable (by simp) _) (hQ.differentiableAt (by simp))]
    simp only [comp_apply, hQq, ContinuousLinearMap.coe_comp]
    exact (C.bijective_fderiv_cyl h1).comp
      ((bijective_fderiv_of_inverse hI hI' (I.left_inv 1) (I.right_inv 1) q).comp hQd)

/-- **The push is injective on good points.** -/
theorem injOn_spacePush : InjOn (C.spacePush I) (C.goodSet I R) := by
  have key : ∀ {p : E3}, p ∉ C.tube '' (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) R) →
      ∀ {q}, q ∈ goodCoords I → p = C.cyl (I.toFun 1 q) → p = C.cyl q := fun {p} hp {q} hq e => by
    have hs : I.toFun 1 q ∉ I.support := fun hs =>
      hp (e ▸ C.tube_mem_image (coordRadius_eq (q := I.toFun 1 q) ▸ (hR _ hs).le))
    have hfix := I.eq_self 1 _ hs
    have : I.toFun 1 q = q := by
      have h := congrArg (I.invFun 1) hfix
      rwa [I.left_inv, I.left_inv] at h
    rwa [this] at e
  rintro p (hp | ⟨q, hq, rfl⟩) p' (hp' | ⟨q', hq', rfl⟩) e
  · rwa [C.spacePush_of_notMem_image hR hp, C.spacePush_of_notMem_image hR hp'] at e
  · rw [C.spacePush_of_notMem_image hR hp, C.spacePush_cyl (goodCoords_ne_zero hq').1] at e
    exact key hp hq' e
  · rw [C.spacePush_of_notMem_image hR hp', C.spacePush_cyl (goodCoords_ne_zero hq).1] at e
    exact (key hp' hq e.symm).symm
  · rw [C.spacePush_cyl (goodCoords_ne_zero hq).1, C.spacePush_cyl (goodCoords_ne_zero hq').1]
      at e
    have h := congrArg (I.invFun 1)
      (C.cyl_injective (goodCoords_ne_zero hq).2 (goodCoords_ne_zero hq').2 e)
    rw [I.left_inv, I.left_inv] at h
    rw [h]

/-- **The push across the discs.** At a good point of the tube outside the solid torus of radius
`6/5` the map is the trace on the attaching region of the push across the discs. -/
theorem push_of_mem {τ : ℝ} {z : ℂ} (hz : 6 / 5 < ‖z‖)
    (hp : C.tube (τ, z) ∈ C.goodSet I R) :
    ∃ (τ' : ℝ) (z' : ℂ), 6 / 5 < ‖z'‖ ∧ C.spacePush I (C.tube (τ, z)) = C.tube (τ', z') ∧
      I.push (Complex.exp ((2 * π * τ : ℝ) * Complex.I), z) =
        (Complex.exp ((2 * π * τ' : ℝ) * Complex.I), z') := by
  set a := Complex.exp ((2 * π * τ : ℝ) * Complex.I) with ha
  have hna : ‖a‖ = 1 := by rw [ha, Complex.norm_exp_ofReal_mul_I]
  rcases le_or_gt z.re 0 with hre | hre
  · have hno : ∀ q : ℂ × ℝ, q.1 ≠ 0 → C.cyl q ≠ C.tube (τ, z) := fun q hq e => by
      obtain ⟨h, -⟩ := C.isSmoothTubeMap_tube.eq_imp _ _ e
      have hpos : 0 < (cylParam q).2.re := norm_pos_iff.2 hq
      rw [h] at hpos
      exact absurd hpos (not_lt.2 hre)
    exact ⟨τ, z, hz, C.spacePush_of_notMem hno,
      I.push_of_notMem fun hs => absurd hs.1 (not_lt.2 hre)⟩
  · set q := tubeParam (τ, z) with hqdef
    have hq : q = (z.re • a, z.im / z.re) := rfl
    have hq0 : q.1 ≠ 0 := smul_ne_zero hre.ne' (norm_ne_zero_iff.1 (by rw [hna]; norm_num))
    have hcy : C.cyl q = C.tube (τ, z) := C.cyl_tubeParam (p := (τ, z)) hre
    have hrad : coordRadius q = ‖z‖ := by
      obtain ⟨k, hk⟩ := cylParam_tubeParam (p := (τ, z)) hre
      rw [coordRadius_eq, hqdef, hk]
    have hgood : 21 / 20 ≤ coordRadius (I.toFun 1 q) ∧ 6 / 5 < coordRadius (I.toFun 1 q) := by
      rcases hp with hp | ⟨q', hq', e⟩
      · have : I.toFun 1 q = q := I.eq_self 1 q fun hs => hp
          (hcy ▸ C.tube_mem_image (coordRadius_eq (q := q) ▸ (hR q hs).le))
        rw [this, hrad]
        exact ⟨by linarith, hz⟩
      · rw [← C.cyl_injective (goodCoords_ne_zero hq').1 hq0 (e.trans hcy.symm)]
        exact ⟨by linarith [hq'.2], by linarith [hq'.2]⟩
    obtain ⟨hre', hn1, hn2, hZ, hu⟩ := I.push_of_norm_fst_eq_one (q := (a, z)) hre hna
      (by linarith) (show I.toFun 1 (z.re • a, z.im / z.re) =
        ((I.toFun 1 q).1, (I.toFun 1 q).2) by rw [← hq]) hgood.1
    set a' := (I.push (a, z)).1
    set z' := (I.push (a, z)).2
    have hexp : Complex.exp ((2 * π * (Complex.arg a' / (2 * π)) : ℝ) * Complex.I) = a' := by
      rw [show 2 * π * (Complex.arg a' / (2 * π)) = Complex.arg a' by field_simp]
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I a', hn1, Complex.ofReal_one, one_mul]
    refine ⟨Complex.arg a' / (2 * π), z', hn2.symm ▸ hgood.2, ?_, by rw [hexp]⟩
    rw [← hcy, C.spacePush_cyl hq0,
      ← C.cyl_tubeParam (p := (Complex.arg a' / (2 * π), z')) hre']
    simp only [tubeParam, hexp, a', z', hZ, hu]

end SlideWindow

end Kirby.SlideHandlebody

end

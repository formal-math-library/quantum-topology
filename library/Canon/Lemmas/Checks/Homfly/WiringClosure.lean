/-
The closure of a braid by the wiring of the square into the annulus.
-/
import Canon.Homfly.AnnulusClosureMap
import Canon.Lemmas.Braid.ClosedBraid.PathLoop
import Canon.Lemmas.Homfly.Annulus.MulClosure
import Canon.Lemmas.Homfly.CrossingClosure

/-!
# The closure of a braid is its closure by the wiring

On the page (aiston-morton-idempotents-hecke p. 5, morton-manchon-geometrical-relations-plethysms
p. 5) the closure of a tangle of the square is formed by a wiring: the square is placed in the
annulus, and `n` arcs lead around the annulus from the lower points to the upper ones. The library
has this picture as `Homfly.NTangle.IsClosure`, whereas `Homfly.Annulus.braidClosure` winds the
strands of a braid around the core and `Homfly.Annulus.closure` extends this to the Hecke algebra.

Here the two are shown to agree. The geometric braid of a word, drawn over the square, is a braid
among the tangles, it has a closure by the wiring, and the class of this closure in the skein is
the closure of the braid. The wiring runs the strands clockwise with the first one innermost, so the
annulus is turned over in between, by the map that exchanges its two boundary circles.

## Main results

* `Checks.WiringClosure.isBraid_drawnBraid`: the drawn braid is a braid among the tangles.
* `Checks.WiringClosure.exists_isClosure`: for `Homfly.Annulus.braidClosure`.
* `Checks.WiringClosure.exists_isClosure_closure`: for `Homfly.Annulus.closure`.
-/

noncomputable section

namespace Checks.WiringClosure

open Set Metric Homfly Braid Braid.ClosedBraid Manifold
open Homfly.Annulus (region radialHalf)
open scoped ContDiff

/-- The map of the thickened annulus `1 < r < 2` onto the thickened annulus `1 < r < 3` that
exchanges the two boundary circles: it keeps heights and takes the point at the distance `r` from
the axis and the angle `θ` to the one at the distance `5 - 2 r` and the angle `π - θ`. -/
def turnOver (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-((5 / ‖shadow p‖ - 2) * p 0), (5 / ‖shadow p‖ - 2) * p 1, p 2]

/-- In cylindrical coordinates the map is `(r, θ, z) ↦ (5 - 2 r, π - θ, z)`. -/
theorem turnOver_cyl {r : ℝ} (hr : 0 < r) (z θ : ℝ) :
    turnOver (cyl (r, z) θ) = cyl (5 - 2 * r, z) (Real.pi - θ) := by
  have hn : ‖shadow (cyl (r, z) θ)‖ = r := by
    rw [Annulus.norm_shadow, Real.sqrt_eq_iff_mul_self_eq (by positivity) hr.le]
    simp [cyl]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  rw [turnOver, hn]
  ext i
  fin_cases i <;> simp [cyl, Real.cos_pi_sub, Real.sin_pi_sub] <;> field_simp

/-- The linear part of the map: a stretching and a reflection. -/
def mirror : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => !₂[4 * q 0, -4 * q 1, q 2]
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c q => by
        ext i
        fin_cases i <;> simp <;> ring }

/-- Off the axis the map is a radial map followed by a linear one. -/
theorem turnOver_eq {p : EuclideanSpace ℝ (Fin 3)} (hp : shadow p ≠ 0) :
    turnOver p = mirror (radialHalf (-(5 / 2)) p) := by
  have hr : ‖shadow p‖ ≠ 0 := by simpa using hp
  rw [Annulus.radialHalf_eq _ hp, ← Annulus.norm_shadow, turnOver]
  ext i
  fin_cases i <;> simp [mirror] <;> field_simp <;> ring

/-- Near a point off the axis the map is a radial map followed by a linear one. -/
theorem turnOver_eventuallyEq {p : EuclideanSpace ℝ (Fin 3)} (hp : shadow p ≠ 0) :
    turnOver =ᶠ[nhds p] fun q => mirror (radialHalf (-(5 / 2)) q) := by
  have hc : Continuous shadow := by
    have : shadow = fun p => ((p 0 : ℝ) : ℂ) + ((p 1 : ℝ) : ℂ) * Complex.I := by
      funext p
      apply Complex.ext <;> simp [shadow]
    rw [this]
    fun_prop
  filter_upwards [(isOpen_ne_fun hc continuous_const).mem_nhds hp] with q hq
  exact turnOver_eq hq

/-- The map takes the distance `r` from the axis to `5 - 2 r`. -/
theorem norm_shadow_turnOver {p : EuclideanSpace ℝ (Fin 3)} (h1 : 1 < ‖shadow p‖)
    (h2 : ‖shadow p‖ < 2) : ‖shadow (turnOver p)‖ = 5 - 2 * ‖shadow p‖ := by
  have hr : 0 < ‖shadow p‖ := by linarith
  have hn : ‖shadow p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [Annulus.norm_shadow, Real.sq_sqrt (by positivity)]
  rw [Annulus.norm_shadow (turnOver p), Real.sqrt_eq_iff_mul_self_eq (by positivity) (by linarith)]
  simp only [turnOver]
  simp
  generalize ‖shadow p‖ = r at *
  have e : 5 - 2 * r = (5 / r - 2) * r := by field_simp
  rw [e]
  linear_combination -(5 / r - 2) ^ 2 * hn

/-- The interior of the annulus of the wiring is `1 < r < 3`. -/
theorem mem_thickening_annulus {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ thickening annulus ↔ 1 < ‖shadow p‖ ∧ ‖shadow p‖ < 3 := by
  show shadow p ∈ interior annulus ↔ _
  rw [annulus, Knot.PlaneCurve.interior_annulus one_pos three_pos]
  simp [and_comm]

/-- The map is an orientation-preserving embedding of the one thickened annulus into the other. -/
theorem isEmbeddingFamily_turnOver :
    IsEmbeddingFamily (fun _ => region) annulus fun _ : Fin 1 => turnOver := by
  have hne : ∀ p ∈ thickening region, shadow p ≠ 0 := fun p hp =>
    norm_pos_iff.1 (by linarith [(Annulus.mem_thickening_region.1 hp).1])
  refine ⟨fun _ p hp => ?_, fun _ p hp => ?_, fun i j p hp q hq h => ⟨Subsingleton.elim _ _, ?_⟩,
    fun _ p hp => ?_⟩
  · exact ((mirror.contDiff.contDiffAt.comp p (Annulus.contDiffAt_radialHalf _ (hne p hp))
      ).congr_of_eventuallyEq (turnOver_eventuallyEq (hne p hp))).contDiffWithinAt
  · obtain ⟨D, hD, hDu⟩ := Annulus.exists_hasFDerivAt_radialHalf (-(5 / 2)) (hne p hp)
    have hT : HasFDerivAt turnOver (mirror.comp D) p :=
      (mirror.hasFDerivAt.comp p hD).congr_of_eventuallyEq (turnOver_eventuallyEq (hne p hp))
    have hr : 0 < ‖shadow p‖ := norm_pos_iff.2 (hne p hp)
    have h2 := (Annulus.mem_thickening_region.1 hp).2
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, hT.fderiv,
      Module.Basis.det_apply, Matrix.det_fin_three]
    simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, ContinuousLinearMap.comp_apply, hDu, mirror]
    simp
    have hn : ‖shadow p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
      rw [Annulus.norm_shadow, Real.sq_sqrt (by positivity)]
    generalize ‖shadow p‖ = r at *
    have hk : 2⁻¹ + -(5 / 2) / (2 * r) < 0 := by
      have : 1 / 2 < 5 / 2 / (2 * r) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith
      rw [neg_div]
      linarith
    have ha : -(5 / 2) / (2 * r ^ 3) * (p 0 ^ 2 + p 1 ^ 2) = 2⁻¹ + -(5 / 2) / (2 * r) - 2⁻¹ := by
      rw [← hn]
      field_simp
      ring
    generalize 2⁻¹ + -(5 / 2) / (2 * r) = k at *
    generalize -(5 / 2) / (2 * r ^ 3) = a at *
    have e : 4 * (k - a * p 0 * p 0) * (4 * (k - a * p 1 * p 1)) -
        4 * (a * p 1 * p 0) * (4 * (a * p 0 * p 1)) = 8 * k := by
      linear_combination -16 * k * ha
    linarith
  · have hp' := Annulus.mem_thickening_region.1 hp
    have hq' := Annulus.mem_thickening_region.1 hq
    have hn := congrArg (fun y => ‖shadow y‖) h
    simp only [norm_shadow_turnOver hp'.1 hp'.2, norm_shadow_turnOver hq'.1 hq'.2] at hn
    have hpq : ‖shadow p‖ = ‖shadow q‖ := by linarith
    have hk : 5 / ‖shadow q‖ - 2 ≠ 0 := by
      have : 0 < ‖shadow q‖ := by linarith [hq'.1]
      have : 2 < 5 / ‖shadow q‖ := by rw [lt_div_iff₀ this]; linarith [hq'.2]
      linarith
    have e0 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h
    have e1 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) h
    have e2 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h
    simp only [turnOver, hpq] at e0 e1 e2
    ext i
    fin_cases i
    · simpa [hk] using e0
    · simpa [hk] using e1
    · simpa using e2
  · have hp' := Annulus.mem_thickening_region.1 hp
    rw [mem_thickening_annulus, norm_shadow_turnOver hp'.1 hp'.2]
    constructor <;> linarith [hp'.1, hp'.2]

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The strand that starts at the marked point number `k` of the upper side in the geometric braid
of a word, drawn over the square: the braid is seen from above, its depth runs down the square. -/
def drawnStrand (k : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 + (strand w k (w.length * t)).re, 1 - t, -(strand w k (w.length * t)).im]

/-- A drawn strand is smooth. -/
theorem contDiff_drawnStrand (k : Fin n) : ContDiff ℝ ∞ (drawnStrand w k) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => strand w k (w.length * t) :=
    (contDiff_strand w k).comp (contDiff_const.mul contDiff_id)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.add (Complex.reCLM.contDiff.comp h)
  · exact contDiff_const.sub contDiff_id
  · exact (Complex.imCLM.contDiff.comp h).neg

/-- A drawn strand runs down the square at constant speed. -/
theorem deriv_drawnStrand_one (k : Fin n) (t : ℝ) : deriv (drawnStrand w k) t 1 = -1 := by
  have h := (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
    (((contDiff_drawnStrand w k).differentiable (by simp)).differentiableAt.hasDerivAt (x := t))
  refine h.unique ?_
  simpa [Function.comp_def, drawnStrand] using (hasDerivAt_id' t).const_sub 1

/-- The drawn braid is a framed tangle over the square. -/
theorem isSurfaceTangle_drawnStrand : IsSurfaceTangle (PlanarAlgebra.standardBox n) (squareTop n)
    (squareBottom n) ⟨n, 0, fun k => (drawnStrand w k, fun _ => vertical), Fin.elim0⟩ := by
  refine ⟨fun i => ⟨contDiff_drawnStrand w i, contDiff_const, fun t _ =>
      ⟨fun h => ?_, fun b h => ?_⟩⟩, fun j => j.elim0, fun i i' t ht t' ht' h => ?_,
    fun j => j.elim0, fun _ j => j.elim0, fun i t ht => ?_, fun j => j.elim0, ?_, ?_,
    fun _ => ⟨rfl, rfl⟩⟩
  · have h1 := deriv_drawnStrand_one w i t
    change deriv (drawnStrand w i) t = 0 at h
    simp [h] at h1
  · have h1 := deriv_drawnStrand_one w i t
    have e1 := congrArg (fun p => p 1) h
    have e2 := congrArg (fun p => p 2) h
    simp [vertical, h1] at e1 e2
    simp [e1] at e2
  · have e0 := congrArg (fun p => p 0) h
    have e1 := congrArg (fun p => p 1) h
    have e2 := congrArg (fun p => p 2) h
    simp [drawnStrand] at e0 e1 e2
    subst e1
    exact ⟨strand_injective w _ (Complex.ext e0 e2), rfl⟩
  · show shadow (drawnStrand w i t) ∈ interior (PlanarAlgebra.standardBox n)
    rw [PlanarAlgebra.standardBox_eq, Complex.interior_reProdIm, interior_Icc, interior_Icc]
    have hm := strand_re_mem w i (w.length * t)
    refine ⟨?_, ?_⟩ <;> simp [shadow, drawnStrand] <;> constructor <;>
      linarith [ht.1, ht.2, hm.1, hm.2]
  · rw [squareTop, ← range_comp]
    refine congrArg range (funext fun i => ?_)
    ext k
    fin_cases k <;> simp [drawnStrand, onPlane, add_comm]
  · rw [squareBottom, ← range_comp]
    refine (congrArg range (funext fun i => ?_)).trans ((strandPerm w).surjective.range_comp _)
    ext k
    fin_cases k <;> simp [drawnStrand, onPlane, strand_length, add_comm]

/-- The geometric braid of a word, drawn over the square with the blackboard parallel. -/
def drawnBraid : NTangle n :=
  ⟨_, isSurfaceTangle_drawnStrand w⟩

/-- It is a braid among the oriented tangles of the square. -/
theorem isBraid_drawnBraid : (drawnBraid w).IsBraid :=
  ⟨rfl, fun i => ⟨fun s _ t _ hst => by simpa [drawnBraid, drawnStrand] using hst,
    fun t _ => ⟨1, 0, one_pos, by
      show vertical = (1 : ℝ) • vertical + (0 : ℝ) • deriv (drawnStrand w i) t
      simp⟩⟩⟩

/-- The radii of the loop that runs through the braid of the word in the first half of a turn. -/
def halfR : Fin n → ℝ → ℝ :=
  pathLoopR (strandPerm w) (strand w) (2 * w.length)

/-- The heights of the loop that runs through the braid of the word in the first half of a turn. -/
def halfZ : Fin n → ℝ → ℝ :=
  pathLoopZ (strandPerm w) (strand w) (2 * w.length)

/-- The strands of the word reach their ends within half of the depth of a turn. -/
theorem isBraidPath_half : IsBraidPath (strandPerm w) (strand w) (2 * w.length) :=
  isBraidPath_strand w (by linarith [Nat.cast_nonneg (α := ℝ) w.length])

/-- The radii lie between `1` and `n`. -/
theorem halfR_mem (k : Fin n) (θ : ℝ) : 1 ≤ halfR w k θ ∧ halfR w k θ ≤ n := by
  have h := strand_re_mem w ((strandPerm w ^ turns θ) k)
    (2 * w.length * ((θ - turns θ * (2 * Real.pi)) / (2 * Real.pi)))
  constructor
  · show 1 ≤ (n : ℝ) - _
    linarith [h.2]
  · show (n : ℝ) - _ ≤ n
    linarith [h.1]

/-- The loop of the closed braid is homotopic to the loop that runs twice as fast and then rests. -/
theorem confHomotopic_half : ConfHomotopic (strandPerm w) (fun k θ => (strandPos w k θ).1)
    (fun k θ => (strandPos w k θ).2) (halfR w) (halfZ w) := by
  rcases w with _ | ⟨a, w⟩
  · exact confHomotopic_strandPos_pathLoop [] (Λ := 1) (by simp) one_pos
  · refine confHomotopic_strandPos_pathLoop _ ?_ ?_
    · linarith [Nat.cast_nonneg (α := ℝ) (a :: w).length]
    · have : (0 : ℝ) < (a :: w).length := by
        rw [List.length_cons]
        positivity
      linarith

/-- The radii of the same loop, moved by an increasing function so that the squashed radii are
those of the square bent into the annulus. -/
def bentR (k : Fin n) (θ : ℝ) : ℝ :=
  halfR w k θ / (n + 1 - halfR w k θ)

/-- In the annulus that is turned over, the radius is that of the bent square. -/
theorem squash_bentR (k : Fin n) (θ : ℝ) :
    5 - 2 * AnnulusLoop.squash (bentR w k θ) = closureRadius n (n + 1 - halfR w k θ) := by
  have h := halfR_mem w k θ
  have h1 : (n : ℝ) + 1 - halfR w k θ ≠ 0 := by linarith
  have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h3 : 1 + bentR w k θ = (n + 1) / (n + 1 - halfR w k θ) := by
    rw [bentR]
    field_simp
    ring
  rw [AnnulusLoop.squash, h3, bentR, closureRadius]
  field_simp
  ring

/-- The moved loop is homotopic to the first one, as the order of the radii is the same. -/
theorem confHomotopic_bent :
    ConfHomotopic (strandPerm w) (halfR w) (halfZ w) (bentR w) (halfZ w) := by
  have hc := (confHomotopic_half w).isConfLoop_right
  have hm := halfR_mem w
  refine .of_pattern hc (fun k => (hc.contDiff_r k).div (contDiff_const.sub (hc.contDiff_r k))
    fun θ => by linarith [hm k θ]) hc.contDiff_z
    (fun k θ => div_pos (by linarith [hm k θ]) (by linarith [hm k θ]))
    (fun k θ => by rw [bentR, bentR, hc.shift_r]) hc.shift_z fun θ a b hab => ?_
  rcases hc.ne_or_ne θ hab with h | h
  · refine Or.inl ?_
    have ha := hm a θ
    have hb := hm b θ
    have e : bentR w a θ - bentR w b θ = (n + 1) / ((n + 1 - halfR w a θ) *
        (n + 1 - halfR w b θ)) * (halfR w a θ - halfR w b θ) := by
      have h1 : (n : ℝ) + 1 - halfR w a θ ≠ 0 := by linarith
      have h2 : (n : ℝ) + 1 - halfR w b θ ≠ 0 := by linarith
      rw [bentR, bentR]
      field_simp
      ring
    have hp : 0 < ((n : ℝ) + 1) / ((n + 1 - halfR w a θ) * (n + 1 - halfR w b θ)) :=
      div_pos (by positivity) (mul_pos (by linarith) (by linarith))
    rw [e]
    have := mul_self_pos.2 (sub_ne_zero.2 h)
    nlinarith
  · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 h))

/-- The moved loop is a loop of configurations. -/
theorem isConfLoop_bent : IsConfLoop (strandPerm w) (bentR w) (halfZ w) :=
  (confHomotopic_bent w).isConfLoop_right

/-- The closed braid of the word along the bent loop, a link over the annulus `1 ≤ r ≤ 2`. -/
def bentLink : ClosedLink region :=
  ⟨_, AnnulusLoop.isSurfaceTangle_curves AnnulusLoop.mem_interior_region_of (isConfLoop_bent w)
    (existsUnique_sameCycle_cycleMin (strandPerm w))⟩

/-- In the skein it is the closure of the braid of the word. -/
theorem mk_bentLink {R : Type*} [CommRing R] (x v : Rˣ) (z : R) :
    ClosedSkein.mk x v z (bentLink w) =
      Annulus.braidClosure x v z (BraidGroup.mk n (FreeGroup.mk w)) := by
  refine Annulus.mk_eq_braidClosure x v z ?_
  rw [AnnulusLoop.braidClass_mk]
  show AnnulusLoop.loopClass AnnulusLoop.mem_interior_region_of (isConfLoop_bent w) = _
  exact AnnulusLoop.loopClass_eq_of_confHomotopic
    ((confHomotopic_half w).trans (confHomotopic_bent w)).symm (isConfLoop_bent w)
    (isConfLoop_strandPos w)

/-- The differential of the map keeps the vertical vector. -/
theorem fderiv_turnOver_vertical {p : EuclideanSpace ℝ (Fin 3)} (hp : shadow p ≠ 0) :
    fderiv ℝ turnOver p vertical = vertical := by
  obtain ⟨D, hD, hDu⟩ := Annulus.exists_hasFDerivAt_radialHalf (-(5 / 2)) hp
  rw [((mirror.hasFDerivAt.comp p hD).congr_of_eventuallyEq (turnOver_eventuallyEq hp)).fderiv,
    ContinuousLinearMap.comp_apply, hDu]
  ext i
  fin_cases i <;> simp [mirror, vertical]

/-- The strand of the closed braid after the annulus has been turned over. -/
def woundStrand (k : Fin n) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  cyl (closureRadius n (n + 1 - halfR w k θ), halfZ w k θ) (Real.pi - θ)

/-- It is the image of the strand of the closed braid. -/
theorem turnOver_squashPos (k : Fin n) (θ : ℝ) :
    turnOver (cyl (AnnulusLoop.squashPos (bentR w) (halfZ w) k θ) θ) = woundStrand w k θ := by
  rw [AnnulusLoop.squashPos, turnOver_cyl (zero_lt_one.trans
    (AnnulusLoop.one_lt_squash ((isConfLoop_bent w).pos k θ))), squash_bentR]
  rfl

/-- A wound strand is smooth. -/
theorem contDiff_woundStrand (k : Fin n) : ContDiff ℝ ∞ (woundStrand w k) := by
  have hc := (confHomotopic_half w).isConfLoop_right
  have h := hc.contDiff_r k
  refine contDiff_cyl (ContDiff.prodMk ?_ (hc.contDiff_z k)) (contDiff_const.sub contDiff_id)
  unfold closureRadius
  fun_prop

/-- After full turns a wound strand goes on as the strand of the slot that it has reached. -/
theorem woundStrand_add_int_mul_two_pi (k : Fin n) (m : ℤ) (θ : ℝ) :
    woundStrand w k (θ + m * (2 * Real.pi)) = woundStrand w ((strandPerm w ^ m) k) θ := by
  have hc := (confHomotopic_half w).isConfLoop_right
  have e : Real.pi - (θ + m * (2 * Real.pi)) = Real.pi - θ - m * (2 * Real.pi) := by ring
  rw [woundStrand, woundStrand, hc.shift_r_int, hc.shift_z_int, e]
  ext i
  fin_cases i <;> simp [cyl, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

/-- The closed braid over the annulus `1 ≤ r ≤ 3`, after the annulus has been turned over. -/
def wiredLink : ClosedLink annulus :=
  isEmbeddingFamily_turnOver.push fun _ => bentLink w

/-- The framed points of the link are those of the wound strands. -/
theorem points_wiredLink : (wiredLink w).1.points =
    ⋃ k, framedPointsOn (woundStrand w k) (fun _ => vertical) univ := by
  have hc := isConfLoop_bent w
  have hm : ∀ k t, cyl (AnnulusLoop.squashPos (bentR w) (halfZ w) k t) t ∈
      Homfly.thickening region := fun k t =>
    AnnulusLoop.cyl_mem_thickening AnnulusLoop.mem_interior_region_of
      (AnnulusLoop.one_lt_squash (hc.pos k t)) (AnnulusLoop.squash_lt_two (hc.pos k t)) t
  refine (isEmbeddingFamily_turnOver.points_pushUnion fun _ => (bentLink w).2).trans ?_
  rw [iUnion_const]
  refine (congrArg _ (AnnulusLoop.points_curves hc
    (existsUnique_sameCycle_cycleMin (strandPerm w)))).trans ?_
  rw [AnnulusLoop.loopPoints, image_iUnion]
  refine iUnion_congr fun k => ?_
  rw [← isEmbeddingFamily_turnOver.framedPointsOn_comp 0
    (γ := fun θ => cyl (AnnulusLoop.squashPos (bentR w) (halfZ w) k θ) θ)
    ((contDiff_cyl (AnnulusLoop.contDiff_squashPos hc k) contDiff_id).differentiable (by simp))
    (hm k)]
  simp only [turnOver_squashPos]
  congr 1
  funext t
  exact fderiv_turnOver_vertical (norm_pos_iff.1
    (by linarith [(Annulus.mem_thickening_region.1 (hm k t)).1]))

/-- Smooth curves that agree on a closed interval have the same framed points over it. -/
theorem framedPointsOn_congr {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Differentiable ℝ γ)
    (hδ : Differentiable ℝ δ) (f : ℝ → EuclideanSpace ℝ (Fin 3)) {a b : ℝ} (hab : a < b)
    (h : EqOn γ δ (Icc a b)) :
    framedPointsOn γ f (Icc a b) = framedPointsOn δ f (Icc a b) := by
  have hd : ∀ t ∈ Icc a b, deriv γ t = deriv δ t := fun t ht => by
    have hu := uniqueDiffOn_Icc hab t ht
    rw [← (hγ t).derivWithin hu, ← (hδ t).derivWithin hu, derivWithin_congr h (h ht)]
  ext q
  constructor <;> rintro ⟨t, ht, c, e, d, hc, he, rfl⟩ <;>
    exact ⟨t, ht, c, e, d, hc, he, by rw [h ht, hd t ht]⟩

/-- Framed points with vertical parallel after an increasing affine change of the parameter. -/
theorem framedPointsOn_comp_affine {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {c : ℝ} (hc : 0 < c)
    (d : ℝ) (S : Set ℝ) :
    framedPointsOn (fun t => γ (c * t + d)) (fun _ => vertical) S =
      framedPointsOn γ (fun _ => vertical) ((fun t => c * t + d) '' S) := by
  have hd : ∀ t, deriv (fun t => γ (c * t + d)) t = c • deriv γ (c * t + d) := fun t => by
    rw [deriv_comp_mul_left c (fun s => γ (s + d)), deriv_comp_add_const]
  ext q
  constructor
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, a * c, e, b * c, mul_pos ha hc, he, by rw [hd, smul_smul, smul_smul]⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, a, e, b, ha, he, rfl⟩
    exact ⟨t, ht, a / c, e, b / c, div_pos ha hc, he, by
      rw [hd, smul_smul, smul_smul, div_mul_cancel₀ _ hc.ne', div_mul_cancel₀ _ hc.ne']⟩

/-- The framed points of all wound strands over the whole line are those over one turn. -/
theorem iUnion_woundStrand : ⋃ k, framedPointsOn (woundStrand w k) (fun _ => vertical) univ =
    ⋃ k, (framedPointsOn (woundStrand w k) (fun _ => vertical) (Icc 0 Real.pi) ∪
      framedPointsOn (woundStrand w k) (fun _ => vertical) (Icc Real.pi (2 * Real.pi))) := by
  refine Subset.antisymm (iUnion_subset fun k => ?_) (iUnion_mono fun k => ?_)
  · rintro q ⟨θ, -, a, e, b, ha, he, rfl⟩
    obtain ⟨m, θ₀, h0, rfl⟩ := exists_int_mul_add_mem_Ico θ
    have hd : deriv (woundStrand w k) (θ₀ + m * (2 * Real.pi)) =
        deriv (woundStrand w ((strandPerm w ^ m) k)) θ₀ := by
      rw [← deriv_comp_add_const]
      simp only [woundStrand_add_int_mul_two_pi]
    rw [woundStrand_add_int_mul_two_pi, hd]
    refine mem_iUnion.2 ⟨(strandPerm w ^ m) k, ?_⟩
    rcases le_total θ₀ Real.pi with h | h
    · exact Or.inl ⟨θ₀, ⟨h0.1, h⟩, a, e, b, ha, he, rfl⟩
    · exact Or.inr ⟨θ₀, ⟨h, h0.2.le⟩, a, e, b, ha, he, rfl⟩
  · rintro q (⟨θ, -, h⟩ | ⟨θ, -, h⟩) <;> exact ⟨θ, mem_univ _, h⟩

/-- In the first half of a turn a wound strand is a strand of the drawn braid, bent into the
annulus. -/
theorem framedPointsOn_first_half (k : Fin n) :
    framedPointsOn (woundStrand w k) (fun _ => vertical) (Icc 0 Real.pi) =
      framedPointsOn (fun t => placeInAnnulus n (drawnStrand w k t)) (fun _ => vertical)
        (Icc 0 1) := by
  have hi := image_affine_Icc' Real.pi_pos 0 0 1
  rw [mul_zero, zero_add, mul_one, add_zero] at hi
  rw [← hi, ← framedPointsOn_comp_affine Real.pi_pos]
  refine framedPointsOn_congr (((contDiff_woundStrand w k).differentiable (by simp)).comp
    (by fun_prop)) (fun t => (CrossingClosure.differentiableAt_place n _).comp t
      ((contDiff_drawnStrand w k).differentiable (by simp) t)) _ one_pos fun t ht => ?_
  have hθ : Real.pi * t + 0 ∈ Icc 0 (2 * Real.pi) := by
    constructor <;> nlinarith [Real.pi_pos, ht.1, ht.2]
  have e : 2 * (w.length : ℝ) * ((Real.pi * t + 0) / (2 * Real.pi)) = w.length * t := by
    field_simp
    ring
  have hr : halfR w k (Real.pi * t + 0) = n - (strand w k (w.length * t)).re := by
    rw [halfR, pathLoopR_of_mem_Icc (isBraidPath_half w) k hθ, e]
  have hz : halfZ w k (Real.pi * t + 0) = -(strand w k (w.length * t)).im := by
    rw [halfZ, pathLoopZ_of_mem_Icc (isBraidPath_half w) k hθ, e]
  have e1 : (n : ℝ) + 1 - (n - (strand w k (w.length * t)).re) =
      1 + (strand w k (w.length * t)).re := by ring
  have e2 : Real.pi - (Real.pi * t + 0) = Real.pi * (1 - t) := by ring
  show woundStrand w k (Real.pi * t + 0) = placeInAnnulus n (drawnStrand w k t)
  rw [woundStrand, hr, hz, e1, e2]
  ext i
  fin_cases i <;> simp [cyl, placeInAnnulus, drawnStrand]

/-- In the second half of a turn a wound strand is the closing arc of the point where it ends. -/
theorem framedPointsOn_second_half (k : Fin n) :
    framedPointsOn (woundStrand w k) (fun _ => vertical) (Icc Real.pi (2 * Real.pi)) =
      framedPointsOn (closingArc n (strandPerm w k)) (fun _ => vertical) (Icc 0 1) := by
  have hi := image_affine_Icc' Real.pi_pos Real.pi 0 1
  rw [mul_zero, zero_add, mul_one, ← two_mul] at hi
  have hcl : Differentiable ℝ (closingArc n (strandPerm w k)) := by
    refine differentiable_euclidean.2 fun i => ?_
    fin_cases i <;> simp [closingArc] <;> fun_prop
  rw [← hi, ← framedPointsOn_comp_affine Real.pi_pos]
  refine framedPointsOn_congr (((contDiff_woundStrand w k).differentiable (by simp)).comp
    (by fun_prop)) hcl _ one_pos fun t ht => ?_
  have hθ : Real.pi * t + Real.pi ∈ Icc 0 (2 * Real.pi) := by
    constructor <;> nlinarith [Real.pi_pos, ht.1, ht.2]
  have hd : (w.length : ℝ) ≤
      2 * (w.length : ℝ) * ((Real.pi * t + Real.pi) / (2 * Real.pi)) := by
    have e : 2 * (w.length : ℝ) * ((Real.pi * t + Real.pi) / (2 * Real.pi)) =
        w.length * t + w.length := by
      field_simp
    rw [e]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) w.length) ht.1]
  have hr : halfR w k (Real.pi * t + Real.pi) = n - (strandPerm w k : ℕ) := by
    rw [halfR, pathLoopR_of_mem_Icc (isBraidPath_half w) k hθ, strand_of_length_le w k hd,
      Complex.natCast_re]
  have hz : halfZ w k (Real.pi * t + Real.pi) = 0 := by
    rw [halfZ, pathLoopZ_of_mem_Icc (isBraidPath_half w) k hθ, strand_of_length_le w k hd,
      Complex.natCast_im, neg_zero]
  have e1 : (n : ℝ) + 1 - (n - (strandPerm w k : ℕ)) = (strandPerm w k : ℕ) + 1 := by ring
  have e2 : Real.pi - (Real.pi * t + Real.pi) = -(Real.pi * t) := by ring
  show woundStrand w k (Real.pi * t + Real.pi) = closingArc n (strandPerm w k) t
  rw [woundStrand, hr, hz, e1, e2]
  ext i
  fin_cases i <;> simp [cyl, closingArc]

/-- The wired link is the closure of the drawn braid. -/
theorem isClosure_wiredLink : (drawnBraid w).IsClosure (wiredLink w) := by
  refine ⟨drawnBraid w, rfl, ?_⟩
  have hT : (drawnBraid w).1.points =
      ⋃ k, framedPointsOn (drawnStrand w k) (fun _ => vertical) (Icc 0 1) := by
    ext q
    simp [FramedCurves.points, drawnBraid]
  have hp : ∀ k, (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ×
      EuclideanSpace ℝ (Fin 3) => (placeInAnnulus n q.1, fderiv ℝ (placeInAnnulus n) q.1 q.2.1,
        fderiv ℝ (placeInAnnulus n) q.1 q.2.2)) ''
          framedPointsOn (drawnStrand w k) (fun _ => vertical) (Icc 0 1) =
      framedPointsOn (fun t => placeInAnnulus n (drawnStrand w k t)) (fun _ => vertical)
        (Icc 0 1) := fun k => by
    have h1 : ∀ t, fderiv ℝ (placeInAnnulus n) (drawnStrand w k t) (deriv (drawnStrand w k) t) =
        deriv (fun u => placeInAnnulus n (drawnStrand w k u)) t := fun t =>
      (((CrossingClosure.differentiableAt_place n _).hasFDerivAt.comp_hasDerivAt t
        ((contDiff_drawnStrand w k).differentiable (by simp) t).hasDerivAt).deriv).symm
    ext q
    constructor
    · rintro ⟨_, ⟨t, ht, a, e, b, ha, he, rfl⟩, rfl⟩
      exact ⟨t, ht, a, e, b, ha, he, by simp [h1, CrossingClosure.fderiv_place_vertical]⟩
    · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
      exact ⟨_, ⟨t, ht, a, e, b, ha, he, rfl⟩, by
        simp [h1, CrossingClosure.fderiv_place_vertical]⟩
  rw [points_wiredLink, iUnion_woundStrand, hT, image_iUnion, iUnion_union_distrib]
  simp only [framedPointsOn_first_half, framedPointsOn_second_half, hp]
  rw [(strandPerm w).surjective.iUnion_comp fun j =>
    framedPointsOn (closingArc n j) (fun _ => vertical) (Icc 0 1)]

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R)

/-- **The closure of a braid is its closure by the wiring.** The geometric braid of a word, drawn
over the square, has a closure `L` by the wiring, and turning the annulus over takes the closure of
the braid in the skein to the class of `L`. -/
theorem exists_isClosure : ∃ L : ClosedLink annulus, (drawnBraid w).IsClosure L ∧
    ClosedSkein.pushMap isEmbeddingFamily_turnOver x v z
        (fun _ => Annulus.braidClosure x v z (BraidGroup.mk n (FreeGroup.mk w))) =
      ClosedSkein.mk x v z L := by
  refine ⟨wiredLink w, isClosure_wiredLink w, ?_⟩
  rw [← mk_bentLink]
  exact ClosedSkein.pushMap_mk isEmbeddingFamily_turnOver x v z fun _ => bentLink w

/-- **The closure map is induced by the wiring.** It takes the element of the Hecke algebra that a
drawn braid represents to the class of a closure `L` of the drawn braid by the wiring, up to turning
the annulus over. -/
theorem exists_isClosure_closure : ∃ L : ClosedLink annulus, (drawnBraid w).IsClosure L ∧
    ClosedSkein.pushMap isEmbeddingFamily_turnOver x v z (fun _ => Annulus.closure x v z n
        (SkeinAlgebra.ofBraid (↑x⁻¹ : R) z (BraidGroup.mk n (FreeGroup.mk w)))) =
      ClosedSkein.mk x v z L := by
  simp only [Annulus.closure_ofBraid]
  exact exists_isClosure w x v z

end Checks.WiringClosure

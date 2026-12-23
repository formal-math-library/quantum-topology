/-
Turns of discs with prescribed angles, and the angle of a moving vector.
-/
import Canon.Lemmas.Manifold.CircleAngle
import Canon.Lemmas.Surface.AnnulusExtension
import Canon.Lemmas.Surface.PlanarHalfTwist

/-!
# Turns of discs with prescribed angles

Finitely many disjoint discs in an oriented surface can be turned about their centres by
prescribed angles which depend smoothly on the time, by diffeomorphisms which fix the complement
of the discs.  The angle of a nowhere zero smooth curve in the plane is a smooth function of the
time.

## Main results

* `Surface.exists_smooth_angle`: the angle.
* `Surface.exists_radialTurn_family`, `Surface.exists_turn_family`: the turns.
-/

open scoped Manifold ContDiff Real
open Set Function

noncomputable section

namespace Surface

/-- A nowhere zero smooth curve in the plane has a smooth angle function, which starts at `0`. -/
theorem exists_smooth_angle {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hne : ∀ t, z t ≠ 0) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ θ 0 = 0 ∧
      ∀ t, z t / z 0 = ‖z t / z 0‖ * Complex.exp (θ t * Complex.I) := by
  let w : ℝ → ℂ := fun t => z t / z 0
  have hw : ∀ t, w t ≠ 0 := fun t => div_ne_zero (hne t) (hne 0)
  have hws : ContDiff ℝ ∞ w := hz.div_const _
  let g : ℝ → ℂ := fun t => w t / (‖w t‖ : ℂ)
  have hn : ∀ t, ((‖w t‖ : ℝ) : ℂ) ≠ 0 := fun t =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hw t))
  have hg : ContDiff ℝ ∞ g := by
    have h1 : ContDiff ℝ ∞ fun t => ((‖w t‖ : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (hws.norm ℝ hw)
    exact hws.mul (h1.inv hn)
  have hg1 : ∀ t, ‖g t‖ = 1 := fun t => by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hw t))]
  obtain ⟨Θ, hΘc, hΘ, hinc⟩ := Manifold.exists_angle_of_norm_eq_one (hg.of_le (by simp)) hg1
  let c : ℝ → ℝ := fun t => (2 * π)⁻¹ * (starRingEnd ℂ (g t) * deriv g t).im
  have hcs : ContDiff ℝ ∞ c :=
    contDiff_const.mul (Complex.imCLM.contDiff.comp
      ((Complex.conjCLE.toContinuousLinearMap.contDiff.comp hg).mul
        (contDiff_infty_iff_deriv.1 hg).2))
  have hΘd : ∀ t, HasDerivAt Θ (c t) t := by
    intro t
    have h1 : Θ = fun s => Θ 0 + ∫ u in (0 : ℝ)..s, c u := funext fun s => by
      simp only [c]
      rw [intervalIntegral.integral_const_mul, ← hinc 0 s, add_sub_cancel]
    rw [h1]
    exact ((hcs.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _
  have hΘs : ContDiff ℝ ∞ Θ :=
    contDiff_infty_iff_deriv.2 ⟨fun t => (hΘd t).differentiableAt,
      by rwa [show deriv Θ = c from funext fun t => (hΘd t).deriv]⟩
  refine ⟨fun t => 2 * π * (Θ t - Θ 0), contDiff_const.mul (hΘs.sub contDiff_const), by simp,
    fun t => ?_⟩
  have h0 : g 0 = 1 := by
    simp [g, w, hne 0]
  have h2 : Complex.exp (((2 * π * (Θ t - Θ 0) : ℝ) : ℂ) * Complex.I) = g t := by
    have e : ((2 * π * (Θ t - Θ 0) : ℝ) : ℂ) * Complex.I =
        2 * π * Θ t * Complex.I - 2 * π * Θ 0 * Complex.I := by
      push_cast
      ring
    rw [e, Complex.exp_sub, ← hΘ, ← hΘ, h0, div_one]
  rw [h2]
  change w t = (‖w t‖ : ℂ) * (w t / (‖w t‖ : ℂ))
  rw [mul_div_cancel₀ _ (hn t)]

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- The map which turns the circle of square radius `u` about the origin by the angle `A u`. -/
def radialTurn (A : ℝ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((A (‖z‖ ^ 2) : ℝ) * Complex.I) * z

/-- A radial turn is undone by the turn of the opposite angles. -/
theorem radialTurn_neg (A : ℝ → ℝ) (z : ℂ) : radialTurn (-A) (radialTurn A z) = z := by
  have hn : ‖radialTurn A z‖ = ‖z‖ := by
    rw [radialTurn, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [radialTurn, hn, radialTurn, ← mul_assoc, ← Complex.exp_add, Pi.neg_apply,
    Complex.ofReal_neg, neg_mul, neg_add_cancel, Complex.exp_zero, one_mul]

/-- A radial turn keeps the centre. -/
theorem radialTurn_zero (A : ℝ → ℝ) : radialTurn A 0 = 0 := by rw [radialTurn, mul_zero]

/-- Radial turns by angles which depend smoothly on the time and the square radius are smooth in
the time and the point together. -/
theorem contDiff_radialTurn {A : ℝ → ℝ → ℝ} (hA : ContDiff ℝ ∞ fun q : ℝ × ℝ => A q.1 q.2) :
    ContDiff ℝ ∞ fun q : ℝ × ℂ => radialTurn (A q.1) q.2 :=
  (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
    (hA.comp (contDiff_fst.prodMk ((contDiff_norm_sq ℝ).comp contDiff_snd)))).mul
      contDiff_const)).mul contDiff_snd

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- One disc turned about its centre by angles which depend smoothly on the time and the radius
and vanish outside a smaller disc. -/
theorem exists_disc_turn_family (o : Manifold.Orientation (𝓡 2) S) {P : Set S} {e : ℂ → S}
    (he : Injective e) (hsm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e)
    (hbij : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z)) (hP : ∀ x ∈ P, x ∈ range e → x = e 0)
    {b : ℝ} (hb : 0 < b) {A : ℝ → ℝ → ℝ} (hA : ContDiff ℝ ∞ fun q : ℝ × ℝ => A q.1 q.2)
    (hAb : ∀ t u, b ≤ u → A t u = 0) :
    ∃ R : ℝ → S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S, (∀ t, (R t).toHomeomorph ∈ diffeoGroup o P) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × S => R q.1 q.2) ∧
      (∀ t z, R t (e z) = e (radialTurn (A t) z)) ∧
      ∀ t x, x ∉ range e → R t x = x := by
  have hA' : ContDiff ℝ ∞ fun q : ℝ × ℝ => -A q.1 q.2 := hA.neg
  have hj := contDiff_radialTurn hA
  have hj' := contDiff_radialTurn (A := fun t => -A t) hA'
  let Φ : ℝ → ℂ ≃ₜ ℂ := fun t =>
    { toFun := radialTurn (A t)
      invFun := radialTurn (-A t)
      left_inv := radialTurn_neg _
      right_inv := fun z => by simpa using radialTurn_neg (-A t) z
      continuous_toFun := hj.continuous.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hj'.continuous.comp (continuous_const.prodMk continuous_id) }
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × ℂ => Φ q.1 q.2 :=
    hj.comp_contMDiff (contMDiff_fst.prodMk_space contMDiff_snd)
  have hΦ' : ∀ t, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Φ t).symm := fun t =>
    (hj'.comp (contDiff_const.prodMk contDiff_id)).contMDiff
  have hid : ∀ t z, z ∉ Metric.closedBall (0 : ℂ) (Real.sqrt b) → Φ t z = z := by
    intro t z hz
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    have h1 : b ≤ ‖z‖ ^ 2 := by
      rw [← Real.sq_sqrt hb.le]
      gcongr
    change radialTurn (A t) z = z
    rw [radialTurn, hAb t _ h1, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  have hK : Metric.closedBall (0 : ℂ) (Real.sqrt b) ≠ univ := fun h =>
    noncompact_univ ℂ (h ▸ isCompact_closedBall _ _)
  obtain ⟨F, hF, hFs, hFe, hFo⟩ := AnnulusExtension.exists_extend_family o (P := ∅) he hsm
    (isCompact_closedBall _ _) hK (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (fun z _ => hbij z) (disjoint_empty _) hΦ hΦ' hid
  have hpres : ∀ t, F t ∈ diffeoGroup o P := by
    refine fun t => ⟨(hF t).1, ?_⟩
    change F t '' P = P
    have h : ∀ x ∈ P, F t x = x := by
      intro x hx
      by_cases hr : x ∈ range e
      · rw [hP x hx hr, hFe]
        exact congrArg e (radialTurn_zero _)
      · exact hFo t x hr
    rw [image_congr h, image_id']
  exact ⟨fun t => { toEquiv := (F t).toEquiv
                    contMDiff_toFun := (hF t).1.1.1
                    contMDiff_invFun := (hF t).1.1.2.1 },
    fun t => hpres t, hFs, hFe, hFo⟩

/-- **Turns of finitely many discs.**  Disjoint discs which contain no point of `P` but, possibly,
their centres are turned about their centres by angles which depend smoothly on the time and the
radius, by members of the diffeomorphism group of `P` which fix the complement of the discs. -/
theorem exists_radialTurn_family (o : Manifold.Orientation (𝓡 2) S) {P : Set S} {ι : Type*}
    [Finite ι] (e : ι → ℂ → S) (he : ∀ i, Injective (e i))
    (hsm : ∀ i, ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (e i))
    (hbij : ∀ i z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (e i) z))
    (hP : ∀ i, ∀ x ∈ P, x ∈ range (e i) → x = e i 0)
    (hdisj : ∀ i j, i ≠ j → Disjoint (range (e i)) (range (e j))) {b : ℝ} (hb : 0 < b)
    {A : ι → ℝ → ℝ → ℝ} (hA : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => A i q.1 q.2)
    (hAb : ∀ i t u, b ≤ u → A i t u = 0) :
    ∃ R : ℝ → S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S, (∀ t, (R t).toHomeomorph ∈ diffeoGroup o P) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × S => R q.1 q.2) ∧
      (∀ t i z, R t (e i z) = e i (radialTurn (A i t) z)) ∧
      ∀ t x, (∀ i, x ∉ range (e i)) → R t x = x := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices key : ∀ J : Finset ι, ∃ R : ℝ → S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S,
      (∀ t, (R t).toHomeomorph ∈ diffeoGroup o P) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × S => R q.1 q.2) ∧
      (∀ t, ∀ i ∈ J, ∀ z, R t (e i z) = e i (radialTurn (A i t) z)) ∧
      ∀ t x, (∀ i ∈ J, x ∉ range (e i)) → R t x = x by
    obtain ⟨R, h1, h2, h3, h4⟩ := key Finset.univ
    exact ⟨R, h1, h2, fun t i z => h3 t i (Finset.mem_univ i) z,
      fun t x hx => h4 t x fun i _ => hx i⟩
  intro J
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Diffeomorph.refl (𝓡 2) S ∞, fun _ => one_mem _, contMDiff_snd, by simp,
      fun _ _ _ => rfl⟩
  | insert i J hi ih =>
    obtain ⟨R, h1, h2, h3, h4⟩ := ih
    obtain ⟨T, k1, k2, k3, k4⟩ :=
      exists_disc_turn_family o (he i) (hsm i) (hbij i) (hP i) hb (hA i) (hAb i)
    have hout : ∀ j, j ≠ i → ∀ z, e j z ∉ range (e i) := fun j hj z hz =>
      disjoint_left.1 (hdisj j i hj) (mem_range_self z) hz
    refine ⟨fun t => (R t).trans (T t), fun t => mul_mem (k1 t) (h1 t),
      k2.comp (contMDiff_fst.prodMk h2), fun t j hj z => ?_, fun t x hx => ?_⟩
    · change T t (R t (e j z)) = _
      rcases Finset.mem_insert.1 hj with rfl | hjA
      · rw [h4 t _ fun l hl hz =>
          disjoint_left.1 (hdisj j l fun h => hi (h ▸ hl)) (mem_range_self z) hz, k3]
      · rw [h3 t j hjA, k4 t _ (hout j (fun h => hi (h ▸ hjA)) _)]
    · change T t (R t x) = x
      rw [h4 t x fun l hl => hx l (Finset.mem_insert_of_mem hl),
        k4 t x (hx i (Finset.mem_insert_self i J))]

/-- The planar rotation isotopy about the origin is a radial turn. -/
theorem rotation_zero_eq_radialTurn (a b s : ℝ) (z : ℂ) :
    PlanarHalfTwist.rotation 0 a b (s, z) =
      radialTurn (fun u => π * s * PlanarHalfTwist.cutoff a b u) z := by
  rw [PlanarHalfTwist.rotation, radialTurn, zero_add, sub_zero]

/-- Turns by the angles of the planar rotation isotopy. -/
theorem exists_turn_family (o : Manifold.Orientation (𝓡 2) S) {P : Set S} {ι : Type*} [Finite ι]
    (e : ι → ℂ → S) (he : ∀ i, Injective (e i))
    (hsm : ∀ i, ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (e i))
    (hbij : ∀ i z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (e i) z))
    (hP : ∀ i, ∀ x ∈ P, x ∈ range (e i) → x = e i 0)
    (hdisj : ∀ i j, i ≠ j → Disjoint (range (e i)) (range (e j))) {a b : ℝ} (hab : a < b)
    (hb : 0 < b) {s : ι → ℝ → ℝ} (hs : ∀ i, ContDiff ℝ ∞ (s i)) :
    ∃ R : ℝ → S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S, (∀ t, (R t).toHomeomorph ∈ diffeoGroup o P) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × S => R q.1 q.2) ∧
      (∀ t i z, R t (e i z) = e i (PlanarHalfTwist.rotation 0 a b (s i t, z))) ∧
      ∀ t x, (∀ i, x ∉ range (e i)) → R t x = x := by
  simp only [rotation_zero_eq_radialTurn]
  exact exists_radialTurn_family o e he hsm hbij hP hdisj hb
    (A := fun i t u => π * s i t * PlanarHalfTwist.cutoff a b u)
    (fun i => (contDiff_const.mul ((hs i).comp contDiff_fst)).mul
      ((PlanarHalfTwist.contDiff_cutoff a b).comp contDiff_snd))
    fun i t u hu => by rw [PlanarHalfTwist.cutoff_of_ge hab hu, mul_zero]

end Surface

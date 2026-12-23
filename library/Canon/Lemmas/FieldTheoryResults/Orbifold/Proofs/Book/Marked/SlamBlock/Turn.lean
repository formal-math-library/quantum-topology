/-
Slam dunks in the solid tori of a tube as one surgery map.
-/
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.Manifold3.SlamDunk.Dunk
import Canon.Lemmas.Manifold3.SlamDunk.Move
import Canon.Manifold3.SurgeryMap

/-!
# Turned discs

In a solid torus of a tube the angle along the torus and the distance from the core are polar
coordinates of a plane, and the angle about the core runs round it.  A diffeomorphism `ψ` of that
plane with compact support and `ψ 0 ≠ 0`, applied at every angle about the core, is a surgery map
to the same manifold: the link consists of the cores and the circles of `ψ⁻¹ 0`, with the
coefficients `0 / 1`.

## Main definitions

* `FieldTheoryResults.Orbifold.turnPoint T i p`: the point with the plane coordinate `p.2` at the angle
  `-p.1` about the core.
* `FieldTheoryResults.Orbifold.slamLink T q`: the cores and the circles of `q`.
* `FieldTheoryResults.Orbifold.slamMap T ψ`: `ψ` at every angle about the cores.

## Main results

* `FieldTheoryResults.Orbifold.exists_tube_isSurgeryMap_slamMap`: the surgery.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff ComplexConjugate
open Complex (I)
open Knot (Link Tube radialShrink)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : Link (𝓡 3) Y n} (T : Tube L)

/-- The point of the `i`-th solid torus at the angle `arg u` along it, at the distance `‖u‖` and
the angle `-s` about the core, for `p = (s, u)`. -/
def turnPoint (i : Fin n) (p : ℝ × ℂ) : Y :=
  T i (p.2.arg, (‖p.2‖ : ℂ) * Complex.exp ((-p.1 : ℝ) * I))

/-- The swap of the two angles. -/
theorem surgeryMap_eq_turnPoint (i : Fin n) {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    Manifold3.surgeryMap T (fun _ => 0) (fun _ => 1) (fun _ => -1) (fun _ => 0) (T i p) =
      turnPoint T i p := by
  have h := Manifold3.surgeryMap_apply T (fun _ => 0) (fun _ => 1) (fun _ => -1) (fun _ => 0) i
    (p.1, Complex.log p.2)
  simp only [Manifold3.expCoord, Complex.exp_log hp] at h
  rw [h, turnPoint]
  simp only [Manifold3.angleChange_apply, Int.cast_zero, Int.cast_one, Int.cast_neg,
    Complex.log_re, Complex.log_im]
  congr 2
  · ring
  · rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hp)]
    congr 3
    ring_nf

/-- The angle about the core and the one along it change places. -/
theorem turnPoint_exp (i : Fin n) (s : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    turnPoint T i (s, (r : ℂ) * Complex.exp (θ * I)) =
      T i (θ, (r : ℂ) * Complex.exp ((-s : ℝ) * I)) := by
  have hn : ‖(r : ℂ) * Complex.exp (θ * I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hr.le,
      mul_one]
  refine T.apply_eq_iff.2 ⟨rfl, by simp only [hn], ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I ((r : ℂ) * Complex.exp (θ * I))
  rw [hn] at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h)
  refine ⟨k, ?_⟩
  have h' := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat] at h'
  linarith

/-- Every point off the core of a solid torus is a turned point. -/
theorem exists_eq_turnPoint (i : Fin n) (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    ∃ p : ℝ × ℂ, p.2 ≠ 0 ∧ ‖p.2‖ = ‖w‖ ∧ T i (t, w) = turnPoint T i p := by
  refine ⟨(-w.arg, (‖w‖ : ℂ) * Complex.exp (t * I)), by simp [hw], ?_, ?_⟩
  · simp [Complex.norm_exp_ofReal_mul_I]
  · rw [turnPoint_exp T i _ (norm_pos_iff.2 hw), neg_neg, Complex.norm_mul_exp_arg_mul_I]

/-- The turned points are apart from the cores. -/
theorem turnPoint_ne_core (i j : Fin n) {p : ℝ × ℂ} (hp : p.2 ≠ 0) (t : ℝ) :
    turnPoint T i p ≠ T j (t, 0) := fun e =>
  mul_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp)) (Complex.exp_ne_zero _)
    (T.injective e).2.1

/-- Equal turned points have the same torus, the same plane coordinate and the same angle. -/
theorem turnPoint_injective {i j : Fin n} {p q : ℝ × ℂ} (hq : q.2 ≠ 0)
    (h : turnPoint T i p = turnPoint T j q) :
    i = j ∧ p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi) := by
  obtain ⟨rfl, hw, k, hk⟩ := T.injective h
  have hn : ‖p.2‖ = ‖q.2‖ := by
    have h' := congrArg (fun z : ℂ => ‖z‖) hw
    simpa only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, norm_norm,
      mul_one] using h'
  have he : Complex.exp ((-p.1 : ℝ) * I) = Complex.exp ((-q.1 : ℝ) * I) := by
    rw [hn] at hw
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hq)) hw
  obtain ⟨l, hl⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  refine ⟨rfl, ?_, -l, ?_⟩
  · rw [← Complex.norm_mul_exp_arg_mul_I p.2, ← Complex.norm_mul_exp_arg_mul_I q.2, hn]
    congr 1
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
    rw [show (p.2.arg : ℝ) = q.2.arg + k * (2 * Real.pi) by linarith]
    push_cast
    ring
  · have h' := congrArg Complex.im hl
    simp at h'
    push_cast
    linarith

/-- The turned points are periodic in the angle. -/
theorem turnPoint_congr (i : Fin n) {p q : ℝ × ℂ} (h : p.2 = q.2)
    (hk : ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi)) : turnPoint T i p = turnPoint T i q := by
  obtain ⟨k, hk⟩ := hk
  rw [turnPoint, turnPoint, h]
  congr 3
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, ?_⟩
  rw [show p.1 = q.1 + k * (2 * Real.pi) by linarith]
  push_cast
  ring

section Smooth

variable [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}

/-- The turned points depend smoothly on their coordinates and preserve the orientation. -/
theorem turnPoint_regular (hT : T.PreservesOrientation oY) (i : Fin n) {p : ℝ × ℂ}
    (hp : p.2 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (turnPoint T i) p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt oY (turnPoint T i) p := by
  set σ := Manifold3.surgeryMap T (fun _ => 0) (fun _ => 1) (fun _ => -1) (fun _ => 0) with hσ
  have hev : turnPoint T i =ᶠ[𝓝 p] σ ∘ T i := by
    filter_upwards [continuous_snd.continuousAt.eventually_ne hp] with q hq
    exact (surgeryMap_eq_turnPoint T i hq).symm
  have hx : T i (Manifold3.expCoord (p.1, Complex.log p.2)) = T i p := by
    simp [Manifold3.expCoord, Complex.exp_log hp]
  have hs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ σ (T i p) :=
    hx ▸ Manifold3.contMDiffAt_surgeryMap T _ _ _ _ i _
  have ho : oY.PreservesAt oY σ (T i p) :=
    hx ▸ Manifold3.preservesAt_surgeryMap T hT (fun _ => by norm_num) i _
  exact ⟨(hs.comp p (T.contMDiff_self i p)).congr_of_eventuallyEq hev,
    ((ho.comp (hT i p) (hs.mdifferentiableAt (by simp))
      ((T.contMDiff_self i).mdifferentiableAt (by simp)))).congr_of_eventuallyEq hev.symm⟩

/-- A change of the coordinates of the form `(t, w) ↦ (c t, F w)` whose Jacobian is positive
keeps the turned points smooth and positive. -/
theorem turnPoint_regular_comp (hT : T.PreservesOrientation oY) (i : Fin n) {c : ℝ} {F : ℂ → ℂ}
    (hF : ContDiff ℝ ∞ F) {x : ℝ × ℂ} (hx : F x.2 ≠ 0) (hdet : 0 < c * (fderiv ℝ F x.2).det) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun y : ℝ × ℂ => turnPoint T i (c * y.1, F y.2)) x ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
        oY (fun y : ℝ × ℂ => turnPoint T i (c * y.1, F y.2)) x := by
  have hν : ContDiff ℝ ∞ fun y : ℝ × ℂ => (c * y.1, F y.2) :=
    (contDiff_const.mul contDiff_fst).prodMk (hF.comp contDiff_snd)
  obtain ⟨h1, h2⟩ := turnPoint_regular T hT i (p := (c * x.1, F x.2)) hx
  refine ⟨ContMDiffAt.comp (g := turnPoint T i) x h1 hν.contMDiff.contMDiffAt, ?_⟩
  refine Manifold.Orientation.PreservesAt.comp (g := turnPoint T i)
    (f := fun y : ℝ × ℂ => (c * y.1, F y.2)) h2 ?_ (h1.mdifferentiableAt (by simp))
    (hν.differentiable (by simp) x).mdifferentiableAt
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  have hd : HasFDerivAt (Prod.map (fun t : ℝ => c * t) F)
      ((c • ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ F x.2)) x :=
    ((hasFDerivAt_id x.1).const_smul c).prodMap x
      (hF.differentiable (by simp) x.2).hasFDerivAt
  rw [show (fun y : ℝ × ℂ => (c * y.1, F y.2)) = Prod.map (fun t : ℝ => c * t) F from rfl,
    hd.fderiv]
  change 0 < LinearMap.det ((c • LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap
    (fderiv ℝ F x.2).toLinearMap)
  rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id]
  simpa using hdet

end Smooth

/-- The cores and, in each solid torus, the circle of the plane coordinate `q`. -/
def slamLink (T : Tube L) {q : ℂ} (hq : q ≠ 0) : Link (𝓡 3) Y (n + n) where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun := Fin.append (fun i => (L i : ℝ → Y))
    fun i t => T i (q.arg, (‖q‖ : ℂ) * Complex.exp (t * I))
  contMDiff' := Fin.addCases (fun i => by rw [Fin.append_left]; exact L.contMDiff i) fun i => by
    rw [Fin.append_right]
    exact Knot.Tube.contMDiff_comp_curve (T.contMDiff i) contDiff_const
      (contDiff_const.mul Knot.Tube.contDiff_cexp_mul_I)
  periodic' := Fin.addCases (fun i => by rw [Fin.append_left]; exact L.periodic i) fun i t => by
    rw [Fin.append_right]
    congr 3
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  mfderiv_ne_zero' := Fin.addCases
    (fun i t => by rw [Fin.append_left]; exact L.mfderiv_ne_zero i t) fun i t => by
    rw [Fin.append_right]
    refine Knot.Tube.mfderiv_comp_ne_zero (T.contMDiff i) (hasDerivAt_const t q.arg)
      ((Knot.Tube.hasDerivAt_cexp_mul_I t).const_mul _) (Or.inr ?_) (T.mfderiv_injective i _)
    simp [hq, Complex.exp_ne_zero]
  injective' := by
    refine Fin.addCases (fun i => Fin.addCases (fun j s t h => ?_) fun j s t h => ?_)
      fun i => Fin.addCases (fun j s t h => ?_) fun j s t h => ?_ <;>
      simp only [Fin.append_left, Fin.append_right] at h
    · obtain ⟨rfl, hk⟩ := L.injective h
      exact ⟨rfl, hk⟩
    · rw [← T.core] at h
      exact absurd (T.injective h).2.1.symm (by simp [hq, Complex.exp_ne_zero])
    · rw [← T.core] at h
      exact absurd (T.injective h).2.1 (by simp [hq, Complex.exp_ne_zero])
    · obtain ⟨rfl, hw, -⟩ := T.injective h
      refine ⟨rfl, ?_⟩
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
        (mul_left_cancel₀ (by simpa using hq) hw)
      refine ⟨k, ?_⟩
      have h' := congrArg Complex.im hk
      simp at h'
      linarith

/-- A circle of the link, read as turned points. -/
theorem slamLink_natAdd {q : ℂ} (hq : q ≠ 0) (i : Fin n) (t : ℝ) :
    slamLink T hq (Fin.natAdd n i) t = turnPoint T i (-t, q) := by
  show (Fin.append (fun i => (L i : ℝ → Y))
    (fun i t => T i (q.arg, (‖q‖ : ℂ) * Complex.exp (t * I))) (Fin.natAdd n i)) t = _
  rw [Fin.append_right, turnPoint, neg_neg]

/-- A core of the link. -/
theorem slamLink_castAdd {q : ℂ} (hq : q ≠ 0) (i : Fin n) (t : ℝ) :
    slamLink T hq (Fin.castAdd n i) t = L i t := by
  show (Fin.append (fun i => (L i : ℝ → Y))
    (fun i t => T i (q.arg, (‖q‖ : ℂ) * Complex.exp (t * I))) (Fin.castAdd n i)) t = _
  rw [Fin.append_left]

open Classical in
/-- The map `ψ` of the plane coordinates at every angle about the cores; the other points are
fixed. -/
def slamMap (ψ : ℂ → ℂ) (y : Y) : Y :=
  if h : ∃ i p, p.2 ≠ 0 ∧ turnPoint T i p = y then
    turnPoint T h.choose (h.choose_spec.choose.1, ψ h.choose_spec.choose.2)
  else y

/-- The map on the turned points. -/
theorem slamMap_turnPoint (ψ : ℂ → ℂ) (i : Fin n) {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    slamMap T ψ (turnPoint T i p) = turnPoint T i (p.1, ψ p.2) := by
  have h : ∃ j q, q.2 ≠ 0 ∧ turnPoint T j q = turnPoint T i p := ⟨i, p, hp, rfl⟩
  rw [slamMap, dif_pos h]
  have key : ∀ (j : Fin n) (q : ℝ × ℂ), q.2 ≠ 0 → turnPoint T j q = turnPoint T i p →
      turnPoint T j (q.1, ψ q.2) = turnPoint T i (p.1, ψ p.2) := fun j q hq e => by
    obtain ⟨rfl, hu, hk⟩ := turnPoint_injective T hp e
    exact turnPoint_congr T j (by simp only [hu]) hk
  exact key _ _ h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2

/-- The map fixes the points that are not moved in their discs. -/
theorem slamMap_eq_self (ψ : ℂ → ℂ) {y : Y}
    (h : ∀ i p, p.2 ≠ 0 → turnPoint T i p = y → ψ p.2 = p.2) : slamMap T ψ y = y := by
  by_cases hy : ∃ i p, p.2 ≠ 0 ∧ turnPoint T i p = y
  · obtain ⟨i, p, hp, rfl⟩ := hy
    rw [slamMap_turnPoint T ψ i hp, h i p hp rfl]
  · exact dif_neg hy

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}

set_option maxHeartbeats 1000000 in
/-- **Slam dunks in all solid tori at once.**  For `ψ` with compact support, positive Jacobian
and `ψ 0 ≠ 0` the map `slamMap T ψ` is the surgery map of a tube of `slamLink T (ψ⁻¹ 0)` with
the coefficients `0 / 1`.  The tube may be taken as close to the link as wanted. -/
theorem exists_tube_isSurgeryMap_slamMap (hT : T.PreservesOrientation oY)
    (ψ : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) {R : ℝ} (hR : ∀ z, R < ‖z‖ → ψ z = z)
    (hdet : ∀ z, 0 < (fderiv ℝ ψ z).det) (h0 : ψ 0 ≠ 0) {q : ℂ} (hq : q ≠ 0) (hψq : ψ q = 0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ T' : Tube (slamLink T hq),
      Manifold3.IsSurgeryMap oY T' 0 1 oY (slamMap T ψ) ∧
      (∀ c x, ∃ i p, T' c x = T i p) ∧
      ∀ c x i p, p.2 ≠ 0 → T' c x = turnPoint T i p → ‖p.2‖ < ρ ∨ ‖ψ p.2‖ < ρ := by
  classical
  have hψs : ContDiff ℝ ∞ ψ := contMDiff_iff_contDiff.1 ψ.contMDiff
  have hψ's : ContDiff ℝ ∞ ψ.symm := contMDiff_iff_contDiff.1 ψ.symm.contMDiff
  have hψ'det : ∀ v, 0 < (fderiv ℝ ψ.symm v).det := fun v => by
    have h := ((hψs.differentiable (by simp)) (ψ.symm v)).hasFDerivAt.comp v
      ((hψ's.differentiable (by simp)) v).hasFDerivAt
    rw [show (ψ ∘ ψ.symm : ℂ → ℂ) = id from funext ψ.apply_symm_apply] at h
    have h' := congrArg (fun A : ℂ →L[ℝ] ℂ => LinearMap.det (A : ℂ →ₗ[ℝ] ℂ))
      (h.unique (hasFDerivAt_id v))
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h'
    change _ = LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ) at h'
    rw [LinearMap.det_id] at h'
    exact (pos_iff_pos_of_mul_pos (h' ▸ one_pos)).1 (hdet _)
  -- the two radii
  obtain ⟨ρ₂, hρ₂, hρ₂ρ, hρ₂0⟩ : ∃ r, 0 < r ∧ r ≤ ρ ∧ r < ‖ψ 0‖ := by
    have := norm_pos_iff.2 h0
    exact ⟨min ρ (‖ψ 0‖ / 2), lt_min hρ (by linarith), min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith)⟩
  obtain ⟨ρ₁, hρ₁, hρ₁ρ, hsep⟩ : ∃ r, 0 < r ∧ r ≤ ρ ∧ ∀ u, ‖u‖ < r → ρ₂ < ‖ψ u‖ := by
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1
      ((hψs.continuous.norm.continuousAt (x := (0 : ℂ))).eventually (eventually_gt_nhds hρ₂0))
    exact ⟨min r ρ, lt_min hr hρ, min_le_right _ _,
      fun u hu => h (by simpa using hu.trans_le (min_le_left _ _))⟩
  set S₁ : ℝ := ρ₁⁻¹ ^ 2 with hS₁
  set S₂ : ℝ := ρ₂⁻¹ ^ 2 with hS₂
  have hS₁0 : 0 ≤ S₁ := sq_nonneg _
  have hS₂0 : 0 ≤ S₂ := sq_nonneg _
  have hn₁ : ∀ w, ‖radialShrink S₁ w‖ < ρ₁ := Knot.norm_radialShrink_lt hρ₁ le_rfl
  have hn₂ : ∀ w, ‖radialShrink S₂ w‖ < ρ₂ := Knot.norm_radialShrink_lt hρ₂ le_rfl
  have hsh : ∀ {S : ℝ}, 0 ≤ S → ContDiff ℝ ∞ (radialShrink S) := fun {S} hS =>
    Knot.contDiff_radialShrink (g := fun _ : ℂ => S) contDiff_const contDiff_id fun _ => hS
  have hshdet : ∀ {S : ℝ}, 0 ≤ S → ∀ w, 0 < (fderiv ℝ (radialShrink S) w).det := fun hS w =>
    Knot.det_fderiv_radialShrink_pos hS w
  -- the plane coordinates of the two new families of discs
  set F₁ : ℂ → ℂ := fun w => ψ (radialShrink S₁ w) with hF₁
  set F₂ : ℂ → ℂ := fun w => ψ.symm (conj (radialShrink S₂ w)) with hF₂
  have hF₁s : ContDiff ℝ ∞ F₁ := hψs.comp (hsh hS₁0)
  have hF₂s : ContDiff ℝ ∞ F₂ :=
    hψ's.comp ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (hsh hS₂0))
  have hF₁n : ∀ w, ρ₂ < ‖F₁ w‖ := fun w => hsep _ (hn₁ w)
  have hF₂n : ∀ w, ρ₁ ≤ ‖F₂ w‖ := fun w => le_of_not_gt fun h => by
    have := hsep _ h
    rw [ψ.apply_symm_apply, Complex.norm_conj] at this
    exact lt_asymm this (hn₂ w)
  have hF₁0 : ∀ w, F₁ w ≠ 0 := fun w h => by
    have := hF₁n w
    rw [h, norm_zero] at this
    linarith
  have hF₂0 : ∀ w, F₂ w ≠ 0 := fun w h => by
    have := hF₂n w
    rw [h, norm_zero] at this
    linarith
  have hF₁det : ∀ w, 0 < 1 * (fderiv ℝ F₁ w).det := fun w => by
    rw [hF₁, one_mul, show (fun z => ψ (radialShrink S₁ z)) = ψ ∘ radialShrink S₁ from rfl,
      fderiv_comp w (hψs.differentiable (by simp) _) ((hsh hS₁0).differentiable (by simp) _),
      ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (hdet _) (hshdet hS₁0 w)
  have hF₂det : ∀ w, 0 < (-1 : ℝ) * (fderiv ℝ F₂ w).det := fun w => by
    have h := (hψ's.differentiable (by simp) _).hasFDerivAt.comp w
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp w
        ((hsh hS₂0).differentiable (by simp) w).hasFDerivAt)
    rw [show F₂ = ψ.symm ∘ (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ radialShrink S₂ from rfl, h.fderiv,
      ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp, LinearMap.det_comp]
    change 0 < (-1 : ℝ) * (_ * (LinearMap.det Complex.conjAe.toLinearMap * _))
    rw [Complex.det_conjAe]
    have h1 : (0 : ℝ) < _ := mul_pos (hψ'det ((Complex.conjCLE : ℂ →L[ℝ] ℂ) (radialShrink S₂ w)))
      (hshdet hS₂0 w)
    simp only [Function.comp_apply, ContinuousLinearMap.det] at h1 ⊢
    linarith
  -- the tube
  let W : Fin (n + n) → ℝ × ℂ → Y :=
    Fin.append (fun i (x : ℝ × ℂ) => T i (x.1, radialShrink S₁ x.2))
      fun i (x : ℝ × ℂ) => turnPoint T i (-1 * x.1, F₂ x.2)
  have hA : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun x : ℝ × ℂ => T i (x.1, radialShrink S₁ x.2)) :=
    fun i => (T.contMDiff_self i).comp
      (contDiff_fst.prodMk ((hsh hS₁0).comp contDiff_snd)).contMDiff
  have hAo : ∀ (S : ℝ) (hS : 0 ≤ S) (i : Fin n), (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves oY
        (fun x : ℝ × ℂ => T i (x.1, radialShrink S x.2)) := fun S hS i =>
    Knot.Tube.squash_preservesOrientation hT (fun _ => S) (fun _ => hS) i
  have hWs : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (W c) := Fin.addCases
    (fun i => by simpa only [W, Fin.append_left] using hA i) fun i x => by
      simpa only [W, Fin.append_right] using
        (turnPoint_regular_comp T hT i hF₂s (hF₂0 x.2) (hF₂det x.2)).1
  have hWo : ∀ c, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves oY (W c) := Fin.addCases
    (fun i => by simpa only [W, Fin.append_left] using hAo S₁ hS₁0 i)
    fun i x => by
      simpa only [W, Fin.append_right] using
        (turnPoint_regular_comp T hT i hF₂s (hF₂0 x.2) (hF₂det x.2)).2
  have hmixed : ∀ i j (x y : ℝ × ℂ),
      T i (x.1, radialShrink S₁ x.2) ≠ turnPoint T j (-1 * y.1, F₂ y.2) := by
    intro i j x y e
    rcases eq_or_ne (radialShrink S₁ x.2) 0 with h | h
    · rw [h] at e
      exact turnPoint_ne_core T j i (p := (-1 * y.1, F₂ y.2)) (hF₂0 y.2) x.1 e.symm
    · obtain ⟨p, hp, hpn, e'⟩ := exists_eq_turnPoint T i x.1 h
      have hp' := (turnPoint_injective T (hF₂0 y.2) (e'.symm.trans e)).2.1
      have := hn₁ x.2
      rw [← hpn, hp'] at this
      exact absurd this (not_lt.2 (hF₂n y.2))
  let T' : Tube (slamLink T hq) :=
    { toFun := W
      contMDiff' := fun c => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hWs c
      periodic' := Fin.addCases
        (fun i t w => by simpa only [W, Fin.append_left] using T.periodic i t _)
        fun i t w => by
          simp only [W, Fin.append_right]
          exact turnPoint_congr T i rfl ⟨-1, by push_cast; ring⟩
      mfderiv_injective' := fun c x => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hWo c x)).1
      injective' := by
        refine Fin.addCases (fun i => Fin.addCases (fun j s t w w' e => ?_) fun j s t w w' e => ?_)
          fun i => Fin.addCases (fun j s t w w' e => ?_) fun j s t w w' e => ?_ <;>
          simp only [W, Fin.append_left, Fin.append_right] at e
        · obtain ⟨rfl, hw, hk⟩ := T.injective e
          exact ⟨rfl, Knot.radialShrink_injective hS₁0 hw, hk⟩
        · exact absurd e (hmixed i j (s, w) (t, w'))
        · exact absurd e.symm (hmixed j i (t, w') (s, w))
        · obtain ⟨rfl, hw, k, hk⟩ := turnPoint_injective T (hF₂0 w') e
          refine ⟨rfl, Knot.radialShrink_injective hS₂0 ((starRingEnd ℂ).injective
            (ψ.symm.injective hw)), -k, ?_⟩
          push_cast
          linarith
      core' := Fin.addCases (fun i t => by
          simp only [W, Fin.append_left, slamLink_castAdd, Knot.radialShrink_zero, T.core])
        fun i t => by
          simp only [W, Fin.append_right, slamLink_natAdd, hF₂, Knot.radialShrink_zero, map_zero]
          rw [← hψq, ψ.symm_apply_apply, neg_one_mul] }
  have hWl : ∀ i x, T' (Fin.castAdd n i) x = T i (x.1, radialShrink S₁ x.2) := fun i x => by
    show W (Fin.castAdd n i) x = _
    simp only [W, Fin.append_left]
  have hWr : ∀ i x, T' (Fin.natAdd n i) x = turnPoint T i (-1 * x.1, F₂ x.2) := fun i x => by
    show W (Fin.natAdd n i) x = _
    simp only [W, Fin.append_right]
  -- the complement of the new link
  have hnotL : ∀ {y : Y}, y ∈ (slamLink T hq).complement → ∀ i t, y ≠ L i t := fun hy i t e =>
    (Knot.Link.mem_complement _ _).1 hy (Fin.castAdd n i) t
      ((slamLink_castAdd T hq i t).trans e.symm)
  have hnotq : ∀ {i : Fin n} {p : ℝ × ℂ}, p.2 ≠ 0 →
      turnPoint T i p ∈ (slamLink T hq).complement → ψ p.2 ≠ 0 := by
    intro i p hp hy e
    refine (Knot.Link.mem_complement _ _).1 hy (Fin.natAdd n i) (-p.1) ?_
    rw [slamLink_natAdd, neg_neg]
    exact turnPoint_congr T i (ψ.injective (hψq.trans e.symm)) ⟨0, by simp⟩
  have hmove : ∀ {y : Y}, (∀ i p, p.2 ≠ 0 → turnPoint T i p = y → ψ p.2 = p.2) ∨
      ∃ i p, p.2 ≠ 0 ∧ turnPoint T i p = y := fun {y} => by
    by_cases h : ∃ i p, p.2 ≠ 0 ∧ turnPoint T i p = y
    · exact Or.inr h
    · exact Or.inl fun i p hp e => absurd ⟨i, p, hp, e⟩ h
  -- the map on the complement
  have hC : IsClosed (⋃ i, {y | ∃ t z, ‖z‖ ≤ R ∧ T i (t, z) = y}) :=
    isClosed_iUnion_of_finite fun i => T.isClosed_image_disc i R
  have hσd : ∀ y ∈ (slamLink T hq).complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (slamMap T ψ) y ∧
      oY.PreservesAt oY (slamMap T ψ) y := by
    intro y hy
    by_cases hy' : ∃ i p, p.2 ≠ 0 ∧ turnPoint T i p = y
    · obtain ⟨i, p, hp, rfl⟩ := hy'
      have h1 := turnPoint_regular T hT i hp
      have h2 := turnPoint_regular_comp T hT i (c := 1) hψs (x := p) (hnotq hp hy)
        (by rw [one_mul]; exact hdet _)
      have hev : slamMap T ψ ∘ turnPoint T i =ᶠ[𝓝 p]
          fun z => turnPoint T i (1 * z.1, ψ z.2) := by
        filter_upwards [continuous_snd.continuousAt.eventually_ne hp] with z hz
        simp [slamMap_turnPoint T ψ i hz]
      have hs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (slamMap T ψ) (turnPoint T i p) :=
        Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) h1.1
          (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt h1.2) h2.1 hev
      exact ⟨hs, Manifold.Orientation.PreservesAt.of_comp_right (j := turnPoint T i) h1.2
        (h2.2.congr_of_eventuallyEq hev.symm) (hs.mdifferentiableAt (by simp))
        (h1.1.mdifferentiableAt (by simp))⟩
    · have hout : y ∉ ⋃ i, {y | ∃ t z, ‖z‖ ≤ R ∧ T i (t, z) = y} := by
        rintro ⟨-, ⟨i, rfl⟩, t, z, -, rfl⟩
        rcases eq_or_ne z 0 with rfl | hz
        · exact hnotL hy i t (T.core i t)
        · obtain ⟨p, hp, -, e⟩ := exists_eq_turnPoint T i t hz
          exact hy' ⟨i, p, hp, e.symm⟩
      have hev : slamMap T ψ =ᶠ[𝓝 y] id := by
        filter_upwards [hC.isOpen_compl.mem_nhds hout] with z hz
        refine slamMap_eq_self T ψ fun i p _ e => hR _ (lt_of_not_ge fun hle => hz ?_)
        exact mem_iUnion.2 ⟨i, _, _, by
          rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, norm_norm, mul_one], e⟩
      exact ⟨contMDiffAt_id.congr_of_eventuallyEq hev,
        (oY.preservesAt_id y).congr_of_eventuallyEq hev.symm⟩
  have hinj : Injective fun y : (slamLink T hq).complement => slamMap T ψ y := by
    rintro ⟨y, hy⟩ ⟨y', hy'⟩ e
    simp only at e
    refine Subtype.ext ?_
    rcases hmove (y := y) with h | ⟨i, p, hp, rfl⟩
    · rcases hmove (y := y') with h' | ⟨j, p', hp', rfl⟩
      · rwa [slamMap_eq_self T ψ h, slamMap_eq_self T ψ h'] at e
      · rw [slamMap_eq_self T ψ h, slamMap_turnPoint T ψ j hp'] at e
        exact e.trans (turnPoint_congr T j (ψ.injective (h j _ (hnotq hp' hy') e.symm))
          ⟨0, by simp⟩)
    · rcases hmove (y := y') with h' | ⟨j, p', hp', rfl⟩
      · rw [slamMap_eq_self T ψ h', slamMap_turnPoint T ψ i hp] at e
        exact (turnPoint_congr T i (ψ.injective (h' i _ (hnotq hp hy) e)).symm
          ⟨0, by simp⟩).trans e
      · rw [slamMap_turnPoint T ψ i hp, slamMap_turnPoint T ψ j hp'] at e
        obtain ⟨rfl, hu, hk⟩ := turnPoint_injective T (hnotq hp' hy') e
        exact turnPoint_congr T i (ψ.injective hu) hk
  have hE : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : (slamLink T hq).complement => slamMap T ψ y :=
    fun y => (hσd _ y.2).1.comp y (contMDiff_subtype_val y)
  have hEo : ∀ y : (slamLink T hq).complement,
      (oY.restrictOpens (slamLink T hq).complement).PreservesAt oY
        (fun z : (slamLink T hq).complement => slamMap T ψ z) y := fun y =>
    Manifold.Orientation.PreservesAt.comp (f := (Subtype.val : (slamLink T hq).complement → Y))
      (g := slamMap T ψ) (hσd _ y.2).2 (oY.restrictOpens_preserves _ y)
      ((hσd _ y.2).1.mdifferentiableAt (by simp))
      (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n := ∞) (by simp))
  -- the new solid tori
  let h : Fin (n + n) → ℝ × ℂ → Y :=
    Fin.append (fun i x => turnPoint T i (1 * x.1, F₁ x.2))
      fun i x => T i (x.1, radialShrink S₂ x.2)
  have hhmixed : ∀ i j (x y : ℝ × ℂ),
      turnPoint T i (1 * x.1, F₁ x.2) ≠ T j (y.1, radialShrink S₂ y.2) := by
    intro i j x y e
    rcases eq_or_ne (radialShrink S₂ y.2) 0 with h | h
    · rw [h] at e
      exact turnPoint_ne_core T i j (p := (1 * x.1, F₁ x.2)) (hF₁0 x.2) y.1 e
    · obtain ⟨p, hp, hpn, e'⟩ := exists_eq_turnPoint T j y.1 h
      have hp' := (turnPoint_injective T (hF₁0 x.2) (e'.symm.trans e.symm)).2.1
      have := hn₂ y.2
      rw [← hpn, hp'] at this
      exact lt_asymm this (hF₁n x.2)
  refine ⟨T', ⟨inferInstance, hWo, h, fun _ => -1, fun _ => 0,
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hE.continuous hinj
      (Manifold.isOpenMap_of_bijective_mfderiv (hE.of_le (by simp))
        fun y => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hEo y)),
    hE, ⟨oY.restrictOpens _, oY.restrictOpens_preserves _, hEo⟩, ?_, ?_, ?_, fun i => by simp,
    ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine Fin.addCases (fun i x => ?_) fun i => ?_
    · simpa only [h, Fin.append_left] using
        (turnPoint_regular_comp T hT i hF₁s (hF₁0 x.2) (hF₁det x.2)).1
    · simpa only [h, Fin.append_right, Function.comp_def] using (T.contMDiff_self i).comp
        (contDiff_fst.prodMk ((hsh hS₂0).comp contDiff_snd)).contMDiff
  · refine Fin.addCases (fun i x => ?_) fun i => ?_
    · simpa only [h, Fin.append_left] using
        (turnPoint_regular_comp T hT i hF₁s (hF₁0 x.2) (hF₁det x.2)).2
    · simpa only [h, Fin.append_right] using hAo S₂ hS₂0 i
  · refine eq_univ_of_forall fun m => ?_
    by_cases hm : ∃ i p, p.2 ≠ 0 ∧ turnPoint T i p = m
    · obtain ⟨i, p, hp, rfl⟩ := hm
      rcases eq_or_ne (ψ.symm p.2) 0 with e | e
      · refine Or.inr (mem_iUnion.2 ⟨Fin.castAdd n i, (p.1, 0), ?_⟩)
        simp only [h, Fin.append_left, hF₁, Knot.radialShrink_zero, one_mul]
        rw [← e, ψ.apply_symm_apply]
      · refine Or.inl ⟨⟨turnPoint T i (p.1, ψ.symm p.2), ?_⟩, ?_⟩
        · rw [Knot.Link.mem_complement]
          refine Fin.addCases (fun j t e' => ?_) fun j t e' => ?_
          · rw [slamLink_castAdd, ← T.core] at e'
            exact turnPoint_ne_core T i j (p := (p.1, ψ.symm p.2)) e t e'.symm
          · rw [slamLink_natAdd] at e'
            have h2 := (turnPoint_injective T (p := (-t, q)) (q := (p.1, ψ.symm p.2)) e e').2.1
            simp only at h2
            rw [h2, ψ.apply_symm_apply] at hψq
            exact hp hψq
        · show slamMap T ψ (turnPoint T i (p.1, ψ.symm p.2)) = _
          rw [slamMap_turnPoint T ψ i (p := (p.1, ψ.symm p.2)) e]
          simp
    · by_cases hL : ∃ i t, L i t = m
      · obtain ⟨i, t, rfl⟩ := hL
        refine Or.inr (mem_iUnion.2 ⟨Fin.natAdd n i, (t, 0), ?_⟩)
        simp only [h, Fin.append_right, Knot.radialShrink_zero, T.core]
      · refine Or.inl ⟨⟨m, ?_⟩, slamMap_eq_self T ψ fun i p hp e => absurd ⟨i, p, hp, e⟩ hm⟩
        rw [Knot.Link.mem_complement]
        refine Fin.addCases (fun j t e' => ?_) fun j t e' => ?_
        · rw [slamLink_castAdd] at e'
          exact hL ⟨j, t, e'⟩
        · rw [slamLink_natAdd] at e'
          exact hm ⟨j, (-t, q), hq, e'⟩
  · refine Fin.addCases (fun i y t u θ hy => ?_) fun i y t u θ hy => ?_
    all_goals
      simp only [Pi.one_apply, Pi.zero_apply, Int.cast_one, Int.cast_zero, Int.cast_neg,
        one_mul, zero_mul, add_zero, zero_add] at hy
    · rw [hWl] at hy
      obtain ⟨u', hu'⟩ := Knot.exists_radialShrink_exp hS₁0 u
      simp only [h, Fin.append_left, hF₁]
      rw [hy, hu', hu', Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_add,
        ← Complex.ofReal_exp, neg_one_mul, ← turnPoint_exp T i t (Real.exp_pos u') θ,
        slamMap_turnPoint T ψ i (by simp [Complex.exp_ne_zero])]
      simp [Complex.exp_add]
    · rw [hWr] at hy
      obtain ⟨u', hu'⟩ := Knot.exists_radialShrink_exp hS₂0 u
      simp only [h, Fin.append_right]
      rw [hy, slamMap_turnPoint T ψ i (p := (-1 * θ, F₂ _)) (hF₂0 _)]
      simp only [hF₂, ψ.apply_symm_apply, hu']
      rw [show conj (Complex.exp ((u' : ℂ) + ((-1 * t : ℝ) : ℂ) * I)) =
          (Real.exp u' : ℂ) * Complex.exp (t * I) by
            rw [← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add]; simp,
        turnPoint_exp T i _ (Real.exp_pos u') t, Complex.exp_add ((u' : ℂ)),
        ← Complex.ofReal_exp]
      congr 3
      push_cast
      ring_nf
  · refine Fin.addCases (fun i => Fin.addCases (fun j t t' w w' e => ?_) fun j t t' w w' e => ?_)
      fun i => Fin.addCases (fun j t t' w w' e => ?_) fun j t t' w w' e => ?_ <;>
      simp only [h, Fin.append_left, Fin.append_right] at e
    · obtain ⟨rfl, hw, k, hk⟩ := turnPoint_injective T (hF₁0 w') e
      exact ⟨rfl, Knot.radialShrink_injective hS₁0 (ψ.injective hw), k, by simpa using hk⟩
    · exact absurd e (hhmixed i j (t, w) (t', w'))
    · exact absurd e.symm (hhmixed j i (t', w') (t, w))
    · obtain ⟨rfl, hw, hk⟩ := T.injective e
      exact ⟨rfl, Knot.radialShrink_injective hS₂0 hw, hk⟩
  · refine Fin.addCases (fun i t => ?_) fun i t => ?_
    all_goals
      rintro ⟨⟨y, hy⟩, e⟩
      simp only [h, Fin.append_left, Fin.append_right, hF₁, Knot.radialShrink_zero, one_mul] at e
      rcases hmove (y := y) with h' | ⟨j, p, hp, rfl⟩
    · rw [slamMap_eq_self T ψ h'] at e
      exact h0 (ψ.injective (h' i (t, ψ 0) h0 e.symm))
    · rw [slamMap_turnPoint T ψ j hp] at e
      exact hp (ψ.injective (turnPoint_injective T (p := (p.1, ψ p.2)) (q := (t, ψ 0))
h0 e).2.1)
    · rw [slamMap_eq_self T ψ h'] at e
      exact hnotL hy i t (e.trans (T.core i t))
    · rw [slamMap_turnPoint T ψ j hp] at e
      exact turnPoint_ne_core T j i (p := (p.1, ψ p.2)) (hnotq hp hy) t e
  · refine Fin.addCases (fun i x => ⟨i, _, hWl i x⟩) fun i x => ⟨i, _, hWr i x⟩
  · refine Fin.addCases (fun i x j p hp e => ?_) fun i x j p hp e => ?_
    · rw [hWl] at e
      rcases eq_or_ne (radialShrink S₁ x.2) 0 with h' | h'
      · rw [h'] at e
        exact absurd e.symm (turnPoint_ne_core T j i hp x.1)
      · obtain ⟨p', hp', hpn, e'⟩ := exists_eq_turnPoint T i x.1 h'
        refine Or.inl ?_
        rw [(turnPoint_injective T hp' (e.symm.trans e')).2.1, hpn]
        exact (hn₁ x.2).trans_le hρ₁ρ
    · rw [hWr] at e
      refine Or.inr ?_
      rw [(turnPoint_injective T (hF₂0 x.2) e.symm).2.1]
      simp only [hF₂, ψ.apply_symm_apply, Complex.norm_conj]
      exact (hn₂ x.2).trans_le hρ₂ρ

end FieldTheoryResults.Orbifold

end

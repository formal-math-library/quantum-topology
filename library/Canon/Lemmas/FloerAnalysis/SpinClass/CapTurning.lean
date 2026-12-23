/-
The turns of a transverse vector on a cap about an extremum are the opposite of the turning.
-/
import Canon.Lemmas.EulerStructure.Vect.FramedDisc
import Canon.Lemmas.FloerAnalysis.SpinClass.SpinorLift
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Caps about extrema

A small sphere about an extremum, less a disc about a pole, is read in the plane through
`ζ ↦ (|ζ|² - 1, 2 ζ)`.  A field which is linear with positive determinant in these coordinates
has the spinor `(ζ̄, 1)` up to a homotopy, and the velocity of a loop of the cap has the
conjugate of the velocity in the plane as its normal coordinate, up to a positive factor and a
sign.  So the number of turns of the normal coordinate is the opposite of the turning of the
loop, for every lift of the field to spinors.

## Main results

* `FloerAnalysis.SpinClass.triple`, `FloerAnalysis.SpinClass.triple_map`: the determinant of
  three vectors.
* `FloerAnalysis.SpinClass.triple_planeVel`: its sign on the cap.
* `FloerAnalysis.SpinClass.cap_winds`: the turns.
-/

open Set Metric Function PoleDegree EulerVect ComplexConjugate
open scoped Real

noncomputable section

namespace FloerAnalysis

namespace SpinClass

/-- The plane as the cone over the unit sphere less its positive pole. -/
def planePoint (ζ : ℂ) : ℝ × ℂ := (Complex.normSq ζ - 1, 2 * ζ)

/-- The derivative of `planePoint`. -/
def planeVel (ζ h : ℂ) : ℝ × ℂ := (2 * (conj ζ * h).re, 2 * h)

/-- The point of the plane of a vector off the positive ray. -/
def toPlane (y : ℝ × ℂ) : ℂ := y.2 / ((len y - y.1 : ℝ) : ℂ)

/-- The scale of a vector off the positive ray. -/
def planeScale (y : ℝ × ℂ) : ℝ := (len y - y.1) / 2

/-- Off the positive ray the scale is positive. -/
theorem planeScale_pos {y : ℝ × ℂ} (h : y.2 ≠ 0 ∨ y.1 < 0) : 0 < planeScale y := by
  have h1 := len_sq y
  have h2 : 0 ≤ len y := Real.sqrt_nonneg _
  rw [planeScale]
  rcases h with h | h
  · have := norm_pos_iff.2 h
    nlinarith
  · linarith

/-- A vector off the positive ray is a multiple of its point of the plane. -/
theorem smul_planePoint {y : ℝ × ℂ} (h : y.2 ≠ 0 ∨ y.1 < 0) :
    planeScale y • planePoint (toPlane y) = y := by
  have hp := planeScale_pos h
  rw [planeScale] at hp
  have hd : len y - y.1 ≠ 0 := by linarith
  have h1 := len_sq y
  rw [← Complex.normSq_eq_norm_sq] at h1
  refine Prod.ext ?_ ?_
  · simp only [planeScale, planePoint, toPlane, Prod.smul_fst, smul_eq_mul, map_div₀,
      Complex.normSq_ofReal]
    field_simp
    nlinarith
  · have hd' : ((len y - y.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd
    simp only [planeScale, planePoint, toPlane, Prod.smul_snd, Complex.real_smul]
    rw [Complex.ofReal_div]
    field_simp
    push_cast
    ring

/-- `planePoint` is smooth with derivative `planeVel`. -/
theorem hasDerivAt_planePoint {η : ℝ → ℂ} {h : ℂ} {θ : ℝ} (hη : HasDerivAt η h θ) :
    HasDerivAt (fun θ => planePoint (η θ)) (planeVel (η θ) h) θ := by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hη
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hη
  have h1 : HasDerivAt (fun θ => Complex.normSq (η θ) - 1) (2 * (conj (η θ) * h).re) θ := by
    simp only [Complex.normSq_apply]
    refine (((hre.mul hre).add (him.mul him)).sub_const 1).congr_deriv ?_
    simp
    ring
  exact h1.prodMk (hη.const_mul 2)

/-- `planePoint` is continuous. -/
theorem continuous_planePoint : Continuous planePoint := by
  unfold planePoint
  fun_prop

/-- `planePoint` has no zero. -/
theorem planePoint_ne_zero (ζ : ℂ) : planePoint ζ ≠ 0 := fun h => by
  have h1 : Complex.normSq ζ - 1 = 0 := congrArg Prod.fst h
  have h2 : 2 * ζ = 0 := congrArg Prod.snd h
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h2
  simp [h2] at h1

/-- The spinor of a point of the cap. -/
theorem isSpinor_planePoint (ζ : ℂ) : IsSpinor (planePoint ζ) (conj ζ, 1) := by
  have hl : len (planePoint ζ) = Complex.normSq ζ + 1 := by
    have e : ‖(2 * ζ : ℂ)‖ ^ 2 = 4 * Complex.normSq ζ := by
      rw [← Complex.normSq_eq_norm_sq, map_mul]
      norm_num [Complex.normSq_ofReal]
    have hn := Complex.normSq_nonneg ζ
    rw [len, planePoint, e, show (Complex.normSq ζ - 1) ^ 2 + 4 * Complex.normSq ζ =
      (Complex.normSq ζ + 1) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  constructor <;> rw [hl] <;> simp only [planePoint] <;> apply Complex.ext <;>
    simp [Complex.normSq_apply] <;> ring_nf <;> simp

/-- The normal coordinate of a velocity on the cap. -/
theorem normal_planeVel (ζ h : ℂ) :
    normal (conj ζ, 1) (planeVel ζ h) = ((-2 * (1 + Complex.normSq ζ) : ℝ) : ℂ) * conj h := by
  rw [normal_eq]
  apply Complex.ext <;> simp [planeVel, Complex.normSq_apply, pow_two] <;> ring

/-- A velocity on the cap is not radial. -/
theorem planeVel_ne_smul {ζ h : ℂ} (hh : h ≠ 0) (r : ℝ) : planeVel ζ h ≠ r • planePoint ζ := by
  intro e
  have h1 : 2 * (conj ζ * h).re = r * (Complex.normSq ζ - 1) := congrArg Prod.fst e
  have h2 : 2 * h = r • (2 * ζ) := congrArg Prod.snd e
  have h3 : h = (r : ℂ) * ζ := by
    rw [Complex.real_smul] at h2
    linear_combination h2 / 2
  rw [h3] at h1
  simp [Complex.normSq_apply] at h1
  have h4 : r * (ζ.re * ζ.re + ζ.im * ζ.im + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact hh (by simp [h3, h5])
  · nlinarith

/-- The determinant of three vectors. -/
def triple (u v w : ℝ × ℂ) : ℝ :=
  u.1 * (conj v.2 * w.2).im + v.1 * (conj w.2 * u.2).im + w.1 * (conj u.2 * v.2).im

/-- The determinant of the velocities on the cap. -/
theorem triple_planeVel (ζ h k : ℂ) : triple (planePoint ζ) (planeVel ζ h) (planeVel ζ k) =
    -4 * (1 + Complex.normSq ζ) * (conj h * k).im := by
  simp [triple, planePoint, planeVel, Complex.normSq_apply]
  ring

/-- The standard basis of `ℝ × ℂ`. -/
def stdBasis : Module.Basis (Fin 3) ℝ (ℝ × ℂ) :=
  ((Module.Basis.singleton (Fin 1) ℝ).prod Complex.basisOneI).reindex finSumFinEquiv

/-- The coordinates of the standard basis. -/
theorem stdBasis_repr (u : ℝ × ℂ) :
    stdBasis.repr u 0 = u.1 ∧ stdBasis.repr u 1 = u.2.re ∧ stdBasis.repr u 2 = u.2.im := by
  have e0 : finSumFinEquiv.symm (0 : Fin (1 + 2)) = Sum.inl 0 := rfl
  have e1 : finSumFinEquiv.symm (1 : Fin (1 + 2)) = Sum.inr 0 := rfl
  have e2 : finSumFinEquiv.symm (2 : Fin (1 + 2)) = Sum.inr 1 := rfl
  simp only [stdBasis, Module.Basis.repr_reindex_apply]
  rw [e0, e1, e2]
  simp

/-- The determinant is that of the standard basis. -/
theorem det_stdBasis (u v w : ℝ × ℂ) : stdBasis.det ![u, v, w] = triple u v w := by
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, stdBasis_repr, triple]
  ring

/-- A linear map multiplies the determinant by its own. -/
theorem triple_map (f : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ) (u v w : ℝ × ℂ) :
    triple (f u) (f v) (f w) = LinearMap.det f * triple u v w := by
  rw [← det_stdBasis, ← det_stdBasis, ← Module.Basis.det_comp]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- A spinor gives its vector no normal coordinate. -/
theorem normal_eq_zero {v : ℝ × ℂ} {s : ℂ × ℂ} (h : IsSpinor v s) : normal s v = 0 := by
  obtain ⟨h1, h2⟩ := h
  push_cast at h1 h2
  rw [normal_eq]
  linear_combination s.1 * h2 - s.2 * h1

variable {r R : ℝ → ℝ} {η : ℝ → ℂ}

/-- A lift of a field at the time `0` extends to all times. -/
theorem exists_lift_family {K : Set (ℝ × ℂ)} (hK : IsCompact K) {f : ℝ × (ℝ × ℂ) → ℝ × ℂ}
    (hf : ContinuousOn f (Icc 0 1 ×ˢ K)) (hf0 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ K, f q ≠ 0)
    {s₀ : ℝ × ℂ → ℂ × ℂ} (hs₀ : ContinuousOn s₀ K)
    (h₀ : ∀ p ∈ K, IsSpinor (f (0, p)) (s₀ p) ∧ s₀ p ≠ 0) :
    ∃ S : ℝ × (ℝ × ℂ) → ℂ × ℂ, ContinuousOn S (Icc 0 1 ×ˢ K) ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ K, IsSpinor (f q) (S q) ∧ S q ≠ 0 := by
  have hmem : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ K),
      ((1 - q.1) * q.2.1, q.2.2) ∈ Icc (0 : ℝ) 1 ×ˢ K := fun q hq =>
    ⟨⟨mul_nonneg (by linarith [hq.1.2]) hq.2.1.1,
      mul_le_one₀ (by linarith [hq.1.1]) hq.2.1.1 hq.2.1.2⟩, hq.2.2⟩
  obtain ⟨S, hSc, hS, -⟩ := exists_lift_rel (K := Icc (0 : ℝ) 1 ×ˢ K)
    (f := fun q : ℝ × (ℝ × (ℝ × ℂ)) => f ((1 - q.1) * q.2.1, q.2.2))
    (isCompact_Icc.prod hK) (hf.comp (by fun_prop) hmem) (fun q hq => hf0 _ (hmem q hq))
    (s₁ := fun q => s₀ q.2) (hs₀.comp continuous_snd.continuousOn fun q hq => hq.2)
    fun q hq => by simpa using h₀ q.2 hq.2
  exact ⟨S, hSc, fun q hq => by simpa using hS q hq⟩

/-- Two lifts over a convex set give a loop in it the same turns of the normal coordinate. -/
theorem winds_change {K : Set (ℝ × ℂ)} (hK : Convex ℝ K) {g : ℝ × ℂ → ℝ × ℂ}
    (hg : ∀ p ∈ K, g p ≠ 0) {s s' : ℝ × ℂ → ℂ × ℂ} (hs : ContinuousOn s K)
    (hs' : ContinuousOn s' K) (h : ∀ p ∈ K, IsSpinor (g p) (s p) ∧ s p ≠ 0)
    (h' : ∀ p ∈ K, IsSpinor (g p) (s' p) ∧ s' p ≠ 0) {P : ℝ → ℝ × ℂ} (hP : Continuous P)
    (hPp : Periodic P (2 * π)) (hmem : ∀ θ, P θ ∈ K) (Y : ℝ → ℝ × ℂ) {m : ℤ}
    (hm : Winds (fun θ => normal (s (P θ)) (Y θ)) m) :
    Winds (fun θ => normal (s' (P θ)) (Y θ)) m := by
  set μ : ℝ × ℂ → ℂ := fun p => spinorFactor (s p) (s' p) with hμ
  have heq : ∀ p ∈ K, s' p = (μ p * (s p).1, μ p * (s p).2) := fun p hp =>
    eq_spinorFactor (hg p hp) (h p hp).1 (h p hp).2 (h' p hp).1
  have hμ0 : ∀ p ∈ K, μ p ≠ 0 := fun p hp e => (h' p hp).2 (by rw [heq p hp, e]; simp)
  have hw := winds_zero_of_convex hK
    ((continuousOn_spinorFactor hs hs' fun p hp => (h p hp).2).pow 2)
    (fun p hp => pow_ne_zero 2 (hμ0 p hp)) hP hmem hPp
  have hmul := hw.mul hm
  rw [zero_add] at hmul
  convert hmul using 1
  funext θ
  rw [heq _ (hmem θ), normal_mul]
  rfl

/-- Along a homotopy of injective linear maps the turns of the normal coordinate stay. -/
theorem winds_stage {a b ρ : ℝ} (L : ℝ → ℝ × ℂ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ)
    (hL : ContinuousOn (uncurry L) (Icc 0 1 ×ˢ (Icc a b ×ˢ closedBall 0 ρ)))
    (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc a b ×ˢ closedBall (0 : ℂ) ρ, Injective (L τ p))
    {s₀ s₁ : ℝ × ℂ → ℂ × ℂ} (hs₀ : ContinuousOn s₀ (Icc a b ×ˢ closedBall 0 ρ))
    (hs₁ : ContinuousOn s₁ (Icc a b ×ˢ closedBall 0 ρ))
    (h₀ : ∀ p ∈ Icc a b ×ˢ closedBall (0 : ℂ) ρ,
      IsSpinor (L 0 p (planePoint p.2)) (s₀ p) ∧ s₀ p ≠ 0)
    (h₁ : ∀ p ∈ Icc a b ×ˢ closedBall (0 : ℂ) ρ,
      IsSpinor (L 1 p (planePoint p.2)) (s₁ p) ∧ s₁ p ≠ 0)
    (hr : Continuous r) (hrp : Periodic r (2 * π)) (hη : ContDiff ℝ 1 η)
    (hreg : ∀ θ, deriv η θ ≠ 0) (hηp : Periodic η (2 * π))
    (hmem : ∀ θ, (r θ, η θ) ∈ Icc a b ×ˢ closedBall (0 : ℂ) ρ) {n : ℤ}
    (h : Winds (fun θ => normal (s₀ (r θ, η θ))
      (L 0 (r θ, η θ) (planeVel (η θ) (deriv η θ)))) n) :
    Winds (fun θ => normal (s₁ (r θ, η θ)) (L 1 (r θ, η θ) (planeVel (η θ) (deriv η θ)))) n := by
  set K := Icc a b ×ˢ closedBall (0 : ℂ) ρ with hK
  have hKc : Convex ℝ K := (convex_Icc a b).prod (convex_closedBall (0 : ℂ) ρ)
  have h01 := left_mem_Icc.2 (zero_le_one' ℝ)
  have h11 := right_mem_Icc.2 (zero_le_one' ℝ)
  set f : ℝ × (ℝ × ℂ) → ℝ × ℂ := fun q => L q.1 q.2 (planePoint q.2.2) with hf
  have hfc : ContinuousOn f (Icc 0 1 ×ˢ K) :=
    hL.clm_apply (continuous_planePoint.comp (continuous_snd.comp continuous_snd)).continuousOn
  have hf0 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ K, f q ≠ 0 := fun q hq e =>
    planePoint_ne_zero q.2.2 (hinj q.1 hq.1 q.2 hq.2 (e.trans (map_zero _).symm))
  obtain ⟨S, hSc, hS⟩ := exists_lift_family (K := K) (isCompact_Icc.prod (isCompact_closedBall _ _))
    hfc hf0 hs₀ h₀
  have hSτ : ∀ τ ∈ Icc (0 : ℝ) 1, ContinuousOn (fun p => S (τ, p)) K := fun τ hτ =>
    hSc.comp (by fun_prop) fun p hp => ⟨hτ, hp⟩
  have hder : Periodic (deriv η) (2 * π) := fun θ => by
    have h2 := deriv_comp_add_const η (2 * π) θ
    rw [show (fun x => η (x + 2 * π)) = η from funext hηp] at h2
    exact h2.symm
  have hP : Continuous fun θ => (r θ, η θ) := hr.prodMk hη.continuous
  have hPp : Periodic (fun θ => (r θ, η θ)) (2 * π) := fun θ => by
    show (r (θ + 2 * π), η (θ + 2 * π)) = _
    rw [hrp θ, hηp θ]
  set G : ℝ → ℝ → ℂ := fun τ θ =>
    normal (S (τ, (r θ, η θ))) (L τ (r θ, η θ) (planeVel (η θ) (deriv η θ))) with hG
  have hG0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, G τ θ ≠ 0 := fun τ hτ θ =>
    normal_ne_zero (hf0 _ ⟨hτ, hmem θ⟩) (hS _ ⟨hτ, hmem θ⟩).1 (hS _ ⟨hτ, hmem θ⟩).2 fun c e =>
      planeVel_ne_smul (hreg θ) c (hinj τ hτ _ (hmem θ) (by rw [map_smul]; exact e))
  have hpc : Continuous fun q : ℝ × ℝ => (q.1, (r q.2, η q.2)) :=
    continuous_fst.prodMk (hP.comp continuous_snd)
  have hd := hη.continuous_deriv le_rfl
  have hηc := hη.continuous
  have hvel : Continuous fun q : ℝ × ℝ => planeVel (η q.2) (deriv η q.2) := by
    unfold planeVel
    fun_prop
  have hmap : MapsTo (fun q : ℝ × ℝ => (q.1, (r q.2, η q.2))) (Icc (0 : ℝ) 1 ×ˢ univ)
      (Icc (0 : ℝ) 1 ×ˢ K) := fun q hq => ⟨hq.1, hmem q.2⟩
  have hA1 : ContinuousOn (fun q : ℝ × ℝ => S (q.1, (r q.2, η q.2))) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    hSc.comp hpc.continuousOn hmap
  have hA2 : ContinuousOn (fun q : ℝ × ℝ => uncurry L (q.1, (r q.2, η q.2)))
      (Icc (0 : ℝ) 1 ×ˢ univ) := hL.comp hpc.continuousOn hmap
  have hA3 : ContinuousOn (fun q : ℝ × ℝ => uncurry L (q.1, (r q.2, η q.2))
      (planeVel (η q.2) (deriv η q.2))) (Icc (0 : ℝ) 1 ×ˢ univ) := hA2.clm_apply hvel.continuousOn
  have hGc : ContinuousOn (uncurry G) (Icc 0 1 ×ˢ univ) :=
    Continuous.comp_continuousOn (g := fun p : (ℂ × ℂ) × (ℝ × ℂ) => normal p.1 p.2)
      (f := fun q : ℝ × ℝ => (S (q.1, (r q.2, η q.2)),
        uncurry L (q.1, (r q.2, η q.2)) (planeVel (η q.2) (deriv η q.2))))
      continuous_normal (hA1.prodMk hA3)
  have hGp : ∀ τ ∈ Icc (0 : ℝ) 1, Periodic (G τ) (2 * π) := fun τ _ θ => by
    simp only [hG, hrp θ, hηp θ, hder θ]
  refine winds_change hKc (fun p hp => hf0 (1, p) ⟨h11, hp⟩) (hSτ 1 h11) hs₁
    (fun p hp => hS (1, p) ⟨h11, hp⟩) h₁ hP hPp hmem _ (winds_of_homotopy hGc hG0 hGp ?_)
  exact winds_change hKc (fun p hp => hf0 (0, p) ⟨h01, hp⟩) hs₀ (hSτ 0 h01) h₀
    (fun p hp => hS (0, p) ⟨h01, hp⟩) hP hPp hmem _ h

/-- **The turns on a cap.**  For every lift of a linear field of positive determinant the normal
coordinate of the velocity turns opposite to the loop. -/
theorem cap_winds {a b ρ : ℝ} {A : Set (ℝ × ℂ)} (hA : Convex ℝ A) (hA0 : 0 ∈ A)
    (hKA : ∀ p ∈ Icc a b ×ˢ closedBall (0 : ℂ) ρ, p.1 • planePoint p.2 ∈ A)
    {L : ℝ × ℂ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ} (hL : ContinuousOn L A) (hinj : ∀ y ∈ A, Injective (L y))
    (hdet : 0 < LinearMap.det (L 0).toLinearMap) {s : ℝ × ℂ → ℂ × ℂ}
    (hs : ContinuousOn s (Icc a b ×ˢ closedBall 0 ρ))
    (hsp : ∀ p ∈ Icc a b ×ˢ closedBall (0 : ℂ) ρ,
      IsSpinor (L (p.1 • planePoint p.2) (planePoint p.2)) (s p) ∧ s p ≠ 0)
    (hr : Continuous r) (hrp : Periodic r (2 * π)) (hη : ContDiff ℝ 1 η)
    (hreg : ∀ θ, deriv η θ ≠ 0) (hηp : Periodic η (2 * π))
    (hmem : ∀ θ, (r θ, η θ) ∈ Icc a b ×ˢ closedBall (0 : ℂ) ρ) {n : ℤ}
    (h : Winds (deriv η) n) :
    Winds (fun θ => normal (s (r θ, η θ))
      (L (r θ • planePoint (η θ)) (planeVel (η θ) (deriv η θ)))) (-n) := by
  set K := Icc a b ×ˢ closedBall (0 : ℂ) ρ with hK
  obtain ⟨γ, hγc, hγ0, hγ1, hγi⟩ := exists_path_of_det_pos (L 0) hdet
  have hsc : ContinuousOn (fun p : ℝ × ℂ => (conj p.2, (1 : ℂ))) K :=
    ((Complex.continuous_conj.comp continuous_snd).prodMk continuous_const).continuousOn
  -- the turns for the identity
  have h0 : Winds (fun θ => normal (conj (η θ), 1) (planeVel (η θ) (deriv η θ))) (-n) := by
    have hw := winds_zero_of_convex (E := ℂ) (C := univ) convex_univ
      (μ := fun z => ((-2 * (1 + Complex.normSq z) : ℝ) : ℂ))
      (Continuous.continuousOn (by fun_prop))
      (fun z _ => Complex.ofReal_ne_zero.2 (by nlinarith [Complex.normSq_nonneg z]))
      hη.continuous (fun _ => mem_univ _) hηp
    have := hw.mul h.conj
    rw [zero_add] at this
    simpa only [normal_planeVel] using this
  -- a lift for the linear map at the centre
  obtain ⟨s₀, hs₀, hs₀p, -⟩ := exists_lift_rel (K := K) (f := fun q => γ (1 - q.1) (planePoint q.2.2))
    (isCompact_Icc.prod (isCompact_closedBall _ _))
    (((hγc.comp (by fun_prop : Continuous fun q : ℝ × (ℝ × ℂ) => 1 - q.1)).clm_apply
      (continuous_planePoint.comp (continuous_snd.comp continuous_snd))).continuousOn)
    (fun q _ e => planePoint_ne_zero q.2.2 (hγi _ (e.trans (map_zero _).symm))) hsc
    fun p _ => by
      simp only [sub_self, hγ0, ContinuousLinearMap.id_apply]
      exact ⟨isSpinor_planePoint p.2, fun e => one_ne_zero (congrArg Prod.snd e)⟩
  have h₀ : ∀ p ∈ K, IsSpinor (L 0 (planePoint p.2)) (s₀ p) ∧ s₀ p ≠ 0 := fun p hp => by
    simpa [hγ1] using hs₀p p hp
  have hline : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, τ • (p.1 • planePoint p.2) ∈ A := fun τ hτ p hp =>
    hA.smul_mem_of_zero_mem hA0 (hKA p hp) hτ
  have e1 := winds_stage (fun τ _ => γ τ) (hγc.comp continuous_fst).continuousOn
    (fun τ _ _ _ => hγi τ) hsc hs₀
    (fun p _ => by
      simp only [hγ0, ContinuousLinearMap.id_apply]
      exact ⟨isSpinor_planePoint p.2, fun e => one_ne_zero (congrArg Prod.snd e)⟩)
    (fun p hp => by simpa [hγ1] using h₀ p hp) hr hrp hη hreg hηp hmem
    (by simpa [hγ0] using h0)
  have hmul : Continuous fun q : ℝ × (ℝ × ℂ) => q.1 • (q.2.1 • planePoint q.2.2) := by
    have := continuous_planePoint
    fun_prop
  have e2 := winds_stage (fun τ p => L (τ • (p.1 • planePoint p.2)))
    (hL.comp hmul.continuousOn fun q hq => hline q.1 hq.1 q.2 hq.2)
    (fun τ hτ p hp => hinj _ (hline τ hτ p hp)) hs₀ hs
    (fun p hp => by simpa using h₀ p hp) (fun p hp => by simpa using hsp p hp)
    hr hrp hη hreg hηp hmem (by simpa [hγ1] using e1)
  simpa using e2

end SpinClass

end FloerAnalysis

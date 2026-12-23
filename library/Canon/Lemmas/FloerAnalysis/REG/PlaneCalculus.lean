/-
Directional derivatives and the Laplacian of maps of the plane.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Directional derivatives and the Laplacian of maps of the plane

Calculus lemmas for the maximum principle arguments in the regularity theory of holomorphic
strips: the derivative in a fixed direction as an operator on maps, its commutation, product and
chain rules, the Laplacian `∂²/∂s² + ∂²/∂t²` on maps of `ℝ × ℝ`, and its sign at a local maximum.
-/

open Filter
open scoped Topology

namespace FloerAnalysis

section Direction

variable {Z F G : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivative of `f` in the direction `e`, as a function of the point. -/
noncomputable def dirDeriv (e : Z) (f : Z → F) : Z → F := fun p => fderiv ℝ f p e

variable {e e' : Z} {p : Z} {f g : Z → F}

/-- Maps that agree near a point have the same directional derivatives near it. -/
theorem dirDeriv_congr (h : f =ᶠ[𝓝 p] g) : dirDeriv e f =ᶠ[𝓝 p] dirDeriv e g :=
  (h.fderiv (𝕜 := ℝ)).mono fun q hq => by simp [dirDeriv, hq]

/-- A directional derivative is one order less smooth. -/
theorem contDiffAt_dirDeriv {n m : WithTop ℕ∞} (hf : ContDiffAt ℝ n f p) (hn : m + 1 ≤ n) :
    ContDiffAt ℝ m (dirDeriv e f) p :=
  (hf.fderiv_right hn).clm_apply contDiffAt_const

/-- Derivatives in two directions commute for a map of class `C²`. -/
theorem dirDeriv_comm (hf : ContDiffAt ℝ 2 f p) :
    dirDeriv e (dirDeriv e' f) p = dirDeriv e' (dirDeriv e f) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h (a b : Z) : dirDeriv a (dirDeriv b f) p = fderiv ℝ (fderiv ℝ f) p a b := by
    unfold dirDeriv
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h]
  exact hf.isSymmSndFDerivAt (by simp) e e'

/-- The directional derivative of a sum. -/
theorem dirDeriv_add (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dirDeriv e (fun q => f q + g q) p = dirDeriv e f p + dirDeriv e g p := by
  simp [dirDeriv, fderiv_fun_add hf hg]

/-- The directional derivative of the opposite map. -/
theorem dirDeriv_neg : dirDeriv e (fun q => -f q) p = -dirDeriv e f p := by
  simp [dirDeriv, fderiv_fun_neg]

/-- The chain rule for a directional derivative. -/
theorem dirDeriv_comp {φ : F → G} (hφ : DifferentiableAt ℝ φ (f p))
    (hf : DifferentiableAt ℝ f p) :
    dirDeriv e (fun q => φ (f q)) p = fderiv ℝ φ (f p) (dirDeriv e f p) := by
  change fderiv ℝ (φ ∘ f) p e = _
  rw [fderiv_comp p hφ hf]
  rfl

/-- A fixed linear map commutes with a directional derivative. -/
theorem dirDeriv_clm (A : F →L[ℝ] G) (hf : DifferentiableAt ℝ f p) :
    dirDeriv e (fun q => A (f q)) p = A (dirDeriv e f p) := by
  rw [dirDeriv_comp A.differentiableAt hf, A.fderiv]

/-- The product rule for the application of operators to vectors. -/
theorem dirDeriv_clm_apply {A : Z → F →L[ℝ] G} (hA : DifferentiableAt ℝ A p)
    (hf : DifferentiableAt ℝ f p) :
    dirDeriv e (fun q => A q (f q)) p = A p (dirDeriv e f p) + dirDeriv e A p (f p) := by
  simp [dirDeriv, fderiv_clm_apply hA hf]

/-- The product rule for real functions. -/
theorem dirDeriv_mul {a b : Z → ℝ} (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
    dirDeriv e (fun q => a q * b q) p = dirDeriv e a p * b p + a p * dirDeriv e b p := by
  simp [dirDeriv, fderiv_fun_mul ha hb]
  ring

/-- At a local maximum of a `C²` function no second directional derivative is positive. -/
theorem dirDeriv_dirDeriv_nonpos_of_isLocalMax {a : Z → ℝ} (ha : ContDiffAt ℝ 2 a p)
    (h : IsLocalMax a p) : dirDeriv e (dirDeriv e a) p ≤ 0 := by
  set γ : ℝ → Z := fun x => p + x • e with hγ
  have hγd (x : ℝ) : HasDerivAt γ e x := by
    simpa [hγ] using ((hasDerivAt_id x).smul_const e).const_add p
  have hγc : ContinuousAt γ 0 := (hγd 0).continuousAt
  have hγ0 : γ 0 = p := by simp [hγ]
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 a (γ x) :=
    hγc.eventually (hγ0.symm ▸ ha.eventually (by simp))
  have hd1 : deriv (a ∘ γ) =ᶠ[𝓝 0] fun x => dirDeriv e a (γ x) := by
    filter_upwards [hev] with x hx
    exact ((hx.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x (hγd x)).deriv
  have hd2 : deriv (deriv (a ∘ γ)) 0 = dirDeriv e (dirDeriv e a) p := by
    rw [hd1.deriv_eq, ← hγ0]
    have hdd : DifferentiableAt ℝ (dirDeriv e a) (γ 0) :=
      (contDiffAt_dirDeriv (m := 1) (hγ0.symm ▸ ha) (by norm_num)).differentiableAt (by norm_num)
    exact (hdd.hasFDerivAt.comp_hasDerivAt 0 (hγd 0)).deriv
  by_contra hpos
  rw [not_le, ← hd2] at hpos
  have hmax : IsLocalMax (a ∘ γ) 0 := IsLocalMax.comp_continuous (hγ0.symm ▸ h) hγc
  have hcont : ContinuousAt (a ∘ γ) 0 := (hγ0.symm ▸ ha.continuousAt).comp hγc
  have hmin : IsLocalMin (a ∘ γ) 0 := isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hcont
  have hconst : (a ∘ γ) =ᶠ[𝓝 0] fun _ => (a ∘ γ) 0 := by
    filter_upwards [hmax, hmin] with x h1 h2
    exact le_antisymm h1 h2
  have hzero := hconst.deriv.deriv_eq
  simp only [deriv_const'] at hzero
  linarith

end Direction

section Plane

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Laplacian `∂²f/∂s² + ∂²f/∂t²` of a map of the plane with coordinates `(s, t)`. -/
noncomputable def planeLaplacian (f : ℝ × ℝ → F) : ℝ × ℝ → F := fun p =>
  dirDeriv (1, 0) (dirDeriv (1, 0) f) p + dirDeriv (0, 1) (dirDeriv (0, 1) f) p

variable {p : ℝ × ℝ} {f g : ℝ × ℝ → F}

/-- The Laplacian of the opposite map. -/
theorem planeLaplacian_neg : planeLaplacian (fun q => -f q) p = -planeLaplacian f p := by
  have h (e : ℝ × ℝ) : dirDeriv e (fun q => -f q) = fun q => -dirDeriv e f q :=
    funext fun q => dirDeriv_neg
  simp only [planeLaplacian, h, dirDeriv_neg]
  abel

/-- The Laplacian is additive on maps of class `C²`. -/
theorem planeLaplacian_add (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    planeLaplacian (fun q => f q + g q) p = planeLaplacian f p + planeLaplacian g p := by
  have h (e : ℝ × ℝ) : dirDeriv e (dirDeriv e fun q => f q + g q) p =
      dirDeriv e (dirDeriv e f) p + dirDeriv e (dirDeriv e g) p := by
    have hev : dirDeriv e (fun q => f q + g q) =ᶠ[𝓝 p]
        fun q => dirDeriv e f q + dirDeriv e g q := by
      filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with q h1 h2
      exact dirDeriv_add (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num))
    rw [(dirDeriv_congr hev).eq_of_nhds]
    exact dirDeriv_add
      ((contDiffAt_dirDeriv (m := 1) hf (by norm_num)).differentiableAt (by norm_num))
      ((contDiffAt_dirDeriv (m := 1) hg (by norm_num)).differentiableAt (by norm_num))
  simp only [planeLaplacian, h]
  abel

/-- A fixed linear map commutes with the Laplacian. -/
theorem planeLaplacian_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (A : F →L[ℝ] G)
    (hf : ContDiffAt ℝ 2 f p) :
    planeLaplacian (fun q => A (f q)) p = A (planeLaplacian f p) := by
  have h (e : ℝ × ℝ) : dirDeriv e (dirDeriv e fun q => A (f q)) p =
      A (dirDeriv e (dirDeriv e f) p) := by
    have hev : dirDeriv e (fun q => A (f q)) =ᶠ[𝓝 p] fun q => A (dirDeriv e f q) := by
      filter_upwards [hf.eventually (by simp)] with q hq
      exact dirDeriv_clm A (hq.differentiableAt (by norm_num))
    rw [(dirDeriv_congr hev).eq_of_nhds]
    exact dirDeriv_clm A
      ((contDiffAt_dirDeriv (m := 1) hf (by norm_num)).differentiableAt (by norm_num))
  simp only [planeLaplacian, h, map_add]

/-- At a local maximum of a `C²` function of the plane the Laplacian is not positive. -/
theorem planeLaplacian_nonpos_of_isLocalMax {a : ℝ × ℝ → ℝ} (ha : ContDiffAt ℝ 2 a p)
    (h : IsLocalMax a p) : planeLaplacian a p ≤ 0 :=
  add_nonpos (dirDeriv_dirDeriv_nonpos_of_isLocalMax ha h)
    (dirDeriv_dirDeriv_nonpos_of_isLocalMax ha h)

/-- The Laplacian of a product of two real functions. -/
theorem planeLaplacian_mul {a b : ℝ × ℝ → ℝ} (ha : ContDiffAt ℝ 2 a p)
    (hb : ContDiffAt ℝ 2 b p) :
    planeLaplacian (fun q => a q * b q) p = planeLaplacian a p * b p + a p * planeLaplacian b p +
      2 * (dirDeriv (1, 0) a p * dirDeriv (1, 0) b p) +
        2 * (dirDeriv (0, 1) a p * dirDeriv (0, 1) b p) := by
  have h (e : ℝ × ℝ) : dirDeriv e (dirDeriv e fun q => a q * b q) p =
      dirDeriv e (dirDeriv e a) p * b p + 2 * (dirDeriv e a p * dirDeriv e b p) +
        a p * dirDeriv e (dirDeriv e b) p := by
    have hev : dirDeriv e (fun q => a q * b q) =ᶠ[𝓝 p]
        fun q => dirDeriv e a q * b q + a q * dirDeriv e b q := by
      filter_upwards [ha.eventually (by simp), hb.eventually (by simp)] with q h1 h2
      exact dirDeriv_mul (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num))
    have a1 := ha.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    have b1 := hb.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    have a2 := (contDiffAt_dirDeriv (e := e) (m := 1) ha (by norm_num)).differentiableAt
      (by norm_num)
    have b2 := (contDiffAt_dirDeriv (e := e) (m := 1) hb (by norm_num)).differentiableAt
      (by norm_num)
    rw [(dirDeriv_congr hev).eq_of_nhds,
      dirDeriv_add (f := fun q => dirDeriv e a q * b q) (g := fun q => a q * dirDeriv e b q)
        (a2.mul b1) (a1.mul b2), dirDeriv_mul a2 b1, dirDeriv_mul a1 b2]
    ring
  simp only [planeLaplacian, h]
  ring

end Plane

end FloerAnalysis

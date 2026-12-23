/-
Partial derivatives of a smooth function of two real variables.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Partial derivatives of a smooth function of two real variables

For a function `f : ℝ → ℝ → E` which is jointly smooth on an open set `O` of the plane:

* `Analysis.hasDerivAt_fst_of_contDiffOn`, `Analysis.hasDerivAt_snd_of_contDiffOn`: the partial
  derivatives exist at every point of `O`;
* `Analysis.contDiffOn_deriv_fst`, `Analysis.contDiffOn_deriv_snd`: they are jointly smooth on
  `O`;
* `Analysis.hasDerivAt_comp_graph`: the chain rule along the graph of a differentiable function;
* `Analysis.deriv_deriv_comm`: the mixed second partial derivatives agree.

The partial derivatives are the values of the Fréchet derivative of the uncurried function at
the two vectors of the basis of the plane (`Analysis.hasDerivAt_fst_fderiv`,
`Analysis.hasDerivAt_snd_fderiv`).
-/

open scoped ContDiff

noncomputable section

namespace Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → ℝ → E}
  {O : Set (ℝ × ℝ)} {x y : ℝ}

/-- A jointly smooth function on an open set has a Fréchet derivative at every point of the
set. -/
theorem hasFDerivAt_of_contDiffOn (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) O) {p : ℝ × ℝ} (h : p ∈ O) :
    HasFDerivAt (fun p : ℝ × ℝ => f p.1 p.2) (fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) p) p :=
  ((hf.contDiffAt (hO.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt

/-- The partial derivative in the first variable is the Fréchet derivative applied to the first
vector of the basis. -/
theorem hasDerivAt_fst_fderiv (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) O) (h : (x, y) ∈ O) :
    HasDerivAt (fun x' => f x' y) (fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (x, y) (1, 0)) x :=
  HasFDerivAt.comp_hasDerivAt (l := fun p : ℝ × ℝ => f p.1 p.2) (f := fun x' : ℝ => (x', y)) x
    (hasFDerivAt_of_contDiffOn hO hf h) ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))

/-- The partial derivative in the second variable is the Fréchet derivative applied to the
second vector of the basis. -/
theorem hasDerivAt_snd_fderiv (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) O) (h : (x, y) ∈ O) :
    HasDerivAt (fun y' => f x y') (fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (x, y) (0, 1)) y :=
  HasFDerivAt.comp_hasDerivAt (l := fun p : ℝ × ℝ => f p.1 p.2) (f := fun y' : ℝ => (x, y')) y
    (hasFDerivAt_of_contDiffOn hO hf h) ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))

/-- A function of two real variables that is jointly smooth on an open set is differentiable in
the first variable. -/
theorem hasDerivAt_fst_of_contDiffOn (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) O) (h : (x, y) ∈ O) :
    HasDerivAt (fun x' => f x' y) (deriv (fun x' => f x' y) x) x :=
  (hasDerivAt_fst_fderiv hO hf h).differentiableAt.hasDerivAt

/-- A function of two real variables that is jointly smooth on an open set is differentiable in
the second variable. -/
theorem hasDerivAt_snd_of_contDiffOn (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) O) (h : (x, y) ∈ O) :
    HasDerivAt (fun y' => f x y') (deriv (fun y' => f x y') y) y :=
  (hasDerivAt_snd_fderiv hO hf h).differentiableAt.hasDerivAt

/-- The Fréchet derivative of a jointly smooth function, applied to a fixed vector, is jointly
smooth. -/
theorem contDiffOn_fderiv_apply (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) O) (v : ℝ × ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) p v) O :=
  (hf.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const

/-- The partial derivative in the first variable of a jointly smooth function is jointly
smooth. -/
theorem contDiffOn_deriv_fst (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) O) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => deriv (fun x' => f x' p.2) p.1) O :=
  (contDiffOn_fderiv_apply hO hf (1, 0)).congr fun p hp =>
    (hasDerivAt_fst_fderiv hO hf (x := p.1) (y := p.2) hp).deriv

/-- The partial derivative in the second variable of a jointly smooth function is jointly
smooth. -/
theorem contDiffOn_deriv_snd (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) O) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => deriv (fun y' => f p.1 y') p.2) O :=
  (contDiffOn_fderiv_apply hO hf (0, 1)).congr fun p hp =>
    (hasDerivAt_snd_fderiv hO hf (x := p.1) (y := p.2) hp).deriv

/-- The derivative of a jointly smooth function along the graph of a differentiable function. -/
theorem hasDerivAt_comp_graph (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) O) {c : ℝ → ℝ} {c' : ℝ}
    (hc : HasDerivAt c c' x) (h : (x, c x) ∈ O) :
    HasDerivAt (fun x' => f x' (c x'))
      (deriv (fun x' => f x' (c x)) x + c' • deriv (fun y' => f x y') (c x)) x := by
  have h1 := HasFDerivAt.comp_hasDerivAt (l := fun p : ℝ × ℝ => f p.1 p.2)
    (f := fun x' : ℝ => (x', c x')) x (hasFDerivAt_of_contDiffOn hO hf h)
    ((hasDerivAt_id' x).prodMk hc)
  have h2 : ((1 : ℝ), c') = (1, 0) + c' • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [(hasDerivAt_fst_fderiv hO hf h).deriv, (hasDerivAt_snd_fderiv hO hf h).deriv, ← map_smul,
    ← map_add, ← h2]
  exact h1

/-- The Fréchet derivative of a jointly smooth function, applied to a fixed vector, has a
Fréchet derivative at every point of the open set: the second derivative applied to the
vector. -/
theorem hasFDerivAt_fderiv_apply (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) O) {p : ℝ × ℝ} (h : p ∈ O) (v : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) p v)
      ((ContinuousLinearMap.apply ℝ E v).comp
        (fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ => f p.1 p.2) p)) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ fun p : ℝ × ℝ => f p.1 p.2) p :=
    ((hf.fderiv_of_isOpen hO (m := ∞) (by simp)).contDiffAt (hO.mem_nhds h)).differentiableAt
      (by simp)
  exact (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp p hd.hasFDerivAt

/-- The two mixed second partial derivatives of a jointly smooth function agree. -/
theorem deriv_deriv_comm (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) O) (h : (x, y) ∈ O) :
    deriv (fun x' => deriv (fun y' => f x' y') y) x =
      deriv (fun y' => deriv (fun x' => f x' y') x) y := by
  have hx : ∀ᶠ x' in nhds x, (x', y) ∈ O :=
    (Continuous.prodMk_left y).continuousAt.eventually (hO.mem_nhds h)
  have hy : ∀ᶠ y' in nhds y, (x, y') ∈ O :=
    (Continuous.prodMk_right x).continuousAt.eventually (hO.mem_nhds h)
  have e1 : (fun x' => deriv (fun y' => f x' y') y) =ᶠ[nhds x]
      fun x' => fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (x', y) (0, 1) :=
    hx.mono fun x' hx' => (hasDerivAt_snd_fderiv hO hf hx').deriv
  have e2 : (fun y' => deriv (fun x' => f x' y') x) =ᶠ[nhds y]
      fun y' => fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (x, y') (1, 0) :=
    hy.mono fun y' hy' => (hasDerivAt_fst_fderiv hO hf hy').deriv
  have c1 := HasFDerivAt.comp_hasDerivAt
    (l := fun p : ℝ × ℝ => fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) p (0, 1))
    (f := fun x' : ℝ => (x', y)) x (hasFDerivAt_fderiv_apply hO hf h (0, 1))
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
  have c2 := HasFDerivAt.comp_hasDerivAt
    (l := fun p : ℝ × ℝ => fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) p (1, 0))
    (f := fun y' : ℝ => (x, y')) y (hasFDerivAt_fderiv_apply hO hf h (1, 0))
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
  have d1 : HasDerivAt (fun x' => fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (x', y) (0, 1))
      (fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ => f p.1 p.2) (x, y) (1, 0) (0, 1)) x := c1
  have d2 : HasDerivAt (fun y' => fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (x, y') (1, 0))
      (fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ => f p.1 p.2) (x, y) (0, 1) (1, 0)) y := c2
  rw [e1.deriv_eq, e2.deriv_eq, d1.deriv, d2.deriv]
  exact ((hf.contDiffAt (hO.mem_nhds h)).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)).eq
    (1, 0) (0, 1)

end Analysis

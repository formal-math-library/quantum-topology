/-
Maps of Euclidean space that change one coordinate.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Maps that change one coordinate

Many explicit diffeomorphisms of Euclidean space are composed of maps that replace one
coordinate `p i` of a point `p` by a number `f p` and keep the other coordinates: shears,
stretchings of one axis by a factor depending on the other coordinates, reparametrisations of the
lines parallel to an axis.  This file treats one such step.

## Main definitions

* `CoordinateUpdate.map i f`: the map `p ↦ p + (f p - p i) • e i` of `EuclideanSpace ℝ ι`, which
  replaces the `i`-th coordinate of `p` by `f p`.

## Main results

* `CoordinateUpdate.det_fderiv_map`: the Jacobian determinant of `map i f` at `p` is the partial
  derivative of `f` at `p` in the `i`-th direction.
* `CoordinateUpdate.map_injective`, `CoordinateUpdate.map_surjective`: `map i f` is injective
  (surjective) as soon as `f` is injective (surjective) on each line parallel to the `i`-th axis.
* `CoordinateUpdate.det_fderiv_map_eq_deriv`: the same determinant as the derivative of `f` along
  the line through `p` parallel to the `i`-th axis.
* `CoordinateUpdate.map_add_injective`, `CoordinateUpdate.map_add_surjective`,
  `CoordinateUpdate.det_fderiv_map_add`: the case `f p = s (p i) + c p` with `c` independent of the
  `i`-th coordinate.
* `CoordinateUpdate.det_fderiv_comp`: the Jacobian determinant of a composition.
-/

open scoped ContDiff

namespace CoordinateUpdate

variable {ι : Type*} [DecidableEq ι]

/-- The map of Euclidean space that replaces the `i`-th coordinate of a point `p` by `f p` and
keeps the other coordinates. -/
noncomputable def map (i : ι) (f : EuclideanSpace ℝ ι → ℝ) (p : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  p + (f p - p i) • EuclideanSpace.single i (1 : ℝ)

variable {i : ι} {f : EuclideanSpace ℝ ι → ℝ}

/-- The `i`-th coordinate of `map i f p` is `f p`. -/
@[simp] theorem map_apply_self (i : ι) (f : EuclideanSpace ℝ ι → ℝ) (p : EuclideanSpace ℝ ι) :
    map i f p i = f p := by
  simp [map]

/-- The coordinates of `map i f p` other than the `i`-th are those of `p`. -/
theorem map_apply_of_ne {j : ι} (h : j ≠ i) (f : EuclideanSpace ℝ ι → ℝ)
    (p : EuclideanSpace ℝ ι) : map i f p j = p j := by
  simp [map, h]

/-- On the line through `p` parallel to the `i`-th axis, `map i f` only moves points along the
line. -/
theorem map_add_smul_single (i : ι) (f : EuclideanSpace ℝ ι → ℝ) (p : EuclideanSpace ℝ ι)
    (s : ℝ) :
    map i f (p + s • EuclideanSpace.single i (1 : ℝ)) =
      p + (f (p + s • EuclideanSpace.single i (1 : ℝ)) - p i) • EuclideanSpace.single i (1 : ℝ) := by
  unfold map
  have h : (p + s • EuclideanSpace.single i (1 : ℝ)) i = p i + s := by simp
  rw [h, add_assoc, ← add_smul]
  congr 2
  ring

/-- `map i f` is injective if `f` is injective on every line parallel to the `i`-th axis. -/
theorem map_injective
    (h : ∀ p, Function.Injective fun s : ℝ => f (p + s • EuclideanSpace.single i (1 : ℝ))) :
    Function.Injective (map i f) := by
  intro p q hpq
  have hi : f p = f q := by
    have := congrArg (fun x : EuclideanSpace ℝ ι => x i) hpq
    simpa using this
  have hq : q = p + (q i - p i) • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · have := congrArg (fun x : EuclideanSpace ℝ ι => x j) hpq
      simp only [map_apply_of_ne hj] at this
      simp [hj, this]
  have h0 : (fun s : ℝ => f (p + s • EuclideanSpace.single i (1 : ℝ))) 0 =
      (fun s : ℝ => f (p + s • EuclideanSpace.single i (1 : ℝ))) (q i - p i) := by
    simp only [zero_smul, add_zero]
    rw [← hq]
    exact hi
  have h1 : (0 : ℝ) = q i - p i := h p h0
  rw [hq, ← h1, zero_smul, add_zero]

/-- `map i f` is surjective if `f` is surjective on every line parallel to the `i`-th axis. -/
theorem map_surjective
    (h : ∀ p, Function.Surjective fun s : ℝ => f (p + s • EuclideanSpace.single i (1 : ℝ))) :
    Function.Surjective (map i f) := by
  intro y
  obtain ⟨s, hs⟩ := h y (y i)
  refine ⟨y + s • EuclideanSpace.single i (1 : ℝ), ?_⟩
  rw [map_add_smul_single]
  simp only at hs
  rw [hs, sub_self, zero_smul, add_zero]

/-- The map that replaces the `i`-th coordinate `p i` by `s (p i) + c p`, where `s` is injective
and `c` does not depend on the `i`-th coordinate, is injective. -/
theorem map_add_injective (i : ι) {s : ℝ → ℝ} (hs : Function.Injective s)
    {c : EuclideanSpace ℝ ι → ℝ}
    (hci : ∀ (q : EuclideanSpace ℝ ι) (t : ℝ), c (q + t • EuclideanSpace.single i (1 : ℝ)) = c q) :
    Function.Injective (map i fun q => s (q i) + c q) := by
  refine map_injective fun p t₁ t₂ h => ?_
  simp only [hci] at h
  have h1 : s (p i + t₁) = s (p i + t₂) := by simpa using h
  have h2 := hs h1
  linarith

/-- The map that replaces the `i`-th coordinate `p i` by `s (p i) + c p`, where `s` is surjective
and `c` does not depend on the `i`-th coordinate, is surjective. -/
theorem map_add_surjective (i : ι) {s : ℝ → ℝ} (hs : Function.Surjective s)
    {c : EuclideanSpace ℝ ι → ℝ}
    (hci : ∀ (q : EuclideanSpace ℝ ι) (t : ℝ), c (q + t • EuclideanSpace.single i (1 : ℝ)) = c q) :
    Function.Surjective (map i fun q => s (q i) + c q) := by
  refine map_surjective fun p y => ?_
  obtain ⟨u, hu⟩ := hs (y - c p)
  refine ⟨u - p i, ?_⟩
  simp only [hci]
  have h1 : (p + (u - p i) • EuclideanSpace.single i (1 : ℝ)) i = u := by simp
  rw [h1, hu]
  ring

/-- `map i f` does not move a point `p` with `f p = p i`. -/
theorem map_eq_self {p : EuclideanSpace ℝ ι} (h : f p = p i) : map i f p = p := by
  unfold map
  rw [h, sub_self, zero_smul, add_zero]

variable [Fintype ι]

/-- `map i f` is smooth when `f` is. -/
theorem contDiff_map {n : WithTop ℕ∞} (i : ι) (hf : ContDiff ℝ n f) : ContDiff ℝ n (map i f) := by
  unfold map
  fun_prop

/-- The derivative of `map i f`. -/
theorem hasFDerivAt_map (i : ι) {p : EuclideanSpace ℝ ι} (hf : DifferentiableAt ℝ f p) :
    HasFDerivAt (map i f)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) +
        (fderiv ℝ f p - EuclideanSpace.proj i).smulRight (EuclideanSpace.single i (1 : ℝ))) p := by
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ ι => f q - q i)
      (fderiv ℝ f p - EuclideanSpace.proj i) p :=
    hf.hasFDerivAt.sub (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  exact (hasFDerivAt_id p).add (h1.smul_const _)

/-- The Jacobian determinant of `map i f` at `p` is the derivative of `f` at `p` in the direction
of the `i`-th axis. -/
theorem det_fderiv_map (i : ι) {p : EuclideanSpace ℝ ι} (hf : DifferentiableAt ℝ f p) :
    (fderiv ℝ (map i f) p).det = fderiv ℝ f p (EuclideanSpace.single i (1 : ℝ)) := by
  have hlin : ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) +
      (fderiv ℝ f p - EuclideanSpace.proj i).smulRight (EuclideanSpace.single i (1 : ℝ)) :
        EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) =
      LinearMap.transvection
        ((fderiv ℝ f p - EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ) :
          EuclideanSpace ℝ ι →ₗ[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)) := by
    ext h
    simp [LinearMap.transvection.apply]
  rw [(hasFDerivAt_map i hf).fderiv, ContinuousLinearMap.det, hlin, LinearMap.transvection.det]
  simp

/-- The Jacobian determinant of `map i f` at `p` is the derivative at `0` of `f` along the line
through `p` parallel to the `i`-th axis. -/
theorem det_fderiv_map_eq_deriv (i : ι) {p : EuclideanSpace ℝ ι} (hf : DifferentiableAt ℝ f p) :
    (fderiv ℝ (map i f) p).det =
      deriv (fun t : ℝ => f (p + t • EuclideanSpace.single i (1 : ℝ))) 0 := by
  rw [det_fderiv_map i hf]
  have hline : HasDerivAt (fun t : ℝ => p + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add p
  have hd : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    rw [zero_smul, add_zero]
    exact hf.hasFDerivAt
  exact (hd.comp_hasDerivAt 0 hline).deriv.symm

/-- The Jacobian determinant of the map that replaces the `i`-th coordinate `p i` by
`s (p i) + c p`, where `c` does not depend on the `i`-th coordinate, is the derivative of `s`. -/
theorem det_fderiv_map_add (i : ι) {s : ℝ → ℝ} {c : EuclideanSpace ℝ ι → ℝ}
    {p : EuclideanSpace ℝ ι} (hs : DifferentiableAt ℝ s (p i)) (hc : DifferentiableAt ℝ c p)
    (hci : ∀ (q : EuclideanSpace ℝ ι) (t : ℝ), c (q + t • EuclideanSpace.single i (1 : ℝ)) = c q) :
    (fderiv ℝ (map i fun q => s (q i) + c q) p).det = deriv s (p i) := by
  have hpi : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ ι => q i) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  have hf : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ ι => s (q i) + c q) p :=
    (hs.comp p hpi).add hc
  rw [det_fderiv_map i hf]
  -- the derivative along the `i`-th axis, computed on the line through `p`
  have hline : HasDerivAt (fun t : ℝ => p + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add p
  have h1 : HasDerivAt
      (fun t : ℝ => (fun q : EuclideanSpace ℝ ι => s (q i) + c q)
        (p + t • EuclideanSpace.single i (1 : ℝ)))
      (fderiv ℝ (fun q : EuclideanSpace ℝ ι => s (q i) + c q) p
        (EuclideanSpace.single i (1 : ℝ))) 0 := by
    have hd : HasFDerivAt (fun q : EuclideanSpace ℝ ι => s (q i) + c q)
        (fderiv ℝ (fun q : EuclideanSpace ℝ ι => s (q i) + c q) p)
        (p + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
      rw [zero_smul, add_zero]
      exact hf.hasFDerivAt
    exact hd.comp_hasDerivAt 0 hline
  have heq : (fun t : ℝ => (fun q : EuclideanSpace ℝ ι => s (q i) + c q)
      (p + t • EuclideanSpace.single i (1 : ℝ))) = fun t : ℝ => s (p i + t) + c p := by
    funext t
    simp only [hci]
    congr 2
    simp
  have h2 : HasDerivAt (fun t : ℝ => s (p i + t) + c p) (deriv s (p i)) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => p i + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (p i)
    have h4 : HasDerivAt s (deriv s (p i)) (p i + 0) := by
      rw [add_zero]
      exact hs.hasDerivAt
    simpa using (h4.comp 0 h3).add_const (c p)
  rw [heq] at h1
  exact h1.unique h2

/-- The Jacobian determinant of a composition is the product of the Jacobian determinants. -/
theorem det_fderiv_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g h : F → F}
    {p : F} (hg : DifferentiableAt ℝ g (h p)) (hh : DifferentiableAt ℝ h p) :
    (fderiv ℝ (g ∘ h) p).det = (fderiv ℝ g (h p)).det * (fderiv ℝ h p).det := by
  rw [fderiv_comp p hg hh]
  exact LinearMap.det_comp _ _

end CoordinateUpdate

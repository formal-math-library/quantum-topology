/-
Products of maps with values in the endomorphisms of a normed space.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Products of endomorphism-valued maps

The endomorphisms of a normed space are a normed algebra, so the calculus of products applies to
maps with values in them.  The same statements are given here for the norm and the topology that
continuous linear maps carry as such; they apply without a comparison of the two structures.

## Main results

* `ContDiff.clm_mul` and its local forms: products of smooth maps are smooth.
* `contDiffAt_clm_ringInverse`: inversion is smooth at the units.
* `ContinuousOn.clm_mul`, `Filter.Tendsto.clm_mul`, `HasDerivWithinAt.clm_mul`: the same for
  continuity, limits and derivatives of curves.
* `ContinuousOn.clm_add`, `Filter.Tendsto.clm_add`: sums.
* `derivWithin_clm_mul`, `fderivWithin_clm_mul_apply`: the derivatives of a product within a set.
-/

open Filter Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

section ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {n : WithTop ℕ∞}
  {f g : X → E →L[𝕜] E} {s : Set X} {x : X}

/-- The product of two endomorphism-valued maps that are smooth at a point within a set. -/
theorem ContDiffWithinAt.clm_mul (hf : ContDiffWithinAt 𝕜 n f s x)
    (hg : ContDiffWithinAt 𝕜 n g s x) : ContDiffWithinAt 𝕜 n (fun x => f x * g x) s x :=
  hf.clm_comp hg

/-- The product of two endomorphism-valued maps that are smooth at a point. -/
theorem ContDiffAt.clm_mul (hf : ContDiffAt 𝕜 n f x) (hg : ContDiffAt 𝕜 n g x) :
    ContDiffAt 𝕜 n (fun x => f x * g x) x :=
  hf.clm_comp hg

/-- The product of two endomorphism-valued maps that are smooth on a set. -/
theorem ContDiffOn.clm_mul (hf : ContDiffOn 𝕜 n f s) (hg : ContDiffOn 𝕜 n g s) :
    ContDiffOn 𝕜 n (fun x => f x * g x) s :=
  hf.clm_comp hg

/-- The product of two smooth endomorphism-valued maps. -/
theorem ContDiff.clm_mul (hf : ContDiff 𝕜 n f) (hg : ContDiff 𝕜 n g) :
    ContDiff 𝕜 n fun x => f x * g x :=
  hf.clm_comp hg

/-- Inversion of endomorphisms of a complete space is smooth at the invertible ones. -/
theorem contDiffAt_clm_ringInverse (𝕜 : Type*) [NontriviallyNormedField 𝕜] {n : WithTop ℕ∞}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] (u : (E →L[𝕜] E)ˣ) :
    ContDiffAt 𝕜 n Ring.inverse (u : E →L[𝕜] E) :=
  contDiffAt_ringInverse 𝕜 u

end ContDiff

section Continuous

variable {X : Type*} {f g : X → E →L[𝕜] E}

/-- The limit of a product of endomorphisms. -/
theorem Filter.Tendsto.clm_mul {l : Filter X} {a b : E →L[𝕜] E} (hf : Tendsto f l (𝓝 a))
    (hg : Tendsto g l (𝓝 b)) : Tendsto (fun x => f x * g x) l (𝓝 (a * b)) :=
  hf.mul hg

/-- The limit of a sum of endomorphisms. -/
theorem Filter.Tendsto.clm_add {l : Filter X} {a b : E →L[𝕜] E} (hf : Tendsto f l (𝓝 a))
    (hg : Tendsto g l (𝓝 b)) : Tendsto (fun x => f x + g x) l (𝓝 (a + b)) :=
  have : ContinuousAdd (E →L[𝕜] E) := IsTopologicalAddGroup.toContinuousAdd
  hf.add hg

variable [TopologicalSpace X] {s : Set X} {x : X}

/-- The sum of two endomorphism-valued maps that are continuous on a set. -/
theorem ContinuousOn.clm_add (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => f x + g x) s :=
  fun x hx => (hf x hx).clm_add (hg x hx)

/-- The product of two endomorphism-valued maps that are continuous at a point within a set. -/
theorem ContinuousWithinAt.clm_mul (hf : ContinuousWithinAt f s x)
    (hg : ContinuousWithinAt g s x) : ContinuousWithinAt (f * g) s x :=
  hf.clm_comp hg

/-- The product of two endomorphism-valued maps that are continuous at a point. -/
theorem ContinuousAt.clm_mul (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (f * g) x :=
  hf.clm_comp hg

/-- The product of two endomorphism-valued maps that are continuous on a set. -/
theorem ContinuousOn.clm_mul (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (f * g) s :=
  hf.clm_comp hg

/-- The product of two continuous endomorphism-valued maps. -/
theorem Continuous.clm_mul (hf : Continuous f) (hg : Continuous g) : Continuous (f * g) :=
  hf.clm_comp hg

end Continuous

section Deriv

variable {f g : 𝕜 → E →L[𝕜] E} {f' g' : E →L[𝕜] E} {s : Set 𝕜} {x : 𝕜}

/-- The derivative of a product of two curves of endomorphisms. -/
theorem HasDerivWithinAt.clm_mul (hf : HasDerivWithinAt f f' s x)
    (hg : HasDerivWithinAt g g' s x) :
    HasDerivWithinAt (f * g) (f' * g x + f x * g') s x :=
  hf.clm_comp hg

/-- The derivative of a product of two curves of endomorphisms, within a set. -/
theorem derivWithin_clm_mul (hs : UniqueDiffWithinAt 𝕜 s x) (hf : DifferentiableWithinAt 𝕜 f s x)
    (hg : DifferentiableWithinAt 𝕜 g s x) :
    derivWithin (fun x => f x * g x) s x = derivWithin f s x * g x + f x * derivWithin g s x :=
  (hf.hasDerivWithinAt.clm_comp hg.hasDerivWithinAt).derivWithin hs

/-- The derivative of a curve of endomorphisms after a fixed endomorphism, within a set. -/
theorem derivWithin_clm_const_mul (A : E →L[𝕜] E) (hs : UniqueDiffWithinAt 𝕜 s x)
    (hf : DifferentiableWithinAt 𝕜 f s x) :
    derivWithin (fun x => A * f x) s x = A * derivWithin f s x :=
  ((ContinuousLinearMap.compL 𝕜 E E E A).hasFDerivAt.comp_hasDerivWithinAt x
    hf.hasDerivWithinAt).derivWithin hs

end Deriv

section FDeriv

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {f g : X → E →L[𝕜] E} {s : Set X}
  {x : X}

/-- The product of two endomorphism-valued maps that are differentiable within a set. -/
theorem DifferentiableWithinAt.clm_mul (hf : DifferentiableWithinAt 𝕜 f s x)
    (hg : DifferentiableWithinAt 𝕜 g s x) : DifferentiableWithinAt 𝕜 (fun x => f x * g x) s x :=
  hf.clm_comp hg

/-- The derivative of a product of two endomorphism-valued maps, at a vector. -/
theorem fderivWithin_clm_mul_apply (hs : UniqueDiffWithinAt 𝕜 s x)
    (hf : DifferentiableWithinAt 𝕜 f s x) (hg : DifferentiableWithinAt 𝕜 g s x) (v : X) :
    fderivWithin 𝕜 (fun x => f x * g x) s x v =
      f x * fderivWithin 𝕜 g s x v + fderivWithin 𝕜 f s x v * g x :=
  DFunLike.congr_fun ((hf.hasFDerivWithinAt.clm_comp hg.hasFDerivWithinAt).fderivWithin hs) v

end FDeriv

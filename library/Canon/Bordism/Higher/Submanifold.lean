import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Smooth submanifolds of a real vector space, as subsets

A subset `M` of a finite-dimensional real normed space `E` is treated as an embedded smooth
submanifold through local equations: near each of its points it is the zero set of a smooth map
to `ℝ^c` whose derivative at the point is onto.  The tangent space at the point is then the kernel
of that derivative, and a linear map restricts to a submersion on `M` at the point when it maps
this kernel onto the tangent space of the target, and into nothing larger.

These notions serve the spaces of embedded bordisms of `Canon.Bordism.Higher`.
-/

open scoped ContDiff

namespace HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `F : E → ℝ^c` is a local equation of the set `M` at the point `x`: `F` is smooth, its
derivative at `x` is onto `ℝ^c`, and on some open neighbourhood of `x` the set `M` is exactly the
zero set of `F`. -/
def IsLocalEquation (M : Set E) (x : E) {c : ℕ} (F : E → Fin c → ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ Function.Surjective (fderiv ℝ F x) ∧
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ M ∩ U = F ⁻¹' {0} ∩ U

/-- `M` is a smooth embedded submanifold of dimension `d` of the real normed space `E`: each point
of `M` has a local equation with values in `ℝ^c`, where `c + d` is the dimension of `E`.

See more: standard textbooks
Convention: E is meant to be finite-dimensional; for an infinite-dimensional E its dimension is read as zero, as Mathlib's finrank does, and then only open subsets qualify, with d = 0. -/
def IsSubmanifold (d : ℕ) (M : Set E) : Prop :=
  ∀ x ∈ M, ∃ (c : ℕ) (F : E → Fin c → ℝ),
    c + d = Module.finrank ℝ E ∧ IsLocalEquation M x F

/-- The restriction to `M` of the linear map `p` is submersive at the point `x` of `M` onto the
subspace `T`: near `x` the set `M` is a `d`-dimensional submanifold with a local equation `F`,
the image under `p` of the tangent space of `M` at `x`, the kernel of the derivative of `F` at
`x`, is contained in `T`, and every vector of `T` lies in that image.  In short, `p` maps the
tangent space onto `T`.  When `p` maps `M` into a translate `a + T`, this says that `p|M`, as a map
to that affine subspace, is submersive at `x`; for `T = ⊤` it says that the differential of `p|M`
at `x` is onto.

See more: calaque-scheimbauer-infinity-n-cobordisms p.35; calaque-scheimbauer-infinity-n-cobordisms p.38
Convention: E is meant to be finite-dimensional (otherwise its dimension is read as zero); at a point x outside M the restriction of p is not submersive onto any subspace. -/
def IsSubmersiveOnAt (d : ℕ) (M : Set E) {G : Type*} [AddCommGroup G] [Module ℝ G]
    (p : E →ₗ[ℝ] G) (T : Submodule ℝ G) (x : E) : Prop :=
  x ∈ M ∧ ∃ (c : ℕ) (F : E → Fin c → ℝ), c + d = Module.finrank ℝ E ∧ IsLocalEquation M x F ∧
    (∀ e : E, fderiv ℝ F x e = 0 → p e ∈ T) ∧ ∀ w ∈ T, ∃ e : E, fderiv ℝ F x e = 0 ∧ p e = w

end HigherBord

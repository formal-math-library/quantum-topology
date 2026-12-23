/-
Symplectomorphisms of symplectic manifolds.
-/
import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Symplectomorphisms

A symplectomorphism is a diffeomorphism of symplectic manifolds that pulls the symplectic form of
the second back to that of the first.  The forms are given here by their values on pairs of tangent
vectors, as is the form of Atiyah and Bott on the moduli space of flat connections.

## Main definition

* `FurtherTheory.IsSymplectomorphism Ω Ω' f`: the map `f` is a symplectomorphism from `(M, Ω)` to
  `(M', Ω')`.
-/

namespace FurtherTheory

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- The map `f` is a **symplectomorphism** from `(M, Ω)` to `(M', Ω')`, where `Ω` and `Ω'` give the
values of a symplectic form on pairs of tangent vectors: it is a diffeomorphism with `f^*Ω' = Ω`, so
that `Ω'(df v, df w) = Ω(v, w)` for tangent vectors `v` and `w` of `M` at one point.

See more: andersen-asymptotic-faithfulness p.17
Original citation: McDuff, Salamon, Introduction to symplectic topology.
See more: standard notion (Wendl, Lectures on holomorphic curves in symplectic and contact geometry,
arXiv:1011.1690, §1.2)
Convention: that `Ω` is symplectic is part of the notion, and then so is `Ω'`; with other fields of bilinear forms no map is a symplectomorphism. -/
structure IsSymplectomorphism [IsManifold I ∞ M] [IsManifold I' ∞ M']
    (Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (Ω' : Π y : M', TangentSpace I' y →L[ℝ] TangentSpace I' y →L[ℝ] ℝ) (f : M → M') : Prop where
  exists_symplecticForm : ∃ σ : SymplecticForm I M, ∀ x v w, σ.toFun x ![v, w] = Ω x v w
  exists_diffeomorph : ∃ F : M ≃ₘ^∞⟮I, I'⟯ M', ⇑F = f
  apply_mfderiv : ∀ (x : M) (v w : TangentSpace I x),
    Ω' (f x) (mfderiv I I' f x v) (mfderiv I I' f x w) = Ω x v w

end FurtherTheory

import Canon.Geometry.Manifold.Euclidean.Boundary

open scoped Manifold ContDiff

namespace Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N]

/-- `o'` is the orientation of the boundaryless `(n - 1)`-manifold `N` induced by `o`
along `f`, outward normal first. `f` is a smooth topological embedding with injective
`mfderiv` and `range f = ∂M`, and for some volume forms `ω ∈ o`, `ω' ∈ o'` there is at each
`y` some `c > 0` with `ω_{f y}(-e₁, df w₁, …, df w_{n-1}) = c · ω'_y(w₁, …, w_{n-1})`.
Here `e₁` is the first basis vector of the chart at `f y` (index `0` in Lean,
`EuclideanSpace.single 0 1`), and `-e₁` points out of `M`: it is the usual `v₁`. The
outward vector comes first and `df w` follows. So `(w₁, …, w_{n-1})` is an oriented basis of
`T_yN` iff `(-e₁, df w₁, …, df w_{n-1})` is one of `T_{f y}M`. For `n = 1` it says that
`ω'_y` has the sign of `ω_{f y}(-e₁)`: `+1` iff the positive direction points out, the
usual rule in dimension one; on `[0, 1]` with its usual orientation this gives `1` the sign
`+` and `0` the sign `-`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §2.10. If the tangent bundle
τⁿ of X is oriented, the tangent bundle τⁿ⁻¹ of ∂X gets an induced orientation: at a boundary point
x choose an oriented basis v₁, …, vₙ of DXₓ with v₁ pointing out of X and v₂, …, vₙ tangent to ∂X;
the ordered basis v₂, …, vₙ then orients D(∂X)ₓ. A bracketed remark treats the 1-dimensional case,
where the boundary is 0-dimensional and each boundary point gets a sign according to whether the
positive direction of DXₓ points out of or into X.
Catalogue: ht-def-induced-boundary-orientation-outward-normal-first. -/
def FormOrientation.IsInducedOnBoundary [BoundarylessManifold I N] (f : N → M)
    (o : FormOrientation (𝓡∂ n) M n) (o' : FormOrientation I N (n - 1)) : Prop :=
  ContMDiff I (𝓡∂ n) ∞ f ∧ Topology.IsEmbedding f ∧
    (∀ y, Function.Injective (mfderiv I (𝓡∂ n) f y)) ∧
    Set.range f = (𝓡∂ n).boundary M ∧
    ∃ (α : VolumeForm (𝓡∂ n) M n) (α' : VolumeForm I N (n - 1)),
      Quotient.mk _ α = o ∧ Quotient.mk _ α' = o' ∧
      ∀ y, ∃ c : ℝ, 0 < c ∧ ∀ w : Fin (n - 1) → TangentSpace I y,
        α.toFun (f y) (fun j : Fin n => if hj : (j : ℕ) = 0 then
            (-EuclideanSpace.single (⟨0, Nat.pos_of_neZero n⟩ : Fin n) (1 : ℝ) :
              TangentSpace (𝓡∂ n) (f y))
          else mfderiv I (𝓡∂ n) f y (w ⟨(j : ℕ) - 1, by omega⟩)) = c * α'.toFun y w

end Manifold

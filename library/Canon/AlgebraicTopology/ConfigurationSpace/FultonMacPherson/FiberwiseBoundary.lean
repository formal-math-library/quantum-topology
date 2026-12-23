import Canon.AlgebraicTopology.ConfigurationSpace.FultonMacPherson

noncomputable section

/-- The fibrewise boundary `∂^fib EC̄_n(π)` of the associated `C̄_n(S^d, ∞)`-bundle
`EC̄_n(π) → B` of a `(D^d, ∂)`-bundle: the points whose fibre coordinate lies in
`∂C̄_n(S^d, ∞)`, i.e. whose positions `(x_1, …, x_n, ∞)` collide.

See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of
Diff(S⁴), §1.3, unnumbered.
Catalogue: ht-con-vertical-tangent-bundle. -/
def DiskBundle.FultonMacPhersonBundleCore.fiberwiseBoundaryFM {d : ℕ} {EB HB : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB] {J : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {Z : DiskBundle J B d} {n : ℕ}
    (F : Z.FultonMacPhersonBundleCore n) : Set F.TotalSpace :=
  F.toFiberBundleCore.fiberwiseBoundaryOf SphereConfigurationSpace.FultonMacPherson.boundary

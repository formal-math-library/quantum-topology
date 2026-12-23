import Canon.AlgebraicGeometry.Adic.StructurePresheaf

/-!
# Stably uniform Huber pairs

A complete analytic Huber pair `(A, A⁺)` is stably uniform when the ring of sections of the
structure presheaf over each rational subset of `Spa(A, A⁺)` is uniform. Uniformity of `A` alone
does not suffice for this.

## Main definitions

* `HuberPair.IsStablyUniform`: the property.
-/

universe u

/-- A complete analytic Huber pair `(A, A⁺)` is stably uniform if, for each rational subset
`U = U(T/s)` of `Spa(A, A⁺)`, the complete ring `𝒪_X(U) = A⟨T/s⟩` is a uniform Huber ring.

See more: scholze-weinstein-berkeley p.47
See more: scholze-weinstein-berkeley p.47
Convention: rational subsets are run through by their presentations `(T, s)`; completeness of the pair is that of a Hausdorff uniformity compatible with addition; `A⁺` enters only through the rational subsets, so the condition reads only `A`. -/
def HuberPair.IsStablyUniform {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [CompleteSpace A] [T0Space A] [IsAnalyticHuberRing A] (_P : HuberPair A) : Prop :=
  ∀ p : Spa.RationalPresentation A, IsUniformHuberRing p.CompletedRing

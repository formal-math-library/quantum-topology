/-
The elements of the collections of arcs and bracelets on a surface without punctures.
-/
import Canon.MarkedSurface.BandGraph.CurveElement

/-!
# The elements of the collections of arcs and bracelets

The `k`-th bracelet of an essential loop is the closed loop that runs `k` times along it. On a
surface without punctures every collection of arcs and bracelets that do not cross each other has
an element, the product of the elements of its arcs and closed loops. These elements form the
bracelet basis of the cluster algebra.

## Main definition

* `FurtherTheorems.SurfaceBases.braceletProduct`: the element of a collection of arcs and bracelets.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SurfaceBases

open ClusterAlgebra Cluster MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
  {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₀ : SemifieldSeed P F (Fin n)}
  (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
  (hTri : IsIdealTriangulation (Set.range T)) (R : Realisation o T) (hB : S₀.B = R.matrix)

/-- The element `x_C` of a compatible collection `C` of arcs and *bracelets*: the product of the
elements `x_γ` of its arcs `γ`, each as often as `γ` occurs, and of the elements of its bracelets. A
loop `ℓ` of multiplicity `k` stands for one copy of the bracelet `Brac_k ℓ`. This is a single closed
loop, which runs `k` times along `ℓ`, and has the element `x_c` of the closed loop `c = Brac_k ℓ`.
The empty collection has the element `1`. Read so, the compatible collections correspond to the
collections of arcs and bracelets with at most one bracelet of each loop and one copy of it, and
`x_C` is the product over that collection:
`FurtherTheorems.SurfaceBases.exists_equiv_braceletProduct_eq`.

See more: msw-bases-cluster-algebras p.20
See more: msw-bases-cluster-algebras p.19
See more: msw-bases-cluster-algebras p.35
Convention: the collection is given by multiplicities, as for bangles, and the bracelet of a loop is read off from its multiplicity; this loses nothing, as a collection has at most one bracelet of each loop and at most one copy of it. The coefficients lie in any semifield, as in `MarkedSurface.curveElement`. -/
def braceletProduct (C : CompatibleCollection (𝓡∂ 2) M) : F :=
  C.1.prod fun
    | .inl γ, k => curveElement hS hbd hT hTri R hB (Sum.inl γ) ^ k
    | .inr ℓ, k => curveElement hS hbd hT hTri R hB (Sum.inl (Sum.inr (Sum.inr (ℓ.bracelet k), 0)))

end FurtherTheorems.SurfaceBases

end

import Canon.Geometry.Manifold.GenericMap.Multijet

open Set
open scoped Manifold ContDiff

noncomputable section
namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The map (1.6) `T_x M → νS₁ ≅ Hom(K, L)` of a `2`-jet `σ`, read off the `2`-jet:
`v ↦ (u ↦ [D²σ(v, u)])`, with `K = ker dσ` and `L = coker dσ`. Defined for every `2`-jet.
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), §1.4, (1.6) and the passage after it (p. 51).
Catalogue: qt-con-tangent-line-stratification-of-the-double-fold-multijet-stra. -/
def JetSpace.normalMap (σ : JetSpace I I' M N 2) :
    E →ₗ[ℝ] JetSpace.kernel one_le_two σ →ₗ[ℝ] JetSpace.Cokernel one_le_two σ :=
  let D := JetSpace.iteratedDerivative 2 le_rfl σ
  LinearMap.mk₂ ℝ (fun (v : E) (u : JetSpace.kernel one_le_two σ) =>
      Submodule.mkQ (LinearMap.range (JetSpace.differential one_le_two σ : E →ₗ[ℝ] E'))
        (D ![v, (u : E)]))
    (fun v₁ v₂ u => by rw [← map_add]; exact congrArg _ (D.cons_add ![(u : E)] v₁ v₂))
    (fun c v u => by rw [← map_smul]; exact congrArg _ (D.cons_smul ![(u : E)] c v))
    (fun v u₁ u₂ => by
      rw [← map_add]; exact congrArg _ ((D.curryLeft v).cons_add ![] (u₁ : E) u₂))
    (fun c v u => by
      rw [← map_smul]; exact congrArg _ ((D.curryLeft v).cons_smul ![] c (u : E)))

/-- The subspace `C ⊆ T_x M` of a `2`-jet `σ`: the kernel of the map (1.6), `normalMap σ`.
On `S₁^{(2),0}` the source calls it the tangent line of `S₁(f)`. Defined for every `2`-jet;
not claimed: that it is a line.
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), §1.4, (1.6) and the passage after it (p. 51).
Catalogue: qt-con-tangent-line-stratification-of-the-double-fold-multijet-stra. -/
def JetSpace.tangentLine (σ : JetSpace I I' M N 2) : Submodule ℝ E :=
  LinearMap.ker (JetSpace.normalMap σ)

end Manifold

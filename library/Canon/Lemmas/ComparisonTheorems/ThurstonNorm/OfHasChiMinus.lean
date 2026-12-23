/-
A space with a complexity is a compact topological surface with orientable interior.
-/
import Canon.AlgebraicTopology.NegEulerCharacteristic
import Canon.Lemmas.Checks.Manifold3.HomologicalDual.FundamentalChain
import Canon.Lemmas.Checks.Manifold3.HomologicalDual.Pieces
import Canon.Lemmas.Checks.SurfaceCurves.ChiMinus
import Canon.Lemmas.CircleFibration.CompactTotalSpace
import Canon.Lemmas.Surface.ChiMinusSmoothModel

/-!
# Spaces with a complexity

The definition of the complexity `χ₋` of a space presents it as a finite disjoint union of compact
surfaces of finite type.  Such a space is a compact topological surface whose interior has an
orientation in local homology, and its complexity is the sum of the numbers `max (-χ) 0` of its
components.

## Main result

* `ComparisonTheorems.ThurstonNorm.of_hasChiMinus`: spaces with a complexity.
-/

open AlgebraicTopology TopManifold
open scoped Manifold ContDiff

namespace ComparisonTheorems.ThurstonNorm

/-- **Spaces with a complexity.**  A Hausdorff space with a complexity is a compact topological
surface, its interior has an orientation, and its complexity is the sum of the numbers
`max (-χ) 0` of its connected components. -/
theorem of_hasChiMinus {S : Type} [TopologicalSpace S] [T2Space S] {c : ℕ}
    (h : Surface.HasChiMinus S c) : CompactSpace S ∧ IsTopologicalManifold 2 S ∧
      Nonempty (ROrientation ℤ 2 ↥(boundary 2 S)ᶜ) ∧ c = negEulerCharacteristic S := by
  have hcomp := h.compactSpace
  have hM : IsTopologicalManifold 2 S := by
    obtain ⟨F, _, _, _, _, _, ⟨e⟩⟩ := h.exists_smoothModel
    exact (isTopologicalManifold_of_compactSpace fun x =>
      ⟨chartAt (EuclideanHalfSpace 2) x, mem_chart_source _ x⟩ :
        IsTopologicalManifold 2 F).of_homeomorph e
  refine ⟨hcomp, hM, ?_, ?_⟩
  · obtain ⟨z, hz, hgen⟩ := Checks.HomologicalDual.exists_chain_span_relChainClass h
    exact (Checks.HomologicalDual.exists_isRelativeFundamentalClass_relChainClass
      (isClosed_boundary_of_forall_exists_chart hM.exists_halfSpace_chart) hz hgen).nonempty
  · have h' := Checks.HasChiMinus.eq_sum_components h
    rw [negEulerCharacteristic]
    have hfin : Finite (ConnectedComponents S) := by
      have := hM.locallyPathConnectedSpace
      exact finite_of_compact_of_discrete
    have := Fintype.ofFinite (ConnectedComponents S)
    rw [finsum_eq_sum_of_fintype] at h' ⊢
    apply Nat.cast_injective (R := ℤ)
    rw [h', Nat.cast_sum]
    exact Finset.sum_congr rfl fun K _ => (Int.toNat_eq_max _).symm

end ComparisonTheorems.ThurstonNorm

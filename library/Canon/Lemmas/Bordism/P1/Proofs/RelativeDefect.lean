/-
The Hirzebruch defect of a p₁-structure is its relative first Pontryagin number less three times
the signature.
-/
import Canon.Lemmas.Bordism.P1.CollapsedHomotopy
import Canon.Lemmas.Bordism.P1.Proofs.HirzebruchDefect
import Canon.Lemmas.Bordism.P1.RelativeBundleExists
import Canon.Lemmas.Bordism.P1.RelativeClassUnique
import Canon.Lemmas.Bordism.P1.RelativeIntegral
import Canon.Lemmas.BordismPresentation.Signature.Unique

/-!
# The Hirzebruch defect by characteristic classes

Let `W` be a compact oriented four-manifold bounded by `M`, and `α` a p₁-structure on `M`.  The
complexified tangent bundle of `W` descends to `W/M` by `α`, which gives the first Pontryagin number
of `W` relative to `α`.  Less three times the signature of `W` it is the Hirzebruch defect of `α`.

## Main results

* `BordismB.isHirzebruchDefect_iff_relativeP1Number`: the theorem.
-/

open AlgebraicTopology Bundle Manifold
open ComparisonTheorems.FramingNumber (IsChernClass)
open scoped ContDiff

noncomputable section

namespace BordismB

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- Homotopic p₁-structures have the same relative first Pontryagin classes. -/
theorem IsRelativeP1Class.of_homotopic {W : Bounding (𝓡 3) M o} {α β : P1Lift o 0} {c}
    (h : IsRelativeP1Class W α c) (hαβ : α.Homotopic β) : IsRelativeP1Class W β c := by
  obtain ⟨X, e, he, hc⟩ := h
  obtain ⟨Y, hY⟩ := X.exists_of_homotopic hαβ
  have key (V : VectorBundleOfRank ℂ _ 4) (h : V = X.toVectorBundleOfRank) :
      IsChernClass (EuclideanSpace ℂ (Fin 4)) V.E 2
        (-relativeCohomology.forget ℤ _ ℤ {KTheory.collapsePoint _} 4 e) := h ▸ he
  exact ⟨Y, e, key _ hY, hc⟩

/-- **The Hirzebruch defect by characteristic classes.**  For every p₁-structure `α` on a closed
oriented three-manifold `M` and every compact oriented four-manifold `W` bounded by `M`, a real
number is a Hirzebruch defect of `α` if and only if it is the first Pontryagin number of `W`
relative to `α` less three times the signature of `W`.  The relative first Pontryagin class `c`, its
number `n` and the signature `k` exist and are unique. -/
theorem isHirzebruchDefect_iff_relativeP1Number [T2Space M] (α : P1Lift o 0)
    (W : Bounding (𝓡 3) M o) :
    ∃ (c : relativeCohomology ℤ W.carrier ℤ (((𝓡∂ 1).prod (𝓡 3)).boundary W.carrier) 4) (n k : ℤ),
      (∀ c', IsRelativeP1Class W α c' ↔ c' = c) ∧
      (∀ n', IsRelativeP1Number W α n' ↔ n' = n) ∧
      (∀ k', IsSignature 1 W.orientation k' ↔ k' = k) ∧
      ∀ s : ℝ, IsHirzebruchDefect α s ↔ s = n - 3 * k := by
  have : CompactSpace M := W.compactSpace_boundary
  obtain ⟨X⟩ := nonempty_collapsedComplexTangentBundle W α
  obtain ⟨c, n, hc, hn⟩ := exists_isRelativeP1Class X
  obtain ⟨k, hk⟩ := exists_isSignature_bounding W
  have hb : (𝓡 3).boundary M = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  obtain ⟨β, hαβ, hβ, -⟩ := P1Lift.Smoothing.exists_homotopic_smooth α (S := ∅) (U := ∅)
    isClosed_empty isOpen_empty Set.Subset.rfl hb.subset fun q hq => hq.elim
  let _ : MeasurableSpace BoundingModel := borel BoundingModel
  have : BorelSpace BoundingModel := ⟨rfl⟩
  obtain ⟨cov, B, hcov, hB, hp, hint⟩ := exists_isParallelP1_relativeIntegral_eq W hβ
  obtain ⟨c', z, hz, hc', hv⟩ := (hn n).2 rfl
  have hs : IsHirzebruchDefect α (n - 3 * k) := ⟨β, W, k, cov, B, hαβ, hβ, hk, hcov, hB, hp, by
    rw [hint n ⟨c', z, hz, hc'.of_homotopic hαβ, hv⟩]⟩
  exact ⟨c, n, k, hc, hn, fun k' => ⟨fun h => W.isSignature_unique h hk, fun h => h ▸ hk⟩,
    fun s => ⟨fun h => (existsUnique_isHirzebruchDefect α).unique h hs, fun h => h ▸ hs⟩⟩

end BordismB

end

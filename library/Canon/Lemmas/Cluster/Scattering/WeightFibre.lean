/-
The tropical points of the dual of `X` as the points of weight zero.
-/
import Canon.Cluster.Scattering.ClusterChamber
import Canon.Lemmas.Cluster.Scattering.PrincipalData

/-!
# Tropical points of weight zero

The tropical points of the dual of the cluster variety `X` are those of the dual of `A_prin` at
which the weight `w (m, n) = m - p*(n)` is zero, by the map `ξ^T : n ↦ (-p*(n), -n)`.

See more: Gross, Hacking, Keel and Kontsevich, *Canonical bases for cluster algebras*, §7.2.

## Main results

* `Cluster.bijOn_xTropicalPoint`
-/

open Matrix

namespace Cluster

variable {κ : Type*} [Fintype κ]

/-- **The tropical points of the dual of `X`.**  The map `ξ^T : n ↦ (-p*(n), -n)` is a bijection
from `N` onto the points `(m, n)` of `M° ⊕ N` whose weight `m - p*(n)` is zero. -/
theorem bijOn_xTropicalPoint {s : CoordinateSeed κ} {d : κ → ℕ+}
    (hd : ∀ i, s.d i = (d i : ℕ)) {P : Matrix κ κ ℤ}
    (hP : ∀ i j, i ∉ s.frozen ∨ j ∉ s.frozen → (P i j : ℚ) = s.ε j i) :
    Set.BijOn (xTropicalPoint s d hd P hP) Set.univ
      (dualBasisPoint (Sum.elim d d) '' {g | g ∘ Sum.inl - P *ᵥ (g ∘ Sum.inr) = 0}) := by
  refine ⟨fun n _ => ⟨_, ?_, rfl⟩, fun n _ n' _ h => ?_, ?_⟩
  · simp [Matrix.mulVec_neg]
  · have := congrArg (· ∘ Sum.inr) (dualBasisHom_injective _ h)
    simpa using this
  · rintro _ ⟨g, hg, rfl⟩
    refine ⟨-(g ∘ Sum.inr), trivial, congrArg (dualBasisPoint _) ?_⟩
    rw [Matrix.mulVec_neg, neg_neg, neg_neg, ← sub_eq_zero.1 hg, Sum.elim_comp_inl_inr]

end Cluster

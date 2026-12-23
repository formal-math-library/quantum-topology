/-
Basic facts on the collars of a bordism.
-/
import Canon.Lemmas.Bordism.Unoriented.Boundary

/-!
# Collars of a bordism

The collars of a bordism are open embeddings with disjoint images, and the two ends
`x ↦ W.inCollar (0, x)` and `y ↦ W.outCollar (0, y)` are closed embeddings.
-/

namespace Unoriented

open scoped Manifold ContDiff
open Topology Set Function

namespace BordismB

variable {m : ℕ} {M N : ClosedManifold m} (W : BordismB M N)

/-- The in-collar of a bordism is an open embedding. -/
theorem isOpenEmbedding_inCollar : IsOpenEmbedding W.inCollar :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap W.continuous_inCollar W.injective_inCollar
    W.isLocalDiffeomorph_inCollar.isOpenMap

/-- The out-collar of a bordism is an open embedding. -/
theorem isOpenEmbedding_outCollar : IsOpenEmbedding W.outCollar :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap W.continuous_outCollar W.injective_outCollar
    W.isLocalDiffeomorph_outCollar.isOpenMap

/-- A point of the in-collar is not a point of the out-collar. -/
theorem inCollar_ne_outCollar (p : EuclideanHalfSpace 1 × M.carrier)
    (q : EuclideanHalfSpace 1 × N.carrier) : W.inCollar p ≠ W.outCollar q := fun h =>
  Set.disjoint_left.1 W.disjoint_range (mem_range_self p) (h ▸ mem_range_self q)

/-- A point of the in-collar is not the image of a point under the out-collar. -/
theorem inCollar_notMem_image_outCollar (p : EuclideanHalfSpace 1 × M.carrier)
    (s : Set (EuclideanHalfSpace 1 × N.carrier)) : W.inCollar p ∉ W.outCollar '' s := by
  rintro ⟨q, -, hq⟩
  exact W.inCollar_ne_outCollar p q hq.symm

/-- A point of the out-collar is not the image of a point under the in-collar. -/
theorem outCollar_notMem_image_inCollar (q : EuclideanHalfSpace 1 × N.carrier)
    (s : Set (EuclideanHalfSpace 1 × M.carrier)) : W.outCollar q ∉ W.inCollar '' s := by
  rintro ⟨p, -, hp⟩
  exact W.inCollar_ne_outCollar p q hp

/-- The incoming end `x ↦ W.inCollar (0, x)` of a bordism is a closed embedding. -/
theorem isClosedEmbedding_inCollar_zero :
    IsClosedEmbedding fun x : M.carrier => W.inCollar (Manifold.halfLineMk 0, x) :=
  (W.continuous_inCollar.comp (Continuous.prodMk_right _)).isClosedEmbedding
    fun _ _ h => (Prod.mk.inj (W.injective_inCollar h)).2

/-- The outgoing end `y ↦ W.outCollar (0, y)` of a bordism is a closed embedding. -/
theorem isClosedEmbedding_outCollar_zero :
    IsClosedEmbedding fun y : N.carrier => W.outCollar (Manifold.halfLineMk 0, y) :=
  (W.continuous_outCollar.comp (Continuous.prodMk_right _)).isClosedEmbedding
    fun _ _ h => (Prod.mk.inj (W.injective_outCollar h)).2

/-- The part `t = 0` of the in-collar is the image of the incoming end. -/
theorem image_inCollar_zero :
    W.inCollar '' {p | p.1.1 0 = 0} =
      range fun x : M.carrier => W.inCollar (Manifold.halfLineMk 0, x) := by
  ext w
  constructor
  · rintro ⟨⟨t, x⟩, ht, rfl⟩
    obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 ht
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(Manifold.halfLineMk 0, x), (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩

/-- The part `t = 0` of the out-collar is the image of the outgoing end. -/
theorem image_outCollar_zero :
    W.outCollar '' {p | p.1.1 0 = 0} =
      range fun y : N.carrier => W.outCollar (Manifold.halfLineMk 0, y) := by
  ext w
  constructor
  · rintro ⟨⟨t, y⟩, ht, rfl⟩
    obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 ht
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(Manifold.halfLineMk 0, y), (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩

end BordismB

end Unoriented

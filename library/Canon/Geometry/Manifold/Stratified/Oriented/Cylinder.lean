/-
The cylinder of a closed stratified manifold.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Collared
import Canon.Lemmas.OrientedStratified.Cylinder

/-!
# The cylinder

For a closed stratified manifold `M` the product `M × [0, 1]` is a bordism from `M` to itself.

## Main definitions

* `OrientedStratified.Bord.cylinder M`: the bordism `M × [0, 1]`.
-/

open Set Filter Topology TopologicalSpace SignedModel

noncomputable section

universe u

namespace OrientedStratified

namespace Bord

open Cylinder

/-- The cylinder `M × [0, 1]`, a bordism from `M` to itself: each stratum of `M` times the
interval, oriented by a frame of the stratum followed by the direction from `0` to `1`, with `0`
the incoming and `1` the outgoing end. Its class is the unit of gluing.

The collars are a fixed reparametrisation of the interval. -/
def cylinder {n : ℕ} (M : Closed.{u} n) : Bord M M where
  carrier := M.carrier × unitInterval
  strat := Cylinder.strat M.toMfd
  interior_isFrontierFinite := Cylinder.interior_isFrontierFinite M.toMfd
  neat j x := Cylinder.neatAt M.toMfd x.1 j x.2
  meets_interior := Cylinder.meets_interior M.toMfd
  boundary_isFrontierFinite := Cylinder.boundary_isFrontierFinite M.toMfd
  inCollar := ⟨collarMap M.toMfd false, isOrientedIsoAt_collarMap M.toMfd false, injective_collarMap M.toMfd false⟩
  outCollar := ⟨collarMap M.toMfd true, isOrientedIsoAt_collarMap M.toMfd true, injective_collarMap M.toMfd true⟩
  disjoint_range := disjoint_left.2 fun x ⟨p, hp⟩ ⟨q, hq⟩ => by
    have h1 := collarMap_false_lt_half M.toMfd p
    have h2 := half_lt_collarMap_true M.toMfd q
    change collarMap M.toMfd false p = x at hp
    change collarMap M.toMfd true q = x at hq
    rw [hp] at h1
    rw [hq] at h2
    linarith
  boundary_eq := by
    ext x
    simp only [mem_compl_iff, Cylinder.mem_interior_iff, mem_union, mem_range,
      StratifiedEmbedding.toFun,
      show (halfLineZero : (Ici 0 : Set ℝ)) = Cylinder.zeroLine from rfl, collarMap_zero,
      cond_false, cond_true]
    constructor
    · intro h
      by_cases h0 : (x.2 : ℝ) = 0
      · exact Or.inl ⟨x.1, Prod.ext rfl (Subtype.ext h0.symm)⟩
      · refine Or.inr ⟨x.1, Prod.ext rfl (Subtype.ext ?_)⟩
        by_contra h1
        exact h ⟨lt_of_le_of_ne x.2.2.1 (Ne.symm h0), lt_of_le_of_ne x.2.2.2 fun e => h1 e.symm⟩
    · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩) <;> simp

end Bord

end OrientedStratified

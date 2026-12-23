import Canon.Lemmas.Braid.Homological.Rel.Assembly
import Canon.Lemmas.Braid.Homological.Rel.RigidCells

/-!
# The rigid moves on the classes of the cells

The classes of the triangle and square cells of the standard punctures in the representation
of the braid group on the homology of the cover, over the field of fractions of the group
ring of the covering group (`Braid.LKCover.triVec`, `Braid.LKCover.sqVec`), under the two
mapping classes that move the cells rigidly.  Write `q` and `t` for the images of the covering
transformations `(1, 0)` and `(0, 1)`.

* `Braid.LKCover.halfTwist_smul_triVec_self`: the half twist about an edge multiplies the
  class of the triangle cell of that edge by `-(t q ^ 2)`.
* `Braid.LKCover.tripleHalfTwist_smul_triVec_left`, `tripleHalfTwist_smul_sqVec`,
  `tripleHalfTwist_smul_triVec_right`: the half turn of three consecutive punctures exchanges
  the classes of the triangle cells of the two edges, up to `-(t q ^ 2)` and `-(t q ^ 4)`, and
  multiplies the class of their square cell by `-(t q ^ 3)`.

Each statement transports to the field of fractions the corresponding fact on the relative
classes of the lifted cells (`Canon/Lemmas/Braid/Homological/Rel/RigidCells.lean`).
-/

open TensorProduct

namespace Braid

namespace LKCover

variable (F : Type*) [Field F] [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
  [IsFractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F] {n : ℕ}

omit [IsFractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F] in
/-- The image in `F` of the covering transformation `(k, 1)` is `t q ^ k`. -/
theorem algebraMap_of_ofAdd (k : ℕ) :
    algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd ((k : ℤ), 1))) =
      algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))) *
        algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))) ^ k := by
  rw [← map_pow, ← map_mul, ← map_pow, ← map_mul]
  congr 2
  rw [← ofAdd_nsmul, ← ofAdd_add]
  congr 1
  ext <;> simp

/-- **The half twist on the class of the cell of its edge.**  The half twist about the edge
`i` multiplies the class of the triangle cell of that edge by `-(t q ^ 2)`. -/
theorem halfTwist_smul_triVec_self (i : Fin (n - 1)) :
    coverHomologyRepBaseChange (standardPunctures n) 2 F (QuotientGroup.mk (halfTwist n i)) •
        triVec F n i =
      (-(algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))) *
        algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))) ^ 2)) •
        triVec F n i := by
  obtain ⟨δ, η, hδ, hle, hη, hη', hηδ, -, hB⟩ :=
    exists_scale_mapsTo_lift F (halfTwist n i) one_pos
  rw [← fracClass_triCell F i hle hη hη' hηδ, ← fracClass_relMap_lift
      (bijective_baseChange_fromCover_of_le_cellScale F hδ hle)
      (bijective_baseChange_fromCover_of_le_cellScale F (cellScale_pos F n) le_rfl) _ hB,
    relMap_lift_halfTwist_triCell i hη hη' hηδ (hηδ.trans_le hle) hB, map_neg, fracClass_smul,
    fracClass_triCell F i le_rfl hη hη' (hηδ.trans_le hle),
    fracClass_triCell F i hle hη hη' hηδ]
  exact (congrArg (fun c => -(c • triVec F n i)) (algebraMap_of_ofAdd F 2)).trans
    (neg_smul _ _).symm

/-- **The half turn of three punctures on the class of the cell of its first edge.**  The half
turn of the punctures `i`, `i + 1`, `i + 2` takes the class of the triangle cell of the edge
`i` to `-(t q ^ 2)` times that of the edge `i + 1`. -/
theorem tripleHalfTwist_smul_triVec_left (i : ℕ) (hi : i + 2 < n) :
    coverHomologyRepBaseChange (standardPunctures n) 2 F
        (QuotientGroup.mk (tripleHalfTwist n i hi)) • triVec F n ⟨i, by omega⟩ =
      (-(algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))) *
        algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))) ^ 2)) •
        triVec F n ⟨i + 1, by omega⟩ := by
  obtain ⟨δ, η, hδ, hle, hη, hη', hηδ, -, hB⟩ :=
    exists_scale_mapsTo_lift F (tripleHalfTwist n i hi) one_pos
  rw [← fracClass_triCell F ⟨i, by omega⟩ hle hη hη' hηδ, ← fracClass_relMap_lift
      (bijective_baseChange_fromCover_of_le_cellScale F hδ hle)
      (bijective_baseChange_fromCover_of_le_cellScale F (cellScale_pos F n) le_rfl) _ hB,
    relMap_lift_tripleHalfTwist_triCell_left i hi hη hη' hηδ (hηδ.trans_le hle) hB, map_neg,
    fracClass_smul, fracClass_triCell F ⟨i + 1, by omega⟩ le_rfl hη hη' (hηδ.trans_le hle)]
  exact (congrArg (fun c => -(c • triVec F n ⟨i + 1, by omega⟩)) (algebraMap_of_ofAdd F 2)).trans
    (neg_smul _ _).symm

/-- **The half turn of three punctures on the class of the cell of its two edges.**  The half
turn of the punctures `i`, `i + 1`, `i + 2` multiplies the class of the square cell of the
edges `i` and `i + 1` by `-(t q ^ 3)`. -/
theorem tripleHalfTwist_smul_sqVec (i : ℕ) (hi : i + 2 < n)
    (hab : (⟨i, by omega⟩ : Fin (n - 1)) < ⟨i + 1, by omega⟩) :
    coverHomologyRepBaseChange (standardPunctures n) 2 F
        (QuotientGroup.mk (tripleHalfTwist n i hi)) • sqVec F n hab =
      (-(algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))) *
        algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))) ^ 3)) •
        sqVec F n hab := by
  obtain ⟨δ, η, hδ, hle, hη, hη', hηδ, -, hB⟩ :=
    exists_scale_mapsTo_lift F (tripleHalfTwist n i hi) one_pos
  rw [← fracClass_sqCell F hab hle hη hη' hηδ, ← fracClass_relMap_lift
      (bijective_baseChange_fromCover_of_le_cellScale F hδ hle)
      (bijective_baseChange_fromCover_of_le_cellScale F (cellScale_pos F n) le_rfl) _ hB,
    relMap_lift_tripleHalfTwist_sqCell i hi hη hη' hηδ (hηδ.trans_le hle) hB hab, map_neg,
    fracClass_smul, fracClass_sqCell F hab le_rfl hη hη' (hηδ.trans_le hle),
    fracClass_sqCell F hab hle hη hη' hηδ]
  exact (congrArg (fun c => -(c • sqVec F n hab)) (algebraMap_of_ofAdd F 3)).trans
    (neg_smul _ _).symm

/-- **The half turn of three punctures on the class of the cell of its second edge.**  The
half turn of the punctures `i`, `i + 1`, `i + 2` takes the class of the triangle cell of the
edge `i + 1` to `-(t q ^ 4)` times that of the edge `i`. -/
theorem tripleHalfTwist_smul_triVec_right (i : ℕ) (hi : i + 2 < n) :
    coverHomologyRepBaseChange (standardPunctures n) 2 F
        (QuotientGroup.mk (tripleHalfTwist n i hi)) • triVec F n ⟨i + 1, by omega⟩ =
      (-(algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))) *
        algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))) ^ 4)) •
        triVec F n ⟨i, by omega⟩ := by
  obtain ⟨δ, η, hδ, hle, hη, hη', hηδ, -, hB⟩ :=
    exists_scale_mapsTo_lift F (tripleHalfTwist n i hi) one_pos
  rw [← fracClass_triCell F ⟨i + 1, by omega⟩ hle hη hη' hηδ, ← fracClass_relMap_lift
      (bijective_baseChange_fromCover_of_le_cellScale F hδ hle)
      (bijective_baseChange_fromCover_of_le_cellScale F (cellScale_pos F n) le_rfl) _ hB,
    relMap_lift_tripleHalfTwist_triCell_right i hi hη hη' hηδ (hηδ.trans_le hle) hB, map_neg,
    fracClass_smul, fracClass_triCell F ⟨i, by omega⟩ le_rfl hη hη' (hηδ.trans_le hle)]
  exact (congrArg (fun c => -(c • triVec F n ⟨i, by omega⟩)) (algebraMap_of_ofAdd F 4)).trans
    (neg_smul _ _).symm

end LKCover

end Braid

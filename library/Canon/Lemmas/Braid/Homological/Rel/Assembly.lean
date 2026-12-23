import Canon.Lemmas.Braid.Homological.Rel.BadSetMap
import Canon.Lemmas.Braid.Homological.Rel.CellTorsion
import Canon.Lemmas.Braid.Homological.Rel.FarCells
import Canon.Lemmas.Braid.Homological.Rel.Transport

/-!
# The classes of the cells in the homology of the cover over the field of fractions

For the disc with its `n` standard punctures, the cells `Braid.LKCover.triCell` and
`Braid.LKCover.sqCell` are classes in the relative homology of the Lawrence–Krammer cover modulo
its part above the neighbourhood `PairConfig.badSet _ 2 δ` of the ends of the configuration
space.  Over a field of fractions `F` of the group ring `Λ` of the covering group the relative
homology is the homology `H` of the cover, for every sufficiently small `δ`, so the cells have
classes in `F ⊗ H`.  This file defines these classes, `Braid.LKCover.triVec` and
`Braid.LKCover.sqVec`, shows that they do not depend on the scale `δ` nor on the truncation of
the cells, that the class of a triangle cell is not zero, and translates the identities between
cells in relative homology into identities for the homological representation with coefficients
in `F`.

## Main definitions

* `Braid.LKCover.cellScale F n`: a scale below which the relative homology is the homology of the
  cover over `F` and the triangle cells are not torsion classes.
* `Braid.LKCover.triVec F n a`, `Braid.LKCover.sqVec F n hab`: the classes of the cells in
  `F ⊗ H`.

## Main statements

* `Braid.LKCover.fracClass_triCell`, `Braid.LKCover.fracClass_sqCell`: the classes do not depend
  on the scale nor on the truncation.
* `Braid.LKCover.triVec_ne_zero`: the class of a triangle cell is not zero.
* `Braid.LKCover.halfTwist_smul_triVec_of_far`: the half twists away from an edge fix the class
  of its triangle cell.
-/

open TensorProduct

namespace Braid

namespace LKCover

variable (F : Type*) [Field F] [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
  [IsFractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F] (n : ℕ)

/-- For the disc with the standard punctures there is a scale `δ₀ > 0` such that, for every
positive `δ ≤ δ₀`, the map from the homology of degree two of the cover to the relative homology
modulo the part above `PairConfig.badSet _ 2 δ` is bijective over the field of fractions, and no
non-zero element of the group ring kills a triangle cell with truncation less than `δ`. -/
theorem exists_cellScale :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → Function.Bijective
        ((fromCover (standardPunctures n)
          (PairConfig.badSet (standardPunctures n) 2 δ) 2).baseChange F)) ∧
      ∀ (a : Fin (n - 1)) (δ η : ℝ) (hη : 0 < η) (hη' : 3 * η < 2 / ((n : ℝ) + 1)), η < δ →
        δ ≤ δ₀ → ∀ lam : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)),
          lam • triCell n a δ hη hη' = 0 → lam = 0 := by
  obtain ⟨δ₁, hδ₁, hbij⟩ := exists_bijective_baseChange_fromCover_badSet (standardPunctures n) F
    (r := 2) fun p _ => (mem_ball_zero_iff.1 p.2).trans one_lt_two
  obtain ⟨β, hβ, htor⟩ := exists_pos_forall_smul_triCell_eq_zero_imp
  have hn : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  refine ⟨min δ₁ (β * (2 / ((n : ℝ) + 1)) / 5), lt_min hδ₁ (by positivity),
    fun δ hδ hle => hbij δ hδ (hle.trans (min_le_left _ _)) 1,
    fun a δ η hη hη' hηδ hle => htor n a δ η hη hη' hηδ ?_⟩
  have h := hle.trans (min_le_right _ _)
  linarith

/-- A scale below which the relative homology of the cover modulo the part above the
neighbourhoods `PairConfig.badSet _ 2 δ` of the ends is the homology of the cover, over the field
of fractions `F`, and the triangle cells are not torsion classes: a number with the properties
of `Braid.LKCover.exists_cellScale`.  The classes `triVec` and `sqVec` defined with it do not
depend on it, see `Braid.LKCover.fracClass_triCell` and `Braid.LKCover.fracClass_sqCell`. -/
noncomputable def cellScale : ℝ :=
  Classical.choose (exists_cellScale F n)

/-- The scale `cellScale F n` is positive. -/
theorem cellScale_pos : 0 < cellScale F n :=
  (Classical.choose_spec (exists_cellScale F n)).1

variable {n}

/-- Below the scale `cellScale F n`, the map from the homology of degree two of the cover to the
relative homology is bijective over the field of fractions. -/
theorem bijective_baseChange_fromCover_of_le_cellScale {δ : ℝ} (hδ : 0 < δ)
    (hle : δ ≤ cellScale F n) :
    Function.Bijective ((fromCover (standardPunctures n)
      (PairConfig.badSet (standardPunctures n) 2 δ) 2).baseChange F) :=
  (Classical.choose_spec (exists_cellScale F n)).2.1 δ hδ hle

variable (n)

/-- The truncation of the cells that is used at the scale `cellScale F n`. -/
noncomputable def cellTrunc : ℝ :=
  min (cellScale F n / 2) (1 / (2 * ((n : ℝ) + 1)))

/-- The truncation `cellTrunc F n` is positive. -/
theorem cellTrunc_pos : 0 < cellTrunc F n :=
  lt_min (half_pos (cellScale_pos F n)) (by positivity)

/-- The truncation `cellTrunc F n` is less than a third of the distance of two punctures. -/
theorem three_mul_cellTrunc_lt : 3 * cellTrunc F n < 2 / ((n : ℝ) + 1) := by
  have h : cellTrunc F n ≤ 1 / (2 * ((n : ℝ) + 1)) := min_le_right _ _
  have h2 : 3 * (1 / (2 * ((n : ℝ) + 1))) < 2 / ((n : ℝ) + 1) := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [← sub_pos]
    have : 2 / ((n : ℝ) + 1) - 3 * (1 / (2 * ((n : ℝ) + 1))) = 1 / (2 * ((n : ℝ) + 1)) := by
      field_simp
      ring
    rw [this]
    positivity
  linarith

/-- The truncation `cellTrunc F n` is less than the scale `cellScale F n`. -/
theorem cellTrunc_lt_cellScale : cellTrunc F n < cellScale F n :=
  (min_le_left _ _).trans_lt (half_lt_self (cellScale_pos F n))

/-- **The class of the triangle cell** of the edge from `p_a` to `p_{a+1}` in `F ⊗ H`, for the
homology `H` of degree two of the cover and a field of fractions `F` of the group ring. -/
noncomputable def triVec (a : Fin (n - 1)) :
    F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology (standardPunctures n) 2 :=
  fracClass F (PairConfig.badSet (standardPunctures n) 2 (cellScale F n)) 2
    (triCell n a (cellScale F n) (cellTrunc_pos F n) (three_mul_cellTrunc_lt F n))

/-- **The class of the square cell** of the edges from `p_a` and from `p_b`, `a < b`, in
`F ⊗ H`, for the homology `H` of degree two of the cover and a field of fractions `F` of the
group ring. -/
noncomputable def sqVec {a b : Fin (n - 1)} (hab : a < b) :
    F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology (standardPunctures n) 2 :=
  fracClass F (PairConfig.badSet (standardPunctures n) 2 (cellScale F n)) 2
    (sqCell n hab (cellScale F n) (cellTrunc_pos F n) (three_mul_cellTrunc_lt F n))

variable {n}

/-- The identity of the cover commutes with the covering transformations. -/
private theorem id_deck (g : Multiplicative (ℤ × ℤ)) (x : LKCover (standardPunctures n)) :
    (ContinuousMap.id (LKCover (standardPunctures n))) (deck (standardPunctures n) g x) =
      deck (standardPunctures n) g ((ContinuousMap.id (LKCover (standardPunctures n))) x) :=
  rfl

/-- The part of the cover above the neighbourhood of the ends grows with the scale. -/
private theorem mapsTo_id_over_badSet {δ δ' : ℝ} (h : δ ≤ δ') :
    Set.MapsTo (ContinuousMap.id (LKCover (standardPunctures n)))
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ')) :=
  fun _ hx => over_mono _ (PairConfig.badSet_mono 2 h) hx

/-- **The class of a triangle cell does not depend on the scale nor on the truncation**: for
every positive scale `δ ≤ cellScale F n` and every truncation `η < δ`, the class in `F ⊗ H` of
the triangle cell modulo the part above `PairConfig.badSet _ 2 δ` is `triVec F n a`. -/
theorem fracClass_triCell (a : Fin (n - 1)) {δ η : ℝ} (hle : δ ≤ cellScale F n) (hη : 0 < η)
    (hη' : 3 * η < 2 / ((n : ℝ) + 1)) (hηδ : η < δ) :
    fracClass F (PairConfig.badSet (standardPunctures n) 2 δ) 2 (triCell n a δ hη hη') =
      triVec F n a := by
  rw [triVec, ← fracClass_restrict
      (bijective_baseChange_fromCover_of_le_cellScale F (hη.trans hηδ) hle)
      (bijective_baseChange_fromCover_of_le_cellScale F (cellScale_pos F n) le_rfl) id_deck
      (mapsTo_id_over_badSet hle),
    relMap_id_triCell n a hη hη' id_deck (mapsTo_id_over_badSet hle) hηδ,
    triCell_eq_of_lt n a hη hη' (cellTrunc_pos F n) (three_mul_cellTrunc_lt F n)
      (hηδ.trans_le hle) (cellTrunc_lt_cellScale F n)]

/-- **The class of a square cell does not depend on the scale nor on the truncation**: for
every positive scale `δ ≤ cellScale F n` and every truncation `η < δ`, the class in `F ⊗ H` of
the square cell modulo the part above `PairConfig.badSet _ 2 δ` is `sqVec F n hab`. -/
theorem fracClass_sqCell {a b : Fin (n - 1)} (hab : a < b) {δ η : ℝ} (hle : δ ≤ cellScale F n)
    (hη : 0 < η) (hη' : 3 * η < 2 / ((n : ℝ) + 1)) (hηδ : η < δ) :
    fracClass F (PairConfig.badSet (standardPunctures n) 2 δ) 2 (sqCell n hab δ hη hη') =
      sqVec F n hab := by
  rw [sqVec, ← fracClass_restrict
      (bijective_baseChange_fromCover_of_le_cellScale F (hη.trans hηδ) hle)
      (bijective_baseChange_fromCover_of_le_cellScale F (cellScale_pos F n) le_rfl) id_deck
      (mapsTo_id_over_badSet hle),
    relMap_id_sqCell n a hab hη hη' id_deck (mapsTo_id_over_badSet hle) hηδ,
    sqCell_eq_of_lt n a hab hη hη' (cellTrunc_pos F n) (three_mul_cellTrunc_lt F n)
      (hηδ.trans_le hle) (cellTrunc_lt_cellScale F n)]

/-- **The class of a triangle cell is not zero.** -/
theorem triVec_ne_zero (a : Fin (n - 1)) : triVec F n a ≠ 0 :=
  fracClass_ne_zero (bijective_baseChange_fromCover_of_le_cellScale F (cellScale_pos F n) le_rfl)
    ((Classical.choose_spec (exists_cellScale F n)).2.2 a _ _ (cellTrunc_pos F n)
      (three_mul_cellTrunc_lt F n) (cellTrunc_lt_cellScale F n) le_rfl)

/-- **Scales for a homeomorphism.**  For every member `h` of the group of the punctured disc
there are a scale `δ ≤ cellScale F n` such that the lift of `h` maps the part of the cover above
`PairConfig.badSet _ 2 δ` into the part above `PairConfig.badSet _ 2 (cellScale F n)`, and
truncations `η < δ` of the cells below any given positive bound. -/
theorem exists_scale_mapsTo_lift (h : discHomeoGroup (standardPunctures n)) {η₀ : ℝ}
    (hη₀ : 0 < η₀) :
    ∃ δ η : ℝ, 0 < δ ∧ δ ≤ cellScale F n ∧ 0 < η ∧ 3 * η < 2 / ((n : ℝ) + 1) ∧ η < δ ∧
      η < η₀ ∧ Set.MapsTo (lift (standardPunctures n) h)
        (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
        (over (standardPunctures n)
          (PairConfig.badSet (standardPunctures n) 2 (cellScale F n))) := by
  obtain ⟨δ₁, hδ₁, hmaps⟩ := exists_mapsTo_lift_over_badSet h (cellScale_pos F n)
  have hδ : 0 < min δ₁ (cellScale F n) := lt_min hδ₁ (cellScale_pos F n)
  have hn : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
  have hη : 0 < min (min (min δ₁ (cellScale F n)) η₀ / 2) (cellTrunc F n) :=
    lt_min (half_pos (lt_min hδ hη₀)) (cellTrunc_pos F n)
  have hlt : min (min (min δ₁ (cellScale F n)) η₀ / 2) (cellTrunc F n) <
      min (min δ₁ (cellScale F n)) η₀ :=
    (min_le_left _ _).trans_lt (half_lt_self (lt_min hδ hη₀))
  exact ⟨min δ₁ (cellScale F n), min (min (min δ₁ (cellScale F n)) η₀ / 2) (cellTrunc F n), hδ,
    min_le_right _ _, hη, lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _)
      (by norm_num)) (three_mul_cellTrunc_lt F n), hlt.trans_le (min_le_left _ _),
    hlt.trans_le (min_le_right _ _), hmaps _ (min_le_left _ _)⟩

/-- **The half twists away from an edge fix the class of its triangle cell**: if `a` and `i`
differ by at least two, the braid of the half twist `σ_i` fixes `triVec F n a`. -/
theorem halfTwist_smul_triVec_of_far (a i : Fin (n - 1))
    (hia : (a : ℕ) + 1 < i ∨ (i : ℕ) + 1 < a) :
    coverHomologyRepBaseChange (standardPunctures n) 2 F (QuotientGroup.mk (halfTwist n i)) •
      triVec F n a = triVec F n a := by
  obtain ⟨δ, η, hδ, hle, hη, hη', hηδ, -, hB⟩ :=
    exists_scale_mapsTo_lift F (halfTwist n i) one_pos
  rw [← fracClass_triCell F a hle hη hη' hηδ, ← fracClass_relMap_lift
      (bijective_baseChange_fromCover_of_le_cellScale F hδ hle)
      (bijective_baseChange_fromCover_of_le_cellScale F (cellScale_pos F n) le_rfl) _ hB,
    relMap_lift_halfTwist_triCell_of_far n a hη hη' i hia hB hηδ,
    fracClass_triCell F a le_rfl hη hη' (hηδ.trans_le hle),
    fracClass_triCell F a hle hη hη' hηδ]

end LKCover

end Braid

import Mathlib.Topology.Algebra.LinearTopology
import Mathlib.Topology.Algebra.TopologicallyNilpotent
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt

/-!
# The topology on the integers of a valued field

The ring of integers of a valued field is linearly topologised, and complete if the field is. If
the value group is archimedean, the elements of its maximal ideal are topologically nilpotent.
-/

open Filter Topology MonoidWithZeroHom

namespace ComplementaryLemmas.FormalGroup

variable (L : Type*) [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [Valued L Γ₀]

/-- The integers of a valued field are a uniform group under addition. -/
instance isUniformAddGroup_integer : IsUniformAddGroup (Valued.integer L) :=
  inferInstanceAs (IsUniformAddGroup (Valued.integer L).toAddSubgroup)

/-- The integers of a complete valued field are complete. -/
instance completeSpace_integer [CompleteSpace L] : CompleteSpace (Valued.integer L) :=
  (Valued.isClosed_integer L).completeSpace_coe

/-- The integers of a valued field have a neighbourhood basis of `0` consisting of ideals. -/
instance isLinearTopology_integer : IsLinearTopology (Valued.integer L) (Valued.integer L) := by
  let s (γ : (ValueGroup₀ (.ofClass (Valued.v (R := L) (Γ₀ := Γ₀))))ˣ) :
      Ideal (Valued.integer L) :=
    { carrier := {x | Valued.v.restrict (x : L) < γ}
      add_mem' := fun {x y} hx hy =>
        (Valued.v.restrict.map_add (x : L) y).trans_lt (max_lt hx hy)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        have hc : Valued.v.restrict (c : L) ≤ 1 := Valuation.restrict_le_one_iff _ |>.2 c.2
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, map_mul] at hx ⊢
        exact (mul_le_of_le_one_left' hc).trans_lt hx }
  refine IsLinearTopology.mk_of_hasBasis (Valued.integer L) (s := s) (p := fun _ => True) ?_
  rw [nhds_subtype]
  exact (Valued.hasBasis_nhds_zero L Γ₀).comap _

variable {L}

/-- The maximal ideal consists of the elements of value less than `1`. -/
theorem mem_maximalIdeal_iff {x : Valued.integer L} :
    x ∈ Valued.maximalIdeal L ↔ Valued.v (x : L) < 1 :=
  Valuation.mem_maximalIdeal_iff L Valued.v

/-- The maximal ideal is closed. -/
theorem isClosed_maximalIdeal : IsClosed (Valued.maximalIdeal L : Set (Valued.integer L)) := by
  have h : (Valued.maximalIdeal L : Set (Valued.integer L)) =
      ((↑) : Valued.integer L → L) ⁻¹' {x | Valued.v.restrict x < 1} := by
    ext x
    rw [SetLike.mem_coe, mem_maximalIdeal_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      Valuation.restrict_lt_one_iff]
  rw [h]
  exact (Valued.isClosed_ball L 1).preimage continuous_subtype_val

/-- The elements of the maximal ideal are topologically nilpotent. -/
theorem isTopologicallyNilpotent_of_mem [MulArchimedean Γ₀] {x : Valued.integer L}
    (hx : x ∈ Valued.maximalIdeal L) : IsTopologicallyNilpotent x := by
  rw [IsTopologicallyNilpotent, nhds_subtype, tendsto_comap_iff]
  exact Valued.tendsto_zero_pow_of_v_lt_one (mem_maximalIdeal_iff.1 hx)

end ComplementaryLemmas.FormalGroup

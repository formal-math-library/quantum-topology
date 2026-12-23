/-
The degree of the families of dotted disks.
-/
import Canon.Lemmas.BarNatan.DottedDisks
import Canon.Lemmas.BarNatan.DottedGrading
import Canon.Lemmas.BarNatan.KhovanovFunctor

/-!
# The degree of dotted disks and the degree of states

A family of disks out of the empty smoothing, dotted on the loops of a set `T`, has the degree
of the state `T` in the grading of Khovanov's field theory.
-/

open Finset

namespace BarNatan

namespace DottedCobordism

variable {O₀ O' : Smoothing 0}

/-- The disks on the loops of `O'`, dotted on those of `T`, have the degree of the state `T`. -/
theorem deg_dotDisks [IsEmpty O₀.Loop] (T : Finset O'.Loop) :
    (dotDisks O₀ O' T).deg = O'.stateDegree T := by
  rw [deg_eq_degree]
  unfold degree Cobordism.degree
  rw [Cobordism.sum_partWeight_univ]
  change ∑ p, ((dotDisks O₀ O' T).weigh 1).mass p + (0 : ℤ) = _
  rw [add_zero]
  have hm : ∀ l : O'.Loop,
      ((dotDisks O₀ O' T).weigh 1).mass (Sum.inr (Sum.inr l)) =
        1 - 2 * (if l ∈ T then (1 : ℤ) else 0) := by
    intro l
    have hrel : ∀ x y, ((dotDisks O₀ O' T).weigh 1).rel.r x y ↔ x = y := dotDisks_rel T
    unfold Cobordism.mass
    rw [if_pos ((hrel _ _).1 (Quotient.mk_out (s := ((dotDisks O₀ O' T).weigh 1).rel) _))]
    have hc : ((dotDisks O₀ O' T).weigh 1).cls (Sum.inr (Sum.inr l)) =
        {Sum.inr (Sum.inr l)} := by
      ext y
      unfold Cobordism.cls
      rw [mem_filter, mem_singleton, hrel]
      exact ⟨fun h => h.2.symm, fun h => ⟨mem_univ _, h.symm⟩⟩
    unfold Cobordism.weight
    rw [hc]
    have h1 : circleCount O₀ O' {Sum.inr (Sum.inr l)} = 1 := by
      unfold circleCount
      rw [show (univ.filter fun i : Fin 0 => (Sum.inl i : Port O₀ O') ∈
        ({Sum.inr (Sum.inr l)} : Finset (Port O₀ O'))) = ∅ from Finset.eq_empty_of_isEmpty _,
        image_empty, card_empty, zero_add, card_eq_one]
      exact ⟨Sum.inr l, by ext m; simp⟩
    have h2 : pointCount ({Sum.inr (Sum.inr l)} : Finset (Port O₀ O')) = 0 := by
      unfold pointCount
      rw [card_eq_zero]
      exact Finset.eq_empty_of_isEmpty _
    unfold partWeight
    rw [h1, h2]
    change 2 - 2 * ((0 + 1 * (if l ∈ T then 1 else 0) : ℕ) : ℤ) - 1 - ((0 / 2 : ℕ) : ℤ) = _
    split <;> norm_num
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [univ_eq_empty, sum_empty, zero_add, hm]
  rw [sum_sub_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter]
  simp [Smoothing.stateDegree]

/-- The basis vector of the dotted loops of a family of disks lies in the degree of the family. -/
theorem IsDisks.single_mem_statePart [IsEmpty O₀.Loop] {C : DottedCobordism O₀ O'}
    (h : C.IsDisks) :
    (Pi.single (univ.filter fun l : O'.Loop => C.dots (Sum.inr (Sum.inr l)) = 1) 1 :
        Finset O'.Loop → ℤ) ∈ O'.statePart C.deg := by
  intro S hS
  conv_rhs => rw [h.eq_dotDisks]
  rw [deg_dotDisks]
  by_contra hne
  exact hS (Pi.single_eq_of_ne (fun e => hne (congrArg O'.stateDegree e)) _)

end DottedCobordism

end BarNatan

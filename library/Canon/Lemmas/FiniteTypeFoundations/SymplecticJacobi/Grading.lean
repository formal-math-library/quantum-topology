/-
The internal grading and the unit of the space of symplectic Jacobi diagrams.
-/
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.MatchingBracket
import Canon.Lemmas.LMO.Trees
import Mathlib.Algebra.DirectSum.Module

/-!
# The internal grading of symplectic Jacobi diagrams

The parts of the different internal degrees are independent, being separated by the projections
that keep the diagrams with a given number of trivalent vertices, and the empty diagram is a unit
of the product.

## Main results

* `SymplecticJacobi.Space.degreeProj_of_mem`.
* `SymplecticJacobi.Space.star_emptyDiagram_left`, `star_emptyDiagram_right`.
-/

noncomputable section

namespace FiniteTypeFoundations.SymplecticJacobi.Space

open Jacobi

variable {H : Type} [AddCommGroup H] [Module ℚ H]

/-- The projection that keeps the diagrams with `k` trivalent vertices and kills the others. -/
def degreeProj (k : ℕ) : Space H →ₗ[ℚ] Space H :=
  lift (fun _ _ _ c => (ofSpace c).comp
      (Jacobi.Space.lift (fun n D => if n = k then Jacobi.Space.of ℚ n D else 0)
        (fun n D f => by rw [Jacobi.Space.of_relabel])
        (fun n D v i j hij => by
          rw [Jacobi.Space.of_swap_slots _ _ _ hij]
          split_ifs <;> simp)
        (fun n D v w hvw h => by
          split_ifs
          · exact Jacobi.Space.of_ihx n D hvw h
          · rw [add_zero])))
    (fun L L' _ _ _ _ e c x => by
      induction x using Jacobi.Space.induction_on with
      | h0 => simp
      | hof n D =>
        simp only [LinearMap.comp_apply, Jacobi.Space.relabelLegs_of, Jacobi.Space.lift_of]
        split_ifs <;> simp [← ofSpace_relabelLegs]
      | hadd x y hx hy => simp only [map_add, hx, hy]
      | hsmul r x hx => simp only [map_smul, hx])
    (fun _ _ _ c l a b => by rw [← LinearMap.add_comp, ofSpace_update_add])
    (fun _ _ _ c l r a => by rw [← LinearMap.smul_comp, ofSpace_update_smul])
    (fun n m D c h => by
      simp only [LinearMap.comp_apply, Jacobi.Space.lift_of]
      split_ifs <;> simp [ofFin_eq_zero h])

theorem degreeProj_ofFin (k : ℕ) {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (c : Fin m → H) :
    degreeProj k (ofFin D c) = if n = k then ofFin D c else 0 := by
  rw [degreeProj, lift_ofFin]
  simp only [LinearMap.comp_apply, Jacobi.Space.lift_of]
  split_ifs <;> simp

/-- The projection fixes its degree and kills the others. -/
theorem degreeProj_of_mem (k : ℕ) {j : ℕ} {x : Space H} (hx : x ∈ degreePart H j) :
    degreeProj k x = if j = k then x else 0 := by
  refine Submodule.span_induction
    (p := fun x _ => degreeProj k x = if j = k then x else 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨m, D, c, rfl⟩
    exact degreeProj_ofFin k D c
  · simp
  · intro x y _ _ hx hy
    rw [map_add, hx, hy]
    split_ifs <;> simp
  · intro r x _ hx
    rw [map_smul, hx]
    split_ifs <;> simp

/-- The connected diagrams of a degree have that degree. -/
theorem connectedPart_le_degreePart (k : ℕ) : connectedPart H k ≤ degreePart H k :=
  Submodule.span_mono fun _ ⟨m, D, c, _, hx⟩ => ⟨m, D, c, hx⟩

/-- No connected diagram has internal degree zero. -/
theorem connectedPart_zero_eq_bot : connectedPart H 0 = ⊥ := by
  rw [connectedPart, Submodule.span_eq_bot]
  rintro _ ⟨m, D, c, hD, rfl⟩
  rcases hD.1 with ⟨v | l⟩
  · exact v.elim0
  · exact ofFin_eq_zero (fun h => (h l).choose.1.elim0) c

variable (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ)

/-- **The empty diagram is a left unit.** -/
theorem star_emptyDiagram_left (x : Space H) : star ω (emptyDiagram H) x = x := by
  suffices h : star ω (emptyDiagram H) = LinearMap.id from LinearMap.congr_fun h x
  refine hom_ext fun n m E d => ?_
  rw [LinearMap.id_apply, emptyDiagram, star_ofFin_eq_sum_pairSet,
    Finset.sum_eq_single (PairSet.empty _) ?_ fun h => absurd (Finset.mem_univ _) h]
  swap
  · intro P _ hP
    rw [pairWeight_crossPair_eq_zero_of_lt ω _ d P
      (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun h => hP (PairSet.ext h))), mul_zero,
      zero_smul]
  rw [pairWeight_empty, show (PairSet.empty (Fin 0 ⊕ Fin m)).pairs.card = 0 from rfl, pow_zero,
    one_mul, one_smul, glueTerm_empty]
  by_cases hE : E.LegsOnVertices
  swap
  · rw [strutFree_cls_sum_eq_zero _ E fun h => hE h.2, map_zero, ofFin_eq_zero hE]
  rw [strutFree_cls _ (Diagram.LegsOnVertices.sum (fun l => l.elim0) hE),
    ← Jacobi.Space.union_cls_cls,
    ← Jacobi.Space.union_comm, ofSpace_relabelLegs,
    show Sum.elim (Fin.elim0 : Fin 0 → H) d ∘ Equiv.sumComm (Fin m) (Fin 0) =
      d ∘ Equiv.sumEmpty (Fin m) (Fin 0) by
        funext u; rcases u with u | u
        · rfl
        · exact u.elim0,
    ← ofSpace_relabelLegs, LMO.union_nil_right, ofSpace_relabelLegs, Diagram.cls_fin, ofSpace_of,
    Equiv.symm_trans_self]
  rfl

/-- The empty diagram commutes with every element. -/
theorem star_emptyDiagram_comm (x : Space H) :
    star ω x (emptyDiagram H) = star ω (emptyDiagram H) x := by
  suffices h : (star ω).flip (emptyDiagram H) = star ω (emptyDiagram H) from LinearMap.congr_fun h x
  refine hom_ext fun n m E d => ?_
  rw [LinearMap.flip_apply, emptyDiagram, star_ofFin_eq_sum_pairSet ω E d,
    star_ofFin_eq_sum_pairSet ω _ Fin.elim0]
  have h0 : ∀ {p q : ℕ} (c : Fin p → H) (e : Fin q → H) (P : PairSet (Fin p ⊕ Fin q)),
      IsEmpty (Fin p) ∨ IsEmpty (Fin q) → P ≠ PairSet.empty _ →
        pairWeight ω crossPair (Sum.elim c e) P = 0 := fun c e P hemp hP => by
    obtain ⟨⟨u, v⟩, hp⟩ := Finset.nonempty_iff_ne_empty.2 fun h => hP (PairSet.ext h)
    refine pairWeight_eq_zero ω _ _ P hp ?_
    rcases u with u | u <;> rcases v with v | v <;>
      first
      | (rcases hemp with h | h; exacts [h.elim u, h.elim v])
      | simp [crossPair]
  rw [Finset.sum_eq_single (PairSet.empty _) ?_ fun h => absurd (Finset.mem_univ _) h,
    Finset.sum_eq_single (PairSet.empty _) ?_ fun h => absurd (Finset.mem_univ _) h]
  rotate_left
  · intro P _ hP
    rw [h0 _ _ P (Or.inl inferInstance) hP, mul_zero, zero_smul]
  · intro P _ hP
    rw [h0 _ _ P (Or.inr inferInstance) hP, mul_zero, zero_smul]
  simp only [pairWeight_empty, show ∀ L, (PairSet.empty L).pairs.card = 0 from fun _ => rfl,
    pow_zero, one_mul, one_smul, glueTerm_empty]
  by_cases hE : E.LegsOnVertices
  swap
  · rw [strutFree_cls_sum_eq_zero E _ fun h => hE h.1,
      strutFree_cls_sum_eq_zero _ E fun h => hE h.2]
    simp
  rw [strutFree_cls _ (Diagram.LegsOnVertices.sum hE fun l => l.elim0),
    strutFree_cls _ (Diagram.LegsOnVertices.sum (fun l => l.elim0) hE), ofSpace_sum_comm]

/-- **The empty diagram is a right unit.** -/
theorem star_emptyDiagram_right (x : Space H) : star ω x (emptyDiagram H) = x := by
  rw [star_emptyDiagram_comm, star_emptyDiagram_left]

end FiniteTypeFoundations.SymplecticJacobi.Space

end

import Canon.Jacobi.Union

/-!
# Tests for the disjoint union on the spaces of Jacobi diagrams

The union of the classes of two graphs is the class of their disjoint union. The empty graph is a
unit for the union, up to the renaming of the legs, and exchanging the two arguments exchanges the
two sets of legs. In the union of two tripods each leg stays joined to the vertex of its own
part. The number of graphs without trivalent vertices is multiplicative, so the union of two
empty graphs is not zero.
-/

noncomputable section

namespace Jacobi.Space.UnionSanity

open Jacobi Jacobi.Space

variable (R : Type*) [CommRing R] {L M : Type*} [DecidableEq L] [DecidableEq M]

/-- Property. The union of the classes of two graphs is the class of their disjoint union
`Jacobi.Diagram.sum`. -/
theorem union_cls {V W : Type*} [Fintype V] [Fintype W] (D : Diagram V L) (E : Diagram W M) :
    union R (D.cls R) (E.cls R) = (D.sum E).cls R :=
  union_cls_cls R D E

/-- Value. In the union of two tripods the first leg of the second tripod is joined to the
half-edge `0` of the second vertex, and not to the first vertex. -/
theorem sum_tripod_pair :
    (Diagram.tripod.sum Diagram.tripod).pair (Sum.inr (Sum.inr 0)) = Sum.inl (Sum.inr 0, 0) := by
  decide

/-- Value. In the union of two tripods the last leg of the first tripod is joined to the
half-edge `2` of the first vertex. -/
theorem sum_tripod_pair_left :
    (Diagram.tripod.sum Diagram.tripod).pair (Sum.inr (Sum.inl 2)) = Sum.inl (Sum.inl 0, 2) := by
  decide

omit [DecidableEq L] in
/-- The renaming of half-edges that removes an empty first summand from a disjoint union. -/
theorem nil_sum_map {W : Type*} (D : Diagram W L) :
    (((Diagram.nil (Fin 0) Empty).sum D).relabelLegs (Equiv.emptySum Empty L)).relabel
      (Equiv.emptySum (Fin 0) W) = D := by
  rw [Diagram.relabelLegs, Diagram.relabel, Diagram.map_map]
  ext y
  have hsymm : ((Diagram.legEquiv (Fin 0 ⊕ W) (Equiv.emptySum Empty L)).trans
      (Diagram.vertexEquiv L (Equiv.emptySum (Fin 0) W))).symm y =
      Diagram.sumEquiv (Fin 0) W Empty L (Sum.inr y) := by
    rw [Equiv.symm_apply_eq]
    rcases y with ⟨w, i⟩ | l <;> rfl
  rw [Diagram.map_pair, hsymm, Diagram.sum_pair_inr]
  rcases D.pair y with ⟨w, i⟩ | l <;> rfl

/-- Property. The empty graph is a unit for the union: the union of the empty graph with `x` is
`x`, once the legs are renamed. -/
theorem union_nil (x : Space R L) :
    Space.relabelLegs R (Equiv.emptySum Empty L)
      (union R ((Diagram.nil (Fin 0) Empty).cls R) x) = x := by
  induction x using Space.induction_on with
  | h0 => simp
  | hof n D =>
    rw [← Diagram.cls_fin, union_cls_cls, relabelLegs_cls]
    conv_rhs => rw [← nil_sum_map D]
    rw [Diagram.cls_relabel]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, hx]

/-- The number of graphs without trivalent vertices in a combination of graphs: the linear map
that sends a graph without trivalent vertices to `1` and every other graph to `0`. -/
def aug (L : Type*) [DecidableEq L] : Space R L →ₗ[R] R :=
  Space.lift (fun n _ => if n = 0 then 1 else 0) (fun _ _ _ => rfl)
    (fun n _ v _ _ _ => by
      have hn : n ≠ 0 := fun h => (h ▸ v).elim0
      simp [hn])
    (fun n _ v _ _ _ => by
      have hn : n ≠ 0 := fun h => (h ▸ v).elim0
      simp [hn])

theorem aug_of (n : ℕ) (D : Diagram (Fin n) L) :
    aug R L (Space.of R n D) = if n = 0 then 1 else 0 :=
  Space.lift_of _ _ _ _ n D

theorem aug_cls {V : Type*} [Fintype V] (D : Diagram V L) :
    aug R L (D.cls R) = if Fintype.card V = 0 then 1 else 0 :=
  aug_of R _ _

/-- Property. The number of graphs without trivalent vertices is multiplicative for the
union. -/
theorem aug_union (x : Space R L) (y : Space R M) :
    aug R (L ⊕ M) (union R x y) = aug R L x * aug R M y := by
  induction x using Space.induction_on with
  | h0 => simp
  | hof n D =>
    induction y using Space.induction_on with
    | h0 => simp
    | hof m E =>
      rw [union_of_of, aug_cls, aug_of, aug_of, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin]
      by_cases hn : n = 0 <;> by_cases hm : m = 0 <;> simp [hn, hm]
    | hadd y z hy hz => simp only [map_add, hy, hz, mul_add]
    | hsmul r y hy => simp only [map_smul, hy, smul_eq_mul, mul_left_comm]
  | hadd x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, add_mul]
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx, smul_eq_mul, mul_assoc]

/-- Example. Over a nontrivial ring the union of two empty graphs is not zero. -/
theorem union_nil_nil_ne_zero [Nontrivial R] :
    union R ((Diagram.nil (Fin 0) Empty).cls R) ((Diagram.nil (Fin 0) Empty).cls R) ≠ 0 := by
  intro h
  have h1 := aug_union R ((Diagram.nil (Fin 0) Empty).cls R) ((Diagram.nil (Fin 0) Empty).cls R)
  rw [h, map_zero, aug_cls, Fintype.card_fin, if_pos rfl, mul_one] at h1
  exact zero_ne_one h1

/-- Value. The union of a tripod with the empty graph has no graph without trivalent vertices,
the union of two empty graphs has one. -/
theorem aug_union_values :
    aug R (Fin 3 ⊕ Empty)
        (union R (Diagram.tripod.cls R) ((Diagram.nil (Fin 0) Empty).cls R)) = 0 ∧
      aug R (Empty ⊕ Empty)
        (union R ((Diagram.nil (Fin 0) Empty).cls R) ((Diagram.nil (Fin 0) Empty).cls R)) = 1 := by
  constructor
  · rw [aug_union, aug_cls, aug_cls, Fintype.card_fin, Fintype.card_fin, if_neg one_ne_zero,
      zero_mul]
  · rw [aug_union, aug_cls, Fintype.card_fin, if_pos rfl, mul_one]

/-- Property. The union is additive in each argument. -/
theorem union_add (x x' : Space R L) (y : Space R M) :
    union R (x + x') y = union R x y + union R x' y := by
  rw [map_add, LinearMap.add_apply]

end Jacobi.Space.UnionSanity

end

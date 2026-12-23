/-
Permuting the legs of a diagram permutes the factors of its tensor, with signs.
-/
import Canon.LieSuper.DiagramTensor

/-!
# The tensor of a diagram whose legs are permuted

On the tensor powers of a super vector space the exchange of two neighbouring factors carries the
sign `-1` when both factors are odd.  The tensors of Jacobi diagrams for a metrized Lie
superalgebra respect this action: exchanging two neighbouring legs of a diagram exchanges the two
factors of its tensor, with this sign.

## Main results

* `Checks.LieSuper.tensorCoeff_relabelLegs_swap`: the statement for a numbered diagram.
* `Checks.LieSuper.diagramTensor_relabelLegs_swap`: the statement on the space of diagrams.
-/

namespace Checks.LieSuper

open Jacobi Jacobi.Diagram LieSuperalgebraB

section Coeff

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- The state sum of a diagram in which two neighbouring legs have been exchanged, for coefficients
`Ω` that vanish between indices of different degrees and are symmetric in the graded sense. -/
theorem superStateSum_relabelLegs_swap (p : ι → ZMod 2) (Ω : ι → ι → R) (F : ι → ι → ι → R)
    (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) (hΩ : ∀ i j, Ω j i = ksgn R (p i) (p j) * Ω i j)
    {n m : ℕ} (D : Diagram (Fin n) (Fin m)) {i j : Fin m} (hij : (j : ℕ) = i + 1)
    (a : Fin m → ι) :
    superStateSum p Ω F (D.relabelLegs (Equiv.swap i j)) a =
      ksgn R (p (a i)) (p (a j)) * superStateSum p Ω F D (a ∘ Equiv.swap i j) := by
  unfold superStateSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have he : (legEquiv (Fin n) (Equiv.swap i j) : HalfEdge (Fin n) (Fin m) → _) =
      Equiv.swap (Sum.inr i) (Sum.inr j) := by
    funext x
    rcases x with x | l
    · rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr]
      rfl
    · change Sum.inr (Equiv.swap i j l) = _
      simp only [Equiv.swap_apply_def, Sum.inr.injEq]
      split_ifs <;> rfl
  have hl : Sum.elim s a ∘ legEquiv (Fin n) (Equiv.swap i j) =
      Sum.elim s (a ∘ Equiv.swap i j) := by
    funext x
    rcases x with x | l <;> rfl
  rw [relabelLegs, edgeWeight_map, hl, he,
    edgeWeight_swap_adjacent (rank_injective n m) D.pair D.pair_pair D.pair_ne p Ω hΩ0 hΩ _
      (by simp only [rank]; omega)]
  simp only [Sum.elim_inr, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [ksgn_comm, mul_assoc]

variable {L : Type*} [AddCommGroup L] [Module R L] [DecidableEq ι]

/-- If two neighbouring legs `i`, `j` of a diagram are exchanged, the coefficient of its tensor at
`b (a 0) ⊗ ⋯ ⊗ b (a (m - 1))` is the old coefficient with the labels of the two legs exchanged,
times `-1` if both labels are odd. -/
theorem tensorCoeff_relabelLegs_swap {g : LieSuperalgebraB R L} {B : LinearMap.BilinForm R L}
    (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hG : IsUnit (LinearMap.BilinForm.toMatrix b.basis B).det) {n m : ℕ}
    (D : Diagram (Fin n) (Fin m)) {i j : Fin m} (hij : (j : ℕ) = i + 1) (a : Fin m → ι) :
    g.tensorCoeff B b (D.relabelLegs (Equiv.swap i j)) a =
      (-1 : R) ^ ((b.degree (a i)).val * (b.degree (a j)).val) *
        g.tensorCoeff B b D (a ∘ Equiv.swap i j) := by
  rw [neg_one_pow_val_mul]
  exact superStateSum_relabelLegs_swap b.degree (casimirMatrix B b.basis) _
    (fun _ _ hij => casimirMatrix_eq_zero h b.mem_part hG hij)
    (casimirMatrix_symm h b.mem_part hG) D hij a

end Coeff

section Space

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- If two neighbouring legs `i`, `j` are exchanged in a combination of diagrams, the two factors
of its tensor are exchanged, with the sign `-1` if both are odd. -/
theorem diagramTensor_relabelLegs_swap (k : Type*) [CommRing k] [Algebra k K]
    {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) {m : ℕ} {i j : Fin m} (hij : (j : ℕ) = i + 1)
    (x : Space k (Fin m)) (a : Fin m → ι) :
    g.diagramTensor k B b m (Space.relabelLegs k (Equiv.swap i j) x) a =
      (-1 : K) ^ ((b.degree (a i)).val * (b.degree (a j)).val) *
        g.diagramTensor k B b m x (a ∘ Equiv.swap i j) := by
  have hT : ∀ (n : ℕ) (D : Diagram (Fin n) (Fin m)),
      g.diagramTensor k B b m (Space.of k n D) = g.tensorCoeff B b D := fun n D => by
    rw [diagramTensor, dif_pos h]
    exact Space.lift_of _ _ _ _ n D
  have hlin : (LinearMap.proj (R := k) a) ∘ₗ g.diagramTensor k B b m ∘ₗ
        Space.relabelLegs k (Equiv.swap i j) =
      LinearMap.mulLeft k ((-1 : K) ^ ((b.degree (a i)).val * (b.degree (a j)).val)) ∘ₗ
        LinearMap.proj (R := k) (a ∘ Equiv.swap i j) ∘ₗ
          g.diagramTensor k B b m := by
    refine Space.hom_ext fun n D => ?_
    simp only [LinearMap.comp_apply, Space.relabelLegs_of, hT, LinearMap.mulLeft_apply]
    exact tensorCoeff_relabelLegs_swap h b (h.isUnit_det_toMatrix b.basis) D hij a
  exact LinearMap.congr_fun hlin x

end Space

end Checks.LieSuper

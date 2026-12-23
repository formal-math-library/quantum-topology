/-
Factors which commute with the master operator.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Laplacian

/-!
# Factors that commute with the master operator

Let `Q = c₁ Δ + c₂ D` for the Laplacian `Δ` of the residual fields and the derivation `D` of a
linear vector field on the boundary fields.  A closed function `A` of the boundary fields commutes
with `Q` up to the sign of its parity, and `D` kills the linear functions of the residual fields.

## Main results

* `BVBFV.master_mul_of_closed`
* `BVBFV.derivation_pairingFunctional`
-/

universe u w

noncomputable section

namespace BVBFV

variable {V : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {B : GradedSpace.{u}} {R : Type w} [CommRing R] [Algebra ℝ R]
  {L : GradedMap ((GradedSpace.ofDegrees V).prod B) ((GradedSpace.ofDegrees V).prod B) (-1)}
  {c₁ c₂ : R}

omit [Algebra ℝ R] in
/-- A derivation kills a function of one entry which vanishes on the images of the vector
field. -/
theorem derivation_eq_zero_of_forall_apply {W : GradedSpace.{u}} {s : ℤ} (M : GradedMap W W s)
    {f : List W.Point → R} (h2 : ∀ x y l, f (x :: y :: l) = 0)
    (hM : ∀ x, ∀ z ∈ M.apply x, f [z] = 0) : derivation M f = 0 := by
  funext l
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · rfl
  · rw [derivation_cons, derivation_nil, mul_zero, add_zero,
      List.sum_eq_zero fun r hr => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
        exact hM x z hz]
    rfl
  · rw [derivation_cons, derivation_cons,
      List.sum_eq_zero fun r hr => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 hr
        exact h2 z y l,
      List.sum_eq_zero fun r hr => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 hr
        exact h2 x z l, zero_add, zero_add]
    have h3 : derivation M (insertion y (insertion x f)) = 0 := by
      have h0 : insertion y (insertion x f) = (0 : R) • insertion y (insertion x f) := by
        funext m
        rw [zero_smul]
        exact h2 x y m
      rw [h0, derivation_smul, zero_smul]
    rw [h3]
    simp

/-- The vector field of the boundary fields kills the linear functions of the residual fields. -/
theorem derivation_pairingFunctional (hL : ∀ y, ∀ z ∈ L.apply y, ∃ i, z.1 = Sum.inr i) {g : ℤ}
    {x : V g} : derivation L (pairingFunctional (R := R) b B x) = 0 := by
  refine derivation_eq_zero_of_forall_apply L (fun y z l => ?_) fun y z hz => ?_
  · obtain ⟨i | i, v⟩ := y
    · obtain ⟨h⟩ : ULift.{u} ℤ := i
      rfl
    · rfl
  · obtain ⟨i, hi⟩ := hL y z hz
    obtain ⟨j, v⟩ := z
    obtain rfl : j = Sum.inr i := hi
    rfl

/-- **Closed factors**: the master operator passes a closed function of the boundary fields. -/
theorem master_mul_of_closed (hb : IsOddSymplectic b)
    {A : List ((GradedSpace.ofDegrees V).prod B).Point → R} {m : ℤ}
    (hA : ∀ a, twist a A = koszulSign R a m • A)
    (h0 : ∀ (g : ℤ) (v : V g), insertion (leftPoint B v) A = 0) (hd : derivation L A = 0)
    (G : List ((GradedSpace.ofDegrees V).prod B).Point → R) :
    c₁ • laplacian b (mul A G) + c₂ • derivation L (mul A G) =
      koszulSign R 1 m • mul A (c₁ • laplacian b G + c₂ • derivation L G) := by
  rw [laplacian_mul_of_insertion_eq_zero hb hA h0, derivation_mul, hd, zero_mul', zero_add, hA,
    smul_mul', koszulSign_neg_one, mul_add', mul_smul', mul_smul', smul_add,
    smul_comm (koszulSign R 1 m), smul_comm (koszulSign R 1 m) c₂]

end BVBFV

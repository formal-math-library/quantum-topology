import Canon.Geometry.Hyperbolic.Model


noncomputable section

namespace SpaceForm

variable {n : ℕ}

theorem mem_quadricSheet_one_iff (x : Fin (n + 1) → ℝ) :
    x ∈ quadricSheet 1 n ↔
      WithLp.toLp 2 x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
    EuclideanSpace.real_norm_sq_eq]
  simp only [quadricSheet, Set.mem_ofPred_eq, SignType.coe_one, one_mul, ne_eq,
    not_true_eq_false, IsEmpty.forall_iff, and_true, Fin.sum_univ_succ]

def toSphere (n : ℕ) :
    quadricSheet 1 n ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  (PiLp.homeomorph 2 fun _ : Fin (n + 1) => ℝ).symm.subtype fun x => mem_quadricSheet_one_iff x

theorem coe_toSphere (x : quadricSheet 1 n) :
    (toSphere n x : EuclideanSpace ℝ (Fin (n + 1))) = WithLp.toLp 2 (x : Fin (n + 1) → ℝ) :=
  rfl

def toElliptic (x : quadricSheet 1 n) : EllipticSpace n :=
  Quotient.mk (EllipticSpace.antipodalSetoid n) (toSphere n x)

end SpaceForm

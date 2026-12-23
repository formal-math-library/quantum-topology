import Canon.Geometry.Hyperbolic.Model.Widening.CheckToElliptic


noncomputable section

namespace ToEllipticRows

open SpaceForm

variable {n : ℕ}

theorem toElliptic_surjective : Function.Surjective (toElliptic (n := n)) := fun p =>
  Quotient.inductionOn p fun y =>
    ⟨(toSphere n).symm y, congrArg (Quotient.mk _) ((toSphere n).apply_symm_apply y)⟩

theorem toElliptic_eq_iff (x y : quadricSheet 1 n) :
    toElliptic x = toElliptic y ↔
      (y : Fin (n + 1) → ℝ) = x ∨ (y : Fin (n + 1) → ℝ) = -x := by
  have e : ∀ a b : Fin (n + 1) → ℝ,
      WithLp.toLp 2 b = (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin (n + 1))) ↔ b = a :=
    fun a b => (WithLp.toLp_injective 2).eq_iff
  constructor
  · intro h
    have h' := Quotient.exact h
    change (toSphere n y : EuclideanSpace ℝ (Fin (n + 1))) = toSphere n x ∨
      (toSphere n y : EuclideanSpace ℝ (Fin (n + 1))) = -(toSphere n x) at h'
    rw [coe_toSphere, coe_toSphere, ← WithLp.toLp_neg, e, e] at h'
    exact h'
  · intro h
    refine Quotient.sound ?_
    change (toSphere n y : EuclideanSpace ℝ (Fin (n + 1))) = toSphere n x ∨
      (toSphere n y : EuclideanSpace ℝ (Fin (n + 1))) = -(toSphere n x)
    rw [coe_toSphere, coe_toSphere, ← WithLp.toLp_neg, e, e]
    exact h

theorem toElliptic_antipode (x y : quadricSheet 1 n) (h : (y : Fin (n + 1) → ℝ) = -x) :
    toElliptic x = toElliptic y ∧ y ≠ x := by
  refine ⟨(toElliptic_eq_iff x y).2 (Or.inr h), fun hyx => ?_⟩
  have h2 : (x : Fin (n + 1) → ℝ) = -x := by rw [← h, hyx]
  have hx0 : (x : Fin (n + 1) → ℝ) = 0 := funext fun i => by
    have := congrFun h2 i
    simp only [Pi.neg_apply] at this
    simp only [Pi.zero_apply]
    linarith
  have hx : (x : Fin (n + 1) → ℝ) ∈ quadricSheet 1 n := x.2
  rw [hx0] at hx
  simp [quadricSheet] at hx

theorem continuous_toElliptic : Continuous (toElliptic (n := n)) :=
  continuous_quot_mk.comp (toSphere n).continuous

theorem isQuotientMap_toElliptic : Topology.IsQuotientMap (toElliptic (n := n)) :=
  isQuotientMap_quotient_mk'.comp (toSphere n).isQuotientMap

theorem toElliptic_eq_mk (x : quadricSheet 1 n)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (h : (y : EuclideanSpace ℝ (Fin (n + 1))) = WithLp.toLp 2 (x : Fin (n + 1) → ℝ)) :
    toElliptic x = Quotient.mk (EllipticSpace.antipodalSetoid n) y :=
  congrArg (Quotient.mk _) (Subtype.ext h.symm)

theorem angularDist_toElliptic (x y : quadricSheet 1 n) :
    EllipticSpace.angularDist (toElliptic x) (toElliptic y) =
      Real.arccos |∑ i, (x : Fin (n + 1) → ℝ) i * (y : Fin (n + 1) → ℝ) i| := by
  change Real.arccos |inner ℝ (toSphere n x : EuclideanSpace ℝ (Fin (n + 1))) (toSphere n y)| = _
  rw [coe_toSphere, coe_toSphere, EuclideanSpace.inner_toLp_toLp]
  congr 2
  simp only [dotProduct, Pi.star_apply, star_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end ToEllipticRows

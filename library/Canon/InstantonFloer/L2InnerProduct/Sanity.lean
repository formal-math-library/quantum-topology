/-
Tests for the L² inner product of forms with values in the imaginary quaternions.
-/
import Canon.InstantonFloer.L2InnerProduct
import Canon.InstantonFloer.Orbifold.Sanity
import Canon.Lemmas.InstantonFloer.KillingForm
import Canon.Lemmas.InstantonFloer.NonRegular
import Canon.Lemmas.InstantonFloer.SphereIntegral
import Canon.Lemmas.InstantonFloer.UnitQuaternion

/-!
# Tests for `InstantonFloer.l2InnerProduct`

* The Killing form of the quaternions with the commutator is minus eight times the product of the
  imaginary parts; on the imaginary quaternions it is the Killing form of that Lie algebra.
* For the round metric the pairing is eight times the integral of the pointwise inner product:
  `16 π²` for `e¹ ⊗ i`, `48 π²` for the Maurer-Cartan form, `0` between `e¹ ⊗ i` and `e² ⊗ i` and
  between `e¹ ⊗ i` and `e¹ ⊗ j`.
* The metric enters by the Hodge star: the metric `4 g` doubles the pairing, and for
  `4 e¹ ⊗ e¹ + e² ⊗ e² + e³ ⊗ e³` the forms `e¹ ⊗ i` and `e² ⊗ i` have the squared lengths `8 π²`
  and `32 π²`.
* It is symmetric for a symmetric Gram matrix, non-negative for a positive definite one, in
  particular for the cone metric of the Hopf link, definite on continuous forms for the round
  metric, additive on continuous forms, and invariant under gauge transformations; forms with real
  values pair to zero with every form.
-/

namespace InstantonFloer.L2InnerProductSanity

open scoped Quaternion RealInnerProductSpace
open Metric MeasureTheory SingularInstanton

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

/-! ### The Killing form -/

/-- The Lie algebra `su(2)` of imaginary quaternions. -/
def imagQuat : LieSubalgebra ℝ ℍ[ℝ] where
  carrier := {z | z.re = 0}
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := by simp
  smul_mem' r a ha := by simp_all
  lie_mem' {a b} _ _ := by
    simp [LieRing.of_associative_ring_bracket, Quaternion.re_mul]
    ring

/-- On the imaginary quaternions the Killing form of all quaternions is the Killing form of
`su(2)`. -/
theorem killingForm_imagQuat (p q : imagQuat) :
    killingForm ℝ imagQuat p q = killingForm ℝ ℍ[ℝ] p q := by
  let B : Module.Basis (Fin 3) ℝ imagQuat := Module.Basis.ofEquivFun
    { toFun := fun z => ![(z : ℍ[ℝ]).imI, (z : ℍ[ℝ]).imJ, (z : ℍ[ℝ]).imK]
      invFun := fun v => ⟨⟨0, v 0, v 1, v 2⟩, rfl⟩
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun r a => by ext i; fin_cases i <;> simp
      left_inv := fun z => by
        apply Subtype.ext
        ext
        · exact z.2.symm
        all_goals rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl }
  have hp : (p : ℍ[ℝ]).re = 0 := p.2
  have hr : ∀ (z : imagQuat) (i : Fin 3),
      B.repr z i = ![(z : ℍ[ℝ]).imI, (z : ℍ[ℝ]).imJ, (z : ℍ[ℝ]).imK] i :=
    fun z i => Module.Basis.ofEquivFun_repr_apply _ z i
  have e : ∀ i, (B i : ℍ[ℝ]).re = 0 ∧ (B i : ℍ[ℝ]).imI = ![1, 0, 0] i ∧
      (B i : ℍ[ℝ]).imJ = ![0, 1, 0] i ∧ (B i : ℍ[ℝ]).imK = ![0, 0, 1] i := by
    intro i
    have h : ∀ j, ![(B i : ℍ[ℝ]).imI, (B i : ℍ[ℝ]).imJ, (B i : ℍ[ℝ]).imK] j =
        if i = j then 1 else 0 :=
      fun j => by rw [← hr, B.repr_self, Finsupp.single_apply]
    refine ⟨(B i).2, ?_⟩
    fin_cases i <;> exact ⟨h 0, h 1, h 2⟩
  have key : ∀ f : imagQuat →ₗ[ℝ] imagQuat,
      (∀ z, (f z : ℍ[ℝ]) = p * ((q : ℍ[ℝ]) * z - z * q) - ((q : ℍ[ℝ]) * z - z * q) * p) →
      LinearMap.trace ℝ imagQuat f = killingForm ℝ ℍ[ℝ] (p : ℍ[ℝ]) (q : ℍ[ℝ]) := by
    intro f hf
    rw [killingForm_quaternion, LinearMap.trace_eq_matrix_trace ℝ B, Matrix.trace,
      Fin.sum_univ_three]
    simp only [Matrix.diag, LinearMap.toMatrix_apply, hr]
    simp [hf, e, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, hp]
    ring
  rw [killingForm_apply_apply]
  exact key _ fun _ => rfl

/-- The value of the Killing form on two standard imaginary units. -/
theorem killingForm_imUnit (a b : Fin 3) :
    killingForm ℝ ℍ[ℝ] (imUnit a) (imUnit b) = if a = b then -8 else 0 := by
  rw [killingForm_quaternion]
  fin_cases a <;> fin_cases b <;> simp [imUnit]

/-- Minus the Killing form is eight times the inner product as soon as one argument is
imaginary. -/
theorem neg_killingForm {p q : ℍ[ℝ]} (h : p.re = 0 ∨ q.re = 0) :
    -killingForm ℝ ℍ[ℝ] p q = 8 * ⟪p, q⟫ := by
  rw [killingForm_quaternion, inner_eq_components]
  rcases h with h | h <;> simp [h]

/-! ### The round metric -/

/-- For the round metric and forms with imaginary values the pairing is eight times the integral
of the pointwise inner product. -/
theorem l2InnerProduct_round (b b' : Form) (hb' : ∀ a x, (b' a x).re = 0) :
    l2InnerProduct (fun _ => 1) b b' = 8 * sphereIntegral fun x => ∑ a, ⟪b a x, b' a x⟫ := by
  rw [← sphereIntegral_const_mul]
  refine sphereIntegral_congr fun x _ => ?_
  simp only [OrbifoldSanity.starOne_one, ← Finset.sum_neg_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => neg_killingForm (Or.inr (hb' a x))

/-- The pairing of two forms with constant components. -/
theorem l2InnerProduct_round_const (v w : Fin 3 → ℍ[ℝ]) (hw : ∀ a, (w a).re = 0) :
    l2InnerProduct (fun _ => 1) (fun a _ => v a) (fun a _ => w a) =
      16 * Real.pi ^ 2 * ∑ a, ⟪v a, w a⟫ := by
  rw [l2InnerProduct_round _ _ fun a _ => hw a, sphereIntegral_const_eq]
  ring

/-- The form `eᶜ ⊗ v`. -/
def frameForm (c : Fin 3) (v : ℍ[ℝ]) : Form := fun a _ => if a = c then v else 0

/-- The squared length of `e¹ ⊗ i` is `16 π²`. -/
theorem l2InnerProduct_frameForm_self :
    l2InnerProduct (fun _ => 1) (frameForm 0 (imUnit 0)) (frameForm 0 (imUnit 0)) =
      16 * Real.pi ^ 2 := by
  unfold frameForm
  rw [l2InnerProduct_round_const _ _ fun a => by split_ifs <;> simp [re_imUnit]]
  simp [Fin.sum_univ_three, norm_imUnit]

/-- The squared length of the Maurer-Cartan form, whose components are `i`, `j`, `k`, is
`48 π²`. -/
theorem l2InnerProduct_maurerCartan :
    l2InnerProduct (fun _ => 1) (fun a _ => imUnit a) (fun a _ => imUnit a) =
      48 * Real.pi ^ 2 := by
  rw [l2InnerProduct_round_const _ _ re_imUnit]
  simp [norm_imUnit]
  ring

/-- The forms `e¹ ⊗ i` and `e² ⊗ i` are orthogonal, and so are `e¹ ⊗ i` and `e¹ ⊗ j`. -/
theorem l2InnerProduct_frameForm_orthogonal :
    l2InnerProduct (fun _ => 1) (frameForm 0 (imUnit 0)) (frameForm 1 (imUnit 0)) = 0 ∧
      l2InnerProduct (fun _ => 1) (frameForm 0 (imUnit 0)) (frameForm 0 (imUnit 1)) = 0 := by
  constructor <;> unfold frameForm <;>
    rw [l2InnerProduct_round_const _ _ fun a => by split_ifs <;> simp [re_imUnit]] <;>
    simp [Fin.sum_univ_three, inner_eq_components, imUnit]

/-! ### The metric -/

/-- The metric `4 g` doubles the pairing. -/
theorem l2InnerProduct_four (b b' : Form) :
    l2InnerProduct (fun _ => (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) b b' =
      2 * l2InnerProduct (fun _ => 1) b b' := by
  rw [l2InnerProduct, l2InnerProduct, ← sphereIntegral_const_mul]
  refine sphereIntegral_congr fun x _ => ?_
  simp only [OrbifoldSanity.starOne_four, OrbifoldSanity.starOne_one, map_smul,
    LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_neg]

/-- For the metric `4 e¹ ⊗ e¹ + e² ⊗ e² + e³ ⊗ e³` the squared length of `e¹ ⊗ i` is `8 π²` and
that of `e² ⊗ i` is `32 π²`. -/
theorem l2InnerProduct_diagonal :
    l2InnerProduct (fun _ => Matrix.diagonal ![4, 1, 1]) (frameForm 0 (imUnit 0))
        (frameForm 0 (imUnit 0)) = 8 * Real.pi ^ 2 ∧
      l2InnerProduct (fun _ => Matrix.diagonal ![4, 1, 1]) (frameForm 1 (imUnit 0))
        (frameForm 1 (imUnit 0)) = 32 * Real.pi ^ 2 := by
  have key : ∀ (c : Fin 3) (r : ℝ), (∀ (b : Form) (x : ℍ[ℝ]),
      starOne (fun _ => Matrix.diagonal ![4, 1, 1]) b c x = r • b c x) →
      l2InnerProduct (fun _ => Matrix.diagonal ![4, 1, 1]) (frameForm c (imUnit 0))
        (frameForm c (imUnit 0)) = 2 * Real.pi ^ 2 * (8 * r) := by
    intro c r hc
    rw [l2InnerProduct, ← sphereIntegral_const_eq]
    refine sphereIntegral_congr fun x _ => ?_
    rw [Finset.sum_eq_single c (fun a _ ha => by simp [frameForm, ha]) (by simp), hc]
    simp [frameForm, killingForm_imUnit]
    ring
  refine ⟨?_, ?_⟩
  · rw [key 0 _ fun b x => (OrbifoldSanity.starOne_diagonal b x).1]
    ring
  · rw [key 1 _ fun b x => (OrbifoldSanity.starOne_diagonal b x).2]
    ring

/-- The integrand as a quadratic expression in the components. -/
theorem integrand_eq (G : Gram) (b b' : Form) (x : ℍ[ℝ]) :
    -∑ a, killingForm ℝ ℍ[ℝ] (starOne G b a x) (b' a x) =
      8 * Real.sqrt (G x).det *
        ∑ a, ∑ d, (G x)⁻¹ a d * ((b d x).imI * (b' a x).imI + (b d x).imJ * (b' a x).imJ +
          (b d x).imK * (b' a x).imK) := by
  simp [killingForm_quaternion, starOne, Fin.sum_univ_three]
  ring

/-- For a symmetric Gram matrix the pairing is symmetric. -/
theorem l2InnerProduct_comm {G : Gram} (hG : ∀ x, ‖x‖ = 1 → (G x).IsSymm) (b b' : Form) :
    l2InnerProduct G b b' = l2InnerProduct G b' b := by
  refine sphereIntegral_congr fun x hx => ?_
  rw [integrand_eq, integrand_eq, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  have h : (G x)⁻¹.transpose = (G x)⁻¹ := by rw [Matrix.transpose_nonsing_inv, (hG x hx).eq]
  have h' : (G x)⁻¹ d a = (G x)⁻¹ a d := congrFun (congrFun h a) d
  rw [h']
  ring

/-- For a positive definite Gram matrix the squared length is non-negative. -/
theorem l2InnerProduct_self_nonneg {G : Gram} (hG : ∀ x, (G x).PosDef) (b : Form) :
    0 ≤ l2InnerProduct G b b := by
  refine integral_nonneg fun p => ?_
  simp only [Pi.zero_apply, integrand_eq]
  have hq : ∀ v : Fin 3 → ℝ, 0 ≤ v ⬝ᵥ ((G (toQuaternion p))⁻¹).mulVec v := fun v => by
    simpa using (hG (toQuaternion p)).inv.posSemidef.dotProduct_mulVec_nonneg v
  have hI := hq fun a => (b a (toQuaternion p)).imI
  have hJ := hq fun a => (b a (toQuaternion p)).imJ
  have hK := hq fun a => (b a (toQuaternion p)).imK
  refine mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) ?_
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at hI hJ hK ⊢
  linarith

/-- For the cone metric of the Hopf link the pairing is symmetric and non-negative. -/
theorem l2InnerProduct_coneMetric_hopf (b b' : Form) :
    l2InnerProduct (coneMetric hopfFn) b b' = l2InnerProduct (coneMetric hopfFn) b' b ∧
      0 ≤ l2InnerProduct (coneMetric hopfFn) b b :=
  ⟨l2InnerProduct_comm (fun x _ => OrbifoldSanity.coneMetric_isSymm _ x) b b',
    l2InnerProduct_self_nonneg (OrbifoldSanity.coneMetric_posDef _) b⟩

/-- For the round metric a continuous form with imaginary values of length zero vanishes on the
sphere. -/
theorem l2InnerProduct_definite {b : Form} (hc : ∀ a, ContinuousOn (b a) (sphere 0 1))
    (hb : ∀ a x, (b a x).re = 0) (h0 : l2InnerProduct (fun _ => 1) b b = 0) {x : ℍ[ℝ]}
    (hx : ‖x‖ = 1) (a : Fin 3) : b a x = 0 := by
  rw [l2InnerProduct_round b b hb] at h0
  have h := eq_zero_of_sphere_integral_eq_zero
    (F := fun y => ∑ c, ⟪b c y, b c y⟫) (continuousOn_finsetSum _ fun c _ => (hc c).inner (hc c))
    (fun y _ => Finset.sum_nonneg fun c _ => real_inner_self_nonneg)
    ((mul_eq_zero.1 h0).resolve_left (by norm_num)) hx
  exact inner_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun c _ => real_inner_self_nonneg).1 h a (Finset.mem_univ a))

/-! ### Linearity and gauge invariance -/

/-- The pairing is additive on continuous forms with imaginary values. -/
theorem l2InnerProduct_add {b₁ b₂ b' : Form} (h₁ : ∀ a, ContinuousOn (b₁ a) (sphere 0 1))
    (h₂ : ∀ a, ContinuousOn (b₂ a) (sphere 0 1)) (h' : ∀ a, ContinuousOn (b' a) (sphere 0 1))
    (hb' : ∀ a x, (b' a x).re = 0) :
    l2InnerProduct (fun _ => 1) (b₁ + b₂) b' =
      l2InnerProduct (fun _ => 1) b₁ b' + l2InnerProduct (fun _ => 1) b₂ b' := by
  simp only [l2InnerProduct_round _ _ hb', ← mul_add]
  congr 1
  simp only [Pi.add_apply, inner_add_left, Finset.sum_add_distrib]
  exact integral_add
    (integrable_comp_toQuaternion (continuousOn_finsetSum _ fun c _ => (h₁ c).inner (h' c)))
    (integrable_comp_toQuaternion (continuousOn_finsetSum _ fun c _ => (h₂ c).inner (h' c)))

/-- The pairing is homogeneous. -/
theorem l2InnerProduct_smul (G : Gram) (r : ℝ) (b b' : Form) :
    l2InnerProduct G (r • b) b' = r * l2InnerProduct G b b' := by
  rw [l2InnerProduct, l2InnerProduct, ← sphereIntegral_const_mul]
  refine sphereIntegral_congr fun x _ => ?_
  rw [integrand_eq, integrand_eq]
  simp [Fin.sum_univ_three]
  ring

/-- Forms with real values pair to zero with every form. -/
theorem l2InnerProduct_real (G : Gram) (c : Fin 3 → ℍ[ℝ] → ℝ) (b : Form) :
    l2InnerProduct G b (fun a x => (c a x : ℍ[ℝ])) = 0 := by
  rw [← mul_zero (2 * Real.pi ^ 2), ← sphereIntegral_const_eq]
  exact sphereIntegral_congr fun x _ => by simp [killingForm_quaternion]

/-- Conjugation by a unit quaternion preserves the Killing form. -/
theorem killingForm_conj {u : ℍ[ℝ]} (hu : ‖u‖ = 1) (p q : ℍ[ℝ]) :
    killingForm ℝ ℍ[ℝ] (u * p * star u) (u * q * star u) = killingForm ℝ ℍ[ℝ] p q := by
  have hre : ∀ z : ℍ[ℝ], (u * z * star u).re = z.re := fun z => by
    have hcomm : (u * z * star u).re = (star u * (u * z)).re := by
      simp [Quaternion.re_mul]
      ring
    rw [hcomm, ← mul_assoc, star_mul_of_norm_eq_one hu, one_mul]
  have hin : ⟪u * p * star u, u * q * star u⟫ = ⟪p, q⟫ := by
    rw [Quaternion.inner_def, Quaternion.inner_def, StarMul.star_mul, StarMul.star_mul, star_star]
    rw [show u * p * star u * (u * (star q * star u)) =
      u * p * (star u * u) * (star q * star u) by simp only [mul_assoc],
      star_mul_of_norm_eq_one hu, mul_one, ← mul_assoc, mul_assoc u p (star q), hre]
  have hk : ∀ a b : ℍ[ℝ], killingForm ℝ ℍ[ℝ] a b = -8 * (⟪a, b⟫ - a.re * b.re) := fun a b => by
    rw [killingForm_quaternion, inner_eq_components]
    ring
  rw [hk, hk, hin, hre, hre]

/-- The pairing is invariant under gauge transformations `b ↦ u b u⁻¹`. -/
theorem l2InnerProduct_gauge (G : Gram) (b b' : Form) {u : ℍ[ℝ] → ℍ[ℝ]}
    (hu : ∀ x, ‖x‖ = 1 → ‖u x‖ = 1) :
    l2InnerProduct G (fun a x => u x * b a x * star (u x)) (fun a x => u x * b' a x * star (u x)) =
      l2InnerProduct G b b' := by
  refine sphereIntegral_congr fun x hx => ?_
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : starOne G (fun a x => u x * b a x * star (u x)) a x =
      u x * starOne G b a x * star (u x) := by
    simp only [starOne, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  rw [h, killingForm_conj (hu x hx)]

end

end InstantonFloer.L2InnerProductSanity

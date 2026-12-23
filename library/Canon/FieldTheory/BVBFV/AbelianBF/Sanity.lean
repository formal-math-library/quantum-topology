import Canon.FieldTheory.BVBFV.AbelianBF
import Canon.FieldTheory.BVBFV.GradedLinearMap.Sanity
import Canon.FieldTheory.BVBFV.Models.Disc.GaugeFixing
import Canon.FieldTheory.BVBFV.Models.Disc.Pairing
import Canon.FieldTheory.BVBFV.PolarisedManifold.Sanity
import Canon.Lemmas.FieldTheory.BVBFV.Berezinian
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.GaugeFixingChange
import Canon.Lemmas.FieldTheory.BVBFV.IntervalBoundary
import Canon.Lemmas.FieldTheory.BVBFV.OddSymplectic
import Canon.Lemmas.FieldTheory.BVBFV.State.MasterEquation
import Canon.Lemmas.Manifold.IntervalPairs
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.FurtherNotions.BVBFV.BoundaryVelocity
import Canon.Lemmas.FurtherNotions.BVBFV.MasterOperator
import Canon.Lemmas.FurtherNotions.BVBFV.MixedSurface
import Canon.Lemmas.FurtherNotions.BVBFV.ResidualFunctions
import Canon.Lemmas.FurtherNotions.BVBFV.ResidualLaplacian

/-!
# Tests for boundary fields, the boundary operator and the effective action

On the interval with `0` in the `A`-representation the action is `𝔹 (1) 𝔸 (0)`, graded symmetric
of degree zero; with two `A`-ends the residual constant pairs with `𝔸` by `𝔸 (0) - 𝔸 (1)` and with
two `B`-ends by `𝔹 (1) - 𝔹 (0)`; on a planar surface it pairs with `∫ 𝔹`.  In dimension `d` the
operator `Ω` differentiates along the boundary, `𝔸` with the factor `(-1) ^ (d - 1) iħ` and `𝔹` with
`iħ`.  On the quadratic function of the pairing `ħ² Δ` counts the conjugate pairs, with weight `ħ²`.

With one end in each representation the interval has no residual fields, with two `A`-ends they are
lines in the degrees `0` and `-1`, with two `B`-ends in `1` and `-2`.  Both `Ω` and `ħ²Δ + Ω` square
to zero, and `exp (i S / ħ)` solves the master equation for every gauge fixing; on a planar surface
with both representations it would not with the other sign of the term in two boundary fields.
For the integration pairing `ħ²Δ` is the source's sum over the coordinates of dual bases, and the
exponentials of the actions of two gauge fixings differ by an exact term, up to a sign.  On the disc
with its circle in the `A`-representation `Δ` is the derivative along the area form and the constant,
and the action of the residual constant is `∮ 𝔸`.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace BVBFV.AbelianBFSanity

open Manifold IntervalModel IntervalBoundary

/-! ### Boundary fields -/

/-- The degrees of the fields of degree zero on the two parts, and dual degrees cancel. -/
theorem boundaryFields_degree {n : ℕ} (P : PolarisedManifold n) :
    (boundaryFields P).degree (Sum.inl 0) = 1 ∧
      (boundaryFields P).degree (Sum.inr 0) = (n : ℤ) - 1 ∧
      ∀ p q : ℕ, p + q = n →
        (boundaryFields P).degree (Sum.inl q) + (boundaryFields P).degree (Sum.inr p) = 0 := by
  refine ⟨?_, ?_, fun p q h => ?_⟩
  · show (1 : ℤ) - (0 : ℕ) = 1
    simp
  · show (n : ℤ) - 1 - (0 : ℕ) = (n : ℤ) - 1
    simp
  · show (1 : ℤ) - q + ((n : ℤ) - 1 - p) = 0
    omega

/-- The fields live on their parts. -/
theorem boundaryFields_support {n : ℕ} (P : PolarisedManifold n) (q : ℕ)
    (α : (boundaryFields P).space (Sum.inl q))
    (β : (boundaryFields P).space (Sum.inr q)) (y : P.N) :
    (y ∉ P.aPart → α.1 y = 0) ∧ (y ∈ P.aPart → β.1 y = 0) :=
  ⟨fun h => α.2.2 y h, fun h => β.2.2 y fun h' => h' h⟩

/-- With all of the boundary in the `A`-representation there is no field `𝔹`, and there is a field
`𝔸` that is not zero. -/
theorem boundaryFields_allA :
    Subsingleton ((boundaryFields (interval (univ : Set Ends))).space (Sum.inr 0)) ∧
      Nontrivial ((boundaryFields (interval (univ : Set Ends))).space (Sum.inl 0)) := by
  refine ⟨⟨fun β β' => Subtype.ext (funext fun y => ?_)⟩, ?_⟩
  · rw [β.2.2 y fun h => h trivial, β'.2.2 y fun h => h trivial]
  · refine ⟨⟨endFun 1 1, isSmoothForm_endFun 1 1, fun _ hy => absurd trivial hy⟩,
      ⟨endFun 0 0, isSmoothForm_endFun 0 0, fun _ hy => absurd trivial hy⟩, fun h => ?_⟩
    have h2 := congrArg (fun α => α.1 (Sum.inl 0 : Ends) ![]) h
    exact one_ne_zero (show (1 : ℝ) = 0 from h2)

/-- The value `a` at the left end, a field of the mixed interval. -/
def aField (a : ℝ) : (boundaryFields (interval IntervalPropagator.leftEnd)).space (Sum.inl 0) :=
  ⟨endFun a 0, isSmoothForm_endFun a 0, fun _ hy => endFun_eq_zero_right a hy⟩

/-- The value `b` at the right end, a field of the mixed interval. -/
def bField (b : ℝ) : (boundaryFields (interval IntervalPropagator.leftEnd)).space (Sum.inr 0) :=
  ⟨endFun 0 b, isSmoothForm_endFun 0 b, fun _ hy => endFun_eq_zero_left b (not_not.1 hy)⟩

/-- A field on two `A`-ends. -/
def aField₂ (a b : ℝ) : (boundaryFields (interval (univ : Set Ends))).space (Sum.inl 0) :=
  ⟨endFun a b, isSmoothForm_endFun a b, fun _ hy => absurd trivial hy⟩

/-- A field on two `B`-ends. -/
def bField₂ (a b : ℝ) : (boundaryFields free).space (Sum.inr 0) :=
  ⟨endFun a b, isSmoothForm_endFun a b, fun _ hy => absurd (fun h => h) hy⟩

/-- The two fields of the mixed interval are not zero. -/
theorem field_values (a b : ℝ) :
    (aField a).1 (Sum.inl 0 : Ends) ![] = a ∧ (bField b).1 (Sum.inr 0 : Ends) ![] = b :=
  ⟨rfl, rfl⟩

/-! ### The fields of a state -/

/-- The index of the residual fields whose coordinates have degree `g`. -/
def residualIndex {n : ℕ} (P : PolarisedManifold n) (g : ℤ) : (stateFields P).Index :=
  Sum.inl ⟨g⟩

/-- **With one end in each representation there are no residual fields**: a state of the interval
depends on its boundary fields alone. -/
theorem stateFields_mixed (g : ℤ) :
    Subsingleton ((stateFields (interval IntervalPropagator.leftEnd)).space (residualIndex _ g)) :=
  PolarisedManifoldSanity.interval_mixed_residualFields (s := IntervalPropagator.leftEnd)
    ⟨Sum.inl 0, 0, rfl⟩
    (fun h => by
      obtain ⟨x, hx⟩ : (Sum.inr 0 : Ends) ∈ IntervalPropagator.leftEnd := h ▸ mem_univ _
      exact Sum.inl_ne_inr hx) g

/-- **With two `A`-ends the residual fields are a line in degree `0` and one in degree `-1`.** -/
theorem stateFields_twoA :
    finrank ℝ ((stateFields (interval univ)).space (residualIndex _ 0)) = 1 ∧
      finrank ℝ ((stateFields (interval univ)).space (residualIndex _ (-1))) = 1 ∧
      ∀ g : ℤ, g ≠ 0 → g ≠ -1 →
        Subsingleton ((stateFields (interval univ)).space (residualIndex _ g)) :=
  PolarisedManifoldSanity.interval_A_residualFields

/-- **With two `B`-ends there is a line of them in degree `1` and one in degree `-2`.** -/
theorem stateFields_twoB :
    finrank ℝ ((stateFields free).space (residualIndex _ 1)) = 1 ∧
      finrank ℝ ((stateFields free).space (residualIndex _ (-2))) = 1 :=
  PolarisedManifoldSanity.interval_B_residualFields

/-- The residual constant of two `A`-ends as a field of a state. -/
def residualOneA : (stateFields (interval (univ : Set Ends))).Point :=
  leftPoint (boundaryFields (interval (univ : Set Ends)))
    (residualB (interval univ) 0 ((interval univ).classB 0
      (IntervalForms.closedOne (s := (univ : Set Ends)ᶜ) compl_univ)))

/-- The residual constant of two `B`-ends as a field of a state. -/
def residualOneB : (stateFields free).Point :=
  leftPoint (boundaryFields free) (residualA free 0 (free.classA 0 constantOne))

/-! ### The effective action -/

/-- **On the mixed interval the action is `𝔹 (1) 𝔸 (0)`.** -/
theorem action_mixed (a b : ℝ) :
    effectiveAction IntervalPropagator.mixedGauge
      [⟨Sum.inr (Sum.inr 0), bField b⟩, ⟨Sum.inr (Sum.inl 0), aField a⟩] = b * a := by
  simp only [effectiveAction, orderedAction]
  rw [mul_zero, add_zero]
  show (-1 : ℝ) ^ (0 + 1) * (-1) ^ ((0 + 0) * (1 + 0)) *
    boundaryKernelIntegral IntervalPropagator.mixedGauge.propagator (bField b).1 (aField a).1 = _
  refine (congrArg ((-1 : ℝ) ^ (0 + 1) * (-1) ^ ((0 + 0) * (1 + 0)) * ·)
    (integral_kernel IntervalPropagator.leftEnd IntervalPropagator.mixedGauge.propagator a b)).trans
      ?_
  show (-1 : ℝ) ^ (0 + 1) * (-1) ^ ((0 + 0) * (1 + 0)) *
    -(IntervalForms.stepAffine 0 0 0 ((1 : unitInterval), (0 : unitInterval)) * (b * a)) = _
  simp [IntervalForms.stepAffine]

/-- In the other order the action changes its sign: both fields are odd. -/
theorem action_mixed_swap (a b : ℝ) :
    effectiveAction IntervalPropagator.mixedGauge
      [⟨Sum.inr (Sum.inl 0), aField a⟩, ⟨Sum.inr (Sum.inr 0), bField b⟩] = -(b * a) := by
  have h := action_mixed a b
  simp only [effectiveAction, orderedAction, mul_zero, add_zero] at h
  simp only [effectiveAction, orderedAction, zero_add]
  refine (congrArg₂ (· * ·) (show _ = (-1 : ℝ) from ?_) h).trans (neg_one_mul _)
  show koszulSign ℝ ((1 : ℤ) - (0 : ℕ)) (((0 : ℕ) : ℤ) - 1 - (0 : ℕ)) = -1
  simp [koszulSign]

/-- **With two `A`-ends the residual constant pairs with `𝔸 (0) - 𝔸 (1)`.** -/
theorem action_twoA (a b : ℝ) :
    effectiveAction IntervalPropagator.gaugeA
      [residualOneA, ⟨Sum.inr (Sum.inl 0), aField₂ a b⟩] = a - b := by
  simp only [effectiveAction, orderedAction, residualOneA, leftPoint]
  rw [mul_zero, add_zero, finsum_eq_single _
    (⟨0, by norm_num⟩ : {k : ℕ // (k : ℤ) =
      ((0 : ℕ) : ℤ) - 1 - (((0 : ℕ) : ℤ) - 1 - ((0 : ℕ) : ℤ))})
    fun k hk => absurd (Subtype.ext (show k.1 = 0 by have := k.2; omega)) hk]
  have hx : (residualB (interval univ) 0 ((interval univ).classB 0
      (IntervalForms.closedOne (s := (univ : Set Ends)ᶜ) compl_univ))).2 ⟨0, by norm_num⟩ =
      (interval univ).classB 0 (IntervalForms.closedOne (s := (univ : Set Ends)ᶜ) compl_univ) := by
    exact Pi.single_eq_same (M := fun k : {k : ℕ // (k : ℤ) = ((0 : ℕ) : ℤ) - 1 -
      (((0 : ℕ) : ℤ) - 1 - ((0 : ℕ) : ℤ))} => (interval univ).cohomologyB k.1) ⟨0, by norm_num⟩ _
  rw [hx]
  refine (congrArg ((-1 : ℝ) ^ (0 + 1) * (-1) ^ (0 * (1 + 0)) * ·) (integral_wedge _ _)).trans ?_
  rw [gaugeA_repB_one]
  show (-1 : ℝ) ^ (0 + 1) * (-1) ^ (0 * (1 + 0)) * (1 * b - 1 * a) = a - b
  ring

/-- **With two `B`-ends the residual constant pairs with `𝔹 (1) - 𝔹 (0)`.** -/
theorem action_twoB (a b : ℝ) :
    effectiveAction IntervalModel.gauge
      [⟨Sum.inr (Sum.inr 0), bField₂ a b⟩, residualOneB] = b - a := by
  simp only [effectiveAction, orderedAction, residualOneB, leftPoint]
  rw [mul_zero, add_zero, finsum_eq_single _
    (⟨0, by norm_num⟩ : {k : ℕ // (k : ℤ) = 1 - (1 - ((0 : ℕ) : ℤ))})
    fun k hk => absurd (Subtype.ext (show k.1 = 0 by have := k.2; omega)) hk]
  have hx : (residualA free 0 (free.classA 0 constantOne)).1 ⟨0, by norm_num⟩ =
      free.classA 0 constantOne := by
    exact Pi.single_eq_same (M := fun k : {k : ℕ // (k : ℤ) = 1 - (1 - ((0 : ℕ) : ℤ))} =>
      free.cohomologyA k.1) ⟨0, by norm_num⟩ _
  rw [hx]
  refine (congrArg ((-1 : ℝ) ^ 0 * (-1) ^ (0 * (1 + 0)) * ·) (integral_wedge _ _)).trans ?_
  rw [gauge_repA_one]
  show (-1 : ℝ) ^ 0 * (-1) ^ (0 * (1 + 0)) * (b * 1 - a * 1) = b - a
  ring

/-- The action has no part of another order. -/
theorem action_length {n : ℕ} {P : PolarisedManifold n} (G : GaugeFixing P)
    (x y z : (stateFields P).Point) (l : List (stateFields P).Point) :
    effectiveAction G [] = 0 ∧ effectiveAction G [x] = 0 ∧
      effectiveAction G (x :: y :: z :: l) = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- **The action is graded symmetric.** -/
theorem action_symm {n : ℕ} {P : PolarisedManifold n} (G : GaugeFixing P)
    (x y : (stateFields P).Point) :
    effectiveAction G [x, y] =
      koszulSign ℝ ((stateFields P).degree x.1) ((stateFields P).degree y.1) *
        effectiveAction G [y, x] := by
  have h2 : koszulSign ℝ ((stateFields P).degree x.1) ((stateFields P).degree y.1) *
      koszulSign ℝ ((stateFields P).degree y.1) ((stateFields P).degree x.1) = 1 := by
    simp only [koszulSign, mul_comm ((stateFields P).degree y.1)]
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  simp only [effectiveAction]
  rw [mul_add, ← mul_assoc, h2, one_mul, add_comm]

/-- A term vanishes unless the degrees cancel. -/
theorem orderedAction_eq_zero {n : ℕ} {P : PolarisedManifold n} (G : GaugeFixing P)
    (x y : (stateFields P).Point)
    (h : (stateFields P).degree x.1 + (stateFields P).degree y.1 ≠ 0) :
    orderedAction G x y = 0 := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hfin2 : finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) = n + n := by simp
  obtain ⟨g | q | q, v⟩ := x <;> obtain ⟨g' | q' | q', w⟩ := y <;> try rfl
  · change g.down + (1 - (q' : ℤ)) ≠ 0 at h
    refine finsum_eq_zero_of_forall_eq_zero fun k => mul_eq_zero_of_right _ ?_
    have hk : (k.1 : ℤ) = (n : ℤ) - 1 - g.down := k.2
    exact dif_neg (by omega)
  · change (n : ℤ) - 1 - q + g'.down ≠ 0 at h
    refine finsum_eq_zero_of_forall_eq_zero fun k => mul_eq_zero_of_right _ ?_
    have hk : (k.1 : ℤ) = 1 - g'.down := k.2
    exact dif_neg (by omega)
  · change (n : ℤ) - 1 - q + (1 - (q' : ℤ)) ≠ 0 at h
    exact mul_eq_zero_of_right _ (dif_neg (by omega))

/-- **The action has degree zero.** -/
theorem action_hasDegree {n : ℕ} {P : PolarisedManifold n} (G : GaugeFixing P) :
    HasDegree 0 (effectiveAction G) := by
  intro l hl
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> try rfl
  simp only [GradedSpace.listDegree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero] at hl
  simp only [effectiveAction]
  rw [orderedAction_eq_zero G x y hl, orderedAction_eq_zero G y x (by rwa [add_comm]), mul_zero,
    add_zero]

/-! ### The boundary operator -/

section BoundaryOperator

variable {n : ℕ} {P : PolarisedManifold n} {y : P.N}

/-- No residual fields. -/
abbrev noFields : ℤ → Type := fun _ => Fin 0 → ℝ

/-- The value at a tangent vector of the one-form part of `𝔸`. -/
def velocityA (v : TangentSpace (𝓡 n) y) :
    List ((GradedSpace.ofDegrees noFields).prod (boundaryFields P)).Point → ℂ
  | [⟨Sum.inr (Sum.inl 1), α⟩] => (α.1 y ![v] : ℝ)
  | _ => 0

/-- The value at a tangent vector of the one-form part of `𝔹`. -/
def velocityB (v : TangentSpace (𝓡 n) y) :
    List ((GradedSpace.ofDegrees noFields).prod (boundaryFields P)).Point → ℂ
  | [⟨Sum.inr (Sum.inr 1), β⟩] => (β.1 y ![v] : ℝ)
  | _ => 0

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]

/-- The boundary operator on one field. -/
theorem abelianBoundaryOperator_singleton (ħ : ℝ)
    (f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ)
    (x : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point) :
    abelianBoundaryOperator P ħ f [x] =
      Complex.I * ħ * (-1) ^ (n + 1) * (boundaryVectorField P).sumImage x fun y => f [y] := by
  simp [abelianBoundaryOperator, GradedLinearMap.derivation]

/-- The vector field on one `𝔸`. -/
theorem sumImage_aField {q : ℕ} (α : (boundaryFields P).space (Sum.inl q))
    (g : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ)
    (h0 : g ⟨Sum.inr (Sum.inl (q + 1)), (0 : formsOn P P.aPart (q + 1))⟩ = 0) :
    (boundaryVectorField P).sumImage ⟨Sum.inr (Sum.inl q), α⟩ g =
      g ⟨Sum.inr (Sum.inl (q + 1)), ((((1 : ℤ) - q).negOnePow : ℤˣ) : ℤ) •
        formsOnDeriv P P.aPart P.isClopen_aPart q α⟩ :=
  GradedLinearMapSanity.sumImage_single (boundaryVectorField P) (i := Sum.inr (Sum.inl q)) rfl α h0

/-- The vector field on one `𝔹`. -/
theorem sumImage_bField {q : ℕ} (β : (boundaryFields P).space (Sum.inr q))
    (g : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ)
    (h0 : g ⟨Sum.inr (Sum.inr (q + 1)), (0 : formsOn P P.bPart (q + 1))⟩ = 0) :
    (boundaryVectorField P).sumImage ⟨Sum.inr (Sum.inr q), β⟩ g =
      g ⟨Sum.inr (Sum.inr (q + 1)), ((((n : ℤ) - 1 - q).negOnePow : ℤˣ) : ℤ) •
        formsOnDeriv P P.bPart P.isClopen_aPart.compl q β⟩ :=
  GradedLinearMapSanity.sumImage_single (boundaryVectorField P) (i := Sum.inr (Sum.inr q)) rfl β h0

/-- **`Ω` differentiates `𝔸` along the boundary**, in dimension `d = n + 1` with the factor
`(-1) ^ (d - 1) iħ`. -/
theorem boundaryOperator_velocityA (v : TangentSpace (𝓡 n) y) (ħ : ℝ)
    (α : (boundaryFields P).space (Sum.inl 0)) :
    abelianBoundaryOperator P ħ (velocityA v) [⟨Sum.inr (Sum.inl 0), α⟩] =
      (-1) ^ n * (Complex.I * ħ * (Manifold.extDeriv (𝓡 n) α.1 y ![v] : ℝ)) := by
  refine (abelianBoundaryOperator_singleton ..).trans ((congrArg _ (sumImage_aField α _
    Complex.ofReal_zero)).trans ((congrArg (fun t : ℝ => Complex.I * ħ * (-1) ^ (n + 1) * (t : ℂ))
      (show _ = -Manifold.extDeriv (𝓡 n) α.1 y ![v] from ?_)).trans ?_))
  · simp
    rfl
  · push_cast
    ring

/-- **`Ω` differentiates `𝔹` along the boundary**, in every dimension with the factor `iħ`. -/
theorem boundaryOperator_velocityB (v : TangentSpace (𝓡 n) y) (ħ : ℝ)
    (β : (boundaryFields P).space (Sum.inr 0)) :
    abelianBoundaryOperator P ħ (velocityB v) [⟨Sum.inr (Sum.inr 0), β⟩] =
      Complex.I * ħ * (Manifold.extDeriv (𝓡 n) β.1 y ![v] : ℝ) := by
  have hs : ((((n : ℤ) - 1 - (0 : ℕ)).negOnePow : ℤˣ) : ℤ) = (-1) ^ (n + 1) := by
    rw [Nat.cast_zero, sub_zero, show (n : ℤ) - 1 = (n + 1 : ℕ) - 2 by push_cast; ring,
      Int.negOnePow_sub, Int.negOnePow_even 2 even_two, mul_one]
    simp only [Int.negOnePow, zpow_natCast]
    simp
  refine (abelianBoundaryOperator_singleton ..).trans ((congrArg _ (sumImage_bField β _
    Complex.ofReal_zero)).trans ((congrArg (fun t : ℝ => Complex.I * ħ * (-1) ^ (n + 1) * (t : ℂ))
      (show _ = (-1) ^ (n + 1) * Manifold.extDeriv (𝓡 n) β.1 y ![v] from ?_)).trans ?_))
  · rw [hs]
    show ((((-1) ^ (n + 1) : ℤ) • formsOnDeriv P P.bPart P.isClopen_aPart.compl 0 β).1 y ![v]) = _
    simp [← Int.cast_smul_eq_zsmul ℝ]
    rfl
  · push_cast
    have h1 : (-1 : ℂ) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow]; simp
    linear_combination (Complex.I * ħ * (Manifold.extDeriv (𝓡 n) β.1 y ![v] : ℝ)) * h1

/-- **`Ω` does not vanish** in dimension at least two, at any boundary point in the
`A`-representation. -/
theorem boundaryOperator_ne_zero [NeZero n] (hy : y ∈ P.aPart) {ħ : ℝ} (hħ : ħ ≠ 0) :
    ∃ v : TangentSpace (𝓡 n) y, abelianBoundaryOperator P ħ (velocityA v) ≠ 0 := by
  obtain ⟨η, v, hη, hη0, hv⟩ :=
    FurtherNotions.BVBFV.exists_function_extDeriv_eq_one P.isClopen_aPart hy
  refine ⟨v, fun h => ?_⟩
  have h1 := (boundaryOperator_velocityA v ħ ⟨η, hη, hη0⟩).symm.trans (congrFun h _)
  simp [hv, hħ] at h1

/-- Residual fields are constants for `Ω`. -/
theorem boundaryOperator_residual (ħ : ℝ)
    (f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) {g : ℤ} (v : V g) :
    abelianBoundaryOperator P ħ f [leftPoint (boundaryFields P) v] = 0 :=
  (abelianBoundaryOperator_singleton ..).trans (mul_eq_zero_of_right _
    (GradedLinearMapSanity.sumImage_zero (boundaryVectorField P) (i := Sum.inl ⟨g⟩) rfl v _))

end BoundaryOperator

/-! ### The action of a residual constant -/

section Constants

variable {n : ℕ} {P : PolarisedManifold n}

/-- The constant one, a residual `a` when all of the boundary is in the `B`-representation. -/
def constantA (hP : P.aPart = ∅) : P.closedA 0 :=
  ⟨⟨functionForm (𝓡∂ (n + 1)) fun _ => 1, isSmoothForm_constOfIsEmpty_const 1,
    fun y hy => absurd hy (hP ▸ notMem_empty y)⟩,
      LinearMap.mem_ker.2 (extDeriv_constOfIsEmpty_const 1)⟩

/-- The constant one, a residual `b` when all of the boundary is in the `A`-representation. -/
def constantB (hP : P.aPart = univ) : P.closedB 0 :=
  ⟨⟨functionForm (𝓡∂ (n + 1)) fun _ => 1, isSmoothForm_constOfIsEmpty_const 1,
    fun y hy => absurd (hP ▸ mem_univ y) hy⟩,
      LinearMap.mem_ker.2 (extDeriv_constOfIsEmpty_const 1)⟩

/-- **With all of the boundary in the `B`-representation the residual constant pairs with `∫ 𝔹`**,
in every dimension. -/
theorem action_constantA (hP : P.aPart = ∅) (G : GaugeFixing P)
    (β : (boundaryFields P).space (Sum.inr n)) :
    effectiveAction G [⟨Sum.inr (Sum.inr n), β⟩,
      leftPoint (boundaryFields P) (residualA P 0 (P.classA 0 (constantA hP)))] =
        Manifold.integral (𝓡 n) P.boundaryOrientation β.1 := by
  simp only [effectiveAction, orderedAction, leftPoint]
  rw [mul_zero, add_zero, finsum_eq_single _
    (⟨0, by norm_num⟩ : {k : ℕ // (k : ℤ) = 1 - (1 - ((0 : ℕ) : ℤ))})
    fun k hk => absurd (Subtype.ext (show k.1 = 0 by have := k.2; omega)) hk]
  have hx : (residualA P 0 (P.classA 0 (constantA hP))).1 ⟨0, by norm_num⟩ =
      P.classA 0 (constantA hP) := by
    exact Pi.single_eq_same (M := fun k : {k : ℕ // (k : ℤ) = 1 - (1 - ((0 : ℕ) : ℤ))} =>
      P.cohomologyA k.1) ⟨0, by norm_num⟩ _
  rw [hx, FurtherNotions.BVBFV.repA_zero]
  show (-1 : ℝ) ^ n * (-1) ^ (n * (1 + 0)) * Manifold.integral (𝓡 n) P.boundaryOrientation
    (wedgeForms β.1 (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (functionForm _ fun _ => 1))) = _
  rw [FurtherNotions.BVBFV.wedgeForms_pullback_functionForm, add_zero, mul_one, ← mul_pow]
  simp only [one_smul]
  norm_num

/-- **With all of the boundary in the `A`-representation it pairs with `(-1) ^ d ∫ 𝔸`**, where
`d = n + 1`. -/
theorem action_constantB (hP : P.aPart = univ) (G : GaugeFixing P)
    (α : (boundaryFields P).space (Sum.inl n)) :
    effectiveAction G [leftPoint (boundaryFields P) (residualB P 0 (P.classB 0 (constantB hP))),
      ⟨Sum.inr (Sum.inl n), α⟩] =
        (-1) ^ (n + 1) * Manifold.integral (𝓡 n) P.boundaryOrientation α.1 := by
  simp only [effectiveAction, orderedAction, leftPoint]
  rw [mul_zero, add_zero, finsum_eq_single _
    (⟨0, by norm_num⟩ : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - ((n : ℤ) - 1 - ((0 : ℕ) : ℤ))})
    fun k hk => absurd (Subtype.ext (show k.1 = 0 by have := k.2; omega)) hk]
  have hx : (residualB P 0 (P.classB 0 (constantB hP))).2 ⟨0, by norm_num⟩ =
      P.classB 0 (constantB hP) := by
    exact Pi.single_eq_same (M := fun k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 -
      ((n : ℤ) - 1 - ((0 : ℕ) : ℤ))} => P.cohomologyB k.1) ⟨0, by norm_num⟩ _
  rw [hx, FurtherNotions.BVBFV.repB_zero]
  show (-1 : ℝ) ^ (n + 1) * (-1) ^ (0 * (1 + n)) * Manifold.integral (𝓡 n) P.boundaryOrientation
    (wedgeForms (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (functionForm _ fun _ => 1)) α.1) = _
  rw [LocalCohomology.wedgeForms_comm, FurtherNotions.BVBFV.wedgeForms_pullback_functionForm, zero_mul,
    zero_mul, pow_zero]
  simp only [one_smul, mul_one]
  rw [LocalCohomology.integral_castForm]

end Constants

/-! ### The operator of the master equation -/

section MasterEquation

variable {n : ℕ} {P : PolarisedManifold n} {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)]

/-- The quadratic function of the residual fields that their pairing defines. -/
def pairingFunction (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) :
    List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ
  | [⟨Sum.inl ⟨g⟩, v⟩, ⟨Sum.inl ⟨h⟩, w⟩] => (b g h v w : ℝ)
  | _ => 0

/-- **The Laplacian enters with the square of `ħ`**: on the quadratic function that the pairing of
the residual fields defines, the value at zero is `ħ ^ 2` times the number of conjugate pairs. -/
theorem quantumOperator_pairingFunction {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} (hb : IsOddSymplectic b)
    (ħ : ℝ) : quantumOperator (P := P) b ħ (pairingFunction b) [] =
      ħ ^ 2 * ((∑ᶠ g, (finrank ℝ (V g) : ℂ)) / 2) := by
  have hterm : ∀ g, (∑ᶠ i : Basis.ofVectorSpaceIndex ℝ (V g), pairingFunction (P := P) b
      [leftPoint (boundaryFields P) (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i)),
        leftPoint (boundaryFields P) (Basis.ofVectorSpace ℝ (V g) i)]) = (finrank ℝ (V g) : ℂ) := by
    intro g
    have := hb.1 g
    have h1 : ∀ i : Basis.ofVectorSpaceIndex ℝ (V g), pairingFunction (P := P) b
        [leftPoint (boundaryFields P) (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i)),
          leftPoint (boundaryFields P) (Basis.ofVectorSpace ℝ (V g) i)] = 1 := fun i => by
      refine (congrArg (fun t : ℝ => (t : ℂ)) ((hb.2.2.2.1 _ _ _ _).trans
        ((hb.dualVector_spec g ((Basis.ofVectorSpace ℝ (V g)).coord i)).1
          (Basis.ofVectorSpace ℝ (V g) i)))).trans ?_
      rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same, Complex.ofReal_one]
    simp only [h1]
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← finrank_eq_card_basis (Basis.ofVectorSpace ℝ (V g))]
  simp only [quantumOperator, Pi.add_apply, Pi.smul_apply, abelianBoundaryOperator,
    GradedLinearMap.derivation, smul_zero, add_zero, laplacian, hterm, Complex.real_smul]
  push_cast
  ring

/-- **The boundary operator squares to zero.** -/
theorem boundaryOperator_boundaryOperator (ħ : ℝ)
    {f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (hf : f ∈ formalFunctions ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ) :
    abelianBoundaryOperator P ħ (abelianBoundaryOperator P ħ f) = 0 :=
  abelianBoundaryOperator_abelianBoundaryOperator P ħ hf

/-- **The boundary operator and the Laplacian of the residual fields anticommute.** -/
theorem laplacian_boundaryOperator {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} (hb : IsOddSymplectic b)
    (ħ : ℝ) (f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) :
    laplacian b (abelianBoundaryOperator P ħ f) = -abelianBoundaryOperator P ħ (laplacian b f) :=
  FurtherNotions.BVBFV.laplacian_boundaryOperator hb ħ f

/-- **The operator `ħ²Δ + Ω` squares to zero** when the residual fields are odd symplectic. -/
theorem quantumOperator_quantumOperator {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} (hb : IsOddSymplectic b)
    (ħ : ℝ) {f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (hf : f ∈ formalFunctions ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ) :
    quantumOperator b ħ (quantumOperator b ħ f) = 0 :=
  FurtherNotions.BVBFV.quantumOperator_quantumOperator hb ħ hf

/-- **In every dimension `exp (i S / ħ)` solves the master equation**, for the action of every gauge
fixing and the pairing of the residual fields: the three signs of the action fit those of `Ω`. -/
theorem quantumOperator_exp_action {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    (hb : IsResidualPairing P b) (G : GaugeFixing P) {ħ : ℝ} (hħ : ħ ≠ 0) :
    quantumOperator b ħ (exponential (fun l => Complex.I / ħ * effectiveAction G l)
      (by simp [effectiveAction])) = 0 :=
  quantumOperator_actionExponential G hb hħ

/-- **The integration pairing gives the source's Laplacian**: in the coordinates `z^i`, `z⁺_i` of a
basis of `H(M, ∂₁M)` and its dual basis of `H(M, ∂₂M)` the operator is
`ħ² ∑ (-1) ^ (k + (d - k) deg z^i) ∂/∂z^i ∂/∂z⁺_i + Ω` with `k = 1`. -/
theorem quantumOperator_residualPairing {gf : GaugeFixing P} (c : ResidualBases gf) (ħ : ℝ)
    {f : List (stateFields P).Point → ℂ} (hf : f ∈ formalFunctions (stateFields P) ℂ)
    (l : List (stateFields P).Point) :
    quantumOperator (residualPairing P) ħ f l =
      ħ ^ 2 * (∑ p : Fin (n + 2), ∑ i : Fin (c.rank p), (-1) ^ (1 + n * (1 + p.1)) *
        f (leftPoint _ (residualB P (n + 1 - p) (c.basisB p i)) ::
          leftPoint _ (residualA P p (c.basisA p i)) :: l)) + abelianBoundaryOperator P ħ f l := by
  rw [quantumOperator, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
    FurtherNotions.OddSymplectic.laplacian_residualFields (isResidualPairing_residualPairing P) c hf]
  push_cast
  rfl

/-- **A change of gauge fixing changes the state by an exact term**, up to one sign. -/
theorem exists_quantumOperator_eq_sub
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ} (hb : IsResidualPairing P b)
    (G G' : GaugeFixing P) {ħ : ℝ} (hħ : ħ ≠ 0) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∃ χ ∈ formalFunctions (stateFields P) ℂ, HasDegree (-1) χ ∧
      quantumOperator b ħ χ =
        exponential (fun l => Complex.I / ħ * effectiveAction G' l) (by simp [effectiveAction]) - ε •
          exponential (fun l => Complex.I / ħ * effectiveAction G l) (by simp [effectiveAction]) := by
  have hfin := finite_setOf_nontrivial_residualFields P
  have := finiteDimensional_residualFields P
  let e : GradedBasis (ResidualFields P) := fun g => finBasis ℝ (ResidualFields P g)
  obtain ⟨ε, hε, χ, hχ, hdeg, h⟩ := areEquivalent_perturbativeState hb hħ
    (isHalfDensity_extend hfin e (1 : ℂ)) G G'
  refine ⟨ε, hε, χ e, (hχ.2 e).1, hdeg e, ?_⟩
  have he : |berezinian e e| ^ (1 / 2 : ℝ) • (1 : ℂ) = 1 := by
    rw [berezinian_self hfin, abs_one, Real.one_rpow, one_smul]
  rw [← h e]
  simp only [perturbativeState, he, one_smul]
  rfl

open Classical in
/-- The action with the other sign of its term in two boundary fields. -/
def oppositeKernel (G : GaugeFixing P) (l : List (stateFields P).Point) : ℝ :=
  if ∀ x ∈ l, x.1.isRight then -effectiveAction G l else effectiveAction G l

end MasterEquation

open FurtherNotions.BVBFV in
/-- **The sign of the term in two boundary fields is forced also in dimension two**: on a planar
surface with both representations there is a gauge fixing for which the other sign violates the
master equation. -/
theorem quantumOperator_exp_oppositeKernel : ∃ G : GaugeFixing MixedSurface.surface,
    ∀ b, IsResidualPairing MixedSurface.surface b → ∀ ħ : ℝ, ħ ≠ 0 →
      quantumOperator b ħ (exponential (fun l => Complex.I / ħ * oppositeKernel G l)
        (by simp [oppositeKernel, effectiveAction])) ≠ 0 := by
  obtain ⟨G, β, α, hG⟩ := MixedSurface.exists_derivation_ne_zero
  refine ⟨G, fun b hb ħ hħ => ?_⟩
  rw [exponential_eq_exp]
  refine quantumOperator_exp_ne_zero_of_reversed G hb hħ _ _ hG (fun l hl => ?_) (fun g u x => ?_)
    fun i j v w => ?_
  · rw [oppositeKernel, effectiveAction_of_length G hl, neg_zero, ite_self]
  · exact if_neg fun h => Bool.false_ne_true (h _ List.mem_cons_self)
  · exact if_pos (by simp)

/-! ### The disc -/

open ClosedDisc in
/-- **The residual fields of the disc** with its circle in the `A`-representation: the value of a
function and the integral of a two-form are conjugate coordinates for the integration pairing, and
`ħ²Δ` is `ħ²` times the derivative along both. -/
theorem quantumOperator_disc :
    IsResidualPairing disc pairing ∧
      (∀ (β : disc.closedB 0) (α : disc.closedA 2),
        pairing _ _ (residualB disc 0 (disc.classB 0 β)) (residualA disc 2 (disc.classA 2 α)) =
          β.1.1 centre ![] * Manifold.integral (𝓡∂ (1 + 1)) disc.orientation α.1.1) ∧
      ∀ (ħ : ℝ), ∀ f ∈ formalFunctions (stateFields disc) ℂ, ∀ l,
        quantumOperator pairing ħ f l =
          ħ ^ 2 * f (leftPoint _ fieldArea :: leftPoint _ fieldOne :: l) +
            abelianBoundaryOperator disc ħ f l := by
  refine ⟨isResidualPairing_pairing, fun β α => ?_, fun ħ f hf l => ?_⟩
  · refine (isResidualPairing_pairing.2.2.2.2 2 0 α β).trans ?_
    rw [ClosedDisc.wedgeIntegral_eq_value_mul]
    norm_num
  · rw [quantumOperator, Pi.add_apply, Pi.smul_apply, laplacian_pairing hf, Complex.real_smul]
    push_cast
    rfl

open ClosedDisc in
/-- **The action on the disc**: the residual constant pairs with the integral of `𝔸` round the
circle. -/
theorem action_disc (α : (boundaryFields disc).space (Sum.inl 1)) :
    effectiveAction ClosedDisc.gauge [leftPoint _ fieldOne, ⟨Sum.inr (Sum.inl 1), α⟩] =
      Manifold.integral (𝓡 1) disc.boundaryOrientation α.1 :=
  (action_constantB (P := disc) rfl ClosedDisc.gauge α).trans (by norm_num)

end BVBFV.AbelianBFSanity

end

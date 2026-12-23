import Canon.FieldTheory.BVBFV.DistributionalFunctional
import Canon.FieldTheory.BVBFV.RegularFunctional.Sanity
import Canon.Lemmas.Checks.DistributionalSecondPart
import Canon.Lemmas.FieldTheory.BVBFV.CircleSawtooth
import Canon.Lemmas.FieldTheory.BVBFV.CircleSequences
import Canon.Lemmas.FieldTheory.BVBFV.SingleField
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Canon.Lemmas.FieldTheory.BVBFV.State.Action
import Canon.Lemmas.FurtherNotions.BVBFV.StateOperator

/-!
# Tests for distributional functionals

Sums, multiples and products of distributional functionals are distributional.  The integral of a
smooth form on the square of the boundary against two fields is distributional, and so is that of
a function on the configuration space of two points of the circle that jumps along the diagonal.
The effective action of abelian BF theory and its exponential are distributional, and the boundary
operator keeps distributional functionals.

On the circle the value of a field at a point and every derivative there are distributional; the
value at a point has no smooth kernel, so the distributional functionals are more than the regular
ones, which they contain.  A linear functional that is one on a sequence tending to zero is not
distributional, in the fields of either part of the boundary, nor is its product with the value at
a point, which vanishes on single fields.  A function that is not linear is not distributional.
Small multiples of a smooth form tend to zero smoothly in every atlas.
-/

noncomputable section

namespace BVBFV.DistributionalFunctionalSanity

open scoped Manifold ContDiff Topology
open Manifold Filter DiscModel RegularFunctionalSanity

set_option maxSynthPendingDepth 3

variable {n : ℕ} {P : PolarisedManifold n}
  {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]

/-- A sequentially continuous linear functional of one field is distributional. -/
theorem isDistributional_singleField (φ : formsOn P P.aPart 0 →ₗ[ℝ] ℂ)
    (h : ∀ α : ℕ → formsOn P P.aPart 0, TendsToZeroSmoothly (fun j => (α j).1) →
      Tendsto (fun j => φ (α j)) atTop (𝓝 0)) :
    IsDistributional (singleField V (aKind P 0) φ) := by
  refine ⟨singleField_mem (j := aKind P 0) φ, fun q l =>
    ⟨fun α hα => ?_, fun β _ => ?_⟩⟩
  · rcases l with _ | ⟨x, l⟩
    · by_cases hq : q = 0
      · subst hq
        exact (h α hα).congr fun j => (singleField_self (V := V) (j := aKind P 0) φ (α j)).symm
      · exact tendsto_const_nhds.congr fun j =>
          (singleField_of_ne (V := V) (j := aKind P 0) (i := aKind P q) φ
            (fun e => hq (Sum.inl.inj e)) (α j)).symm
    · exact tendsto_const_nhds.congr fun j =>
        (singleField_of_length (V := V) (j := aKind P 0) φ (by simp)).symm
  · rcases l with _ | ⟨x, l⟩
    · exact tendsto_const_nhds.congr fun j =>
        (singleField_of_ne (V := V) (j := aKind P 0) (i := bKind P q) φ (by simp) (β j)).symm
    · exact tendsto_const_nhds.congr fun j =>
        (singleField_of_length (V := V) (j := aKind P 0) φ (by simp)).symm

/-- Every derivative at a point tends to zero on a sequence tending to zero. -/
theorem tendsto_jetValue (c : P.N) (k : ℕ) (v : Fin k → EuclideanSpace ℝ (Fin n))
    {α : ℕ → formsOn P P.aPart 0} (hα : TendsToZeroSmoothly fun j => (α j).1) :
    Tendsto (fun j => jetValue P c k v (α j)) atTop (𝓝 0) := by
  have h := (hα c k {extChartAt (𝓡 n) c c}
    (Set.singleton_subset_iff.2 (mem_extChartAt_target c)) isCompact_singleton).tendsto_at
    (Set.mem_singleton _)
  have hc : Continuous fun T : ContinuousMultilinearMap ℝ
      (fun _ : Fin k => EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) =>
      ((T v ![] : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      ((continuous_eval_const ![]).comp (continuous_eval_const v))
  exact (hc.tendsto' _ _ (by simp)).comp h

/-- **Derivatives at a point are distributional**, of every order. -/
theorem isDistributional_jetValue (c : P.N) (k : ℕ) (v : Fin k → EuclideanSpace ℝ (Fin n)) :
    IsDistributional (singleField V (aKind P 0) (jetValue P c k v)) :=
  isDistributional_singleField _ fun _ hα => tendsto_jetValue c k v hα

/-- The value at a point is the derivative of order zero. -/
theorem jetValue_zero (c : P.N) (v : Fin 0 → EuclideanSpace ℝ (Fin n))
    (α : formsOn P P.aPart 0) : jetValue P c 0 v α = ((α.1 c ![] : ℝ) : ℂ) := by
  show ((iteratedFDeriv ℝ 0 (formInChartB (𝓡 n) c α.1) (extChartAt (𝓡 n) c c) v ![] : ℝ) : ℂ) = _
  rw [iteratedFDeriv_zero_apply, formInChart_extChartAt_self]
  rfl

/-- **The value at a point of the circle is distributional and not regular**: the distributional
functionals are more than those with smooth kernels. -/
theorem isDistributional_pointValue_not_isRegular :
    IsDistributional (singleField noFields (aKind disc 0) circleValue) ∧
      ¬ IsRegular (singleField noFields (aKind disc 0) circleValue) :=
  ⟨isDistributional_singleField _ fun α hα =>
    (tendsto_jetValue basePoint 0 ![] hα).congr fun j => jetValue_zero _ _ _,
    not_isRegular_pointValue⟩

/-- A functional with smooth kernels is distributional: the value at an end of the interval. -/
theorem isDistributional_endValue (c : ℂ) (y₀ : ends.N) :
    IsDistributional (singleField noFields (bKind ends 0) (c • valueAt ends y₀)) :=
  (isRegular_endValue c y₀).isDistributional

/-- A functional of one field vanishes on none and on two. -/
theorem singleField_none_two (χ : formsOn P P.aPart 0 →ₗ[ℝ] ℂ)
    (x y : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point) :
    singleField V (aKind P 0) χ [] = 0 ∧ singleField V (aKind P 0) χ [x, y] = 0 :=
  ⟨singleField_of_length (j := aKind P 0) χ (by simp),
    singleField_of_length (j := aKind P 0) χ (by simp)⟩

/-- The product of two functionals of one field on two fields. -/
theorem mul_singleField_pair (φ ψ : formsOn P P.aPart 0 →ₗ[ℝ] ℂ) (a a' : formsOn P P.aPart 0) :
    mul (singleField V (aKind P 0) φ) (singleField V (aKind P 0) ψ)
      [⟨Sum.inr (Sum.inl 0), a⟩, ⟨Sum.inr (Sum.inl 0), a'⟩] = φ a * ψ a' - φ a' * ψ a := by
  have e : ∀ (χ : formsOn P P.aPart 0 →ₗ[ℝ] ℂ) (b : formsOn P P.aPart 0),
      singleField V (aKind P 0) χ [⟨Sum.inr (Sum.inl 0), b⟩] = χ b := fun χ b =>
    singleField_self (V := V) (j := aKind P 0) χ b
  have hk : koszulSign ℂ (1 : ℤ) 1 = -1 := by simp [koszulSign]
  show ((splits ℂ [_, _]).map _).sum = _
  simp only [splits, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.cons_append, List.nil_append, e,
    (singleField_none_two φ _ _).2, (singleField_none_two ψ _ _).2, GradedSpace.listDegree]
  simp [koszulSign, boundaryFields, GradedSpace.prod, sub_eq_add_neg]
  ring

/-- **Derivatives at points may be multiplied**: the product is distributional in each field. -/
theorem isDistributional_mul_jetValue (c c' : P.N) (k k' : ℕ)
    (v : Fin k → EuclideanSpace ℝ (Fin n)) (v' : Fin k' → EuclideanSpace ℝ (Fin n)) :
    IsDistributional (mul (singleField V (aKind P 0) (jetValue P c k v))
      (singleField V (aKind P 0) (jetValue P c' k' v'))) :=
  (isDistributional_jetValue c k v).mul (isDistributional_jetValue c' k' v')

/-- **Distributional functionals form an algebra.** -/
theorem isDistributional_algebra
    {f g : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (hf : IsDistributional f) (hg : IsDistributional g) (z : ℂ) :
    IsDistributional (f + g) ∧ IsDistributional (z • f) ∧ IsDistributional (mul f g) :=
  ⟨hf.add hg, hf.smul z, hf.mul hg⟩

/-! ### Forms on the square of the boundary -/

/-- **The integral of a smooth form `γ` on `N ^ 2` against a field of each of two kinds is
distributional**, with the value `∫ γ ∧ π₁*a ∧ π₂*b`. -/
theorem isDistributional_smooth {q : ℕ} {i j : (boundaryFields P).Index} (hij : i ≠ j)
    {γ : (Fin 2 → P.N) → PowerVector n 2 [⋀^Fin q]→L[ℝ] ℝ} (hγ : IsSmoothKernel γ) :
    IsDistributional (kernelFunctional V i j hγ) ∧
      ∀ (a : (boundaryFields P).space i) (b : (boundaryFields P).space j),
        kernelFunctional V i j hγ [⟨Sum.inr i, a⟩, ⟨Sum.inr j, b⟩] =
          boundaryPowerIntegral P fun _ y w =>
            (wedgeValue (⟨q, γ y⟩ :: List.ofFn (fieldAt ![i, j] (twoFields a b) y))
              fun k => (w k).2 : ℂ) :=
  ⟨(isRegular_kernelFunctional i j hγ).isDistributional, fun a b =>
    (kernelFunctional_pair hij hγ a b).trans (smoothPairing_eq_integral i j hγ a b)⟩

/-- The same holds for `∫ γ ∧ A ∧ A` with both fields of one kind. -/
theorem isDistributional_smooth_self {q : ℕ} (i : (boundaryFields P).Index)
    {γ : (Fin 2 → P.N) → PowerVector n 2 [⋀^Fin q]→L[ℝ] ℝ} (hγ : IsSmoothKernel γ) :
    IsDistributional (kernelFunctional V i i hγ) :=
  (isRegular_kernelFunctional i i hγ).isDistributional

/-- **A function on the configuration space of two points of the circle gives a distributional
functional though it jumps along the diagonal**: the kernel of the inverse of the derivative.  On
the sine and the cosine of the angle its value is `1 / 2π`. -/
theorem isDistributional_sawtooth :
    IsDistributional (sawtoothFunctional noFields) ∧
      sawtoothFunctional noFields [⟨Sum.inr (Sum.inl 0), sineField⟩,
        ⟨Sum.inr (Sum.inl 0), cosineField⟩] = ((2 * Real.pi)⁻¹ : ℝ) :=
  ⟨isDistributional_measurePairing _, sawtoothFunctional_sine_cosine⟩

/-! ### The functionals of abelian `BF` theory -/

/-- **The effective action is distributional**: on a field on each part of the boundary its value
is, up to sign, the integral of the propagator against the two. -/
theorem isDistributional_effectiveAction (G : GaugeFixing P) {p q : ℕ} (β : formsOn P P.bPart p)
    (α : formsOn P P.aPart q) :
    IsDistributional (fun l => (effectiveAction G l : ℂ)) ∧
      effectiveAction G [⟨Sum.inr (Sum.inr p), β⟩, ⟨Sum.inr (Sum.inl q), α⟩] =
        (-1) ^ (n + 1) * (-1) ^ ((p + n) * (1 + q)) *
          boundaryKernelIntegral G.propagator β.1 α.1 :=
  ⟨(isRegular_complexAction G).isDistributional, by simp [effectiveAction, orderedAction]⟩

/-- The exponential of the effective action is distributional. -/
theorem isDistributional_actionExponential (G : GaugeFixing P) (ħ : ℝ) :
    IsDistributional (actionExponential G ħ) :=
  actionExponential_eq (G := G) ħ ▸ ((isRegular_complexAction G).smul _).exp.isDistributional

/-- **The boundary operator keeps distributional functionals.** -/
theorem isDistributional_boundaryOperator (ħ : ℝ)
    {f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (hf : IsDistributional f) : IsDistributional (abelianBoundaryOperator P ħ f) :=
  FurtherNotions.BVBFV.isDistributional_abelianBoundaryOperator ħ hf

/-! ### Functionals that are not distributional -/

/-- A function that is not linear in its entries is not distributional. -/
theorem not_isDistributional_residualOnly : ¬ IsDistributional residualOnly := by
  intro h
  have h1 := h.1.1 [] [] (Sum.inl ⟨0⟩) (0 : noFields 0) (0 : noFields 0)
  simp [residualOnly] at h1
  exact Bool.false_ne_true h1

/-- **A linear functional that is one on a sequence tending to zero is not distributional.** -/
theorem not_isDistributional_unbounded :
    ∃ g : formsOn disc disc.aPart 0 →ₗ[ℝ] ℂ,
      ¬ IsDistributional (singleField noFields (aKind disc 0) g) := by
  obtain ⟨g, hg⟩ := exists_unbounded_functional
  refine ⟨g, fun h => ?_⟩
  have h1 := (h.2 0 []).1 expField tendstoUniformlyOn_expField
  have h2 : (fun j => singleField noFields (aKind disc 0) g
      [⟨Sum.inr (Sum.inl 0), expField j⟩]) = fun _ => 1 :=
    funext fun j => (singleField_self (V := noFields) (j := aKind disc 0) g _).trans (hg j)
  rw [h2] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- **Continuity is asked in the fields of both parts**: a functional of one field on the second
part that is continuous in those on the first, and not distributional. -/
theorem not_isDistributional_secondPart :
    ∃ (Q : PolarisedManifold 1)
      (f : List ((GradedSpace.ofDegrees noFields).prod (boundaryFields Q)).Point → ℂ),
      (∀ (q : ℕ) (l : List ((GradedSpace.ofDegrees noFields).prod (boundaryFields Q)).Point)
        (α : ℕ → formsOn Q Q.aPart q),
        Tendsto (fun j => f (⟨Sum.inr (Sum.inl q), α j⟩ :: l)) atTop (𝓝 0)) ∧
      f ∈ formalFunctions ((GradedSpace.ofDegrees noFields).prod (boundaryFields Q)) ℂ ∧
        ¬ IsDistributional f := by
  obtain ⟨f, hf, h, h'⟩ := Checks.DistributionalSecondPart.exists_not_isDistributional noFields
  exact ⟨_, f, h, hf, h'⟩

/-- The constant one as a field. -/
def unitField : formsOn disc disc.aPart 0 :=
  heightField (fun _ => 1) contDiff_const

/-- **Continuity is asked with any other fields present**: the product of a discontinuous
functional and the value at a point vanishes on single fields and is not distributional. -/
theorem not_isDistributional_product (c : disc.N) :
    ∃ g : formsOn disc disc.aPart 0 →ₗ[ℝ] ℂ,
      ¬ IsDistributional (mul (singleField noFields (aKind disc 0) g)
        (singleField noFields (aKind disc 0) (jetValue disc c 0 ![]))) := by
  obtain ⟨g, hg⟩ := exists_unbounded_functional
  refine ⟨g, fun h => ?_⟩
  have h1 := (h.2 0 [⟨Sum.inr (Sum.inl 0), unitField⟩]).1 expField tendstoUniformlyOn_expField
  have hu : jetValue disc c 0 ![] unitField = 1 := by
    rw [jetValue_zero, unitField, heightField_apply]
    exact Complex.ofReal_one
  simp only [mul_singleField_pair, hg, hu, mul_one] at h1
  have h2 : Tendsto (fun j => 1 - g unitField * jetValue disc c 0 ![] (expField j))
      atTop (𝓝 ((1 : ℂ) - g unitField * 0)) :=
    tendsto_const_nhds.sub
      ((tendsto_jetValue c 0 ![] tendstoUniformlyOn_expField).const_mul _)
  rw [mul_zero, sub_zero] at h2
  exact one_ne_zero (tendsto_nhds_unique h2 h1)

/-- The derivative at a point that is one on waves of vanishing height is distributional: smallness
of the derivatives of a sequence is asked, not of its values only. -/
theorem isDistributional_slope :
    ∃ (c : disc.N) (v : Fin 1 → EuclideanSpace ℝ (Fin 1)),
      (∀ j, jetValue disc c 1 v (waveField j) = 1) ∧
        IsDistributional (singleField noFields (aKind disc 0) (jetValue disc c 1 v)) := by
  obtain ⟨c, v, hv⟩ := exists_slope_waveField
  exact ⟨c, v, hv, isDistributional_jetValue c 1 v⟩

/-- So waves of vanishing height do not tend to zero smoothly. -/
theorem not_tendsToZeroSmoothly_waveField : ¬ TendsToZeroSmoothly fun j => (waveField j).1 := by
  intro h
  obtain ⟨c, v, hv, -⟩ := isDistributional_slope
  have h1 := tendsto_jetValue c 1 v (α := waveField) h
  simp only [hv] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- **Small multiples of a smooth form tend to zero smoothly**, whatever the charts: only compact
parts of their targets count. -/
theorem tendsToZeroSmoothly_smul {q : ℕ} {α : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ}
    (hα : Manifold.IsSmoothForm (𝓡 n) α) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    TendsToZeroSmoothly fun j => ε j • α := by
  intro c k K hK hc
  have ho := isOpen_extChartAt_target (I := 𝓡 n) c
  have hF := hα c
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
    (((hF.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
      ho.uniqueDiffOn).congr fun x hx => (iteratedFDerivWithin_of_isOpen k ho hx).symm).mono hK)
  have hz : Tendsto (fun j => ε j * C) atTop (𝓝 0) := by simpa using hε.mul_const C
  refine Metric.tendstoUniformlyOn_iff.2 fun δ hδ => ?_
  filter_upwards [Metric.tendsto_nhds.1 hz δ hδ] with j hj x hx
  rw [Manifold.formInChart_smul, iteratedFDeriv_const_smul_apply
    (((hF.contDiffAt (ho.mem_nhds (hK hx))).of_le (by exact_mod_cast le_top))), Pi.zero_apply,
    dist_zero_left, norm_smul]
  rw [dist_zero_right, norm_mul] at hj
  exact (mul_le_mul_of_nonneg_left ((hC x hx).trans (le_abs_self C)) (norm_nonneg _)).trans_lt hj

end BVBFV.DistributionalFunctionalSanity

end

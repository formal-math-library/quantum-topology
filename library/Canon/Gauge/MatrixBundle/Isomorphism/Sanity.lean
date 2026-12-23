/-
Tests for isomorphisms of bundles over a part of the base and for convergence under them.
-/
import Canon.Gauge.MatrixBundle.Isomorphism
import Canon.Gauge.MatrixBundle.Sanity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for `Gauge.MatrixBundle.IsomorphismOn`

The transition functions are the identity of a bundle, isomorphisms restrict to smaller sets and
can be inverted.  On the product bundle the isomorphisms over the whole base are the gauge
transformations, and pulling back is their action `g⁻¹ A g + g⁻¹ dg`, for which non-commuting
matrices show the order of the factors.  Over the circle the twisted bundle of the group `{1, -1}`
is not isomorphic to the product bundle, although it is over the complement of a point.  Over the
line, with the second section `exp x` times the first, the two rules of change have their signs.

A limit under isomorphisms is unique, and a constant sequence converges to its pull-back.  For
forms `h n x dx` on the line convergence over `U` is uniform convergence of all derivatives of
`h n` on the compact subsets of `U`: constants tending to zero converge, `sin ((n+1) x) / (n+1)`
does not, a bump shrinking to the origin converges away from the origin only, and a bump sliding
to the origin, which tends to zero at every point, does not converge on the line.
-/

noncomputable section

universe w w'

namespace Gauge.MatrixBundle.IsomorphismSanity

open Set Filter MatrixBundleSanity
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : MatrixBundle.{w} I M G} {P' : MatrixBundle.{w'} I M G} {U V : Set M}

/-- A transition function and its opposite are inverse to each other. -/
theorem transition_mul_cancel (P : MatrixBundle.{w} I M G) (i a : P.ι) {x : M}
    (hi : x ∈ P.baseSet i) (ha : x ∈ P.baseSet a) :
    P.transition i a x * P.transition a i x = 1 := by
  rw [P.transition_mul i a i x ⟨⟨hi, ha⟩, hi⟩, P.transition_self i x hi]

/-- The inverse of a transition function is the opposite transition function. -/
theorem inverse_transition (P : MatrixBundle.{w} I M G) (i a : P.ι) {x : M}
    (hi : x ∈ P.baseSet i) (ha : x ∈ P.baseSet a) :
    IsUnit (P.transition i a x) ∧ Ring.inverse (P.transition i a x) = P.transition a i x := by
  let u : 𝔸ˣ := ⟨P.transition i a x, P.transition a i x, transition_mul_cancel P i a hi ha,
    transition_mul_cancel P a i ha hi⟩
  exact ⟨u.isUnit, Ring.inverse_unit u⟩

/-- The identity of a bundle, given by its transition functions, over every set. -/
def refl (P : MatrixBundle.{w} I M G) (U : Set M) : IsomorphismOn P P U where
  toFun := P.transition
  smoothOn i a := (P.contMDiffOn_transition i a).mono inter_subset_left
  mem i a x hx := P.transition_mem i a x hx.1
  isUnit i a x hx := (inverse_transition P i a hx.1.1 hx.1.2).1
  inverse_mem i a x hx := by
    rw [(inverse_transition P i a hx.1.1 hx.1.2).2]
    exact P.transition_mem a i x ⟨hx.1.2, hx.1.1⟩
  compatible i j a b x hx := by
    obtain ⟨⟨⟨hi, hj⟩, ha, hb⟩, -⟩ := hx
    rw [P.transition_mul j i a x ⟨⟨hj, hi⟩, ha⟩, P.transition_mul j a b x ⟨⟨hj, ha⟩, hb⟩]

/-- An isomorphism over a set restricts to a subset. -/
theorem exists_restrict (Φ : IsomorphismOn P' P U) (hVU : V ⊆ U) :
    ∃ Ψ : IsomorphismOn P' P V, Ψ.toFun = Φ.toFun :=
  ⟨⟨Φ.toFun, fun i a => (Φ.smoothOn i a).mono (inter_subset_inter_right _ hVU),
    fun i a x hx => Φ.mem i a x ⟨hx.1, hVU hx.2⟩, fun i a x hx => Φ.isUnit i a x ⟨hx.1, hVU hx.2⟩,
    fun i a x hx => Φ.inverse_mem i a x ⟨hx.1, hVU hx.2⟩,
    fun i j a b x hx => Φ.compatible i j a b x ⟨hx.1, hVU hx.2⟩⟩, rfl⟩

/-- An isomorphism over a set has an inverse, with the inverse local maps. -/
theorem exists_symm [CompleteSpace 𝔸] (Φ : IsomorphismOn P' P U) :
    ∃ Ψ : IsomorphismOn P P' U, ∀ i a, Ψ.toFun a i = fun x => Ring.inverse (Φ.toFun i a x) := by
  refine ⟨{ toFun := fun a i x => Ring.inverse (Φ.toFun i a x)
            smoothOn := fun a i x hx => ?_
            mem := fun a i x hx => Φ.inverse_mem i a x ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩
            isUnit := fun a i x hx => ?_
            inverse_mem := fun a i x hx => ?_
            compatible := fun a b i j x hx => ?_ }, fun _ _ => rfl⟩
  · obtain ⟨u, hu⟩ := Φ.isUnit i a x ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩
    have h : ContDiffAt ℝ ∞ Ring.inverse (Φ.toFun i a x) := hu ▸ contDiffAt_ringInverse ℝ u
    exact h.contMDiffAt.comp_contMDiffWithinAt x
      ((Φ.smoothOn i a x ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩).mono fun y hy => ⟨⟨hy.1.2, hy.1.1⟩, hy.2⟩)
  · exact IsUnit.ringInverse (Φ.isUnit i a x ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩)
  · obtain ⟨u, hu⟩ := Φ.isUnit i a x ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩
    rw [← hu, Ring.inverse_unit, Ring.inverse_unit, inv_inv, hu]
    exact Φ.mem i a x ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩
  · obtain ⟨⟨⟨ha, hb⟩, hi, hj⟩, hU⟩ := hx
    show Ring.inverse (Φ.toFun j b x) = _
    obtain ⟨u, hu⟩ := Φ.isUnit i a x ⟨⟨hi, ha⟩, hU⟩
    have hc := Φ.compatible i j a b x ⟨⟨⟨hi, hj⟩, ha, hb⟩, hU⟩
    let s : 𝔸ˣ := ⟨P.transition j i x, P.transition i j x, transition_mul_cancel P j i hj hi,
      transition_mul_cancel P i j hi hj⟩
    let t : 𝔸ˣ := ⟨P'.transition a b x, P'.transition b a x, transition_mul_cancel P' a b ha hb,
      transition_mul_cancel P' b a hb ha⟩
    rw [hc, ← hu, show P.transition j i x * u * P'.transition a b x = ((s * u * t : 𝔸ˣ) : 𝔸)
      from rfl, Ring.inverse_unit, Ring.inverse_unit]
    simp [s, t, mul_assoc]

/-- Under the identity a connection pulls back to itself. -/
theorem pullbackForm_refl (A : P.Connection) (i a : P.ι) {x : M} (hi : x ∈ P.baseSet i)
    (ha : x ∈ P.baseSet a) :
    (refl P U).pullbackForm A i a x = A.form a x := by
  ext v
  obtain ⟨w, rfl⟩ : ∃ w : TangentSpace I x, v = ![w] :=
    ⟨v 0, funext fun k => by fin_cases k; rfl⟩
  rw [A.compatible i a x ⟨hi, ha⟩ w]
  show Ring.inverse (P.transition i a x) * (A.form i x ![w] * P.transition i a x) +
    Ring.inverse (P.transition i a x) * NormedSpace.fromTangentSpace (P.transition i a x)
      (mfderiv I 𝓘(ℝ, 𝔸) (P.transition i a) x w) = _
  rw [(inverse_transition P i a hi ha).2, mul_assoc]

/-- Convergence of a sequence of connections gives convergence of the values of the pulled back
forms at each point of `U`. -/
theorem tendsto_pullbackForm {Φ : ℕ → IsomorphismOn P' P U} {A : ℕ → P.Connection}
    {A' : P'.Connection} (h : IsomorphismOn.ConvergesSmoothly Φ A A') (i : P.ι) (a : P'.ι)
    {x : M} (hi : x ∈ P.baseSet i) (ha : x ∈ P'.baseSet a) (hU : x ∈ U) (v : TangentSpace I x) :
    Tendsto (fun n => (Φ n).pullbackForm (A n) i a x ![v]) atTop (𝓝 (A'.form a x ![v])) := by
  let z := extChartAt I x x
  have hz : (extChartAt I x).symm z = x := extChartAt_to_inv x
  have hK : ({z} : Set E) ⊆ P.chartDomain i x ∩ P'.chartDomain a x ∩
      (extChartAt I x).symm ⁻¹' U := by
    rw [singleton_subset_iff]
    exact ⟨⟨⟨mem_extChartAt_target x, by simpa [z] using hi⟩,
      mem_extChartAt_target x, by simpa [z] using ha⟩, by simpa [z] using hU⟩
  have h0 := ((h i a x 0 {z} isCompact_singleton hK).tendsto_at rfl)
  have h1 : ∀ η : (y : M) → TangentSpace I y [⋀^Fin 1]→L[ℝ] 𝔸,
      Manifold.formInChartB I x η z ![v] = η x ![v] := fun η => by
    rw [Manifold.formInChart_apply, hz]
    refine congrArg (η x) (funext fun k => ?_)
    exact tangentCoordChange_self (mem_extChartAt_source (I := I) x)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 := tendsto_zero_iff_norm_tendsto_zero.1 h0
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (by simpa using h2.mul_const ‖(show E from v)‖)
  refine le_of_eq_of_le (congrArg norm (congrArg₂ (· - ·) (h1 _).symm (h1 _).symm)) ?_
  refine (ContinuousAlternatingMap.le_opNorm (Manifold.formInChartB I x
    ((Φ n).pullbackForm (A n) i a) z - Manifold.formInChartB I x (A'.form a) z) ![v]).trans ?_
  simp

/-- The limit of a sequence of connections under isomorphisms is unique on `U`. -/
theorem limit_unique {Φ : ℕ → IsomorphismOn P' P U} {A : ℕ → P.Connection}
    {A' A'' : P'.Connection} (h : IsomorphismOn.ConvergesSmoothly Φ A A')
    (h' : IsomorphismOn.ConvergesSmoothly Φ A A'') (a : P'.ι) {x : M} (ha : x ∈ P'.baseSet a)
    (hU : x ∈ U) (v : TangentSpace I x) : A'.form a x ![v] = A''.form a x ![v] := by
  obtain ⟨i, hi⟩ := P.exists_mem x
  exact tendsto_nhds_unique (tendsto_pullbackForm h i a hi ha hU v)
    (tendsto_pullbackForm h' i a hi ha hU v)

/-- A constant sequence converges to a connection with the pulled back forms. -/
theorem convergesSmoothly_of_eq {Φ : IsomorphismOn P' P U} {A : P.Connection}
    {A' : P'.Connection}
    (h : ∀ i a, ∀ x ∈ P.baseSet i ∩ P'.baseSet a ∩ U, ∀ v,
      Φ.pullbackForm A i a x ![v] = A'.form a x ![v]) :
    IsomorphismOn.ConvergesSmoothly (fun _ => Φ) (fun _ => A) A' := by
  intro i a x₀ m K _ hK
  rw [Metric.tendstoUniformlyOn_iff]
  refine fun ε hε => Eventually.of_forall fun n z hz => ?_
  have he : EqOn (fun z => Manifold.formInChartB I x₀ (Φ.pullbackForm A i a) z -
      Manifold.formInChartB I x₀ (A'.form a) z) (fun _ => 0)
      (P.chartDomain i x₀ ∩ P'.chartDomain a x₀ ∩ (extChartAt I x₀).symm ⁻¹' U) := fun y hy => by
    have hx : (extChartAt I x₀).symm y ∈ P.baseSet i ∩ P'.baseSet a ∩ U :=
      ⟨⟨hy.1.1.2, hy.1.2.2⟩, hy.2⟩
    show Manifold.formInChartB I x₀ (Φ.pullbackForm A i a) y -
      Manifold.formInChartB I x₀ (A'.form a) y = 0
    rw [sub_eq_zero]
    ext v
    rw [Manifold.formInChart_apply, Manifold.formInChart_apply]
    obtain ⟨w, hw⟩ : ∃ w : TangentSpace I ((extChartAt I x₀).symm y), (fun k =>
        tangentCoordChange I x₀ ((extChartAt I x₀).symm y) ((extChartAt I x₀).symm y) (v k)) =
        ![w] := ⟨_, funext fun k => by fin_cases k; rfl⟩
    rw [hw]
    exact h i a _ hx w
  rw [iteratedFDerivWithin_congr he (hK hz)]
  simpa using hε

/-- A constant sequence converges to itself under the identity. -/
theorem convergesSmoothly_refl (A : P.Connection) :
    IsomorphismOn.ConvergesSmoothly (fun _ => refl P U) (fun _ => A) A :=
  convergesSmoothly_of_eq fun i a x hx v =>
    congrArg (fun η : TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸 => η ![v])
      (pullbackForm_refl A i a hx.1.1 hx.1.2)

end General

/-! ### The product bundle -/

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- A gauge transformation as an isomorphism of the product bundle with itself. -/
def ofGauge (g : GaugeTransformation I M G) :
    IsomorphismOn (product I M G) (product I M G) univ where
  toFun _ _ := g
  smoothOn _ _ := g.smooth'.contMDiffOn
  mem _ _ x _ := g.mem' x
  isUnit _ _ x _ := g.isUnit' x
  inverse_mem _ _ x _ := g.inverse_mem' x
  compatible _ _ _ _ x _ := by simp [product]

/-- The isomorphisms of the product bundle over the whole base are the gauge transformations. -/
theorem exists_equiv_gaugeTransformation :
    ∃ e : IsomorphismOn (product I M G) (product I M G) univ ≃ GaugeTransformation I M G,
      ∀ Φ, (e Φ).toFun = Φ.toFun PUnit.unit PUnit.unit :=
  ⟨{ toFun := fun Φ => ⟨Φ.toFun PUnit.unit PUnit.unit,
        fun x => (Φ.smoothOn PUnit.unit PUnit.unit x ⟨⟨trivial, trivial⟩, trivial⟩).contMDiffAt
          (by simp [product]),
        fun x => Φ.mem _ _ x ⟨⟨trivial, trivial⟩, trivial⟩,
        fun x => Φ.isUnit _ _ x ⟨⟨trivial, trivial⟩, trivial⟩,
        fun x => Φ.inverse_mem _ _ x ⟨⟨trivial, trivial⟩, trivial⟩⟩
     invFun := ofGauge
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ => rfl⟩

/-- Pulling back along a gauge transformation is its action `g⁻¹ A g + g⁻¹ dg`. -/
theorem pullbackForm_ofGauge_iff (g : GaugeTransformation I M G)
    (A A' : Gauge.Connection I M G) :
    (∀ (x : M) (v : TangentSpace I x),
      (ofGauge g).pullbackForm (ofForm A) PUnit.unit PUnit.unit x ![v] = A' x ![v]) ↔
      g.Carries A A' := by
  refine forall₂_congr fun x v => ?_
  show Ring.inverse (g x) * (A x ![v] * g x) + Ring.inverse (g x) *
    NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, 𝔸) g x v) = A' x ![v] ↔ _
  rw [← mul_assoc, eq_comm]

/-- A constant sequence converges to the connection to which a gauge transformation carries it,
and to no other. -/
theorem convergesSmoothly_ofGauge_iff (g : GaugeTransformation I M G)
    (A A' : Gauge.Connection I M G) :
    IsomorphismOn.ConvergesSmoothly (fun _ => ofGauge g) (fun _ => ofForm A) (ofForm A') ↔
      g.Carries A A' := by
  rw [← pullbackForm_ofGauge_iff]
  refine ⟨fun h x v => ?_, fun h => convergesSmoothly_of_eq fun _ _ x _ v => h x v⟩
  exact tendsto_nhds_unique tendsto_const_nhds
    (tendsto_pullbackForm h PUnit.unit PUnit.unit (x := x) trivial trivial trivial v)

/-- The order of the factors: with `g = 1 + N`, `N² = 0`, constant, a constant form `X` pulls back
to `(1 - N) X (1 + N)`. -/
theorem pullbackForm_one_add [CompleteSpace 𝔸] (g : GaugeTransformation I M (⊤ : Submonoid 𝔸))
    {N X : 𝔸} (hN : N * N = 0) (hg : ∀ x, g x = 1 + N)
    (A : Gauge.Connection I M (⊤ : Submonoid 𝔸)) (x : M) (v : TangentSpace I x)
    (hA : A x ![v] = X) :
    (ofGauge g).pullbackForm (ofForm A) PUnit.unit PUnit.unit x ![v] = (1 - N) * X * (1 + N) := by
  let u : 𝔸ˣ := ⟨1 + N, 1 - N, by simp [mul_sub, add_mul, hN], by simp [mul_add, sub_mul, hN]⟩
  show Ring.inverse (g x) * (A x ![v] * g x) + Ring.inverse (g x) *
    NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, 𝔸) g.toFun x v) = _
  have hc : g.toFun = fun _ => 1 + N := funext hg
  have hd : NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, 𝔸) g.toFun x v) = 0 := by
    rw [hc, mfderiv_const]
    rfl
  rw [hd, hg, hA, show (1 + N : 𝔸) = (u : 𝔸) from rfl, Ring.inverse_unit, mul_zero, add_zero,
    ← mul_assoc]
  rfl

end Product

/-! ### Bundles over the line -/

section LineBundles

/-- An isomorphism of a bundle over the line given by one chart cannot have the local map
`1 + |x|`: the local maps are smooth. -/
theorem not_exists_toFun_abs (P : MatrixBundle.{0} 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ))
    (hP : ∀ i, P.baseSet i = univ) :
    ¬ ∃ Φ : IsomorphismOn P P univ, ∀ i a x, Φ.toFun i a x = 1 + |x| := by
  rintro ⟨Φ, hΦ⟩
  obtain ⟨i, hi⟩ := P.exists_mem (0 : ℝ)
  have h := ((Φ.smoothOn i i 0 ⟨⟨hi, hi⟩, trivial⟩).contMDiffAt
    (by simp [hP])).contDiffAt.differentiableAt (by simp)
  rw [funext (hΦ i i)] at h
  refine not_differentiableAt_abs_zero ?_
  simpa using h.sub_const 1

/-- If the section `j` of `Q` is `exp x` times the section `i`, an isomorphism from a bundle with
one section that is `1` in the section `i` is `exp (-x)` in the section `j`. -/
theorem toFun_target_exp (P Q : MatrixBundle.{0} 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)) (i j : Q.ι)
    (a : P.ι) (hQ : ∀ k, Q.baseSet k = univ) (ha : P.baseSet a = univ)
    (hji : Q.transition j i = fun x => Real.exp (-x))
    (_ : Q.transition i j = Real.exp) (Φ : IsomorphismOn P Q univ)
    (h1 : ∀ x, Φ.toFun i a x = 1) (x : ℝ) : Φ.toFun j a x = Real.exp (-x) := by
  rw [Φ.compatible i j a a x ⟨⟨⟨hQ i ▸ trivial, hQ j ▸ trivial⟩, ha ▸ trivial, ha ▸ trivial⟩,
    trivial⟩, h1, P.transition_self a x (ha ▸ trivial), hji, mul_one, mul_one]

/-- If the section `b` of `P` is `exp x` times the section `a`, an isomorphism to a bundle with one
section that is `1` from the section `a` is `exp x` from the section `b`. -/
theorem toFun_source_exp (P Q : MatrixBundle.{0} 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)) (i : Q.ι)
    (a b : P.ι) (hi : Q.baseSet i = univ) (hP : ∀ k, P.baseSet k = univ)
    (hab : P.transition a b = Real.exp) (_ : P.transition b a = fun x => Real.exp (-x))
    (Φ : IsomorphismOn P Q univ) (h1 : ∀ x, Φ.toFun i a x = 1) (x : ℝ) :
    Φ.toFun i b x = Real.exp x := by
  rw [Φ.compatible i i a b x ⟨⟨⟨hi ▸ trivial, hi ▸ trivial⟩, hP a ▸ trivial, hP b ▸ trivial⟩,
    trivial⟩, h1, Q.transition_self i x (hi ▸ trivial), hab, mul_one, one_mul]

/-- If the second section of `P` is `exp x` times the first, the product bundle maps to `P` by
`1` in the first section and by `exp (-x)` in the second. -/
theorem exists_isomorphismOn_regauge
    (g : GaugeTransformation 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)) (hg : ∀ x, g x = Real.exp x) :
    ∃ Φ : IsomorphismOn (product 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)) (regauge g) univ,
      ∀ x : ℝ, Φ.toFun false PUnit.unit x = 1 ∧ Φ.toFun true PUnit.unit x = Real.exp (-x) := by
  refine ⟨{ toFun := fun b _ x => cond b (Real.exp (-x)) 1
            smoothOn := fun b _ => ?_
            mem := fun _ _ _ _ => trivial
            isUnit := fun b _ x _ => ?_
            inverse_mem := fun _ _ _ _ => trivial
            compatible := fun b c _ _ x _ => ?_ }, fun _ => ⟨rfl, rfl⟩⟩
  · cases b
    · exact contMDiffOn_const
    · exact (Real.contDiff_exp.comp contDiff_neg).contMDiff.contMDiffOn
  · cases b <;> simp [(Real.exp_pos _).ne']
  · cases b <;> cases c <;> simp [regauge, product, hg, Real.exp_neg, (Real.exp_pos _).ne']

/-- The same with the two bundles exchanged: `P` maps to the product bundle by `1` from the first
section and by `exp x` from the second. -/
theorem exists_isomorphismOn_of_regauge
    (g : GaugeTransformation 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)) (hg : ∀ x, g x = Real.exp x) :
    ∃ Φ : IsomorphismOn (regauge g) (product 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)) univ,
      ∀ x : ℝ, Φ.toFun PUnit.unit false x = 1 ∧ Φ.toFun PUnit.unit true x = Real.exp x := by
  refine ⟨{ toFun := fun _ b x => cond b (Real.exp x) 1
            smoothOn := fun _ b => ?_
            mem := fun _ _ _ _ => trivial
            isUnit := fun _ b x _ => ?_
            inverse_mem := fun _ _ _ _ => trivial
            compatible := fun _ _ b c x _ => ?_ }, fun _ => ⟨rfl, rfl⟩⟩
  · cases b
    · exact contMDiffOn_const
    · exact Real.contDiff_exp.contMDiff.contMDiffOn
  · cases b <;> simp [(Real.exp_pos _).ne']
  · cases b <;> cases c <;> simp [regauge, product, hg, (Real.exp_pos _).ne']

/-- Under the gauge transformation `exp x` of the line the zero connection pulls back to `dx`. -/
theorem pullbackForm_exp
    (P : MatrixBundle.{0} 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)) (Φ : IsomorphismOn P P univ)
    (hΦ : ∀ i a x, Φ.toFun i a x = Real.exp x) (A : P.Connection)
    (hA : ∀ i x, A.form i x ![(1 : ℝ)] = 0) (i a : P.ι) (x : ℝ) :
    Φ.pullbackForm A i a x ![(1 : ℝ)] = 1 := by
  show Ring.inverse (Φ.toFun i a x) *
    (A.form i x ![(1 : ℝ)] * Φ.toFun i a x) +
    Ring.inverse (Φ.toFun i a x) *
      NormedSpace.fromTangentSpace (Φ.toFun i a x)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Φ.toFun i a) x (1 : ℝ)) = 1
  rw [funext (hΦ i a), mfderiv_eq_fderiv, hA]
  show Ring.inverse (Real.exp x) * (0 * Real.exp x) +
    Ring.inverse (Real.exp x) * fderiv ℝ Real.exp x (1 : ℝ) = 1
  rw [fderiv_apply_one_eq_deriv, Real.deriv_exp, zero_mul, mul_zero, zero_add,
    Ring.inverse_mul_cancel _ (isUnit_iff_ne_zero.2 (Real.exp_pos x).ne')]

/-- The factors of `h⁻¹ A h` in their order: for `h = 1 + e₁₂` and `A dx` with `A = e₂₁`. -/
theorem pullbackForm_matrix
    (P : MatrixBundle.{0} 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid (Matrix (Fin 2) (Fin 2) ℝ)))
    (Φ : IsomorphismOn P P univ) (hΦ : ∀ i a x, Φ.toFun i a x = !![1, 1; 0, 1])
    (A : P.Connection) (hA : ∀ i x, A.form i x ![(1 : ℝ)] = !![0, 0; 1, 0]) (i a : P.ι) :
    Φ.pullbackForm A i a 0 ![(1 : ℝ)] = !![-1, -1; 1, 1] := by
  let u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  show Ring.inverse (Φ.toFun i a 0) *
    (A.form i (0 : ℝ) ![(1 : ℝ)] * Φ.toFun i a 0) +
    Ring.inverse (Φ.toFun i a 0) *
      NormedSpace.fromTangentSpace (Φ.toFun i a 0)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Φ.toFun i a) 0
          (1 : ℝ)) = _
  rw [funext (hΦ i a), mfderiv_const]
  erw [hA, show (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = (u : Matrix (Fin 2) (Fin 2) ℝ)
    from rfl, Ring.inverse_unit, map_zero, mul_zero, add_zero]
  show !![1, -1; 0, 1] * (!![0, 0; 1, 0] * !![1, 1; 0, 1]) = _
  ext p q
  fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end LineBundles

/-! ### The twisted bundle of the circle -/

section Circle

/-- The group `{1, -1}` of real numbers. -/
def signs : Submonoid ℝ where
  carrier := {t | t = 1 ∨ t = -1}
  mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  one_mem' := Or.inl rfl

/-- The sign of the imaginary part of a point of the circle, `-1` on the real line. -/
def side (z : Circle) : ℝ := if 0 < (z : ℂ).im then 1 else -1

/-- The sign of the imaginary part squares to one. -/
theorem side_mul_self (z : Circle) : side z * side z = 1 := by
  unfold side
  split_ifs <;> simp

/-- A point of the circle other than `1` and `-1` is not real. -/
theorem im_ne_zero {z : Circle} (h : z ≠ 1) (h' : (z : ℂ) ≠ -1) : (z : ℂ).im ≠ 0 := by
  intro h0
  have hn := Circle.normSq_coe z
  rw [Complex.normSq_apply, h0, mul_zero, add_zero, mul_self_eq_one_iff] at hn
  rcases hn with hn | hn
  · exact h (Circle.ext (Complex.ext (by simpa using hn) (by simpa using h0)))
  · exact h' (Complex.ext (by simpa using hn) (by simpa using h0))

/-- The twisted bundle of the group `{1, -1}` over the circle: the complements of `1` and of `-1`,
compared by the sign of the imaginary part. -/
def twisted : MatrixBundle.{0} (𝓡 1) Circle signs where
  ι := Bool
  baseSet b := cond b {z | (z : ℂ) ≠ -1} {z | z ≠ 1}
  isOpen_baseSet b := by
    cases b
    · exact isClosed_singleton.isOpen_compl
    · exact (isClosed_eq continuous_subtype_val continuous_const).isOpen_compl
  exists_mem z := by
    by_cases h : z = 1
    · refine ⟨true, ?_⟩
      rw [h]
      show ((1 : Circle) : ℂ) ≠ -1
      norm_num
    · exact ⟨false, h⟩
  transition i j z := if i = j then 1 else side z
  contMDiffOn_transition i j := by
    by_cases hij : i = j
    · simpa [hij] using (contMDiffOn_const (c := (1 : ℝ)))
    · intro z hz
      have him : (z : ℂ).im ≠ 0 := by
        cases i <;> cases j <;> simp_all
        exacts [im_ne_zero hz.1 hz.2, im_ne_zero hz.2 hz.1]
      have hcont : Continuous fun y : Circle => (y : ℂ).im :=
        Complex.continuous_im.comp continuous_subtype_val
      refine ContMDiffAt.contMDiffWithinAt ?_
      refine (contMDiffAt_const (c := side z)).congr_of_eventuallyEq ?_
      simp only [if_neg hij, side]
      rcases lt_or_gt_of_ne him with hlt | hgt
      · filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const hlt] with y hy
        rw [if_neg (not_lt.2 hy.le), if_neg (not_lt.2 hlt.le)]
      · filter_upwards [continuousAt_const.eventually_lt hcont.continuousAt hgt] with y hy
        rw [if_pos hy, if_pos hgt]
  transition_mem i j z _ := by
    show (_ = (1 : ℝ)) ∨ _ = -1
    unfold side
    split_ifs <;> simp
  transition_self i z _ := if_pos rfl
  transition_mul i j k z _ := by
    cases i <;> cases j <;> cases k <;> simp [side_mul_self]

/-- Over the circle the twisted bundle is not isomorphic to the product bundle. -/
theorem isEmpty_isomorphismOn_twisted :
    IsEmpty (IsomorphismOn (product (𝓡 1) Circle signs) twisted univ) := by
  refine ⟨fun Φ => ?_⟩
  have hsame : ∀ (b : Bool) (s t : ℝ), s ≤ t →
      (∀ r ∈ Icc s t, Circle.exp r ∈ twisted.baseSet b) →
      Φ.toFun b PUnit.unit (Circle.exp s) = Φ.toFun b PUnit.unit (Circle.exp t) := by
    intro b s t hst hr
    let f : ℝ → ℝ := fun r => Φ.toFun b PUnit.unit (Circle.exp r)
    have hf : ContinuousOn f (Icc s t) :=
      (Φ.smoothOn b PUnit.unit).continuousOn.comp Circle.exp.continuous.continuousOn
        fun r hr' => ⟨⟨hr r hr', trivial⟩, trivial⟩
    have hv : ∀ r ∈ Icc s t, f r = 1 ∨ f r = -1 := fun r hr' =>
      Φ.mem b PUnit.unit _ ⟨⟨hr r hr', trivial⟩, trivial⟩
    rcases hv s (left_mem_Icc.2 hst) with h1 | h1 <;>
      rcases hv t (right_mem_Icc.2 hst) with h2 | h2 <;> show f s = f t
    · rw [h1, h2]
    · obtain ⟨r, hr', h0⟩ := intermediate_value_Icc' hst hf
        (show (0 : ℝ) ∈ Icc (f t) (f s) by rw [h1, h2]; norm_num)
      rcases hv r hr' with h | h <;> rw [h] at h0 <;> norm_num at h0
    · obtain ⟨r, hr', h0⟩ := intermediate_value_Icc hst hf
        (show (0 : ℝ) ∈ Icc (f s) (f t) by rw [h1, h2]; norm_num)
      rcases hv r hr' with h | h <;> rw [h] at h0 <;> norm_num at h0
    · rw [h1, h2]
  have hcoe : ∀ r : ℝ, ((Circle.exp r : Circle) : ℂ).re = Real.cos r ∧
      ((Circle.exp r : Circle) : ℂ).im = Real.sin r := fun r => by
    rw [Circle.coe_exp]
    exact ⟨Complex.exp_ofReal_mul_I_re r, Complex.exp_ofReal_mul_I_im r⟩
  have hπ := Real.pi_pos
  -- the arc through `1`, from `-i` to `i`
  have ht := hsame true (-(Real.pi / 2)) (Real.pi / 2) (by linarith) fun r hr h => by
    have := congrArg Complex.re h
    rw [(hcoe r).1] at this
    simp at this
    linarith [Real.cos_nonneg_of_mem_Icc hr]
  -- the arc through `-1`, from `i` to `-i`
  have hf := hsame false (Real.pi / 2) (3 * Real.pi / 2) (by linarith) fun r hr h => by
    have := congrArg (fun z : Circle => (z : ℂ).re) h
    simp only [(hcoe r).1, Circle.coe_one, Complex.one_re] at this
    linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hr.1 (by linarith [hr.2])]
  have hend : Circle.exp (3 * Real.pi / 2) = Circle.exp (-(Real.pi / 2)) := by
    refine Circle.ext (Complex.ext ?_ ?_)
    · rw [(hcoe _).1, (hcoe _).1,
        show 3 * Real.pi / 2 = -(Real.pi / 2) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    · rw [(hcoe _).2, (hcoe _).2,
        show 3 * Real.pi / 2 = -(Real.pi / 2) + 2 * Real.pi by ring, Real.sin_add_two_pi]
  rw [hend] at hf
  have hboth : ∀ r : ℝ, Real.cos r = 0 → Circle.exp r ∈ twisted.baseSet false ∩
      twisted.baseSet true := fun r hr => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := congrArg (fun z : Circle => (z : ℂ).re) h
      simp [hr] at this
    · have := congrArg Complex.re h
      simp [hr] at this
  have hc : ∀ r : ℝ, Real.cos r = 0 → Φ.toFun true PUnit.unit (Circle.exp r) =
      side (Circle.exp r) * Φ.toFun false PUnit.unit (Circle.exp r) := fun r hr => by
    have h := Φ.compatible false true PUnit.unit PUnit.unit (Circle.exp r)
      ⟨⟨hboth r hr, trivial, trivial⟩, trivial⟩
    simpa [twisted, product] using h
  have hup := hc (Real.pi / 2) Real.cos_pi_div_two
  have hdown := hc (-(Real.pi / 2)) (by rw [Real.cos_neg, Real.cos_pi_div_two])
  have hs1 : side (Circle.exp (Real.pi / 2)) = 1 := by simp [side]
  have hs2 : side (Circle.exp (-(Real.pi / 2))) = -1 := by simp [side]
  rw [hs1, one_mul] at hup
  rw [hs2, ← hf, ← hup, ht] at hdown
  have hne := Φ.mem true PUnit.unit (Circle.exp (Real.pi / 2))
    ⟨⟨(hboth _ Real.cos_pi_div_two).2, trivial⟩, trivial⟩
  rcases hne with h | h <;> rw [h] at hdown <;> norm_num at hdown

/-- Over the complement of the point `1` the twisted bundle is isomorphic to the product. -/
theorem nonempty_isomorphismOn_twisted :
    Nonempty (IsomorphismOn (product (𝓡 1) Circle signs) twisted {z | z ≠ 1}) :=
  ⟨{ toFun := fun b _ => twisted.transition b false
     smoothOn := fun b _ => (twisted.contMDiffOn_transition b false).mono
       fun z hz => ⟨hz.1.1, hz.2⟩
     mem := fun b _ z hz => twisted.transition_mem b false z ⟨hz.1.1, hz.2⟩
     isUnit := fun b _ z hz => (inverse_transition twisted b false hz.1.1 hz.2).1
     inverse_mem := fun b _ z hz => by
       rw [(inverse_transition twisted b false hz.1.1 hz.2).2]
       exact twisted.transition_mem false b z ⟨hz.2, hz.1.1⟩
     compatible := fun b c _ _ z hz => by
       rw [twisted.transition_mul c b false z ⟨⟨hz.1.1.2, hz.1.1.1⟩, hz.2⟩]
       exact (mul_one _).symm }⟩

end Circle

/-! ### Convergence on the line -/

section Line

/-- The connection `f x dx` on the product bundle of the line with group `ℝ`. -/
def lineConn (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    (product 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)).Connection :=
  ofForm ⟨fun x => ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ) (F := ℝ)
      (0 : Fin 1) (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ (f x)),
    (Manifold.isSmoothForm_self_iff _).2
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ) (F := ℝ)
        (0 : Fin 1)).contDiff.comp ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).contDiff.comp hf)),
    fun _ _ _ => trivial⟩

/-- The zero connection of the line. -/
def lineZero : (product 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)).Connection :=
  lineConn (fun _ => 0) contDiff_const

/-- A one-form on the line is determined by its value on `1`. -/
theorem eq_of_apply_one (η : ℝ [⋀^Fin 1]→L[ℝ] ℝ) :
    η = (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).trans
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ) (F := ℝ) (0 : Fin 1))
        (η ![1]) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0] := funext fun k => by fin_cases k; rfl
  have h : η ![v 0] = v 0 * η ![1] := by
    have := η.map_smul_univ (fun _ => v 0) ![(1 : ℝ)]
    simp only [smul_eq_mul, Fin.prod_univ_one] at this
    rw [← this]
    exact congrArg η (funext fun k => by fin_cases k; simp)
  rw [hv, h]
  rfl

/-- On the line convergence over an open set `U` to zero, under isomorphisms with all local maps
`1`, is uniform convergence to zero of every derivative of the coefficients on the compact
subsets of `U`. -/
theorem convergesSmoothly_line_iff {U : Set ℝ} (hU : IsOpen U) (h : ℕ → ℝ → ℝ)
    (P : MatrixBundle.{0} 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)) (hP : ∀ i, P.baseSet i = univ)
    (Φ : ℕ → IsomorphismOn P P U) (hΦ : ∀ n i a x, (Φ n).toFun i a x = 1)
    (A : ℕ → P.Connection)
    (hA : ∀ n i x, (A n).form i x ![(1 : ℝ)] = h n x)
    (A' : P.Connection)
    (hA' : ∀ i x, A'.form i x ![(1 : ℝ)] = 0) :
    IsomorphismOn.ConvergesSmoothly Φ A A' ↔
      ∀ (m : ℕ) (K : Set ℝ), IsCompact K → K ⊆ U →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ K, |iteratedDeriv m (h n) x| < ε := by
  let L : ℝ ≃ₗᵢ[ℝ] (ℝ [⋀^Fin 1]→L[ℝ] ℝ) := (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).trans
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ) (F := ℝ) (0 : Fin 1))
  have hset : ∀ (i a : P.ι) (x₀ : ℝ), P.chartDomain i x₀ ∩ P.chartDomain a x₀ ∩
      (extChartAt 𝓘(ℝ, ℝ) x₀).symm ⁻¹' U = U := fun i a x₀ => by
    ext y
    simp [MatrixBundle.chartDomain, hP, chartAt_self_eq]
  have hkey : ∀ (i a : P.ι) (x₀ : ℝ) (n m : ℕ) (y : ℝ), y ∈ U → ‖iteratedFDerivWithin ℝ m
      (fun z => Manifold.formInChartB 𝓘(ℝ, ℝ) x₀ ((Φ n).pullbackForm (A n) i a) z -
        Manifold.formInChartB 𝓘(ℝ, ℝ) x₀ (A'.form a) z) U y‖ =
      |iteratedDeriv m (h n) y| := by
    intro i a x₀ n m y hy
    have he : EqOn (fun z => Manifold.formInChartB 𝓘(ℝ, ℝ) x₀
        ((Φ n).pullbackForm (A n) i a) z -
        Manifold.formInChartB 𝓘(ℝ, ℝ) x₀ (A'.form a) z) (L ∘ h n) U := fun z _ => by
      have hc : (Φ n).toFun i a = fun _ => 1 := funext fun x => hΦ n _ _ x
      have h1 : Manifold.formInChartB 𝓘(ℝ, ℝ) x₀
          ((Φ n).pullbackForm (A n) i a) z = L (h n z) := by
        rw [Manifold.formInChart_modelSpace]
        refine (eq_of_apply_one _).trans (congrArg L ?_)
        show Ring.inverse ((Φ n).toFun i a z) *
          ((A n).form i z ![(1 : ℝ)] * (Φ n).toFun i a z) +
          Ring.inverse ((Φ n).toFun i a z) *
            NormedSpace.fromTangentSpace ((Φ n).toFun i a z)
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((Φ n).toFun i a) z (1 : ℝ)) = h n z
        rw [hc, mfderiv_const]
        rw [hA]
        simp
        rfl
      have h2 : Manifold.formInChartB 𝓘(ℝ, ℝ) x₀ (A'.form a) z = L 0 := by
        rw [Manifold.formInChart_modelSpace]
        exact (eq_of_apply_one _).trans (congrArg L (hA' _ z))
      show _ - _ = L (h n z)
      rw [h1, h2, map_zero, sub_zero]
    rw [iteratedFDerivWithin_congr he hy, L.norm_iteratedFDerivWithin_comp_left _
      hU.uniqueDiffOn hy, iteratedFDerivWithin_of_isOpen m hU hy,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  constructor
  · intro hc m K hK hKU ε hε
    obtain ⟨i, -⟩ := P.exists_mem (0 : ℝ)
    have h1 := hc i i (0 : ℝ) m K hK ((hset i i 0).symm ▸ hKU)
    rw [Metric.tendstoUniformlyOn_iff] at h1
    filter_upwards [h1 ε hε] with n hn x hx
    have h2 := hn x hx
    rw [Pi.zero_apply, dist_zero_left, hset] at h2
    rwa [← hkey i i 0 n m x (hKU hx)]
  · intro hc i a x₀ m K hK hKs
    rw [hset i a x₀] at hKs ⊢
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hc m K hK hKs ε hε] with n hn x hx
    rw [Pi.zero_apply, dist_zero_left, hkey i a x₀ n m x (hKs hx)]
    exact hn x hx

/-- The coefficient of `lineConn f` is `f`. -/
theorem lineConn_apply (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    (lineConn f hf).form PUnit.unit x ![(1 : ℝ)] = f x := by
  show (1 : ℝ) • f x = f x
  exact one_smul _ _

/-- The isomorphisms of the product bundle of the line whose local maps are `1`. -/
def lineRefl (U : Set ℝ) : IsomorphismOn (product 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ))
    (product 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)) U :=
  refl _ U

/-- The constants `1 / (n + 1)` converge to zero with all derivatives. -/
theorem convergesSmoothly_const :
    IsomorphismOn.ConvergesSmoothly (fun _ => lineRefl (univ : Set ℝ))
      (fun n => lineConn (fun _ => 1 / ((n : ℝ) + 1)) contDiff_const) lineZero := by
  rw [convergesSmoothly_line_iff isOpen_univ (fun n _ => 1 / ((n : ℝ) + 1)) _ (fun _ => rfl) _
    (fun _ _ _ _ => rfl) _ (fun _ _ x => lineConn_apply _ _ x) lineZero
    (fun _ x => lineConn_apply _ _ x)]
  intro m K _ _ ε hε
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat).eventually
    (Iio_mem_nhds hε)] with n hn x _
  rw [iteratedDeriv_const]
  split_ifs
  · rwa [abs_of_pos (by positivity)]
  · simpa using hε

/-- `sin ((n + 1) x) / (n + 1)` tends to zero uniformly but not with its derivative. -/
theorem not_convergesSmoothly_sin
    (P : MatrixBundle.{0} 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)) (hP : ∀ i, P.baseSet i = univ)
    (Φ : ℕ → IsomorphismOn P P univ) (hΦ : ∀ n i a x, (Φ n).toFun i a x = 1)
    (A : ℕ → P.Connection)
    (hA : ∀ n i x, (A n).form i x ![(1 : ℝ)] = Real.sin (((n : ℝ) + 1) * x) / ((n : ℝ) + 1))
    (A' : P.Connection)
    (hA' : ∀ i x, A'.form i x ![(1 : ℝ)] = 0) :
    ¬ IsomorphismOn.ConvergesSmoothly Φ A A' := by
  rw [convergesSmoothly_line_iff isOpen_univ _ P hP Φ hΦ A hA A' hA']
  intro h
  obtain ⟨n, hn⟩ := (h 1 {0} isCompact_singleton (subset_univ _) (1 / 2) (by norm_num)).exists
  have h1 := hn 0 rfl
  have hd : HasDerivAt (fun x => Real.sin (((n : ℝ) + 1) * x) / ((n : ℝ) + 1)) 1 0 := by
    have h2 := (((hasDerivAt_id (0 : ℝ)).const_mul ((n : ℝ) + 1)).sin).div_const ((n : ℝ) + 1)
    simpa [div_self (show ((n : ℝ) + 1) ≠ 0 by positivity)] using h2
  rw [iteratedDeriv_one, hd.deriv] at h1
  norm_num at h1

/-- A bump that equals one on `[-1, 1]` and zero outside `(-2, 2)`. -/
def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The bump moved to the centre `c / (n + 1)` and shrunk by `1 / (n + 1)`. -/
def shrunk (c : ℝ) (n : ℕ) : ℝ → ℝ := fun x => bump (((n : ℝ) + 1) * x - c)

/-- The moved bumps are smooth. -/
theorem contDiff_shrunk (c : ℝ) (n : ℕ) : ContDiff ℝ ∞ (shrunk c n) :=
  bump.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- A bump shrinking at the origin converges to zero away from the origin, with all
derivatives. -/
theorem convergesSmoothly_shrunk
    (P : MatrixBundle.{0} 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)) (hP : ∀ i, P.baseSet i = univ)
    (Φ : ℕ → IsomorphismOn P P ({0}ᶜ : Set ℝ)) (hΦ : ∀ n i a x, (Φ n).toFun i a x = 1)
    (A : ℕ → P.Connection)
    (hA : ∀ n i x, (A n).form i x ![(1 : ℝ)] =
      (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)) (((n : ℝ) + 1) * x - 0))
    (A' : P.Connection)
    (hA' : ∀ i x, A'.form i x ![(1 : ℝ)] = 0) :
    IsomorphismOn.ConvergesSmoothly Φ A A' := by
  rw [convergesSmoothly_line_iff isOpen_compl_singleton (shrunk 0) P hP Φ hΦ A hA A' hA']
  intro m K hK hKU ε hε
  obtain ⟨δ, hδ, hd⟩ : ∃ δ > 0, ∀ x ∈ K, δ ≤ |x| := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne continuous_abs.continuousOn
      exact ⟨|p|, abs_pos.2 (hKU hp), fun x hx => hmin hx⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (3 / δ)]
    with n hn x hx
  have hz : shrunk 0 n =ᶠ[𝓝 x] fun _ => 0 := by
    have hlt : 2 < |((n : ℝ) + 1) * x - 0| := by
      rw [sub_zero, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      calc (2 : ℝ) < 3 / δ * δ := by rw [div_mul_cancel₀ _ hδ.ne']; norm_num
        _ ≤ ((n : ℝ) + 1) * |x| := mul_le_mul (by linarith) (hd x hx) hδ.le (by positivity)
    have hc : Continuous fun y : ℝ => |((n : ℝ) + 1) * y - 0| := by fun_prop
    filter_upwards [(continuous_const (y := (2 : ℝ))).continuousAt.eventually_lt
      hc.continuousAt hlt] with y hy
    exact bump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hy.le)
  rw [hz.iteratedDeriv_eq, iteratedDeriv_const]
  split_ifs <;> simpa using hε

/-- The shrinking bump at the origin does not converge to zero on the line. -/
theorem not_convergesSmoothly_shrunk :
    ¬ IsomorphismOn.ConvergesSmoothly (fun _ => lineRefl (univ : Set ℝ))
      (fun n => lineConn (shrunk 0 n) (contDiff_shrunk 0 n)) lineZero := by
  rw [convergesSmoothly_line_iff isOpen_univ (shrunk 0) _ (fun _ => rfl) _ (fun _ _ _ _ => rfl) _
    (fun _ _ x => lineConn_apply _ _ x) lineZero (fun _ x => lineConn_apply _ _ x)]
  intro h
  obtain ⟨n, hn⟩ := (h 0 {0} isCompact_singleton (subset_univ _) (1 / 2) (by norm_num)).exists
  have h1 := hn 0 rfl
  rw [iteratedDeriv_zero, shrunk, mul_zero, sub_zero,
    bump.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)] at h1
  norm_num at h1

/-- A bump sliding to the origin tends to zero at every point of the line, and does not converge
to zero on the line. -/
theorem not_convergesSmoothly_sliding
    (P : MatrixBundle.{0} 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)) (hP : ∀ i, P.baseSet i = univ)
    (Φ : ℕ → IsomorphismOn P P univ) (hΦ : ∀ n i a x, (Φ n).toFun i a x = 1)
    (A : ℕ → P.Connection)
    (hA : ∀ n i x, (A n).form i x ![(1 : ℝ)] =
      (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)) (((n : ℝ) + 1) * x - 3))
    (A' : P.Connection)
    (hA' : ∀ i x, A'.form i x ![(1 : ℝ)] = 0) :
    (∀ x : ℝ, Tendsto (fun n : ℕ =>
      (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)) (((n : ℝ) + 1) * x - 3)) atTop (𝓝 0)) ∧
      ¬ IsomorphismOn.ConvergesSmoothly Φ A A' := by
  constructor
  · intro x
    refine tendsto_const_nhds.congr' ?_
    rcases eq_or_ne x 0 with rfl | hx
    · refine Eventually.of_forall fun n => (bump.zero_of_le_dist ?_).symm
      rw [Real.dist_eq]
      show (2 : ℝ) ≤ _
      norm_num
    · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (5 / |x|)]
        with n hn
      refine (bump.zero_of_le_dist ?_).symm
      rw [Real.dist_eq, sub_zero]
      show (2 : ℝ) ≤ _
      have h1 : 5 ≤ |((n : ℝ) + 1) * x| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        calc (5 : ℝ) = 5 / |x| * |x| := (div_mul_cancel₀ _ (abs_ne_zero.2 hx)).symm
          _ ≤ ((n : ℝ) + 1) * |x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x)
      have h2 := abs_sub_abs_le_abs_sub (((n : ℝ) + 1) * x) 3
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h2
      linarith
  · rw [convergesSmoothly_line_iff isOpen_univ (shrunk 3) P hP Φ hΦ A hA A' hA']
    intro h
    obtain ⟨n, hn⟩ :=
      (h 0 (Icc 0 3) isCompact_Icc (subset_univ _) (1 / 2) (by norm_num)).exists
    have h1 := hn (3 / ((n : ℝ) + 1)) ⟨by positivity,
      div_le_self (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])⟩
    rw [iteratedDeriv_zero, shrunk, mul_div_cancel₀ _ (by positivity), sub_self,
      bump.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)] at h1
    norm_num at h1

end Line

end Gauge.MatrixBundle.IsomorphismSanity

end

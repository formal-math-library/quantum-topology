/-
Tests for parametrised Lagrangian solid tori.
-/
import Canon.Geometry.Conifold.SolidTorus
import Canon.Lemmas.Geometry.Conifold.DiscBoundary
import Canon.Lemmas.Geometry.Conifold.KnotTorus
import Canon.Lemmas.Geometry.Conifold.LagrangianIff
import Canon.Lemmas.Geometry.Conifold.LagrangianSubspace
import Canon.Lemmas.Geometry.Conifold.RelativeHomology
import Canon.Lemmas.Geometry.Conifold.SolidTorusTopology
import Canon.Lemmas.StatementNotions.HolomorphicVolumeForm.Coordinates
import Canon.Lemmas.StatementNotions.HolomorphicVolumeForm.Phase
import Canon.LinearAlgebra.Lagrangian
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Canon.Geometry.Conifold.CotangentSphere.Sanity
import Canon.Geometry.Conifold.ResolvedConifold.Sanity
import Canon.Lemmas.SingularHomology.Pair
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Canon.Lemmas.SingularHomology.SphereHomology
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Real.Irrational

/-!
# Tests for parametrised Lagrangian solid tori
-/

namespace ConifoldTransition.SolidTorusTest

noncomputable section

open scoped RealInnerProductSpace ContDiff Matrix Topology
open Real

open CotangentSphereTest AlgebraicTopology

/-- The great circle `(cos t, sin t, 0, 0)`. -/
def greatCircle (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  cos t • EuclideanSpace.single 0 1 + sin t • EuclideanSpace.single 1 1

/-- It is the great circle of the tests of the cotangent sphere. -/
theorem greatCircle_eq : greatCircle = great := rfl

/-- The shifted conormal of the great circle: over `γ t` the covectors `c γ'(t) + x e₂ + y e₃`. -/
def shifted (c : ℝ) (x : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  (greatCircle x.1, (c * -sin x.1) • EuclideanSpace.single 0 1 + (c * cos x.1) •
      EuclideanSpace.single 1 1 +
    x.2.re • EuclideanSpace.single 2 1 + x.2.im • EuclideanSpace.single 3 1)

theorem contDiff_shifted (c : ℝ) : ContDiff ℝ ∞ (shifted c) := by
  have ht : ContDiff ℝ ∞ (fun x : ℝ × ℂ => x.1) := contDiff_fst
  have hre : ContDiff ℝ ∞ (fun x : ℝ × ℂ => x.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ (fun x : ℝ × ℂ => x.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
  exact ((ht.cos.smul contDiff_const).add (ht.sin.smul contDiff_const)).prodMk
    ((((contDiff_const.mul ht.sin.neg).smul contDiff_const).add
      ((contDiff_const.mul ht.cos).smul contDiff_const)).add
      (hre.smul contDiff_const) |>.add (him.smul contDiff_const))

theorem shifted_periodic (c t : ℝ) (v : ℂ) : shifted c (t + 2 * π, v) = shifted c (t, v) := by
  simp [shifted, greatCircle, sin_add_two_pi, cos_add_two_pi]

/-- The differential of the shifted conormal. -/
theorem fderiv_shifted (c : ℝ) (x u : ℝ × ℂ) :
    fderiv ℝ (shifted c) x u =
      (u.1 • (-sin x.1 • EuclideanSpace.single 0 1 + cos x.1 • EuclideanSpace.single 1 1),
        (u.1 * (c * -cos x.1)) • EuclideanSpace.single 0 1 +
        (u.1 * (c * -sin x.1)) • EuclideanSpace.single 1 1 +
        u.2.re • EuclideanSpace.single 2 1 + u.2.im • EuclideanSpace.single 3 1) := by
  have hline : HasDerivAt (fun r : ℝ => x + r • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have hd := ((contDiff_shifted c).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline (by simp)
  have ht : HasDerivAt (fun r : ℝ => x.1 + r * u.1) u.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u.1).const_add x.1
  have hre : HasDerivAt (fun r : ℝ => x.2.re + r * u.2.re) u.2.re 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u.2.re).const_add x.2.re
  have him : HasDerivAt (fun r : ℝ => x.2.im + r * u.2.im) u.2.im 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u.2.im).const_add x.2.im
  have hexp := ((ht.cos.smul_const (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).add
      (ht.sin.smul_const (EuclideanSpace.single 1 1))).prodMk
    ((((ht.sin.neg.const_mul c).smul_const (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).add
      ((ht.cos.const_mul c).smul_const (EuclideanSpace.single 1 1))).add
      (hre.smul_const (EuclideanSpace.single 2 1)) |>.add
      (him.smul_const (EuclideanSpace.single 3 1)))
  refine (hd.unique (hexp.congr_of_eventuallyEq ?_)).trans ?_
  · refine Filter.Eventually.of_forall fun r => ?_
    simp [shifted, greatCircle]
  · refine Prod.ext ?_ ?_ <;> ext k <;> fin_cases k <;> simp <;> ring

theorem injective_fderiv_shifted (c : ℝ) (x : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (shifted c) x) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  rw [fderiv_shifted] at hu
  have h2 := congrArg (fun z => z.2) hu
  have h1 := congrArg (fun z => z.1) hu
  have a0 := congrArg (fun z => z 0) h1
  have a1 := congrArg (fun z => z 1) h1
  have a2 := congrArg (fun z => z 2) h2
  have a3 := congrArg (fun z => z 3) h2
  simp at a0 a1 a2 a3
  have hu1 : u.1 = 0 := by
    rcases a0 with h | h
    · exact h
    · rcases a1 with h' | h'
      · exact h'
      · exact absurd (sin_sq_add_cos_sq x.1) (by simp [h, h'])
  exact Prod.ext hu1 (Complex.ext a2 a3)

/-- The shifted conormal of the great circle is a proper solid torus: an example. -/
theorem shifted_isProperSolidTorus (c : ℝ) : IsProperSolidTorus (shifted c) := by
  refine ⟨contDiff_shifted c, shifted_periodic c, injective_fderiv_shifted c, fun x y h => ?_,
    fun r => ?_⟩
  · have h1 := congrArg (fun z => z.1) h
    have h2 := congrArg (fun z => z.2) h
    have c0 := congrArg (fun z => z 0) h1
    have c1 := congrArg (fun z => z 1) h1
    have d2 := congrArg (fun z => z 2) h2
    have d3 := congrArg (fun z => z 3) h2
    simp [shifted, greatCircle] at c0 c1 d2 d3
    refine ⟨Complex.ext d2 d3, ?_⟩
    have hexp : Complex.exp (x.1 * Complex.I) = Complex.exp (y.1 * Complex.I) := by
      apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, c0, c1]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this
    linarith
  · refine ((Metric.isBounded_Icc (0 : ℝ) (2 * π)).prod
      (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2 * r))).subset ?_
    rintro x ⟨hx, hn⟩
    refine ⟨hx, ?_⟩
    have h2 : ‖(shifted c x).2‖ ≤ r := (norm_snd_le _).trans hn
    have hre : |x.2.re| ≤ r := by
      have := (PiLp.norm_apply_le (shifted c x).2 2).trans h2
      simpa [shifted] using this
    have him : |x.2.im| ≤ r := by
      have := (PiLp.norm_apply_le (shifted c x).2 3).trans h2
      simpa [shifted] using this
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [Complex.norm_le_abs_re_add_abs_im x.2]

/-- A map that winds twice is not a solid torus. -/
theorem double_not_isProperSolidTorus :
    ¬ IsProperSolidTorus fun x : ℝ × ℂ => (Complex.exp ((2 * x.1 : ℝ) * Complex.I), x.2) := by
  rintro ⟨_, _, _, h, _⟩
  have heq : Complex.exp ((2 * (π, (0 : ℂ)).1 : ℝ) * Complex.I) =
      Complex.exp ((2 * ((0 : ℝ), (0 : ℂ)).1 : ℝ) * Complex.I) := by
    simp
  obtain ⟨_, k, hk⟩ := h (π, 0) (0, 0) (Prod.ext heq rfl)
  simp at hk
  have : (k : ℝ) * 2 = 1 := by
    have hpi := Real.pi_ne_zero
    field_simp at hk
    linarith
  have : k * 2 = 1 := by exact_mod_cast this
  omega

/-- A bounded parametrisation of the plane is not proper. -/
theorem bounded_not_isProperSolidTorus {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : ℝ × ℂ → V) (C : ℝ) (hC : ∀ x, ‖i x‖ ≤ C) : ¬ IsProperSolidTorus i := by
  rintro ⟨_, _, _, _, h⟩
  obtain ⟨R, hR⟩ := (h C).exists_norm_le
  have := hR (0, ((|R| + 1 : ℝ) : ℂ)) ⟨⟨le_rfl, by positivity⟩, hC _⟩
  have h2 := (norm_snd_le _).trans this
  rw [Complex.norm_real, norm_of_nonneg (by positivity)] at h2
  linarith [le_abs_self R]

/-- The circle times a plane curve with a double point, times a line: proper, and an immersion, but
not injective. -/
theorem crossed_not_isProperSolidTorus :
    ¬ IsProperSolidTorus fun x : ℝ × ℂ =>
      (Complex.exp (x.1 * Complex.I), (x.2.re ^ 2, x.2.re ^ 3 - x.2.re), x.2.im) := by
  rintro ⟨_, _, _, h, _⟩
  have h1 := (h (0, 1) (0, -1) (by norm_num)).1
  norm_num at h1

/-- **Proper solid tori are closed submanifolds**: in a space of finite dimension they are the
smooth immersions that descend to a closed embedding of `S¹ × ℝ²`. -/
theorem isProperSolidTorus_iff_isClosedEmbedding {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {i : ℝ × ℂ → V} :
    IsProperSolidTorus i ↔ ContDiff ℝ ∞ i ∧ (∀ x, Function.Injective (fderiv ℝ i x)) ∧
      ∃ j : Circle × ℂ → V, Topology.IsClosedEmbedding j ∧
        ∀ t v, j (Circle.exp t, v) = i (t, v) := by
  constructor
  · intro h
    obtain ⟨j, hj, hij⟩ := h.exists_isEmbedding
    refine ⟨h.1, h.2.2.1, j, ⟨hj, IsSeqClosed.isClosed fun u p hu hp => ?_⟩, hij⟩
    obtain ⟨r, hr⟩ := (Metric.isBounded_range_of_tendsto u hp).exists_norm_le
    have hS : IsCompact {x : ℝ × ℂ | x.1 ∈ Set.Icc 0 (2 * π) ∧ ‖i x‖ ≤ r} :=
      Metric.isCompact_of_isClosed_isBounded
        ((isClosed_Icc.preimage continuous_fst).inter
          (isClosed_le h.1.continuous.norm continuous_const)) (h.2.2.2.2 r)
    have hm : ∀ m, u m ∈ i '' {x : ℝ × ℂ | x.1 ∈ Set.Icc 0 (2 * π) ∧ ‖i x‖ ≤ r} := fun m => by
      obtain ⟨⟨z, v⟩, hz⟩ := hu m
      obtain ⟨t, ht, hte⟩ := Circle.periodic_exp.exists_mem_Ico₀ two_pi_pos (Complex.arg z)
      rw [Circle.exp_arg] at hte
      have e : i (t, v) = u m := by rw [← hij, ← hte, hz]
      exact ⟨(t, v), ⟨⟨ht.1, ht.2.le⟩, e ▸ hr _ ⟨m, rfl⟩⟩, e⟩
    obtain ⟨x, -, hx⟩ := (hS.image h.1.continuous).isClosed.isSeqClosed hm hp
    exact ⟨(Circle.exp x.1, x.2), (hij _ _).trans hx⟩
  · rintro ⟨hs, hi, j, hj, hij⟩
    refine ⟨hs, fun t v => ?_, hi, fun x y h => ?_, fun r => ?_⟩
    · rw [← hij, ← hij, Circle.periodic_exp]
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1
        (hj.injective ((hij x.1 x.2).trans (h.trans (hij y.1 y.2).symm)))
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1
      exact ⟨h2, k, by linarith⟩
    · have hc := (hj.isCompact_preimage (isCompact_closedBall (0 : V) r)).image continuous_snd
      refine ((Metric.isBounded_Icc 0 (2 * π)).prod hc.isBounded).subset fun x hx => ⟨hx.1, ?_⟩
      exact ⟨(Circle.exp x.1, x.2), by simpa [hij] using hx.2, rfl⟩

/-- The shifted conormal is Lagrangian: an example. -/
theorem shifted_isLagrangian (c : ℝ) :
    IsLagrangianImmersion cotangentSphereTangent canonicalForm (shifted c) := by
  refine isLagrangianImmersion_cotangentSphere (contDiff_shifted c) (fun x => ⟨norm_great _, ?_⟩)
    (injective_fderiv_shifted c) fun x u v => ?_
  · simp [shifted, greatCircle_eq, inner_great]
    ring
  · rw [CotangentSphereTest.canonicalForm_apply, fderiv_shifted, fderiv_shifted]
    simp [inner_add_left, inner_smul_left, inner_add_right, inner_smul_right,
      EuclideanSpace.inner_single_left]
    ring

/-- In the whole of `ℝ⁴ × ℝ⁴` the conormal is isotropic but not Lagrangian: the covector
`(0, e₀)` is orthogonal to it and not tangent to it. -/
theorem shifted_not_isLagrangian_univ :
    ¬ IsLagrangianImmersion (fun _ => Set.univ) canonicalForm (shifted 0) := by
  intro h
  obtain ⟨u, hu⟩ := ((h.2 (0, 0)).2 (0, EuclideanSpace.single 0 1)).1 ⟨Set.mem_univ _, fun u => by
    rw [CotangentSphereTest.canonicalForm_apply, fderiv_shifted]
    simp [inner_smul_right, EuclideanSpace.inner_single_left]⟩
  rw [fderiv_shifted] at hu
  have h0 := congrArg (fun z => z.2 0) hu
  simp at h0

/-- A Lagrangian immersion is smooth: the first coordinate may not be `t + t |t|`. -/
theorem kinked_not_isLagrangian :
    ¬ IsLagrangianImmersion (fun _ => Set.univ) (fun _ : ℝ × ℂ => 0)
      (fun x : ℝ × ℂ => (x.1 + x.1 * |x.1|, x.2)) := by
  intro h
  have hf : ContDiff ℝ ∞ fun t : ℝ => t + t * |t| :=
    (contDiff_fst.comp h.1).comp (contDiff_id.prodMk (contDiff_const (c := (0 : ℂ))))
  have hd : ∀ t, HasDerivAt (fun t : ℝ => t + t * |t|) (1 + 2 * |t|) t := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · refine (((hasDerivAt_id t).add ((hasDerivAt_id t).mul (hasDerivAt_abs_neg
        ht)))).congr_deriv ?_
      simp [abs_of_neg ht]
      ring
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have h0 : Filter.Tendsto (fun t : ℝ => 1 + |t|) (nhdsWithin 0 {0}ᶜ) (nhds (1 + 2 * |0|)) :=
        (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
      refine h0.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
      simp only [zero_add, abs_zero, mul_zero, sub_zero, smul_eq_mul, Set.mem_compl_iff,
        Set.mem_singleton_iff] at ht ⊢
      field_simp
    · refine (((hasDerivAt_id t).add ((hasDerivAt_id t).mul (hasDerivAt_abs_pos
        ht)))).congr_deriv ?_
      simp [abs_of_pos ht]
      ring
  have h2 := (contDiff_infty_iff_deriv.1 hf).2.differentiable (by simp) 0
  rw [show deriv (fun t : ℝ => t + t * |t|) = fun t => 1 + 2 * |t| from funext fun t =>
    (hd t).deriv] at h2
  refine not_differentiableAt_abs_zero ((h2.sub_const 1).const_mul (1 / 2 : ℝ)
      |>.congr_of_eventuallyEq
    (.of_forall fun t => ?_))
  simp

/-- An immersion on which `dp ∧ dq` does not vanish is not Lagrangian. -/
theorem not_isLagrangian :
    ¬ IsLagrangianImmersion (fun _ => Set.univ) canonicalForm fun x : ℝ × ℂ =>
      (x.1 • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 4)) +
          x.2.re • EuclideanSpace.single 2 1,
        x.2.im • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 4))) := by
  intro h
  let L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) +
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight
        (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))).prod
      ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (EuclideanSpace.single (1 :
          Fin 4) (1 : ℝ)))
  have hv := (((h.2 (0, 0)).2 _).2 ⟨(1, 0), rfl⟩).2 (0, Complex.I)
  rw [show (fun x : ℝ × ℂ => (x.1 • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 4)) +
      x.2.re • EuclideanSpace.single 2 1,
      x.2.im • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 4)))) = L from rfl, L.fderiv,
    CotangentSphereTest.canonicalForm_apply] at hv
  simp [L] at hv

/-- A constant map is not a Lagrangian immersion, although every form vanishes on its image. -/
theorem const_not_isLagrangian :
    ¬ IsLagrangianImmersion (fun _ => {0}) canonicalForm fun _ : ℝ × ℂ =>
      ((0 : EuclideanSpace ℝ (Fin 4)), (0 : EuclideanSpace ℝ (Fin 4))) := by
  intro h
  have h1 := (h.2 (0, 0)).1
  rw [fderiv_fun_const] at h1
  have h2 : ((1, 0) : ℝ × ℂ) = 0 := h1 rfl
  exact one_ne_zero (congrArg Prod.fst h2)

/-- **The tangent spaces of a Lagrangian immersion are Lagrangian subspaces** of those of the
symplectic manifold, in the sense of linear algebra. -/
theorem isLagrangianImmersion_iff_isLagrangianB {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {T : V → Set V} {η : V → V [⋀^Fin 2]→L[ℝ] ℝ} {i : ℝ × ℂ → V}
    (S : ℝ × ℂ → Submodule ℝ V) (hT : ∀ x, T (i x) = S x)
    (β : ∀ x, LinearMap.BilinForm ℝ (S x)) (hβ : ∀ x (u v : S x), β x u v = η (i x) ![u, v]) :
    IsLagrangianImmersion T η i ↔ ContDiff ℝ ∞ i ∧ ∀ x, Function.Injective (fderiv ℝ i x) ∧
      ∃ L : Submodule ℝ (S x), (β x).IsLagrangianB L ∧
        L.map (S x).subtype = (fderiv ℝ i x : ℝ × ℂ →ₗ[ℝ] V).range := by
  refine and_congr_right fun _ => forall_congr' fun x => and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
  · refine ⟨(fderiv ℝ i x : ℝ × ℂ →ₗ[ℝ] V).range.comap (S x).subtype,
      ⟨?_, fun L' hL h0 w hw => ?_⟩, ?_⟩
    · rintro ⟨_, ha⟩ ⟨u, rfl⟩ b hb
      rw [hβ]
      exact ((h b).2 hb).2 u
    · refine (h w).1 ⟨hT x ▸ w.2, fun u => ?_⟩
      have hu : fderiv ℝ i x u ∈ S x := by
        have := ((h _).2 ⟨u, rfl⟩).1
        rwa [hT x] at this
      exact (hβ x ⟨_, hu⟩ w).symm.trans (h0 _ (hL ⟨u, rfl⟩) w hw)
    · rw [Submodule.map_comap_subtype, inf_eq_right]
      rintro _ ⟨u, rfl⟩
      have := ((h _).2 ⟨u, rfl⟩).1
      rwa [hT x] at this
  · rintro ⟨L, ⟨h0, hmax⟩, hL⟩ w
    have hr : ∀ z, z ∈ Set.range (fderiv ℝ i x) ↔ ∃ a ∈ L, (a : V) = z := fun z => by
      have : z ∈ L.map (S x).subtype ↔ z ∈ (fderiv ℝ i x : ℝ × ℂ →ₗ[ℝ] V).range := by rw [hL]
      exact this.symm
    have halt : ∀ a b : S x, β x a b = - β x b a := fun a b => by
      have := (η (i x)).toAlternatingMap.map_swap ![(b : V), a] (show (0 : Fin 2) ≠ 1 by decide)
      have e : ![(b : V), a] ∘ Equiv.swap (0 : Fin 2) 1 = ![(a : V), b] := by
        funext k; fin_cases k <;> simp
      rw [e] at this
      rw [hβ, hβ]
      exact this
    constructor
    · rintro ⟨hw, h1⟩
      rw [hT x] at hw
      let w' : S x := ⟨w, hw⟩
      have h2 : ∀ a ∈ L, β x a w' = 0 := fun a ha => by
        obtain ⟨u, hu⟩ := (hr a).2 ⟨a, ha, rfl⟩
        rw [hβ, ← hu]
        exact h1 u
      refine (hr w).2 ⟨w', hmax (L ⊔ Submodule.span ℝ {w'}) le_sup_left ?_
        (le_sup_right (a := L) (Submodule.mem_span_singleton_self w')), rfl⟩
      intro a ha b hb
      obtain ⟨a', ha', s, hs, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨b', hb', t, ht, rfl⟩ := Submodule.mem_sup.1 hb
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hs
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 ht
      have h3 : β x w' w' = 0 := by linarith [halt w' w']
      simp [h0 a' ha' b' hb', h2 a' ha', halt w' b', h2 b' hb', h3]
    · intro h
      obtain ⟨a, ha, rfl⟩ := (hr w).1 h
      refine ⟨by rw [hT x]; exact a.2, fun u => ?_⟩
      obtain ⟨b, hb, e⟩ := (hr _).1 ⟨u, rfl⟩
      rw [← e, ← hβ]
      exact h0 b hb a ha

/-- The conormal itself is exact, indeed the Liouville form vanishes on it: an example. -/
theorem conormal_isExactPullback : IsExactPullback liouvilleOneForm (shifted 0) := by
  refine ⟨fun _ => 0, fun _ _ => rfl, differentiable_const 0, fun x u => ?_⟩
  rw [fderiv_shifted, CotangentSphereTest.liouvilleOneForm_apply]
  simp [shifted, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_left]

/-- A shift along a form with nonzero integral is not exact. -/
theorem shifted_not_isExactPullback (c : ℝ) (hc : c ≠ 0) :
    ¬ IsExactPullback liouvilleOneForm (shifted c) := by
  rintro ⟨g, hper, hg, h⟩
  have hd : ∀ t : ℝ, HasDerivAt (fun r => g (r, 0) - c * r) 0 t := by
    intro t
    have h1 := (hg (t, 0)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
    rw [h, fderiv_shifted, CotangentSphereTest.liouvilleOneForm_apply] at h1
    have h2 : HasDerivAt (fun r => g (r, 0)) c t := by
      refine h1.congr_deriv ?_
      simp [shifted, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        EuclideanSpace.inner_single_left]
      linear_combination c * sin_sq_add_cos_sq t
    exact (h2.sub ((hasDerivAt_id t).const_mul c)).congr_deriv (by simp)
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
    (0 + 2 * π) 0
  rw [hper 0 0] at this
  simp [hc, Real.pi_ne_zero] at this

/-- The form `dθ` is closed but not exact, as its integral over the circle is `2π`. -/
theorem angle_not_isExactPullback :
    ¬ IsExactPullback (fun _ : ℝ × ℂ => ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℂ) ℝ
      (0 : Fin 1) (ContinuousLinearMap.fst ℝ ℝ ℂ)) id := by
  rintro ⟨g, hper, hg, h⟩
  have hd : ∀ t : ℝ, HasDerivAt (fun r => g (r, 0) - r) 0 t := fun t => by
    have h1 := (hg (t, 0)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
    rw [h] at h1
    exact (h1.sub (hasDerivAt_id t)).congr_deriv (by simp)
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
    (0 + 2 * π) 0
  rw [hper 0 0] at this
  simp [Real.pi_ne_zero] at this

/-- The form `(1 - cos t) dt`, which vanishes at `t = 0`, is not exact: its integral over the circle
is `2π`. -/
theorem vanishing_not_isExactPullback :
    ¬ IsExactPullback (fun x : ℝ × ℂ => ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℂ) ℝ
      (0 : Fin 1) ((1 - cos x.1) • ContinuousLinearMap.fst ℝ ℝ ℂ)) id := by
  rintro ⟨g, hper, hg, h⟩
  have hd : ∀ t : ℝ, HasDerivAt (fun r => g (r, 0) - (r - sin r)) 0 t := fun t => by
    have h1 := (hg (t, 0)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
    rw [h] at h1
    exact (h1.sub ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t))).congr_deriv (by simp)
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
    (0 + 2 * π) 0
  rw [hper 0 0] at hc
  simp [pi_ne_zero] at hc

/-- The form `x dy` on the plane is not exact, though it vanishes along the circle: its integral
over the unit circle of the plane is `π`. -/
theorem plane_not_isExactPullback :
    ¬ IsExactPullback (fun x : ℝ × ℂ => ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℂ) ℝ
      (0 : Fin 1) (x.2.re • Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) id := by
  rintro ⟨g, -, hg, h⟩
  have hd : ∀ t : ℝ, HasDerivAt
      (fun r : ℝ => g (0, Complex.exp (r * Complex.I)) - (r + sin r * cos r) / 2) 0 t := fun t => by
    have he : HasDerivAt (fun r : ℝ => Complex.exp (r * Complex.I))
        (Complex.exp (t * Complex.I) * Complex.I) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp
    have h1 := (hg (0, Complex.exp (t * Complex.I))).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t (0 : ℝ)).prodMk he)
    rw [h] at h1
    refine (h1.sub (((hasDerivAt_id t).add
      ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t))).div_const 2)).congr_deriv ?_
    simp [Complex.exp_re, Complex.exp_im]
    linear_combination (1 / 2 : ℝ) * sin_sq_add_cos_sq t
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
    (2 * π) 0
  simp [pi_ne_zero] at hc

/-- **Exactness is the vanishing of one period**: where the differential of `l` pulls back to zero,
as on a Lagrangian solid torus with `l` a primitive of the symplectic form, the pullback of `l` is
exact exactly when its integral over the core circle vanishes. -/
theorem isExactPullback_iff_integral_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : V → V [⋀^Fin 1]→L[ℝ] ℝ} (hl : ContDiff ℝ ∞ l) {i : ℝ × ℂ → V} (hi : ContDiff ℝ ∞ i)
    (hper : ∀ t v, i (t + 2 * π, v) = i (t, v))
    (hd : ∀ x u v, extDeriv l (i x) ![fderiv ℝ i x u, fderiv ℝ i x v] = 0) :
    IsExactPullback l i ↔
      ∫ t in (0 : ℝ)..2 * π, l (i (t, 0)) ![fderiv ℝ i (t, 0) (1, 0)] = 0 := by
  let A : ℝ × ℂ → (ℝ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ := fun x =>
    (l (i x)).compContinuousLinearMap (fderiv ℝ i x)
  have hA : Differentiable ℝ A := fun x =>
    ((hl.differentiable (by simp)).comp (hi.differentiable (by simp)) x
      ).continuousAlternatingMapCompContinuousLinearMap
      ((hi.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
  let e := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × ℂ) (F := ℝ)
    (0 : Fin 1)).symm
  let w : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℝ := fun x => e (A x)
  have hwA : ∀ x u, w x u = A x ![u] := fun x u =>
    congrArg (A x) (by funext k; fin_cases k; rfl)
  have hw : ∀ x u, w x u = l (i x) ![fderiv ℝ i x u] := fun x u => by
    rw [hwA]
    exact congrArg (l (i x)) (by funext k; fin_cases k; rfl)
  have hwd : Differentiable ℝ w := fun x => e.differentiable.differentiableAt.comp x (hA x)
  have hwf : ∀ a x y, fderiv ℝ w a x y = fderiv ℝ (fun z => A z ![y]) a x := fun a x y => by
    have h := ((hwd a).hasFDerivAt.clm_apply (hasFDerivAt_const y a)).fderiv
    simp only [hwA] at h
    rw [h]
    simp
  have hws : ∀ a x y, fderiv ℝ w a x y = fderiv ℝ w a y x := fun a x y => by
    have h1 : extDeriv A a = (extDeriv l (i a)).compContinuousLinearMap (fderiv ℝ i a) :=
      extDeriv_pullback (hl.differentiable (by simp) _) (contDiff_infty.1 hi 2).contDiffAt
        (minSmoothness_of_isRCLikeNormedField).le
    have h2 := extDeriv_apply (hA a) ![x, y]
    have h3 : extDeriv A a ![x, y] = 0 := by
      rw [h1, ← hd a x y]
      exact congrArg (extDeriv l (i a)) (by funext k; fin_cases k <;> rfl)
    have h4 : (fun z => A z ((0 : Fin 2).removeNth ![x, y])) = fun z => A z ![y] := by
      funext z; exact congrArg (A z) (by funext k; fin_cases k; rfl)
    have h5 : (fun z => A z ((1 : Fin 2).removeNth ![x, y])) = fun z => A z ![x] := by
      funext z; exact congrArg (A z) (by funext k; fin_cases k; rfl)
    rw [h3, Fin.sum_univ_two, h4, h5] at h2
    rw [hwf, hwf]
    simp at h2
    linarith
  have hwp : ∀ t v, w (t + 2 * π, v) = w (t, v) := fun t v => by
    have h1 : (fun x : ℝ × ℂ => i (x + (2 * π, 0))) = i := by
      funext x
      rw [← hper x.1 x.2]
      exact congrArg i (Prod.ext rfl (add_zero _))
    have h2 : fderiv ℝ i (t + 2 * π, v) = fderiv ℝ i (t, v) := by
      have := fderiv_comp_add_right (𝕜 := ℝ) (f := i) (x := (t, v)) (2 * π, 0)
      rw [h1] at this
      rw [this, Prod.mk_add_mk, add_zero]
    exact ContinuousLinearMap.ext fun u => by rw [hw, hw, hper, h2]
  have key : ∀ g : ℝ × ℂ → ℝ, (∀ x, HasFDerivAt g (w x) x) →
      ∫ t in (0 : ℝ)..2 * π, l (i (t, 0)) ![fderiv ℝ i (t, 0) (1, 0)] =
        g (2 * π, 0) - g (0, 0) := fun g hg => by
    refine (intervalIntegral.integral_congr fun t _ => (hw _ _).symm).trans
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => g (t, 0)) (fun t _ => ?_) ?_)
    · exact (hg (t, 0)).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
    · exact ((hwd.continuous.comp (by fun_prop)).clm_apply continuous_const).intervalIntegrable _ _
  constructor
  · rintro ⟨g, hg, hgd, h⟩
    rw [key g fun x => ?_]
    · have := hg 0 0
      rw [zero_add] at this
      rw [this, sub_self]
    · have : w x = fderiv ℝ g x := ContinuousLinearMap.ext fun u => by rw [hw, h]
      rw [this]
      exact (hgd x).hasFDerivAt
  · intro h
    obtain ⟨g, hg⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ
      hwd.differentiableOn fun a _ => hws a
    have hg' : ∀ x, HasFDerivAt g (w x) x := fun x => hg x (Set.mem_univ x)
    refine ⟨g, fun t v => ?_, fun x => (hg' x).differentiableAt, fun x u => by
      rw [(hg' x).fderiv, hw]⟩
    have h1 : ∀ x, HasFDerivAt (fun y : ℝ × ℂ => g (y + (2 * π, 0)) - g y) (0 : ℝ × ℂ →L[ℝ] ℝ) x :=
      fun x => by
        have h2 := (hasFDerivAt_comp_add_right (2 * π, (0 : ℂ))).2 (hg' (x + (2 * π, 0)))
        have h3 := h2.sub (hg' x)
        have h4 : w (x + (2 * π, 0)) = w x := by
          rw [← hwp x.1 x.2]
          exact congrArg w (Prod.ext rfl (add_zero _))
        rwa [h4, sub_self] at h3
    have h2 := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun x => (h1 x).differentiableAt)
      (fun x => (h1 x).fderiv) (t, v) (0, 0)
    rw [key g hg'] at h
    simp only [Prod.mk_add_mk, zero_add, add_zero] at h2
    linarith

/-- The torus `(θ, φ) ↦ (γ θ, cos φ e₂ + sin φ e₃)`. -/
def coneTorus (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  (greatCircle x.1, cos x.2 • EuclideanSpace.single 2 1 + sin x.2 • EuclideanSpace.single 3 1)

theorem range_coneTorus : Set.range coneTorus = unitConormal greatCircle := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(conormal_great _).2 ⟨x.1, rfl, by simp [coneTorus], by simp [coneTorus]⟩, ?_⟩
    rw [EuclideanSpace.norm_eq, sqrt_eq_one]
    simp [coneTorus, Fin.sum_univ_four, cos_sq_add_sin_sq]
  · rintro ⟨hz, hn⟩
    obtain ⟨t, ht, h0, h1⟩ := (conormal_great _).1 hz
    have hsq : z.2 2 ^ 2 + z.2 3 ^ 2 = 1 := by
      rw [EuclideanSpace.norm_eq, sqrt_eq_one] at hn
      simpa [Fin.sum_univ_four, h0, h1] using hn
    set w : ℂ := ⟨z.2 2, z.2 3⟩ with hw
    have hnw : ‖w‖ = 1 := by
      rw [Complex.norm_def, sqrt_eq_one, Complex.normSq_apply, hw]
      linear_combination hsq
    have hw0 : w ≠ 0 := fun h => by simp [h] at hnw
    refine ⟨(t, Complex.arg w), Prod.ext (ht.symm) ?_⟩
    ext k
    fin_cases k <;>
      simp [coneTorus, Complex.cos_arg hw0, Complex.sin_arg, hnw, h0, h1]
    all_goals rfl

theorem coneTorus_facts :
    ContDiff ℝ ∞ coneTorus ∧
      (∀ a b, coneTorus (a + 2 * π, b) = coneTorus (a, b) ∧
        coneTorus (a, b + 2 * π) = coneTorus (a, b)) ∧
      (∀ x, Function.Injective (fderiv ℝ coneTorus x)) ∧
      ∀ x y, coneTorus x = coneTorus y →
        ∃ k l : ℤ, x.1 - y.1 = k * (2 * π) ∧ x.2 - y.2 = l * (2 * π) := by
  refine ⟨?_, fun a b => by simp [coneTorus, greatCircle, sin_add_two_pi, cos_add_two_pi], fun x
      => ?_,
    fun x y h => ?_⟩
  · have h1 : ContDiff ℝ ∞ (fun x : ℝ × ℝ => x.1) := contDiff_fst
    have h2 : ContDiff ℝ ∞ (fun x : ℝ × ℝ => x.2) := contDiff_snd
    exact ((h1.cos.smul contDiff_const).add (h1.sin.smul contDiff_const)).prodMk
      ((h2.cos.smul contDiff_const).add (h2.sin.smul contDiff_const))
  · have h1 : HasFDerivAt (fun x : ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ
      ℝ) x := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun x : ℝ × ℝ => x.2) (ContinuousLinearMap.snd ℝ ℝ
        ℝ) x := hasFDerivAt_snd
    have hd := ((h1.cos.smul_const (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).add
        (h1.sin.smul_const (EuclideanSpace.single 1 1))).prodMk
      ((h2.cos.smul_const (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))).add
        (h2.sin.smul_const (EuclideanSpace.single 3 1)))
    rw [show fderiv ℝ coneTorus x = _ from HasFDerivAt.fderiv hd, injective_iff_map_eq_zero]
    intro u hu
    have e1 := congrArg Prod.fst hu
    have e2 := congrArg Prod.snd hu
    have a0 := congrArg (fun z => z 0) e1
    have a1 := congrArg (fun z => z 1) e1
    have a2 := congrArg (fun z => z 2) e2
    have a3 := congrArg (fun z => z 3) e2
    simp at a0 a1 a2 a3
    have key : ∀ a r : ℝ, sin a = 0 ∨ r = 0 → cos a = 0 ∨ r = 0 → r = 0 := by
      intro a r h h'
      rcases h with h | h
      · rcases h' with h' | h'
        · exact absurd (sin_sq_add_cos_sq a) (by simp [h, h'])
        · exact h'
      · exact h
    exact Prod.ext (key _ _ a0 a1) (key _ _ a2 a3)
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have c0 := congrArg (fun z => z 0) h1
    have c1 := congrArg (fun z => z 1) h1
    have c2 := congrArg (fun z => z 2) h2
    have c3 := congrArg (fun z => z 3) h2
    simp [coneTorus, greatCircle] at c0 c1 c2 c3
    have e : ∀ a b : ℝ, cos a = cos b → sin a = sin b → ∃ k : ℤ, a - b = k * (2 * π) := by
      intro a b hcos hsin
      have : Complex.exp (a * Complex.I) = Complex.exp (b * Complex.I) := by
        apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          hcos, hsin]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 this
      refine ⟨k, ?_⟩
      have := congrArg Complex.im hk
      simp at this
      linarith
    obtain ⟨k, hk⟩ := e _ _ c0 c1
    obtain ⟨l, hl⟩ := e _ _ c2 c3
    exact ⟨k, l, hk, hl⟩

/-- The cone torus consists of unit covectors. -/
theorem coneTorus_mem (x : ℝ × ℝ) : coneTorus x ∈ cotangentSphere ∧ ‖(coneTorus x).2‖ = 1 :=
  have h : coneTorus x ∈ unitConormal greatCircle := range_coneTorus ▸ Set.mem_range_self x
  ⟨h.1.1, h.2⟩

/-- The cone torus is Legendrian. -/
theorem coneTorus_legendrian (x u : ℝ × ℝ) :
    liouvilleOneForm (coneTorus x) ![fderiv ℝ coneTorus x u] = 0 := by
  have hline : HasDerivAt (fun r : ℝ => x + r • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have hd := ((coneTorus_facts.1).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline (by simp)
  have hev : ∀ᶠ r in nhds (0 : ℝ), coneTorus (x + r • u) ∈ conormal greatCircle :=
    .of_forall fun r => (show coneTorus (x + r • u) ∈ unitConormal greatCircle from
      range_coneTorus ▸ Set.mem_range_self _).1
  have h := (forms_vanish_on_conormal_great _ _ _ _ hev hd hev hd).1
  simpa using h

/-- The coordinates of the deviation of a shifted conormal from the cone. -/
theorem shifted_deviation (c θ φ s : ℝ) :
    liouvilleFlow (-s) (shifted c (θ, Complex.exp (s + φ * Complex.I))) - coneTorus (θ, φ) =
      exp (-s) • (0, (c * -sin θ) • EuclideanSpace.single 0 1 +
        (c * cos θ) • EuclideanSpace.single 1 1) := by
  have hs : exp (-s) * exp s = 1 := by rw [← exp_add]; simp
  refine Prod.ext ?_ ?_
  · simp [liouvilleFlow, shifted, coneTorus]
  · ext k
    fin_cases k <;> simp [liouvilleFlow, shifted, coneTorus, Complex.exp_re, Complex.exp_im]
    · linear_combination cos φ * hs
    · linear_combination sin φ * hs

/-- Off the circle itself the shifted conormal lies in `T^*S³ ∖ S³`. -/
theorem shifted_end (c : ℝ) (x : ℝ × ℂ) (hx : 0 < ‖x.2‖) :
    shifted c x ∈ cotangentSphere ∧ (shifted c x).2 ≠ 0 := by
  refine ⟨⟨norm_great _, ?_⟩, fun h => norm_pos_iff.1 hx ?_⟩
  · simp [shifted, greatCircle_eq, inner_great]
    ring
  · have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 2) h
    have h3 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 3) h
    simp [shifted] at h2 h3
    exact Complex.ext h2 h3

/-- The conormal and its shifts approach the cone over the unit conormal: an example. -/
theorem shifted_isAsymptoticToCone (c : ℝ) :
    IsAsymptoticToCone (unitConormal greatCircle) (shifted c) := by
  obtain ⟨hZ, hper, himm, hinj⟩ := coneTorus_facts
  refine ⟨shifted c, fun r => ⟨r, subset_rfl, subset_rfl⟩, 1, one_pos,
    fun x hx => shifted_end c x (by linarith), fun t v _ => shifted_periodic c t v,
    (contDiff_shifted c).contDiffOn, 1, coneTorus, one_pos, hZ,
    hper, himm, hinj, coneTorus_mem, coneTorus_legendrian, range_coneTorus, fun k => ?_⟩
  let F : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := fun x =>
    exp (-x.2.2) • ((0 : EuclideanSpace ℝ (Fin 4)), (c * -sin x.1) • EuclideanSpace.single 0 1 +
      (c * cos x.1) • EuclideanSpace.single 1 1)
  have hF : ContDiff ℝ ∞ F := by
    have h1 : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ => x.1) := contDiff_fst
    have h3 : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ => x.2.2) := contDiff_snd.snd
    exact h3.neg.exp.smul (contDiff_const.prodMk
      (((contDiff_const.mul h1.sin.neg).smul contDiff_const).add
        ((contDiff_const.mul h1.cos).smul contDiff_const)))
  have hshift : ∀ (s : ℝ) (x : ℝ × ℝ × ℝ),
      iteratedFDeriv ℝ k F (x + (0, 0, s)) = exp (-s) • iteratedFDeriv ℝ k F x := by
    intro s x
    rw [← iteratedFDeriv_comp_add_right k (0, 0, s) x,
      ← iteratedFDeriv_const_smul_apply' (hF.of_le (by exact_mod_cast le_top)).contDiffAt]
    congr 1
    funext y
    simp [F, smul_smul, ← mul_assoc, ← exp_add, neg_add_rev, add_comm]
  have hperiod : ∀ (n : ℤ) (x : ℝ × ℝ × ℝ),
      iteratedFDeriv ℝ k F (x + (n * (2 * π), 0, 0)) = iteratedFDeriv ℝ k F x := by
    intro n x
    rw [← iteratedFDeriv_comp_add_right k ((n : ℝ) * (2 * π), (0 : ℝ), (0 : ℝ)) x]
    congr 1
    funext y
    simp [F, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]
  have hphi : ∀ (φ : ℝ) (x : ℝ × ℝ × ℝ),
      iteratedFDeriv ℝ k F (x + (0, φ, 0)) = iteratedFDeriv ℝ k F x := by
    intro φ x
    rw [← iteratedFDeriv_comp_add_right k ((0 : ℝ), φ, (0 : ℝ)) x]
    congr 1
    funext y
    simp [F]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).bddAbove_image
    (f := fun θ : ℝ => ‖iteratedFDeriv ℝ k F (θ, 0, 0)‖)
    ((hF.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.comp
      (continuous_id.prodMk continuous_const)).continuousOn
  refine ⟨C, fun θ φ s _ => ?_⟩
  have heq : (fun x : ℝ × ℝ × ℝ => liouvilleFlow (-x.2.2)
      (shifted c (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I))) - coneTorus (x.1, x.2.1)) = F := by
    funext x
    exact shifted_deviation c x.1 x.2.1 x.2.2
  rw [heq]
  set n := ⌊θ / (2 * π)⌋ with hn
  have h0 : θ - n * (2 * π) ∈ Set.Icc 0 (2 * π) := by
    have hp : (0 : ℝ) < 2 * π := by positivity
    have h1 := Int.floor_le (θ / (2 * π))
    have h2 := Int.lt_floor_add_one (θ / (2 * π))
    rw [le_div_iff₀ hp] at h1
    rw [div_lt_iff₀ hp] at h2
    constructor <;> linarith
  have hpt : (θ, φ, s) =
      (((θ - n * (2 * π), (0 : ℝ), (0 : ℝ)) + ((n : ℝ) * (2 * π), (0 : ℝ), (0 : ℝ))) + (0, φ, 0)) +
        (0, 0, s) := by simp
  rw [hpt, hshift, hphi, hperiod, norm_smul, norm_of_nonneg (exp_nonneg _), mul_comm]
  simpa using mul_le_mul_of_nonneg_right (hC (Set.mem_image_of_mem _ h0)) (exp_nonneg (-s))

/-- A vector bounded far out by an exponentially decaying function vanishes. -/
theorem eq_zero_of_le_exp {W : Type*} [NormedAddCommGroup W] {a : W} {C δ R : ℝ} (hδ : 0 < δ)
    (h : ∀ s, R < exp s → ‖a‖ ≤ C * exp (-δ * s)) : a = 0 := by
  refine norm_le_zero_iff.1 (ge_of_tendsto ?_
    ((tendsto_exp_atTop.eventually_gt_atTop R).mono h))
  simpa using ((tendsto_exp_atBot.comp
    (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C)

/-- A closed set that the points of the end of an asymptotic torus reach when moved back by large
times contains the limit torus. -/
theorem subset_of_moved_mem {Λ S : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
    {i : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (h : IsAsymptoticToCone Λ i) (hS : IsClosed S) (r : ℝ)
    (hi : ∀ x : ℝ × ℂ, r < ‖x.2‖ → ∀ s : ℝ, r < s → liouvilleFlow (-s) (i x) ∈ S) : Λ ⊆ S := by
  obtain ⟨j, hends, R, -, -, -, -, δ, Z, hδ, -, -, -, -, -, -, rfl, hb⟩ := h
  rintro _ ⟨p, rfl⟩
  obtain ⟨C, hC⟩ := hb 0
  obtain ⟨r', -, hji⟩ := hends r
  set f : ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    fun s => liouvilleFlow (-s) (j (p.1, Complex.exp (s + p.2 * Complex.I)))
  have hlim : Filter.Tendsto f Filter.atTop (nhds (Z p)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
      (Filter.Eventually.of_forall fun s => norm_nonneg _) ?_
      (by simpa using ((tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C)))
    filter_upwards [tendsto_exp_atTop.eventually_gt_atTop R] with s hs
    simpa [f, norm_iteratedFDeriv_zero] using hC p.1 p.2 s hs
  refine hS.mem_of_tendsto hlim ?_
  filter_upwards [tendsto_exp_atTop.eventually_gt_atTop r', Filter.eventually_gt_atTop r]
    with s hs hsr
  obtain ⟨x, hx, hxe⟩ := hji ⟨(p.1, Complex.exp (s + p.2 * Complex.I)),
    by simpa [Complex.norm_exp] using hs, rfl⟩
  simpa [f, ← hxe] using hi x hx s hsr

/-- Being asymptotic to the cone is kept by a change of parameters of the end that carries the
ends of `S¹ × ℝ²` onto one another. -/
theorem isAsymptoticToCone_comp
    {Λ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
    {i : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (h : IsAsymptoticToCone Λ i)
    {Φ : ℝ × ℂ → ℝ × ℂ}
    (hout : ∀ r : ℝ, ∃ r' : ℝ, ∀ x : ℝ × ℂ, r' < ‖x.2‖ → r < ‖(Φ x).2‖)
    (honto : ∀ r : ℝ, ∃ r' : ℝ, ∀ y : ℝ × ℂ, r' < ‖y.2‖ → ∃ x, r < ‖x.2‖ ∧ Φ x = y) :
    IsAsymptoticToCone Λ (i ∘ Φ) := by
  obtain ⟨j, hends, hj⟩ := h
  refine ⟨j, fun r => ?_, hj⟩
  obtain ⟨a, ha, -⟩ := hends r
  obtain ⟨b, hb⟩ := hout a
  obtain ⟨c, hc⟩ := honto r
  obtain ⟨d, -, hd⟩ := hends c
  refine ⟨max b d, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ha ⟨Φ x, hb x ((le_max_left _ _).trans_lt hx), rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hye⟩ := hd ⟨x, (le_max_right b d).trans_lt hx, rfl⟩
    obtain ⟨z, hz, hze⟩ := hc y hy
    exact ⟨z, hz, by rw [Function.comp_apply, hze, hye]⟩

/-- Doubling the radial coordinate carries ends onto ends. -/
theorem double_ends : (∀ r : ℝ, ∃ r' : ℝ, ∀ x : ℝ × ℂ, r' < ‖x.2‖ → r < ‖(x.1, 2 * x.2).2‖) ∧
    ∀ r : ℝ, ∃ r' : ℝ, ∀ y : ℝ × ℂ, r' < ‖y.2‖ →
      ∃ x : ℝ × ℂ, r < ‖x.2‖ ∧ (x.1, 2 * x.2) = y := by
  refine ⟨fun r => ⟨r, fun x hx => ?_⟩, fun r => ⟨2 * r, fun y hy =>
    ⟨(y.1, y.2 / 2), ?_, Prod.ext rfl (mul_div_cancel₀ _ two_ne_zero)⟩⟩⟩
  · simp only [norm_mul, Complex.norm_ofNat]
    linarith [norm_nonneg x.2]
  · simp only [norm_div, Complex.norm_ofNat]
    linarith

/-- The conormal parametrised by `2 v` has the same end, so it is asymptotic to the same cone. -/
theorem doubled_isAsymptoticToCone :
    IsAsymptoticToCone (unitConormal greatCircle) (fun x => shifted 0 (x.1, 2 * x.2)) :=
  isAsymptoticToCone_comp (shifted_isAsymptoticToCone 0) double_ends.1 double_ends.2

/-- The limit torus consists of unit covectors: the conormal is not asymptotic to the cone over
the covectors of length two, though that is the same cone. -/
theorem shifted_not_isAsymptoticToCone_radiusTwo :
    ¬ IsAsymptoticToCone (liouvilleFlow (log 2) '' unitConormal greatCircle) (shifted 0) := by
  rintro ⟨j, -, R, -, -, -, -, δ, Z, -, -, -, -, -, hZU, -, hrange, -⟩
  obtain ⟨p, hp⟩ : liouvilleFlow (log 2) (coneTorus (0, 0)) ∈ Set.range Z :=
    hrange ▸ Set.mem_image_of_mem _ (range_coneTorus ▸ Set.mem_range_self _)
  have h := (hZU p).2
  rw [hp] at h
  norm_num [liouvilleFlow, norm_smul, (coneTorus_mem (0, 0)).2, abs_of_pos] at h

/-- The solid torus over the equator whose two vectors are `x a(t)` and `y (1, e^{it})`. -/
def overEquator (a : ℝ → Fin 2 → ℂ) (p : ℝ × ℂ) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  (![cos p.1, sin p.1, 0],
    ![![(p.2.re : ℂ) * a p.1 0, (p.2.im : ℂ)],
      ![(p.2.re : ℂ) * a p.1 1, (p.2.im : ℂ) * Complex.exp (p.1 * Complex.I)]])

/-- The value of `Ω` on the frame of a solid torus over the equator. -/
theorem holomorphicVolume_overEquator (a : ℝ → Fin 2 → ℂ) (hc : ∀ i, ContDiff ℝ ∞ fun r => a r i)
    (hline : ∀ t, a t 1 = Complex.exp (t * Complex.I) * a t 0) (p : ℝ × ℂ) :
    holomorphicVolume (overEquator a p) ![fderiv ℝ (overEquator a) p (1, 0),
        fderiv ℝ (overEquator a) p (0, 1), fderiv ℝ (overEquator a) p (0, Complex.I)] =
      Complex.I * a p.1 1 := by
  have hd : DifferentiableAt ℝ (overEquator a) p := by
    refine DifferentiableAt.prodMk (differentiableAt_pi.2 fun i => ?_)
      (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => ?_)
    · fin_cases i <;> simp
    · have h0 : DifferentiableAt ℝ (fun q : ℝ × ℂ => a q.1 0) p :=
        ((hc 0).differentiable (by simp) _).comp p differentiableAt_fst
      have h1 : DifferentiableAt ℝ (fun q : ℝ × ℂ => a q.1 1) p :=
        ((hc 1).differentiable (by simp) _).comp p differentiableAt_fst
      have hre : DifferentiableAt ℝ (fun q : ℝ × ℂ => (q.2.re : ℂ)) p := by fun_prop
      have him : DifferentiableAt ℝ (fun q : ℝ × ℂ => (q.2.im : ℂ)) p := by fun_prop
      have hexp : DifferentiableAt ℝ (fun q : ℝ × ℂ => Complex.exp (q.1 * Complex.I)) p := by
        fun_prop
      fin_cases i <;> fin_cases j <;> simp
      exacts [hre.mul h0, him, hre.mul h1, him.mul hexp]
  have key : ∀ u : ℝ × ℂ, ∃ W', fderiv ℝ (overEquator a) p u =
      (![-sin p.1 * u.1, cos p.1 * u.1, 0], W') ∧
      (u.1 = 0 → W' = ![![(u.2.re : ℂ) * a p.1 0, (u.2.im : ℂ)],
        ![(u.2.re : ℂ) * a p.1 1, (u.2.im : ℂ) * Complex.exp (p.1 * Complex.I)]]) := by
    intro u
    have hline' : HasDerivAt (fun r : ℝ => p + r • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add p
    have hall := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline' (by simp)
    have h1 := (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ)
      (Fin 2 → Fin 2 → ℂ)).hasFDerivAt.comp_hasDerivAt 0 hall
    have h2 := (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ)
      (Fin 2 → Fin 2 → ℂ)).hasFDerivAt.comp_hasDerivAt 0 hall
    have ht : HasDerivAt (fun r : ℝ => p.1 + r * u.1) u.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u.1).const_add p.1
    refine ⟨_, Prod.ext (h1.unique ?_) rfl, fun h0 => h2.unique ?_⟩
    · refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · simpa [overEquator, Function.comp_def] using ht.cos
      · simpa [overEquator, Function.comp_def] using ht.sin
      · simpa [overEquator, Function.comp_def] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · have hre : HasDerivAt (fun r : ℝ => ((p.2.re + r * u.2.re : ℝ) : ℂ)) (u.2.re : ℂ) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const u.2.re).const_add p.2.re).ofReal_comp
      have him : HasDerivAt (fun r : ℝ => ((p.2.im + r * u.2.im : ℝ) : ℂ)) (u.2.im : ℂ) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const u.2.im).const_add p.2.im).ofReal_comp
      refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
      fin_cases i <;> fin_cases j <;>
        simp [overEquator, Function.comp_def, h0]
      exacts [by simpa using hre.mul_const (a p.1 0), by simpa using him,
        by simpa using hre.mul_const (a p.1 1),
        by simpa using him.mul_const (Complex.exp (p.1 * Complex.I))]
  obtain ⟨W₀, e₀, -⟩ := key (1, 0)
  obtain ⟨W₁, e₁, w₁⟩ := key (0, 1)
  obtain ⟨W₂, e₂, w₂⟩ := key (0, Complex.I)
  rw [e₀, e₁, e₂, w₁ rfl, w₂ rfl, holomorphicVolume, ResolvedConifoldTest.sum_perm_three]
  simp [overEquator, lineProjection, lineProjectionDeriv, Equiv.swap_apply_def, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, hline]
  rw [Complex.exp_mul_I]
  have hsc := Complex.sin_sq_add_cos_sq (p.1 : ℂ)
  linear_combination (norm := (ring_nf; simp [Complex.I_sq]; try ring))
    (a p.1 0 * (Complex.cos p.1 * Complex.I - Complex.sin p.1) *
      (Complex.sin (p.1 : ℂ) ^ 2 + Complex.cos (p.1 : ℂ) ^ 2 + 7) / 8) * hsc

/-- A solid torus over the equator lies in the resolved conifold when the first vector is in the
line. -/
theorem overEquator_mem (a : ℝ → Fin 2 → ℂ)
    (hline : ∀ t, a t 1 = Complex.exp (t * Complex.I) * a t 0) (p : ℝ × ℂ) :
    overEquator a p ∈ resolvedConifold := by
  have hexp : Complex.exp (p.1 * Complex.I) = (cos p.1 : ℂ) + sin p.1 * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hsc : (cos p.1 : ℂ) ^ 2 + (sin p.1 : ℂ) ^ 2 = 1 := by exact_mod_cast cos_sq_add_sin_sq p.1
  rw [overEquator, mem_resolvedConifold_iff, hline, hexp]
  refine ⟨by simp [← sq, cos_sq_add_sin_sq], fun j => ?_⟩
  fin_cases j <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  · constructor
    · linear_combination (p.2.re : ℂ) * a p.1 0 * hsc -
        (p.2.re : ℂ) * a p.1 0 * (sin p.1 : ℂ) ^ 2 * Complex.I_mul_I
    · ring
  · constructor
    · linear_combination (p.2.im : ℂ) * hsc -
        (p.2.im : ℂ) * (sin p.1 : ℂ) ^ 2 * Complex.I_mul_I
    · ring

/-- The tori over the equator are smooth. -/
theorem contDiff_overEquator (a : ℝ → Fin 2 → ℂ) (hc : ∀ i, ContDiff ℝ ∞ fun r => a r i) :
    ContDiff ℝ ∞ (overEquator a) := by
  refine (contDiff_pi.2 fun k => ?_).prodMk (contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_)
  · fin_cases k <;> simp
    exacts [contDiff_fst.cos, contDiff_fst.sin, contDiff_const]
  · have hre : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.2.re : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_snd)
    have him : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.2.im : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp contDiff_snd)
    have he : ContDiff ℝ ∞ fun q : ℝ × ℂ => Complex.exp (q.1 * Complex.I) :=
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
    fin_cases i <;> fin_cases j <;> simp
    exacts [hre.mul ((hc 0).comp contDiff_fst), him, hre.mul ((hc 1).comp contDiff_fst),
      him.mul he]

/-- Over the equator, with first vector `x (e^{-it}, 1)`: zero Maslov class. -/
theorem overEquator_hasZeroMaslovClass :
    HasZeroMaslovClass
      (overEquator fun t => ![Complex.exp (-(t : ℂ) * Complex.I), 1]) := by
  refine ⟨contDiff_overEquator _ (fun i => by
      fin_cases i
      · simpa [Function.comp_def] using
          (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.neg.mul contDiff_const))
      · simp
        exact contDiff_const),
    overEquator_mem _ fun t => by simp [← Complex.exp_add], fun t v => ?_,
    fun _ => π / 2, continuous_const, fun _ _ => rfl, fun p => ?_⟩
  · simp [overEquator, add_mul, Complex.exp_add, neg_mul, Complex.exp_neg,
      Complex.exp_two_pi_mul_I]
  have hval := holomorphicVolume_overEquator (fun t => ![Complex.exp (-(t : ℂ) * Complex.I), 1])
    (fun i => by
      fin_cases i
      · simpa [Function.comp_def] using
          (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.neg.mul contDiff_const))
      · simp
        exact contDiff_const)
    (fun t => by simp [← Complex.exp_add]) p
  intro Ω
  have hΩ : Ω = Complex.I := hval.trans (by simp)
  refine ⟨by rw [hΩ]; exact Complex.I_ne_zero, ?_⟩
  rw [hΩ]
  simp [Complex.exp_mul_I]

/-- Over the equator, with first vector `x (1, e^{it})`, the phase winds once. -/
theorem overEquator_not_hasZeroMaslovClass :
    ¬ HasZeroMaslovClass
      (overEquator fun t => ![1, Complex.exp ((t : ℂ) * Complex.I)]) := by
  rintro ⟨-, -, -, θ, hθ, hper, h⟩
  have hval := holomorphicVolume_overEquator (fun t => ![1, Complex.exp ((t : ℂ) * Complex.I)])
    (fun i => by
      fin_cases i
      · simp
        exact contDiff_const
      · simpa [Function.comp_def] using
          (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)))
    (fun t => by simp)
  have hint : ∀ t : ℝ, ∃ n : ℤ, θ (t, 0) - t - π / 2 = n * (2 * π) := by
    intro t
    obtain ⟨-, h2⟩ := h (t, 0)
    rw [hval (t, 0)] at h2
    simp [Complex.norm_exp] at h2
    rw [show Complex.I * Complex.exp (t * Complex.I) =
      Complex.exp ((t + π / 2 : ℝ) * Complex.I) by
        push_cast
        rw [add_mul, Complex.exp_add, mul_comm]
        simp [Complex.exp_mul_I]] at h2
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2.symm
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    linarith
  choose n hn using hint
  have hcont : Continuous n := by
    refine Int.isClosedEmbedding_coe_real.toIsEmbedding.continuous_iff.2 ?_
    have : ((fun z : ℤ => (z : ℝ)) ∘ n) = fun t => (θ (t, 0) - t - π / 2) / (2 * π) := by
      funext t
      simp [hn]
    rw [this]
    fun_prop
  have := PreconnectedSpace.constant inferInstance hcont (x := 0) (y := 0 + 2 * π)
  have h0 := hn 0
  have h1 := hn (0 + 2 * π)
  rw [hper, ← this] at h1
  linarith [Real.pi_pos]

/-- A space modulo itself has no second relative homology, so it is not generated by a sphere and
a disc. -/
theorem whole_not_isGenerated {M : Type} [TopologicalSpace M] (X P : Set M) (hP : P ⊆ X) :
    ¬ IsGeneratedBySphereAndDisc X P X hP subset_rfl := by
  rintro ⟨e, g, b, -, -, hb, -⟩
  have := AlgebraicTopology.relativeHomology.subsingleton_of_subset (R := ℤ) (subset_refl X)
    (subset_refl X) 2
  rw [Subsingleton.elim b 0, map_zero] at hb
  exact zero_ne_one (congrArg Prod.snd hb)

section Homology

open AlgebraicTopology CategoryTheory

/-- The unit sphere of `ℝ³`. -/
abbrev sphere₂ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere 0 1

/-- The equator. -/
def equatorMap (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(x : EuclideanSpace ℝ (Fin 2)) 0, (x : EuclideanSpace ℝ (Fin 2)) 1, 0]

/-- The equator is an embedded circle. -/
theorem equatorMap_isEmbedding : Topology.IsEmbedding equatorMap := by
  refine (Continuous.isClosedEmbedding ?_ fun x y h => ?_).isEmbedding
  · unfold equatorMap; fun_prop
  · ext i
    fin_cases i
    · exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) h
    · exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) h

theorem range_equatorMap_subset : Set.range equatorMap ⊆ sphere₂ := by
  rintro _ ⟨x, rfl⟩
  have hx := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 2))
  simp [Fin.sum_univ_two] at hx
  simp [sphere₂, equatorMap, EuclideanSpace.norm_eq, Fin.sum_univ_three, ← hx]

/-- The sphere modulo its equator is generated by the sphere and a hemisphere: a real example of
a sphere and a class bounded by a generator of the circle. -/
theorem sphere_isGenerated :
    IsGeneratedBySphereAndDisc sphere₂ sphere₂ (Set.range equatorMap) subset_rfl
      range_equatorMap_subset := by
  let C := ModuleCat.of ℤ (ULift.{0} ℤ)
  let down : C ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  let f := equatorMap_isEmbedding.toHomeomorph.symm.toHomotopyEquiv
  obtain ⟨φ⟩ := nonempty_singularHomology_sphere_linearEquiv C (d := 2) two_ne_zero
  obtain ⟨ψ⟩ := nonempty_singularHomology_sphere_linearEquiv C (d := 1) one_ne_zero
  have := subsingleton_singularHomology_sphere (M := C) (d := 1) two_ne_zero (by norm_num)
  refine isGeneratedBySphereAndDisc_of_homology _ _ _ _ _
    (subsingleton_singularHomology_sphere (M := C) (d := 2) one_ne_zero (by norm_num)) ?_
    (φ.trans down) (singularHomologyLinearEquivOfHomotopyEquiv C 2 f).toEquiv.subsingleton
    (((singularHomologyLinearEquivOfHomotopyEquiv C 1 f).trans ψ).trans down)
  exact (singularHomologyLinearEquivOfHomotopyEquiv C 2 (.refl sphere₂)).bijective

/-- **The pair of the source**: modulo a proper solid torus the second homology of the resolved
conifold is generated by the zero section and a disc. -/
theorem isGenerated_of_isProperSolidTorus {i : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hi : IsProperSolidTorus i) (hP : zeroSection ⊆ resolvedConifold)
    (hL : Set.range i ⊆ resolvedConifold) :
    IsGeneratedBySphereAndDisc resolvedConifold zeroSection (Set.range i) hP hL := by
  obtain ⟨j, hj, hji⟩ := hi.exists_isEmbedding
  have h : Set.range i = Set.range j := by
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun x => ⟨_, hji x.1 x.2⟩)
      (Set.range_subset_iff.2 fun p => ?_)
    obtain ⟨t, ht⟩ := Circle.exp_surjective p.1
    exact ⟨(t, p.2), by rw [← hji, ht]⟩
  simp only [h] at hL ⊢
  exact isGeneratedBySphereAndDisc_of_isEmbedding j hj hP hL

/-- Where the sphere and the disc generate, the loops of the smaller space are the multiples of
the boundary of the disc. -/
theorem nonempty_homology_equiv_int {M : Type*} [TopologicalSpace M] {X P L : Set M} {hP : P ⊆ X}
    {hL : L ⊆ X} (h : IsGeneratedBySphereAndDisc X P L hP hL) :
    Nonempty ((singularChainComplexB ℤ ↥L).homology 1 ≃+ ℤ) := by
  obtain ⟨e, g, b, -, -, -, hb⟩ := h
  exact ⟨(AddEquiv.ofBijective (zmultiplesHom _ _) hb).symm⟩

/-- Where the sphere and the disc generate, the second homology of `P` is that of a sphere: it is
infinite cyclic. -/
theorem nonempty_sphere_equiv_int {M : Type*} [TopologicalSpace M] {X P L : Set M} {hP : P ⊆ X}
    {hL : L ⊆ X} (h : IsGeneratedBySphereAndDisc X P L hP hL) :
    Nonempty (relativeHomology ℤ P ∅ (Set.empty_subset P) 2 ≃+ ℤ) := by
  obtain ⟨e, g, b, hg, he, -, -⟩ := h
  refine ⟨(AddEquiv.ofBijective (zmultiplesHom _ g) ⟨fun k l hkl => ?_, hg⟩).symm⟩
  have h := congrArg (fun z => e ((relativeHomology.map ℤ (ContinuousMap.id M) (Set.empty_subset P)
    hL hP (Set.mapsTo_empty _ _) 2).hom z)) hkl
  simpa [map_zsmul, he] using h

end Homology

/-- The standard solid torus `(t, v) ↦ (e^{it}, v)` in `ℂ × ℂ`. -/
theorem standard_isProperSolidTorus :
    IsProperSolidTorus fun x : ℝ × ℂ => (Complex.exp (x.1 * Complex.I), x.2) := by
  have hd : ∀ x : ℝ × ℂ, HasFDerivAt (fun x : ℝ × ℂ => (Complex.exp (x.1 * Complex.I), x.2))
      (((Complex.exp (x.1 * Complex.I)) • ((Complex.ofRealCLM.comp
        (ContinuousLinearMap.fst ℝ ℝ ℂ)).smulRight Complex.I)).prod
          (ContinuousLinearMap.snd ℝ ℝ ℂ)) x := fun x => by
    have h1 := (((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)).hasFDerivAt
      (x := x)).mul_const Complex.I).cexp
    refine (h1.prodMk (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt).congr_fderiv ?_
    ext y <;> simp [mul_comm]
  refine ⟨?_, fun t v => ?_, fun x => ?_, fun x y h => ?_, fun r => ?_⟩
  · exact (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)).prodMk contDiff_snd
  · simp [add_mul, Complex.exp_add, mul_assoc]
    exact (congrArg Complex.exp (by ring)).trans Complex.exp_two_pi_mul_I
  · rw [(hd x).fderiv, injective_iff_map_eq_zero]
    intro u hu
    simp [Prod.ext_iff, Complex.exp_ne_zero, Complex.I_ne_zero] at hu
    exact Prod.ext hu.1 hu.2
  · simp [Prod.ext_iff] at h
    refine ⟨h.2, ?_⟩
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h.1
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this
    linarith
  · refine ((Metric.isBounded_Icc (0 : ℝ) (2 * π)).prod
      (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := r))).subset ?_
    rintro x ⟨hx, hn⟩
    exact ⟨hx, by simpa using (norm_snd_le _).trans hn⟩

/-- Exact with a primitive of least period `2π`: the form `cos t dt`. -/
theorem cos_isExactPullback :
    IsExactPullback (fun x : ℝ × ℂ => ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℂ) ℝ
      (0 : Fin 1) (cos x.1 • ContinuousLinearMap.fst ℝ ℝ ℂ)) id := by
  refine ⟨fun x => sin x.1, fun t v => sin_add_two_pi t, ?_, fun x u => ?_⟩
  · exact differentiable_fst.sin
  · rw [(hasFDerivAt_fst.sin).fderiv]
    simp

/-- Moved back, the conormal of the great circle is the cone torus. -/
theorem shifted_zero_moved (θ φ s : ℝ) :
    liouvilleFlow (-s) (shifted 0 (θ, Complex.exp (s + φ * Complex.I))) = coneTorus (θ, φ) :=
  sub_eq_zero.1 (by rw [shifted_deviation]; simp)

/-- The conormal with `2 |v|` added to a coordinate of the covector: moved back it is the cone
torus pushed to radii other than one. -/
def offset (x : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  (greatCircle x.1, (x.2.re + 2 * ‖x.2‖) • EuclideanSpace.single 2 1 +
    x.2.im • EuclideanSpace.single 3 1)

/-- Moved back, the offset conormal is the cone torus translated by twice a unit covector. -/
theorem offset_moved (θ φ s : ℝ) :
    liouvilleFlow (-s) (offset (θ, Complex.exp (s + φ * Complex.I))) =
      coneTorus (θ, φ) + (0, (2 : ℝ) • EuclideanSpace.single 2 1) := by
  have hs : exp (-s) * exp s = 1 := by rw [← exp_add]; simp
  refine Prod.ext ?_ ?_
  · simp [liouvilleFlow, offset, coneTorus]
  · ext k
    fin_cases k <;>
      simp [liouvilleFlow, offset, coneTorus, Complex.exp_re, Complex.exp_im, Complex.norm_exp]
    · linear_combination (cos φ + 2) * hs
    · linear_combination sin φ * hs

/-- A torus whose covectors point into half of the normal plane is not asymptotic to the cone. -/
theorem offset_not_isAsymptoticToCone :
    ¬ IsAsymptoticToCone (unitConormal greatCircle) offset := by
  intro h
  have h1 := subset_of_moved_mem (S := {a | 0 ≤ a.2 2}) h
    (isClosed_le continuous_const (by fun_prop)) 0 (fun x _ s _ => ?_)
    (range_coneTorus ▸ Set.mem_range_self (0, π) : coneTorus (0, π) ∈ unitConormal greatCircle)
  · simp [coneTorus] at h1
    linarith
  · have h2 : 0 ≤ x.2.re + 2 * ‖x.2‖ := by
      linarith [Complex.abs_re_le_norm x.2, neg_abs_le x.2.re, norm_nonneg x.2]
    simpa [offset, liouvilleFlow] using mul_nonneg (exp_nonneg (-s)) h2

/-- The cone over the unit conormal is asymptotic to that torus only, not to all unit covectors. -/
theorem shifted_not_isAsymptoticToCone_cosphere :
    ¬ IsAsymptoticToCone {a | a ∈ cotangentSphere ∧ ‖a.2‖ = 1} (shifted 0) := by
  intro h
  have h1 := subset_of_moved_mem (S := {a | a.2 1 = 0}) h
    (isClosed_eq (by fun_prop) continuous_const) 0
    (fun x _ s _ => by simp [shifted, liouvilleFlow])
    (show ((EuclideanSpace.single 0 1, EuclideanSpace.single 1 1) :
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ∈
        {a | a ∈ cotangentSphere ∧ ‖a.2‖ = 1} from
      ⟨⟨by simp, by simp [EuclideanSpace.inner_single_left]⟩, by simp⟩)
  simp at h1

/-- Half of the conormal, over one ray of the normal plane only, is not asymptotic to the cone. -/
theorem ray_not_isAsymptoticToCone :
    ¬ IsAsymptoticToCone (unitConormal greatCircle)
      (fun x => shifted 0 (x.1, (‖x.2‖ : ℂ))) := by
  intro h
  have h1 := subset_of_moved_mem (S := {a | 0 ≤ a.2 2}) h
    (isClosed_le continuous_const (by fun_prop)) 0
    (fun x _ s _ => by
      simpa [shifted, liouvilleFlow] using mul_nonneg (exp_nonneg (-s)) (norm_nonneg x.2))
    (range_coneTorus ▸ Set.mem_range_self (0, π) : coneTorus (0, π) ∈ unitConormal greatCircle)
  simp [coneTorus] at h1
  linarith

/-- The conormal moved off `T^*S³` along the normal of the sphere. -/
def lifted (x : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  shifted 0 x + (0, greatCircle x.1)

/-- A torus leaving `T^*S³` arbitrarily far out is not asymptotic to the cone, although moved back
it approaches it. -/
theorem lifted_not_isAsymptoticToCone :
    ¬ IsAsymptoticToCone (unitConormal greatCircle) lifted := by
  rintro ⟨j, hends, R, -, hj, -⟩
  obtain ⟨r', hij, -⟩ := hends R
  obtain ⟨y, hy, hye⟩ := hij ⟨(0, ((|r'| + 1 : ℝ) : ℂ)), by
    rw [Set.mem_ofPred_eq, Complex.norm_real, norm_of_nonneg (by positivity)]
    linarith [le_abs_self r'], rfl⟩
  have h' := (hj y hy).1.2
  rw [hye] at h'
  simp [lifted, shifted, greatCircle, inner_add_right, inner_smul_right,
    EuclideanSpace.inner_single_left] at h'

/-- The predicate only reads the map far out. -/
theorem isAsymptoticToCone_congr {Λ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
    {G G' : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {R₀ : ℝ}
    (hG : ∀ x : ℝ × ℂ, R₀ < ‖x.2‖ → G x = G' x) (h : IsAsymptoticToCone Λ G) :
    IsAsymptoticToCone Λ G' := by
  obtain ⟨j, hends, hj⟩ := h
  refine ⟨j, fun r => ?_, hj⟩
  obtain ⟨a, ha, -⟩ := hends r
  obtain ⟨b, -, hb⟩ := hends (max r R₀)
  refine ⟨max (max a b) R₀, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ha ⟨x, ((le_max_left a b).trans (le_max_left _ R₀)).trans_lt hx,
      hG x ((le_max_right _ _).trans_lt hx)⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hye⟩ := hb ⟨x, ((le_max_right a b).trans (le_max_left _ R₀)).trans_lt hx, rfl⟩
    exact ⟨y, (le_max_left r R₀).trans_lt hy,
      (hG y ((le_max_right r R₀).trans_lt hy)).symm.trans hye⟩

/-- Far out on the end of an asymptotic torus the covectors are long. -/
theorem exists_forall_lt_norm_snd
    {Λ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
    {i : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (h : IsAsymptoticToCone Λ i) (M : ℝ) :
    ∃ r : ℝ, ∀ x : ℝ × ℂ, r < ‖x.2‖ → M < ‖(i x).2‖ := by
  obtain ⟨j, hends, R, hR, -, -, -, δ, Z, hδ, -, -, -, -, hZU, -, -, hb⟩ := h
  obtain ⟨C, hC⟩ := hb 0
  have hdec : Filter.Tendsto (fun s : ℝ => |C| * exp (-δ * s)) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul |C|)
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.1 ((hdec.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and
    (tendsto_exp_atTop.eventually_gt_atTop (max R (2 * M))))
  obtain ⟨r', hij, -⟩ := hends (exp S)
  refine ⟨r', fun x hx => ?_⟩
  obtain ⟨y, hy, hye⟩ := hij ⟨x, hx, rfl⟩
  have hy0 : 0 < ‖y.2‖ := (exp_pos S).trans hy
  have hyeq : Complex.exp (log ‖y.2‖ + Complex.arg y.2 * Complex.I) = y.2 := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, exp_log hy0]
    exact Complex.norm_mul_exp_arg_mul_I y.2
  have hlog : S ≤ log ‖y.2‖ := by rw [le_log_iff_exp_le hy0]; exact (Set.mem_ofPred_eq ▸ hy).le
  obtain ⟨hsmall, hbig⟩ := hS _ hlog
  rw [exp_log hy0] at hbig
  have h1 := (norm_iteratedFDeriv_zero (𝕜 := ℝ)).symm.le.trans
    (hC y.1 (Complex.arg y.2) (log ‖y.2‖)
      (by rw [exp_log hy0]; exact (le_max_left _ _).trans_lt hbig))
  simp only [hyeq, hye] at h1
  have h2 := (norm_snd_le _).trans h1
  rw [Prod.snd_sub] at h2
  have h3 := norm_sub_norm_le (Z (y.1, Complex.arg y.2)).2
    (liouvilleFlow (-log ‖y.2‖) (i x)).2
  rw [norm_sub_rev, (hZU _).2] at h3
  simp only [liouvilleFlow, norm_smul, exp_neg, exp_log hy0, norm_inv, norm_norm] at h2 h3
  have h4 : 1 / 2 < ‖y.2‖⁻¹ * ‖(i x).2‖ := by
    have := mul_le_mul_of_nonneg_right (le_abs_self C) (exp_nonneg (-δ * log ‖y.2‖))
    linarith
  rw [lt_inv_mul_iff₀ hy0] at h4
  linarith [le_max_right R (2 * M)]

/-- A torus that keeps coming back to the unit covectors is not asymptotic to the cone, although
its image contains the whole end of the conormal. -/
theorem oscillating_not_isAsymptoticToCone :
    ¬ IsAsymptoticToCone (unitConormal greatCircle)
      (fun x => shifted 0 (x.1, ((1 + ‖x.2‖ * (1 + sin ‖x.2‖)) / ‖x.2‖ : ℝ) * x.2)) := by
  intro h
  obtain ⟨r, hr⟩ := exists_forall_lt_norm_snd h 1
  obtain ⟨n, hn⟩ := exists_nat_ge |r|
  have hp := two_le_pi
  set ρ := 3 * π / 2 + n * (2 * π) with hρ_def
  have hρ : 0 < ρ := by positivity
  have hnρ : (n : ℝ) < ρ := by
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hs : sin ρ = -1 := by
    rw [hρ_def, sin_add_nat_mul_two_pi, show 3 * π / 2 = π + π / 2 by ring, sin_add]
    simp
  have hv : ‖((ρ : ℝ) : ℂ)‖ = ρ := by rw [Complex.norm_real, norm_of_nonneg hρ.le]
  have h1 := hr (0, (ρ : ℂ)) (by rw [hv]; linarith [le_abs_self r])
  simp only [hv, hs] at h1
  have hc : ((1 + ρ * (1 + -1)) / ρ : ℝ) * (ρ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    field_simp
    ring
  rw [hc] at h1
  simp [shifted] at h1

/-- The conormal with an isolated point added to its end is not asymptotic to the cone. -/
theorem cut_not_isAsymptoticToCone :
    ¬ IsAsymptoticToCone (unitConormal greatCircle)
      (fun x => if x.1 < 0 then 0 else shifted 0 x) := by
  rintro ⟨j, hends, R, -, hj, -⟩
  obtain ⟨r', hij, -⟩ := hends R
  obtain ⟨y, hy, hye⟩ := hij ⟨(-1, ((|r'| + 1 : ℝ) : ℂ)), by
    rw [Set.mem_ofPred_eq, Complex.norm_real, norm_of_nonneg (by positivity)]
    linarith [le_abs_self r'], rfl⟩
  have h := (hj y hy).2
  rw [hye] at h
  simp at h

/-- A helicoidal shift of the conormal, whose end has infinitely many sheets, is not asymptotic to
the cone. -/
theorem helix_not_isAsymptoticToCone :
    ¬ IsAsymptoticToCone (unitConormal greatCircle) (fun x => shifted (sigmoid x.1) x) := by
  intro h
  obtain ⟨j, hends, hj⟩ := h
  have hr₂ : ∀ M, ∃ r, ∀ y : ℝ × ℂ, r < ‖y.2‖ → M < ‖(j y).2‖ := fun M =>
    exists_forall_lt_norm_snd ⟨j, fun r => ⟨r, subset_rfl, subset_rfl⟩, hj⟩ M
  obtain ⟨R, -, -, hjper, hjc, -⟩ := hj
  obtain ⟨d, -, hd⟩ := hends 0
  set R' := max R d + 1 with hR'
  obtain ⟨r₁, hr₁, -⟩ := hends R'
  set ρ := |r₁| + 1 with hρ
  obtain ⟨S, hS⟩ := hr₂ (2 + ρ)
  set K : Set (ℝ × ℂ) := Set.Icc 0 (2 * π) ×ˢ
    (Metric.closedBall (0 : ℂ) S ∩ {v : ℂ | R' ≤ ‖v‖}) with hK
  have hsub : K ⊆ {x | R < ‖x.2‖} := fun y hy => by
    have := hy.2.2
    simp only [Set.mem_ofPred_eq] at this ⊢
    linarith [le_max_left R d]
  set f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
    fun a => a.2 1 * a.1 0 - a.2 0 * a.1 1 with hf
  have hcont : ContinuousOn (fun y => f (j y)) K :=
    (show Continuous f by fun_prop).comp_continuousOn (hjc.continuousOn.mono hsub)
  have hfi : ∀ x : ℝ × ℂ, f (shifted (sigmoid x.1) x) = sigmoid x.1 := fun x => by
    simp [hf, shifted, greatCircle]
    linear_combination sigmoid x.1 * sin_sq_add_cos_sq x.1
  have key : ∀ t : ℝ, ∃ y ∈ K, f (j y) = sigmoid t := fun t => by
    obtain ⟨y, hy, hye⟩ := hr₁ ⟨(t, (ρ : ℂ)), by
      rw [Set.mem_ofPred_eq, Complex.norm_real, norm_of_nonneg (by positivity)]
      linarith [le_abs_self r₁], rfl⟩
    have hy' : R < ‖y.2‖ := by
      have h1 : R' < ‖y.2‖ := hy
      linarith [le_max_left R d]
    refine ⟨(toIcoMod two_pi_pos 0 y.1, y.2), ⟨Set.Ico_subset_Icc_self
      (by simpa using toIcoMod_mem_Ico two_pi_pos 0 y.1), ?_, (show R' < ‖y.2‖ from hy).le⟩, ?_⟩
    · rw [mem_closedBall_zero_iff]
      by_contra hlt
      have hb := hS y (not_le.1 hlt)
      rw [hye] at hb
      have hle : ‖(shifted (sigmoid t) (t, (ρ : ℂ))).2‖ ≤ 2 + ρ := by
        have h0 : 0 ≤ ρ := by positivity
        simp [shifted]
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
        · simp [norm_smul]
          nlinarith [abs_sin_le_one t, abs_cos_le_one t, sigmoid_nonneg t, sigmoid_le_one t,
            abs_of_nonneg (sigmoid_nonneg t), abs_nonneg (sin t), abs_nonneg (cos t)]
        · simp [norm_smul, abs_of_nonneg h0]
      linarith
    · have hper : Function.Periodic (fun a => j (a, y.2)) (2 * π) := fun a => hjper a y.2 hy'
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, hper.sub_int_mul_eq, hye]
      exact hfi _
  have hKc : IsCompact K := isCompact_Icc.prod
    ((isCompact_closedBall 0 S).inter_right (isClosed_le continuous_const continuous_norm))
  obtain ⟨y, hy, hy1⟩ : (1 : ℝ) ∈ (fun y => f (j y)) '' K :=
    (hKc.image_of_continuousOn hcont).isClosed.mem_of_tendsto tendsto_sigmoid_atTop
      (Filter.Eventually.of_forall fun t => by
        obtain ⟨y, hy, hye⟩ := key t
        exact ⟨y, hy, hye⟩)
  obtain ⟨x, -, hx⟩ := hd ⟨y, show d < ‖y.2‖ by
    have h1 : R' ≤ ‖y.2‖ := hy.2.2
    linarith [le_max_right R d], rfl⟩
  simp only [← hx, hfi] at hy1
  exact (sigmoid_lt_one _).ne hy1

/-- The function `e^s u` cannot be the sine of `e^{2s} w` for all large `s` when `u` tends to `0`
and `w` to `1`, both with derivatives that tend to `0`. -/
theorem not_eventually_eq_sin {u w u' w' : ℝ → ℝ} (hu : ∀ᶠ s in Filter.atTop, HasDerivAt u (u' s) s)
    (hw : ∀ᶠ s in Filter.atTop, HasDerivAt w (w' s) s) (hu₀ : Filter.Tendsto u Filter.atTop (𝓝 0))
    (hu' : Filter.Tendsto u' Filter.atTop (𝓝 0)) (hw₁ : Filter.Tendsto w Filter.atTop (𝓝 1))
    (hw' : Filter.Tendsto w' Filter.atTop (𝓝 0)) :
    ¬ ∀ᶠ s in Filter.atTop, exp s * u s = sin (exp s ^ 2 * w s) := by
  intro h
  have hcos : Filter.Tendsto (fun s => cos (exp s ^ 2 * w s)) Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun s => exp (-s) * (u s + u' s) / (2 * w s + w' s)) Filter.atTop
        (𝓝 (0 * (0 + 0) / (2 * 1 + 0))) :=
      ((tendsto_exp_neg_atTop_nhds_zero).mul (hu₀.add hu')).div ((hw₁.const_mul 2).add hw')
        (by norm_num)
    rw [zero_mul, zero_div] at h1
    refine h1.congr' ?_
    obtain ⟨S, hS⟩ := Filter.eventually_atTop.1 h
    filter_upwards [hu, hw, Filter.eventually_gt_atTop S, ((hw₁.const_mul 2).add hw').eventually_ne
      (show (2 * 1 + 0 : ℝ) ≠ 0 by norm_num)] with s hu hw hs hne
    have e1 := (Real.hasDerivAt_exp s).mul hu
    have e2 := ((((Real.hasDerivAt_exp s).pow 2).mul hw).sin).congr_of_eventuallyEq
      ((lt_mem_nhds hs).mono fun t ht => hS t ht.le)
    have e3 := e1.unique e2
    rw [Pi.mul_apply, Pi.pow_apply] at e3
    have hE := exp_ne_zero s
    rw [div_eq_iff (by simpa using hne), exp_neg, inv_mul_eq_iff_eq_mul₀ hE]
    refine mul_left_cancel₀ hE ?_
    linear_combination e3
  have hfreq : ∃ᶠ s in Filter.atTop, cos (exp s ^ 2 * w s) = 1 := by
    obtain ⟨S, hS⟩ := Filter.eventually_atTop.1 hw
    refine Filter.frequently_atTop.2 fun a => ?_
    have hc : ContinuousOn (fun s => exp s ^ 2 * w s) (Set.Ici (max a S)) :=
      (continuous_exp.pow 2).continuousOn.mul fun s hs =>
        (hS s ((le_max_right a S).trans hs)).continuousAt.continuousWithinAt
    obtain ⟨n, hn⟩ := exists_nat_ge (exp (max a S) ^ 2 * w (max a S))
    obtain ⟨b, hb, hb'⟩ := intermediate_value_Ici hc (((Filter.tendsto_pow_atTop two_ne_zero).comp
      tendsto_exp_atTop).atTop_mul_pos one_pos hw₁) (show (n * (2 * π) : ℝ) ∈ _ from
        hn.trans (le_mul_of_one_le_right n.cast_nonneg (by linarith [two_le_pi])))
    exact ⟨b, (le_max_left a S).trans hb, by simp [hb']⟩
  obtain ⟨s, hs, hs'⟩ := (hfreq.and_eventually (hcos.eventually (gt_mem_nhds one_pos))).exists
  exact hs'.ne hs

/-- The conormal of the great circle with the ripples `sin (|v|²)` along the circle: moved back it
approaches the cone, but its tangent spaces do not.  So it is not asymptotic to the cone. -/
theorem rippled_not_isAsymptoticToCone :
    ¬ IsAsymptoticToCone (unitConormal greatCircle) (fun x => shifted (sin (‖x.2‖ ^ 2)) x) := by
  rintro ⟨j, hends, R, hR, -, -, hjc, δ, Z, hδ, hZc, -, -, -, -, -, hrange, hb⟩
  obtain ⟨C₀, h0⟩ := hb 0
  obtain ⟨C₁, h1⟩ := hb 1
  obtain ⟨r, -, hji⟩ := hends 0
  obtain ⟨p, hp⟩ : Z (0, 0) ∈ Set.range coneTorus :=
    range_coneTorus ▸ hrange ▸ Set.mem_range_self _
  have hlim (C : ℝ) : Filter.Tendsto (fun s => C * exp (-δ * s)) Filter.atTop (𝓝 0) := by
    simpa using ((tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C)
  have hev := tendsto_exp_atTop.eventually_gt_atTop (max R r)
  set F : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := fun x =>
    liouvilleFlow (-x.2.2) (j (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I))) - Z (x.1, x.2.1)
    with hF
  -- the end along one ray, moved back, and its velocity
  set D : ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := fun s =>
    F (0, 0, s) + Z (0, 0) with hD
  set D' : ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := fun s =>
    fderiv ℝ F (0, 0, s) (0, 0, 1) with hD'
  have hDj (s : ℝ) : D s = liouvilleFlow (-s) (j (0, (exp s : ℂ))) := by
    simp [hD, hF]
  have hDd : ∀ᶠ s in Filter.atTop, HasDerivAt D (D' s) s := by
    filter_upwards [hev] with s hs
    have hjs : DifferentiableAt ℝ j (0, Complex.exp (s + (0 : ℝ) * Complex.I)) :=
      (hjc.contDiffAt ((isOpen_lt continuous_const continuous_snd.norm).mem_nhds
        (by simpa [Complex.norm_exp] using (le_max_left R r).trans_lt hs))).differentiableAt
          (by simp)
    have hc : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℝ =>
        j (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I))) (0, 0, s) :=
      DifferentiableAt.comp (g := j) _ hjs (by fun_prop)
    have hZd : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℝ => Z (x.1, x.2.1)) (0, 0, s) :=
      DifferentiableAt.comp (g := Z) _ (hZc.differentiable (by simp) _) (by fun_prop)
    have he : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℝ => exp (-x.2.2)) (0, 0, s) := by fun_prop
    have hFd : DifferentiableAt ℝ F (0, 0, s) := (hc.fst.prodMk (he.fun_smul hc.snd)).fun_sub hZd
    exact (hFd.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s (0 : ℝ)).prodMk
      ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s)))).add_const _
  have hDl : Filter.Tendsto D Filter.atTop (𝓝 (coneTorus p)) := by
    have h2 : Filter.Tendsto (fun s => F (0, 0, s)) Filter.atTop (𝓝 0) :=
      squeeze_zero_norm' (hev.mono fun s hs => by
        simpa [norm_iteratedFDeriv_zero] using h0 0 0 s ((le_max_left R r).trans_lt hs)) (hlim C₀)
    simpa [hp] using h2.add_const (Z (0, 0))
  have hDl' : Filter.Tendsto D' Filter.atTop (𝓝 0) :=
    squeeze_zero_norm' (hev.mono fun s hs => by
      have h2 := h1 0 0 s ((le_max_left R r).trans_lt hs)
      rw [norm_iteratedFDeriv_one] at h2
      simpa using ContinuousLinearMap.le_of_opNorm_le _ h2 (0, 0, 1)) (hlim C₁)
  have key {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ} (hf : ContDiff ℝ ∞ f) :
      (∀ᶠ s in Filter.atTop, HasDerivAt (f ∘ D) (fderiv ℝ f (D s) (D' s)) s) ∧
        Filter.Tendsto (f ∘ D) Filter.atTop (𝓝 (f (coneTorus p))) ∧
        Filter.Tendsto (fun s => fderiv ℝ f (D s) (D' s)) Filter.atTop (𝓝 0) :=
    ⟨hDd.mono fun s hs => (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hs,
      (hf.continuous.tendsto _).comp hDl, by
        simpa [Function.comp_def] using
          ((((hf.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd).tendsto
            (coneTorus p, 0)).comp (hDl.prodMk_nhds hDl')⟩
  obtain ⟨u1, u2, u3⟩ := key (f := fun a => a.2 1 * a.1 0 - a.2 0 * a.1 1) (by fun_prop)
  obtain ⟨w1, w2, w3⟩ := key (f := fun a => a.2 2 ^ 2 + a.2 3 ^ 2) (by fun_prop)
  refine not_eventually_eq_sin u1 w1 (by simpa [coneTorus] using u2) u3
    (by simpa [coneTorus] using w2) w3 (hev.mono fun s hs => ?_)
  obtain ⟨x, -, hx⟩ := hji ⟨(0, (exp s : ℂ)), by
    simpa [Complex.norm_exp] using (le_max_right R r).trans_lt hs, rfl⟩
  have hs : exp s * exp (-s) = 1 := by rw [← exp_add]; simp
  have e1 (k : Fin 4) : exp s * (D s).2 k = (shifted (sin (‖x.2‖ ^ 2)) x).2 k := by
    rw [hDj, ← hx]
    simp only [liouvilleFlow, PiLp.smul_apply, smul_eq_mul]
    linear_combination ((shifted (sin (‖x.2‖ ^ 2)) x).2 k) * hs
  have e2 (k : Fin 4) : (D s).1 k = (shifted (sin (‖x.2‖ ^ 2)) x).1 k := by
    rw [hDj, ← hx]
    rfl
  have e3 : exp s ^ 2 * ((D s).2 2 ^ 2 + (D s).2 3 ^ 2) = ‖x.2‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h2 := e1 2
    have h3 := e1 3
    simp [shifted] at h2 h3
    rw [← h2, ← h3]
    ring
  simp only [Function.comp_apply]
  rw [e3, mul_sub, ← mul_assoc, ← mul_assoc, e1, e1, e2, e2]
  simp [shifted, greatCircle]
  linear_combination sin (‖x.2‖ ^ 2) * sin_sq_add_cos_sq x.1

/-- The conormal of the great circle, shifted where `|v|` is rational: moved back it approaches the
cone, but its end is no submanifold.  So it is not asymptotic to the cone. -/
theorem scattered_not_isAsymptoticToCone :
    ¬ IsAsymptoticToCone (unitConormal greatCircle)
      (fun x => shifted ((Set.range ((↑) : ℚ → ℝ)).indicator 1 ‖x.2‖) x) := by
  rintro ⟨j, hends, R, hR, -, -, hjc, -⟩
  obtain ⟨r, -, hr⟩ := hends 0
  have hn : ∀ s : ℝ, 0 < s → ‖((0, (s : ℂ)) : ℝ × ℂ).2‖ = s := fun s hs => by
    rw [Complex.norm_real, norm_of_nonneg hs.le]
  -- the radius and the shift, read on the end of `j`
  let N : ℝ → ℝ := fun s => √((j (0, (s : ℂ))).2 2 ^ 2 + (j (0, (s : ℂ))).2 3 ^ 2)
  let A : ℝ → ℝ := fun s => (j (0, (s : ℂ))).2 1 * (j (0, (s : ℂ))).1 0 -
    (j (0, (s : ℂ))).2 0 * (j (0, (s : ℂ))).1 1
  have hval : ∀ (x : ℝ × ℂ) (s : ℝ),
      shifted ((Set.range ((↑) : ℚ → ℝ)).indicator 1 ‖x.2‖) x = j (0, (s : ℂ)) →
      N s = ‖x.2‖ ∧ A s = (Set.range ((↑) : ℚ → ℝ)).indicator 1 (N s) := fun x s h => by
    have hN : N s = ‖x.2‖ := by
      simp only [N, ← h]
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [shifted, sq]
    refine ⟨hN, ?_⟩
    rw [hN]
    simp only [A, ← h]
    simp [shifted, greatCircle]
    linear_combination ((Set.range ((↑) : ℚ → ℝ)).indicator 1 ‖x.2‖) * cos_sq_add_sin_sq x.1
  have hA : ∀ s ∈ Set.Ioi (max R r), A s = (Set.range ((↑) : ℚ → ℝ)).indicator 1 (N s) :=
    fun s hs => by
      have h1 := max_lt_iff.1 (Set.mem_Ioi.1 hs)
      obtain ⟨x, -, hx⟩ := hr ⟨(0, (s : ℂ)), by
        rw [Set.mem_ofPred, hn s (hR.trans h1.1)]; exact h1.2, rfl⟩
      exact (hval x s hx).2
  have hj : ContinuousOn (fun s : ℝ => j (0, (s : ℂ))) (Set.Ioi (max R r)) :=
    hjc.continuousOn.comp (by fun_prop) fun s hs => by
      have h1 := max_lt_iff.1 (Set.mem_Ioi.1 hs)
      rw [Set.mem_ofPred, hn s (hR.trans h1.1)]
      exact h1.1
  have hp (k : Fin 4) : Continuous fun a : EuclideanSpace ℝ (Fin 4) => a k :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous
  have h₁ (k : Fin 4) := (hp k).comp_continuousOn (continuous_fst.comp_continuousOn hj)
  have h₂ (k : Fin 4) := (hp k).comp_continuousOn (continuous_snd.comp_continuousOn hj)
  have hNc : ContinuousOn N (Set.Ioi (max R r)) := (((h₂ 2).pow 2).add ((h₂ 3).pow 2)).sqrt
  have hAc : ContinuousOn A (Set.Ioi (max R r)) :=
    ((h₂ 1).mul (h₁ 0)).sub ((h₂ 0).mul (h₁ 1))
  have hbig : ∀ M, ∃ s ∈ Set.Ioi (max R r), M < N s := fun M => by
    obtain ⟨r', -, hr'⟩ := hends M
    have h0 : 0 < max (max R r) r' + 1 := by
      linarith [hR.trans_le ((le_max_left R r).trans (le_max_left _ r'))]
    obtain ⟨x, hx, hxs⟩ := hr' ⟨(0, ((max (max R r) r' + 1 : ℝ) : ℂ)), by
      rw [Set.mem_ofPred, hn _ h0]; linarith [le_max_right (max R r) r'], rfl⟩
    refine ⟨max (max R r) r' + 1, Set.mem_Ioi.2 (by linarith [le_max_left (max R r) r']), ?_⟩
    rw [(hval x _ hxs).1]
    exact hx
  obtain ⟨a, ha, -⟩ := hbig 0
  obtain ⟨b, hb, hab⟩ := hbig (N a)
  obtain ⟨p, hpi, hp1, hp2⟩ := exists_irrational_btwn hab
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab
  obtain ⟨s, hs, hsp⟩ := isPreconnected_Ioi.intermediate_value ha hb hNc ⟨hp1.le, hp2.le⟩
  obtain ⟨t, ht, htq⟩ := isPreconnected_Ioi.intermediate_value ha hb hNc ⟨hq1.le, hq2.le⟩
  have h0 : A s = 0 := by rw [hA s hs, hsp]; exact Set.indicator_of_notMem hpi _
  have h1 : A t = 1 := by rw [hA t ht, htq]; exact Set.indicator_of_mem (Set.mem_range_self q) _
  obtain ⟨u, hu, hu2⟩ := isPreconnected_Ioi.intermediate_value hs ht hAc
    (show (1 / 2 : ℝ) ∈ Set.Icc (A s) (A t) by rw [h0, h1]; norm_num)
  rw [hA u hu] at hu2
  rcases Set.indicator_eq_zero_or_self (Set.range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ) (N u) with h | h <;>
    norm_num [h] at hu2

/-- Asymptotic in the resolved conifold is asymptotic in `T^*S³ ∖ S³` read by the inverse of the
transition, for a torus with end in `X ∖ P`. -/
theorem isAsymptoticToConeInConifold_iff
    (Λ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)))
    (i : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    IsAsymptoticToConeInConifold Λ i ↔ IsAsymptoticToCone Λ (conifoldInverse ∘ i) ∧
      ∃ R, ∀ x : ℝ × ℂ, R < ‖x.2‖ → i x ∈ resolvedConifold \ zeroSection := by
  refine ⟨fun ⟨G, hG, R₁, hi⟩ => ?_, fun ⟨h, R, hm⟩ =>
    ⟨_, h, R, fun x hx => (conifoldMap_conifoldInverse (hm x hx)).2.2⟩⟩
  obtain ⟨R, hmem⟩ : ∃ R, ∀ x : ℝ × ℂ, R < ‖x.2‖ → G x ∈ cotangentSphere ∧ (G x).2 ≠ 0 := by
    obtain ⟨j, hends, R₀, -, hj, -⟩ := id hG
    obtain ⟨R, hR, -⟩ := hends R₀
    exact ⟨R, fun x hx => by obtain ⟨y, hy, hye⟩ := hR ⟨x, hx, rfl⟩; exact hye ▸ hj y hy⟩
  refine ⟨isAsymptoticToCone_congr (R₀ := max R R₁) (fun x hx => ?_) hG, max R R₁, fun x hx => ?_⟩
  · have h' := hmem x ((le_max_left _ _).trans_lt hx)
    rw [Function.comp_apply, ← hi x ((le_max_right _ _).trans_lt hx),
      conifoldInverse_conifoldMap h'.1 h'.2]
  · have h' := hmem x ((le_max_left _ _).trans_lt hx)
    rw [← hi x ((le_max_right _ _).trans_lt hx)]
    exact conifoldMap_mem h'.1 h'.2

/-- The transition carries the conormal and its shifts to tori asymptotic in the resolved
conifold: an example. -/
theorem shifted_isAsymptoticToConeInConifold (c : ℝ) :
    IsAsymptoticToConeInConifold (unitConormal greatCircle) (conifoldMap ∘ shifted c) :=
  ⟨_, shifted_isAsymptoticToCone c, 0, fun _ _ => rfl⟩

/-- Only the matrices of the transition are not enough: the end lies in the resolved conifold. -/
theorem offLine_not_isAsymptoticToConeInConifold :
    ¬ IsAsymptoticToConeInConifold (unitConormal greatCircle)
      (fun x => (fun _ => 2, (conifoldMap (shifted 0 x)).2)) := by
  intro h
  obtain ⟨-, R, hR⟩ := (isAsymptoticToConeInConifold_iff _ _).1 h
  have h1 := (hR (0, ((|R| + 1 : ℝ) : ℂ)) (by
    rw [Complex.norm_real, norm_of_nonneg (by positivity)]
    linarith [le_abs_self R])).1.1
  norm_num [dotProduct] at h1

/-- What the torus does over a bounded set of `v` does not matter. -/
theorem cutConormal_isAsymptoticToConeInConifold (a : ℝ) :
    IsAsymptoticToConeInConifold (unitConormal greatCircle)
      (fun x => if ‖x.2‖ ≤ a then (fun _ => 2, 0) else conifoldMap (shifted 0 x)) :=
  ⟨_, shifted_isAsymptoticToCone 0, a, fun _ hx => (if_neg hx.not_ge).symm⟩

/-- A bounded end does not approach a cone. -/
theorem const_not_isAsymptoticToConeInConifold
    (Λ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)))
    (c : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    ¬ IsAsymptoticToConeInConifold Λ fun _ => c := by
  intro h
  obtain ⟨r, hr⟩ := exists_forall_lt_norm_snd
    ((isAsymptoticToConeInConifold_iff _ _).1 h).1 ‖(conifoldInverse c).2‖
  have := hr (0, ((|r| + 1 : ℝ) : ℂ)) (by
    rw [Complex.norm_real, norm_of_nonneg (by positivity)]
    linarith [le_abs_self r])
  simp at this

/-- The conormal parametrised by `2 v` is asymptotic in the resolved conifold as well. -/
theorem doubled_isAsymptoticToConeInConifold :
    IsAsymptoticToConeInConifold (unitConormal greatCircle)
      (fun x => conifoldMap (shifted 0 (x.1, 2 * x.2))) :=
  ⟨_, doubled_isAsymptoticToCone, 0, fun _ _ => rfl⟩

/-- A torus of covectors along the circle and across it. -/
def tilted (x : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  (greatCircle x.1, x.2.re • (-sin x.1 • EuclideanSpace.single 0 1 + cos x.1 •
      EuclideanSpace.single 1 1) +
    x.2.im • EuclideanSpace.single 2 1)

/-- A cone over a torus that is not Legendrian is not asymptotically Legendrian: a Legendrian
parametrisation of that torus would stay over one point of the circle. -/
theorem tilted_not_isAsymptoticToCone :
    ¬ IsAsymptoticToCone
      (Set.range fun p : ℝ × ℝ => tilted (p.1, Complex.exp (p.2 * Complex.I))) tilted := by
  rintro ⟨j, -, R, -, -, -, -, δ, Z, -, hc, -, himm, -, -, hleg, hrange, -⟩
  have hZ : ∀ p, ∃ t u, Z p = tilted (t, Complex.exp ((u : ℝ) * Complex.I)) := fun p => by
    obtain ⟨⟨t, u⟩, h⟩ := (hrange ▸ Set.mem_range_self p :
      Z p ∈ Set.range fun p : ℝ × ℝ => tilted (p.1, Complex.exp (p.2 * Complex.I)))
    exact ⟨t, u, h.symm⟩
  have hd : ∀ p, HasFDerivAt Z (fderiv ℝ Z p) p := fun p =>
    (hc.differentiable (by simp) p).hasFDerivAt
  have happ : ∀ (p u : ℝ × ℝ) (k : Fin 4),
      fderiv ℝ (fun p => (Z p).1 k) p u = (fderiv ℝ Z p u).1 k ∧
        fderiv ℝ (fun p => (Z p).2 k) p u = (fderiv ℝ Z p u).2 k := fun p u k => by
    constructor
    · have hk := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) k).hasFDerivAt.comp p (hd p).fst
      exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L u) hk.fderiv
    · have hk := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) k).hasFDerivAt.comp p (hd p).snd
      exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L u) hk.fderiv
  -- the velocity of the base point is along the circle
  have hbase : ∀ p u, (fderiv ℝ Z p u).1 2 = 0 ∧ (fderiv ℝ Z p u).1 3 = 0 ∧
      (Z p).1 0 * (fderiv ℝ Z p u).1 0 + (Z p).1 1 * (fderiv ℝ Z p u).1 1 = 0 := fun p u => by
    have e : ∀ p, (Z p).1 2 = 0 ∧ (Z p).1 3 = 0 ∧
        (Z p).1 0 * (Z p).1 0 + (Z p).1 1 * (Z p).1 1 = 1 := fun p => by
      obtain ⟨t, v, h⟩ := hZ p
      simp only [h, tilted, greatCircle]
      refine ⟨by simp, by simp, ?_⟩
      simp
      nlinarith [sin_sq_add_cos_sq t]
    refine ⟨?_, ?_, ?_⟩
    · rw [← (happ p u 2).1, show (fun p => (Z p).1 2) = fun _ => 0 from funext fun p => (e p).1]
      simp
    · rw [← (happ p u 3).1, show (fun p => (Z p).1 3) = fun _ => 0 from funext fun p => (e p).2.1]
      simp
    · have d0 : DifferentiableAt ℝ (fun p => (Z p).1 0) p := by
        exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) 0).differentiableAt.comp p
          (hd p).fst.differentiableAt
      have d1 : DifferentiableAt ℝ (fun p => (Z p).1 1) p := by
        exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) 1).differentiableAt.comp p
          (hd p).fst.differentiableAt
      have h0 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L u)
        ((show (fun p => (Z p).1 0 * (Z p).1 0 + (Z p).1 1 * (Z p).1 1) = fun _ => (1 : ℝ) from
          funext fun p => (e p).2.2) ▸ fderiv_const_apply (𝕜 := ℝ) (x := p) (1 : ℝ) :
          fderiv ℝ (fun p => (Z p).1 0 * (Z p).1 0 + (Z p).1 1 * (Z p).1 1) p = 0)
      simp only [fderiv_fun_add (d0.fun_mul d0) (d1.fun_mul d1), fderiv_fun_mul d0 d0,
        fderiv_fun_mul d1 d1, add_apply, smul_apply, zero_apply, smul_eq_mul, (happ p u 0).1,
        (happ p u 1).1] at h0
      linarith
  -- where the base point moves the covector is the same up to sign, so the differential drops rank
  have hzero : ∀ p u, (fderiv ℝ Z p u).1 = 0 := fun p u => by
    by_contra hne
    have hcont : Continuous fun q => (fderiv ℝ Z q u).1 :=
      continuous_fst.comp ((hc.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hperp : ∀ q, (fderiv ℝ Z q u).1 ≠ 0 →
        (Z q).2 0 = 0 ∧ (Z q).2 1 = 0 ∧ (Z q).2 3 = 0 ∧ (Z q).2 2 ^ 2 = 1 := fun q hq => by
      obtain ⟨t, v, h⟩ := hZ q
      obtain ⟨b2, b3, b01⟩ := hbase q u
      have hl := hleg q u
      rw [CotangentSphereTest.liouvilleOneForm_apply] at hl
      simp only [h, tilted, greatCircle] at b01 hl ⊢
      simp [PiLp.inner_apply, Fin.sum_univ_four, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, b2, b3] at b01 hl ⊢
      have hcosv : cos v = 0 := by
        by_contra hv
        have ha : cos t * (fderiv ℝ Z q u).1 1 - sin t * (fderiv ℝ Z q u).1 0 = 0 :=
          mul_left_cancel₀ hv (by linear_combination hl)
        refine hq (PiLp.ext fun k => ?_)
        fin_cases k <;> simp [b2, b3]
        · linear_combination cos t * b01 - sin t * ha -
            (fderiv ℝ Z q u).1 0 * sin_sq_add_cos_sq t
        · linear_combination sin t * b01 + cos t * ha -
            (fderiv ℝ Z q u).1 1 * sin_sq_add_cos_sq t
      have hsin := sin_sq_add_cos_sq v
      simp [hcosv] at hsin ⊢
      exact hsin
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (hcont.continuousAt.eventually_ne hne)
    have hconst : ∀ q ∈ Metric.ball p ε, (Z q).2 2 = (Z p).2 2 := fun q hq => by
      by_contra hne'
      have hf : ContinuousOn (fun q => (Z q).2 2) (Metric.ball p ε) :=
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) 2).continuous.comp
          (continuous_snd.comp hc.continuous)).continuousOn
      have hp := (hperp p (hball p (Metric.mem_ball_self hε))).2.2.2
      have hq2 := (hperp q (hball q hq)).2.2.2
      obtain ⟨z, hz, hz0⟩ : (0 : ℝ) ∈ (fun q => (Z q).2 2) '' Metric.ball p ε := by
        have hsum : (Z q).2 2 = -(Z p).2 2 :=
          (sq_eq_sq_iff_eq_or_eq_neg.1 (hq2.trans hp.symm)).resolve_left hne'
        rcases le_or_gt 0 ((Z p).2 2) with hs | hs
        · exact (convex_ball p ε).isPreconnected.intermediate_value hq
            (Metric.mem_ball_self hε) hf ⟨by simp only; linarith, hs⟩
        · exact (convex_ball p ε).isPreconnected.intermediate_value
            (Metric.mem_ball_self hε) hq hf ⟨hs.le, by simp only; linarith⟩
      have := (hperp z (hball z hz)).2.2.2
      simp only at hz0
      rw [hz0] at this
      norm_num at this
    have hsnd : ∀ w, (fderiv ℝ Z p w).2 = 0 := fun w => PiLp.ext fun k => by
      have hk : (fun q => (Z q).2 k) =ᶠ[nhds p] fun _ => (Z p).2 k := by
        filter_upwards [Metric.ball_mem_nhds p hε] with q hq
        have a := hperp q (hball q hq)
        have b := hperp p (hball p (Metric.mem_ball_self hε))
        fin_cases k <;> simp [a.1, a.2.1, a.2.2.1, b.1, b.2.1, b.2.2.1, hconst q hq]
      rw [← (happ p w k).2, hk.fderiv_eq]
      simp
    -- the differential is then injective into the tangent line of the circle
    let L : ℝ × ℝ →ₗ[ℝ] ℝ :=
      (((Z p).1 0) • ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) 1).toLinearMap) -
        ((Z p).1 1) • ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) 0).toLinearMap)).comp
        ((LinearMap.fst ℝ _ _).comp (fderiv ℝ Z p).toLinearMap)
    have hL : Function.Injective L := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => himm p ?_
      obtain ⟨b2, b3, b01⟩ := hbase p w
      obtain ⟨t, v, h⟩ := hZ p
      simp [L] at hw
      simp only [h, tilted, greatCircle] at b01 hw
      simp at b01 hw
      rw [map_zero]
      refine Prod.ext (PiLp.ext fun k => ?_) (hsnd w)
      fin_cases k <;> simp [b2, b3]
      · linear_combination cos t * b01 - sin t * hw - (fderiv ℝ Z p w).1 0 * sin_sq_add_cos_sq t
      · linear_combination sin t * b01 + cos t * hw - (fderiv ℝ Z p w).1 1 * sin_sq_add_cos_sq t
    have := LinearMap.finrank_le_finrank_of_injective hL
    simp at this
  have hfst : ∀ p, HasFDerivAt (fun p => (Z p).1) (0 : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4)) p :=
    fun p => by
      have h := (hd p).fst
      have e : (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace ℝ (Fin 4))).comp (fderiv ℝ Z p) = 0 :=
        ContinuousLinearMap.ext fun u => hzero p u
      rwa [e] at h
  have hsame : ∀ p q, (Z p).1 = (Z q).1 :=
    is_const_of_fderiv_eq_zero (fun p => (hfst p).differentiableAt) fun p => (hfst p).fderiv
  obtain ⟨p, hp⟩ : tilted (0, Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) ∈ Set.range Z :=
    hrange ▸ ⟨(0, 0), rfl⟩
  obtain ⟨q, hq⟩ : tilted (π, Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) ∈ Set.range Z :=
    hrange ▸ ⟨(π, 0), rfl⟩
  have := congrArg (fun a => a 0) (hsame p q)
  simp [hp, hq, tilted, greatCircle] at this
  linarith

/-- Zero Maslov class with a phase that oscillates with period `2π`. -/
theorem exists_oscillating_phase :
    ∃ i : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ), HasZeroMaslovClass i ∧
      ∃ a : ℝ, ‖holomorphicVolume (i (a, 0)) ![fderiv ℝ i (a, 0) (1, 0),
          fderiv ℝ i (a, 0) (0, 1), fderiv ℝ i (a, 0) (0, Complex.I)]‖ =
        ‖holomorphicVolume (i (a + 3 * π, 0)) ![fderiv ℝ i (a + 3 * π, 0) (1, 0),
          fderiv ℝ i (a + 3 * π, 0) (0, 1), fderiv ℝ i (a + 3 * π, 0) (0, Complex.I)]‖ ∧
        holomorphicVolume (i (a, 0)) ![fderiv ℝ i (a, 0) (1, 0), fderiv ℝ i (a, 0) (0, 1),
            fderiv ℝ i (a, 0) (0, Complex.I)] ≠
          holomorphicVolume (i (a + 3 * π, 0)) ![fderiv ℝ i (a + 3 * π, 0) (1, 0),
            fderiv ℝ i (a + 3 * π, 0) (0, 1), fderiv ℝ i (a + 3 * π, 0) (0, Complex.I)] := by
  let a : ℝ → Fin 2 → ℂ := fun t =>
    ![Complex.exp (((sin t - t : ℝ) : ℂ) * Complex.I), Complex.exp ((sin t : ℝ) * Complex.I)]
  have hc : ∀ i, ContDiff ℝ ∞ fun r => a r i := fun i => by
    fin_cases i
    · simpa [a, Function.comp_def] using Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp (contDiff_sin.sub contDiff_id)).mul contDiff_const)
    · simpa [a, Function.comp_def] using Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp contDiff_sin).mul contDiff_const)
  have hval := holomorphicVolume_overEquator a hc
    (fun t => by
      simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.exp_add]
      push_cast
      ring_nf)
  refine ⟨overEquator a, ⟨contDiff_overEquator a hc, overEquator_mem a fun t => ?_, fun t v => ?_,
    fun x => sin x.1 + π / 2, by fun_prop,
    fun t v => by simp [sin_add_two_pi], fun p => ?_⟩, π / 2, ?_, ?_⟩
  · simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.exp_add]
    push_cast
    ring_nf
  · simp only [overEquator, a, Matrix.cons_val_zero, Matrix.cons_val_one, sin_add_two_pi,
      cos_add_two_pi]
    simp [add_mul, sub_mul, Complex.exp_add, Complex.exp_sub, Complex.exp_two_pi_mul_I]
  · intro Ω
    have hΩ : Ω = Complex.exp ((sin p.1 + π / 2 : ℝ) * Complex.I) := by
      refine (hval p).trans ?_
      simp [a, add_mul, Complex.exp_add, Complex.exp_mul_I]
      ring
    refine ⟨by rw [hΩ]; exact Complex.exp_ne_zero _, ?_⟩
    rw [hΩ, Complex.norm_exp_ofReal_mul_I]
    simp
  · rw [hval, hval]
    simp [a, -Complex.ofReal_sin, Complex.norm_exp]
  · rw [hval, hval]
    intro h
    have h2 := mul_left_cancel₀ Complex.I_ne_zero h
    simp [a, -Complex.ofReal_sin] at h2
    have h3 : sin (π / 2 + 3 * π) = -1 := by
      rw [show π / 2 + 3 * π = π / 2 + π + 2 * π by ring, sin_add_two_pi, sin_add_pi,
          sin_pi_div_two]
    rw [h3] at h2
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    have := congrArg Complex.im hk
    simp at this
    have hk' : (2 : ℝ) = k * (2 * π) := by linarith
    rcases le_or_gt k 0 with hk0 | hk0
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      nlinarith [Real.pi_pos]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      nlinarith [Real.two_le_pi]

/-- With the cube of a coordinate the map is injective and proper, but no immersion. -/
theorem cubed_not_isProperSolidTorus :
    ¬ IsProperSolidTorus fun x : ℝ × ℂ =>
      (Complex.exp (x.1 * Complex.I), (x.2.re ^ 3, x.2.im)) := by
  rintro ⟨hs, _, h, _, _⟩
  have h0 : ∀ u : ℝ × ℂ, u.1 = 0 → u.2.im = 0 → fderiv ℝ (fun x : ℝ × ℂ =>
      (Complex.exp (x.1 * Complex.I), (x.2.re ^ 3, x.2.im))) 0 u = 0 := by
    intro u h1 h2
    refine ((hs.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (f := fun r : ℝ => r • u) (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const u)
      (by simp)).unique ?_
    simp only [Function.comp_def, Prod.smul_fst, Prod.smul_snd, h1, Complex.smul_re,
      Complex.smul_im, h2, smul_eq_mul, mul_zero]
    refine (hasDerivAt_const _ _).prodMk (HasDerivAt.prodMk ?_ (hasDerivAt_const _ _))
    exact (((hasDerivAt_id (0 : ℝ)).mul_const u.2.re).pow 3).congr_deriv (by simp)
  have := h 0 (a₁ := (0, (1 : ℂ))) (a₂ := 0) ((h0 _ rfl (by simp)).trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.snd this)

/-- The function `|x| x ^ k` is not smooth: its derivative of order `k + 1` jumps at the origin. -/
theorem not_contDiff_abs_mul_pow (k : ℕ) : ¬ ContDiff ℝ ∞ fun x : ℝ => |x| * x ^ k := by
  intro h
  have hc := h.continuous_iteratedDeriv (k + 1) (by exact_mod_cast le_top)
  have hp : Set.EqOn (iteratedDeriv (k + 1) fun x : ℝ => |x| * x ^ k)
      (fun _ => ((k + 1).factorial : ℝ)) (Set.Ioi 0) :=
    (Set.EqOn.iteratedDeriv_of_isOpen (g := fun x => x ^ (k + 1))
      (fun x hx => by simp [abs_of_pos (Set.mem_Ioi.1 hx), pow_succ']) isOpen_Ioi (k + 1)).trans
      fun x _ => by simp only [iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero,
        mul_one]
  have hn : Set.EqOn (iteratedDeriv (k + 1) fun x : ℝ => |x| * x ^ k)
      (fun _ => -((k + 1).factorial : ℝ)) (Set.Iio 0) :=
    (Set.EqOn.iteratedDeriv_of_isOpen (g := fun x => -x ^ (k + 1))
      (fun x hx => by simp [abs_of_neg (Set.mem_Iio.1 hx), pow_succ']) isOpen_Iio (k + 1)).trans
      fun x _ => by simp only [iteratedDeriv_fun_neg, iteratedDeriv_pow, Nat.descFactorial_self,
        Nat.sub_self, pow_zero, mul_one]
  have e1 := hp.closure hc continuous_const (by simp : (0 : ℝ) ∈ closure (Set.Ioi 0))
  have e2 := hn.closure hc continuous_const (by simp : (0 : ℝ) ∈ closure (Set.Iio 0))
  have h0 : (0 : ℝ) < (k + 1).factorial := by exact_mod_cast (k + 1).factorial_pos
  linarith [e1.symm.trans e2]

/-- A solid torus is smooth: an embedding of any finite class of differentiability is not
enough. -/
theorem kinked_not_isProperSolidTorus (n : ℕ) :
    ¬ IsProperSolidTorus fun x : ℝ × ℂ =>
      (Complex.exp (x.1 * Complex.I), (x.2.re + |x.2.re| * x.2.re ^ (2 * n + 1), x.2.im)) := by
  rintro ⟨hs, -⟩
  have hl : ContDiff ℝ ∞ fun r : ℝ => ((0 : ℝ), (r : ℂ)) :=
    contDiff_const.prodMk Complex.ofRealCLM.contDiff
  refine not_contDiff_abs_mul_pow (2 * n + 1) ?_
  simpa using (hs.comp hl).snd.fst.sub contDiff_id

/-- The plane times the line is no solid torus: the circle variable has no period there. -/
theorem id_not_isProperSolidTorus : ¬ IsProperSolidTorus (id : ℝ × ℂ → ℝ × ℂ) := by
  rintro ⟨_, h, _⟩
  have := congrArg Prod.fst (h 0 0)
  simp [Real.pi_ne_zero] at this

/-- A constant map has no frame, hence no phase and no Maslov class. -/
theorem const_not_hasZeroMaslovClass (c : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    ¬ HasZeroMaslovClass fun _ => c := by
  rintro ⟨-, -, -, θ, -, -, h⟩
  have hv : ![fderiv ℝ (fun _ : ℝ × ℂ => c) 0 (1, 0), fderiv ℝ (fun _ : ℝ × ℂ => c) 0 (0, 1),
      fderiv ℝ (fun _ : ℝ × ℂ => c) 0 (0, Complex.I)] = 0 := by
    funext i
    fin_cases i <;> simp
  refine (h 0).1 ?_
  rw [hv]
  simp [holomorphicVolume, show (fun _ : Fin 2 => (0 : ℂ)) = 0 from rfl]

/-- Among immersions in `T^*S³` the Lagrangians are those on which `dp ∧ dq` vanishes. -/
theorem isLagrangian_cotangentSphere_iff
    {i : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hm : ∀ x, i x ∈ cotangentSphere) :
    IsLagrangianImmersion cotangentSphereTangent canonicalForm i ↔
      ContDiff ℝ ∞ i ∧ (∀ x, Function.Injective (fderiv ℝ i x)) ∧
        ∀ x u v, canonicalForm (i x) ![fderiv ℝ i x u, fderiv ℝ i x v] = 0 :=
  ⟨fun h => ⟨h.1, fun x => (h.2 x).1, h.isotropic⟩,
    fun h => isLagrangianImmersion_cotangentSphere h.1 hm h.2.1 h.2.2⟩

/-- Among immersions in the resolved conifold the Lagrangians of a Kähler form are those on which
it vanishes. -/
theorem isLagrangian_resolvedConifold_iff
    {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsKahlerForm η)
    {i : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hm : ∀ x, i x ∈ resolvedConifold) :
    IsLagrangianImmersion resolvedConifoldTangent η i ↔
      ContDiff ℝ ∞ i ∧ (∀ x, Function.Injective (fderiv ℝ i x)) ∧
        ∀ x u v, η (i x) ![fderiv ℝ i x u, fderiv ℝ i x v] = 0 :=
  ⟨fun h => ⟨h.1, fun x => (h.2 x).1, h.isotropic⟩,
    fun h => isLagrangianImmersion_resolvedConifold hη h.1 hm h.2.1 h.2.2⟩

/-- For a nondegenerate form on six-dimensional tangent spaces Lagrangian means that the form
pulls back to zero. -/
theorem isLagrangian_sixDimensional_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {T : V → Set V} {η : V → V [⋀^Fin 2]→L[ℝ] ℝ} {i : ℝ × ℂ → V}
    (S : ℝ × ℂ → Submodule ℝ V) (hT : ∀ x, T (i x) = S x)
    (hdim : ∀ x, Module.finrank ℝ (S x) = 6)
    (hnd : ∀ x, ∀ v ∈ S x, (∀ w ∈ S x, η (i x) ![v, w] = 0) → v = 0) :
    IsLagrangianImmersion T η i ↔ ContDiff ℝ ∞ i ∧ ∀ x, Function.Injective (fderiv ℝ i x) ∧
      (∀ u, fderiv ℝ i x u ∈ T (i x)) ∧
        ∀ u v, η (i x) ![fderiv ℝ i x u, fderiv ℝ i x v] = 0 :=
  isLagrangianImmersion_iff_pullback_eq_zero S hT hdim hnd

/-- Off the zero section `Ω` does not vanish on the frame of a Lagrangian of a Kähler form. -/
theorem holomorphicVolume_lagrangian_ne_zero
    {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsKahlerForm η)
    {i : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hi : IsLagrangianImmersion resolvedConifoldTangent η i) {x : ℝ × ℂ}
    (hx : i x ∈ resolvedConifold \ zeroSection) :
    holomorphicVolume (i x) ![fderiv ℝ i x (1, 0), fderiv ℝ i x (0, 1),
      fderiv ℝ i x (0, Complex.I)] ≠ 0 := by
  refine holomorphicVolume_ne_zero hη hx (fun k => ?_) ?_ fun k l => ?_
  · fin_cases k <;> exact hi.fderiv_mem x _
  · have hb : LinearIndependent ℝ ![((1, 0) : ℝ × ℂ), (0, 1), (0, Complex.I)] := by
      refine Fintype.linearIndependent_iff.2 fun g hg k => ?_
      simp [Fin.sum_univ_three, Complex.ext_iff] at hg
      fin_cases k <;> simp [hg.1, hg.2.1, hg.2.2]
    refine Fintype.linearIndependent_iff.2 fun g hg => Fintype.linearIndependent_iff.1 hb g
      ((hi.2 x).1 (?_ : fderiv ℝ i x (∑ k, g k • _) = fderiv ℝ i x 0))
    rw [map_zero, map_sum, ← hg]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    fin_cases k <;> rfl
  · fin_cases k <;> fin_cases l <;> exact hi.isotropic x _ _

/-- A two-form of the standard family vanishes on two vectors tangent to the real locus over the
equator: their line parts are horizontal and the rows of their matrices conjugate. -/
theorem standardForm_eq_zero_of_conj (c : ℝ) (z u v : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))
    (hz : z.1 2 = 0) (hu : u.1 2 = 0) (hv : v.1 2 = 0)
    (hu' : ∀ j, u.2 1 j = starRingEnd ℂ (u.2 0 j))
    (hv' : ∀ j, v.2 1 j = starRingEnd ℂ (v.2 0 j)) :
    ResolvedConifoldTest.standardForm c z ![u, v] = 0 := by
  simp [ResolvedConifoldTest.standardForm, ResolvedConifoldTest.coneForm_apply,
    ResolvedConifoldTest.areaForm_apply, Fin.sum_univ_two, hz, hu, hv, hu', hv']
  ring

/-- The first coefficient of the real lines over the equator. -/
def realCos (t : ℝ) : ℂ := (1 + Complex.exp (-(t : ℂ) * Complex.I)) / 2

/-- The second coefficient of the real lines over the equator. -/
def realSin (t : ℝ) : ℂ := Complex.I * (1 - Complex.exp (-(t : ℂ) * Complex.I)) / 2

/-- The real locus over the equator: over `(cos t, sin t, 0)` a pair `(x, y)` of reals, rotated by
`t / 2`, gives the first entries of the two vectors up to the phase of the line, and the second
entries are their conjugates. -/
def realLocus (p : ℝ × ℂ) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  (![cos p.1, sin p.1, 0],
    ![![realCos p.1 * p.2.re + realSin p.1 * p.2.im,
        -(realSin p.1 * p.2.re) + realCos p.1 * p.2.im],
      ![starRingEnd ℂ (realCos p.1 * p.2.re + realSin p.1 * p.2.im),
        starRingEnd ℂ (-(realSin p.1 * p.2.re) + realCos p.1 * p.2.im)]])

theorem conj_realCos (t : ℝ) :
    starRingEnd ℂ (realCos t) = Complex.exp (t * Complex.I) * realCos t ∧
      starRingEnd ℂ (realSin t) = Complex.exp (t * Complex.I) * realSin t := by
  have h : Complex.exp (t * Complex.I) * Complex.exp (-(t : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  constructor
  · simp [realCos, ← Complex.exp_conj, Complex.conj_ofReal, map_ofNat] at h ⊢
    linear_combination (-1 / 2 : ℂ) * h
  · simp [realSin, ← Complex.exp_conj, Complex.conj_ofReal, map_ofNat] at h ⊢
    linear_combination (Complex.I / 2) * h

theorem realCos_sq_add_realSin_sq (t : ℝ) :
    realCos t ^ 2 + realSin t ^ 2 = Complex.exp (-(t : ℂ) * Complex.I) := by
  simp only [realCos, realSin]
  linear_combination (1 - Complex.exp (-(t : ℂ) * Complex.I)) ^ 2 / 4 * Complex.I_sq

theorem realLocus_mem (p : ℝ × ℂ) : realLocus p ∈ resolvedConifold := by
  obtain ⟨hc, hs⟩ := conj_realCos p.1
  have hexp : Complex.exp (p.1 * Complex.I) = (cos p.1 : ℂ) + sin p.1 * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hsc : (cos p.1 : ℂ) ^ 2 + (sin p.1 : ℂ) ^ 2 = 1 := by exact_mod_cast cos_sq_add_sin_sq p.1
  rw [realLocus, mem_resolvedConifold_iff]
  refine ⟨by simp [← sq, cos_sq_add_sin_sq], fun j => ?_⟩
  fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, hc, hs, hexp, Complex.conj_ofReal]
  · constructor
    · linear_combination (realCos p.1 * p.2.re + realSin p.1 * p.2.im) * hsc -
        (realCos p.1 * p.2.re + realSin p.1 * p.2.im) * (sin p.1 : ℂ) ^ 2 * Complex.I_mul_I
    · ring
  · constructor
    · linear_combination (-(realSin p.1 * p.2.re) + realCos p.1 * p.2.im) * hsc -
        (-(realSin p.1 * p.2.re) + realCos p.1 * p.2.im) * (sin p.1 : ℂ) ^ 2 * Complex.I_mul_I
    · ring

theorem contDiff_realLocus : ContDiff ℝ ∞ realLocus := by
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have he : ContDiff ℝ ∞ fun p : ℝ × ℂ => Complex.exp (-(p.1 : ℂ) * Complex.I) :=
    Complex.contDiff_exp.comp (ht.neg.mul contDiff_const)
  have hα : ContDiff ℝ ∞ fun p : ℝ × ℂ => realCos p.1 := (contDiff_const.add he).div_const _
  have hβ : ContDiff ℝ ∞ fun p : ℝ × ℂ => realSin p.1 :=
    (contDiff_const.mul (contDiff_const.sub he)).div_const _
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.2.re : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_snd)
  have hy : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.2.im : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp contDiff_snd)
  have h0 := (hα.mul hx).add (hβ.mul hy)
  have h1 := (hβ.mul hx).neg.add (hα.mul hy)
  refine (contDiff_pi.2 fun i => ?_).prodMk (contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_)
  · fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exacts [contDiff_fst.cos, contDiff_fst.sin, contDiff_const]
  · fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exacts [h0, h1, Complex.conjCLE.contDiff.comp h0, Complex.conjCLE.contDiff.comp h1]

/-- The differential of the real locus: the line moves along the equator, the rows stay
conjugate, and on the fibres it is the map itself. -/
theorem fderiv_realLocus (p u : ℝ × ℂ) :
    ∃ W, fderiv ℝ realLocus p u = (![-sin p.1 * u.1, cos p.1 * u.1, 0], W) ∧
      (∀ j, W 1 j = starRingEnd ℂ (W 0 j)) ∧
      (u.1 = 0 → W = (realLocus (p.1, u.2)).2) := by
  have hline : HasDerivAt (fun r : ℝ => p + r • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add p
  have hall := (contDiff_realLocus.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0
    hline (by simp)
  have h1 := (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ)
    (Fin 2 → Fin 2 → ℂ)).hasFDerivAt.comp_hasDerivAt 0 hall
  have h2 := (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ)
    (Fin 2 → Fin 2 → ℂ)).hasFDerivAt.comp_hasDerivAt 0 hall
  have ht : HasDerivAt (fun r : ℝ => p.1 + r * u.1) u.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u.1).const_add p.1
  refine ⟨_, Prod.ext (h1.unique (hasDerivAt_pi.2 fun i => ?_)) rfl, fun j => ?_, fun h0 => ?_⟩
  · fin_cases i
    · simpa [realLocus, Function.comp_def] using ht.cos
    · simpa [realLocus, Function.comp_def] using ht.sin
    · simpa [realLocus, Function.comp_def] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · refine (hasDerivAt_pi.1 (hasDerivAt_pi.1 h2 1) j).unique ?_
    have hc := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.1 (hasDerivAt_pi.1 h2 0) j)
    refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    fin_cases j <;> simp [realLocus, Function.comp_def]
  · refine h2.unique (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_)
    have hre : HasDerivAt (fun r : ℝ => ((p.2.re + r * u.2.re : ℝ) : ℂ)) (u.2.re : ℂ) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const u.2.re).const_add p.2.re).ofReal_comp
    have him : HasDerivAt (fun r : ℝ => ((p.2.im + r * u.2.im : ℝ) : ℂ)) (u.2.im : ℂ) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const u.2.im).const_add p.2.im).ofReal_comp
    have e0 := (hre.const_mul (realCos p.1)).add (him.const_mul (realSin p.1))
    have e1 := (hre.const_mul (realSin p.1)).neg.add (him.const_mul (realCos p.1))
    fin_cases i <;> fin_cases j <;> simp [realLocus, Function.comp_def, h0]
    exacts [by simpa [Pi.add_def] using e0, by simpa [Pi.add_def] using e1,
      by simpa [Pi.add_def, Function.comp_def] using
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 e0,
      by simpa [Pi.add_def, Function.comp_def] using
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 e1]

/-- The rotated pair determines the pair of reals. -/
theorem realLocus_fibre_injective {t : ℝ} {v w : ℂ}
    (h : (realLocus (t, v)).2 0 = (realLocus (t, w)).2 0) : v = w := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [realLocus] at h0 h1
  have he := realCos_sq_add_realSin_sq t
  have hre : Complex.exp (-(t : ℂ) * Complex.I) * ((v.re : ℂ) - w.re) = 0 := by
    rw [← he]
    linear_combination realCos t * h0 - realSin t * h1
  have him : Complex.exp (-(t : ℂ) * Complex.I) * ((v.im : ℂ) - w.im) = 0 := by
    rw [← he]
    linear_combination realSin t * h0 + realCos t * h1
  simp [sub_eq_zero] at hre him
  exact Complex.ext hre him

/-- The real locus over the equator is a Lagrangian solid torus of the resolved conifold for the
Kähler forms of the standard family: an example. -/
theorem realLocus_isLagrangian (c : ℝ) (hc : 0 < c) :
    IsLagrangianImmersion resolvedConifoldTangent (ResolvedConifoldTest.standardForm c)
      realLocus := by
  refine isLagrangianImmersion_resolvedConifold
    (ResolvedConifoldTest.standardForm_isKahlerForm c hc) contDiff_realLocus realLocus_mem
    (fun p => (injective_iff_map_eq_zero _).2 fun u hu => ?_) fun p u v => ?_
  · obtain ⟨W, hW, -, hW0⟩ := fderiv_realLocus p u
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 (hW.symm.trans hu)
    have e0 := congrFun h1 0
    have e1 := congrFun h1 1
    simp at e0 e1
    have hu1 : u.1 = 0 := by
      rcases e0 with e0 | e0
      · rcases e1 with e1 | e1
        · exact absurd (sin_sq_add_cos_sq p.1) (by simp [e0, e1])
        · exact e1
      · exact e0
    refine Prod.ext hu1 (realLocus_fibre_injective (t := p.1) ?_)
    rw [← hW0 hu1, h2]
    funext j
    fin_cases j <;> simp [realLocus]
  · obtain ⟨W, hW, hWc, -⟩ := fderiv_realLocus p u
    obtain ⟨W', hW', hWc', -⟩ := fderiv_realLocus p v
    rw [hW, hW']
    exact standardForm_eq_zero_of_conj c _ _ _ (by simp [realLocus]) (by simp) (by simp) hWc hWc'

theorem realLocus_periodic (t : ℝ) (v : ℂ) : realLocus (t + 2 * π, v) = realLocus (t, v) := by
  simp [realLocus, realCos, realSin, sin_add_two_pi, cos_add_two_pi, add_mul, Complex.exp_add,
    neg_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I]

/-- The real locus is a proper solid torus. -/
theorem realLocus_isProperSolidTorus : IsProperSolidTorus realLocus := by
  refine ⟨contDiff_realLocus, realLocus_periodic,
    fun x => ((realLocus_isLagrangian 1 one_pos).2 x).1, fun x y h => ?_, fun r => ?_⟩
  · have c0 := congrArg (fun z => z.1 0) h
    have c1 := congrArg (fun z => z.1 1) h
    simp [realLocus] at c0 c1
    have hexp : Complex.exp (x.1 * Complex.I) = Complex.exp (y.1 * Complex.I) := by
      apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, c0, c1]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
    have hk' : x.1 - y.1 = k * (2 * π) := by
      have := congrArg Complex.im hk
      simp at this
      linarith
    refine ⟨realLocus_fibre_injective (t := y.1) ?_, k, hk'⟩
    have hper : Function.Periodic (fun t => realLocus (t, x.2)) (2 * π) :=
      fun t => realLocus_periodic t x.2
    have e : realLocus (y.1, x.2) = realLocus (x.1, x.2) := by
      rw [← show y.1 + k * (2 * π) = x.1 by linarith]
      exact (hper.int_mul k y.1).symm
    rw [e, show ((x.1, x.2) : ℝ × ℂ) = x from rfl, h]
  · refine ((Metric.isBounded_Icc (0 : ℝ) (2 * π)).prod
      (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 4 * r))).subset ?_
    rintro x ⟨hx, hn⟩
    refine ⟨hx, ?_⟩
    have hW : ∀ j, ‖(realLocus x).2 0 j‖ ≤ r := fun j =>
      (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ 0).trans ((norm_snd_le _).trans hn))
    have hle : ∀ t : ℝ, ‖realCos t‖ ≤ 1 ∧ ‖realSin t‖ ≤ 1 := fun t => by
      have h1 : ‖Complex.exp (-(t : ℂ) * Complex.I)‖ = 1 := by simp [Complex.norm_exp]
      constructor
      · rw [realCos, norm_div, Complex.norm_ofNat, div_le_one two_pos]
        exact (norm_add_le _ _).trans (by rw [norm_one, h1]; norm_num)
      · rw [realSin, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_ofNat,
          div_le_one two_pos]
        exact (norm_sub_le _ _).trans (by rw [norm_one, h1]; norm_num)
    have key : ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
        ‖a * (realLocus x).2 0 0 + b * (realLocus x).2 0 1‖ ≤ r + r := fun a b ha hb =>
      (norm_add_le _ _).trans (add_le_add
        (by rw [norm_mul]; nlinarith [hW 0, norm_nonneg ((realLocus x).2 0 0)])
        (by rw [norm_mul]; nlinarith [hW 1, norm_nonneg ((realLocus x).2 0 1)]))
    have k1 := key (realCos x.1) (-realSin x.1) (hle _).1 (by simpa using (hle x.1).2)
    have k2 := key (realSin x.1) (realCos x.1) (hle _).2 (hle _).1
    have he := realCos_sq_add_realSin_sq x.1
    rw [show realCos x.1 * (realLocus x).2 0 0 + -realSin x.1 * (realLocus x).2 0 1 =
      Complex.exp (-(x.1 : ℂ) * Complex.I) * x.2.re by rw [← he]; simp [realLocus]; ring] at k1
    rw [show realSin x.1 * (realLocus x).2 0 0 + realCos x.1 * (realLocus x).2 0 1 =
      Complex.exp (-(x.1 : ℂ) * Complex.I) * x.2.im by rw [← he]; simp [realLocus]; ring] at k2
    simp [Complex.norm_exp] at k1 k2
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [Complex.norm_le_abs_re_add_abs_im x.2]

/-- The value of `Ω` on the frame of the real locus is `i`. -/
theorem holomorphicVolume_realLocus (p : ℝ × ℂ) :
    holomorphicVolume (realLocus p) ![fderiv ℝ realLocus p (1, 0), fderiv ℝ realLocus p (0, 1),
      fderiv ℝ realLocus p (0, Complex.I)] = Complex.I := by
  obtain ⟨W₀, e₀, -, -⟩ := fderiv_realLocus p (1, 0)
  obtain ⟨W₁, e₁, -, w₁⟩ := fderiv_realLocus p (0, 1)
  obtain ⟨W₂, e₂, -, w₂⟩ := fderiv_realLocus p (0, Complex.I)
  obtain ⟨hc, hs⟩ := conj_realCos p.1
  have he := realCos_sq_add_realSin_sq p.1
  have hee : Complex.exp (p.1 * Complex.I) * Complex.exp (-(p.1 : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  rw [e₀, e₁, e₂, w₁ rfl, w₂ rfl, holomorphicVolume, ResolvedConifoldTest.sum_perm_three]
  simp [realLocus, lineProjection, lineProjectionDeriv, Equiv.swap_apply_def, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc, hs]
  rw [Complex.exp_mul_I] at hee ⊢
  have hsc := Complex.sin_sq_add_cos_sq (p.1 : ℂ)
  linear_combination (norm := (ring_nf; simp [Complex.I_sq]; try ring))
    Complex.I * hee + Complex.I * (Complex.cos p.1 + Complex.sin p.1 * Complex.I) * he +
      ((realCos p.1 ^ 2 + realSin p.1 ^ 2) * (Complex.cos p.1 * Complex.I - Complex.sin p.1) *
        (Complex.sin (p.1 : ℂ) ^ 2 + Complex.cos (p.1 : ℂ) ^ 2 + 7) / 8) * hsc

/-- The real locus has zero Maslov class: an example that is Lagrangian. -/
theorem realLocus_hasZeroMaslovClass : HasZeroMaslovClass realLocus := by
  refine ⟨contDiff_realLocus, realLocus_mem, realLocus_periodic, fun _ => π / 2, continuous_const,
    fun _ _ => rfl, fun p => ?_⟩
  intro Ω
  have hΩ : Ω = Complex.I := holomorphicVolume_realLocus p
  refine ⟨by rw [hΩ]; exact Complex.I_ne_zero, ?_⟩
  rw [hΩ]
  simp [Complex.exp_mul_I]

/-- The solid torus over the equator with the vectors `(x, 0)` and `(0, y)`, out of the lines. -/
def diagonalTorus (p : ℝ × ℂ) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  (![cos p.1, sin p.1, 0], ![![(p.2.re : ℂ), 0], ![0, (p.2.im : ℂ)]])

/-- A torus off the resolved conifold has no Maslov class. -/
theorem diagonalTorus_not_hasZeroMaslovClass : ¬ HasZeroMaslovClass diagonalTorus := by
  intro h
  have h1 := ((mem_resolvedConifold_iff _ _).1 (h.2.1 (0, 1))).2 0
  simp at h1

/-- A cylinder over a great circle: over `(sin 2a, 0, cos 2a)` the vectors are `e^{it}` and `b`
times `(cos a, sin a)`, for `v = a + i b`. -/
def windingCylinder (p : ℝ × ℂ) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  (![sin (2 * p.2.re), 0, cos (2 * p.2.re)],
    ![![Complex.exp (p.1 * Complex.I) * cos p.2.re, p.2.im * cos p.2.re],
      ![Complex.exp (p.1 * Complex.I) * sin p.2.re, p.2.im * sin p.2.re]])

theorem contDiff_windingCylinder : ContDiff ℝ ∞ windingCylinder := by
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have hb : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.2.im : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp contDiff_snd)
  have he : ContDiff ℝ ∞ fun p : ℝ × ℂ => Complex.exp (p.1 * Complex.I) :=
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℂ => (cos p.2.re : ℂ) := Complex.ofRealCLM.contDiff.comp ha.cos
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => (sin p.2.re : ℂ) := Complex.ofRealCLM.contDiff.comp ha.sin
  refine (contDiff_pi.2 fun i => ?_).prodMk (contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_)
  · fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exacts [(contDiff_const.mul ha).sin, contDiff_const, (contDiff_const.mul ha).cos]
  · fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exacts [he.mul hc, hb.mul hc, he.mul hs, hb.mul hs]

theorem fderiv_windingCylinder (p u : ℝ × ℂ) :
    fderiv ℝ windingCylinder p u =
      (![2 * cos (2 * p.2.re) * u.2.re, 0, -(2 * sin (2 * p.2.re) * u.2.re)],
        ![![Complex.exp (p.1 * Complex.I) *
              (u.1 * Complex.I * cos p.2.re - u.2.re * sin p.2.re),
            u.2.im * cos p.2.re - p.2.im * (u.2.re * sin p.2.re)],
          ![Complex.exp (p.1 * Complex.I) *
              (u.1 * Complex.I * sin p.2.re + u.2.re * cos p.2.re),
            u.2.im * sin p.2.re + p.2.im * (u.2.re * cos p.2.re)]]) := by
  have hline : HasDerivAt (fun r : ℝ => p + r • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add p
  have hall := (contDiff_windingCylinder.differentiable (by simp)
    p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have ha : HasDerivAt (fun r : ℝ => p.2.re + r * u.2.re) u.2.re 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u.2.re).const_add p.2.re
  have hb : HasDerivAt (fun r : ℝ => ((p.2.im + r * u.2.im : ℝ) : ℂ)) (u.2.im : ℂ) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const u.2.im).const_add p.2.im).ofReal_comp
  have he : HasDerivAt (fun r : ℝ => Complex.exp (((p.1 + r * u.1 : ℝ) : ℂ) * Complex.I))
      (Complex.exp (p.1 * Complex.I) * (u.1 * Complex.I)) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const u.1).const_add p.1).ofReal_comp.mul_const
      Complex.I).cexp
  refine hall.unique ((hasDerivAt_pi.2 fun i => ?_).prodMk
    (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => rfl))
  · fin_cases i
    · simp
      exact (ha.const_mul 2).sin.congr_deriv (by ring_nf)
    · simpa [windingCylinder] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simp
      exact (ha.const_mul 2).cos.congr_deriv (by ring_nf)
  · push_cast at he hb
    fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    · exact (he.fun_mul ha.cos.ofReal_comp).congr_deriv (by simp; ring)
    · exact (hb.fun_mul ha.cos.ofReal_comp).congr_deriv (by simp; ring)
    · exact (he.fun_mul ha.sin.ofReal_comp).congr_deriv (by simp; ring)
    · exact (hb.fun_mul ha.sin.ofReal_comp).congr_deriv (by simp [mul_comm, mul_left_comm])

theorem windingCylinder_mem (p : ℝ × ℂ) : windingCylinder p ∈ resolvedConifold := by
  have hsc : (cos p.2.re : ℂ) ^ 2 + (sin p.2.re : ℂ) ^ 2 = 1 := by
    exact_mod_cast cos_sq_add_sin_sq p.2.re
  rw [windingCylinder, mem_resolvedConifold_iff]
  refine ⟨by simp [← sq, sin_sq_add_cos_sq], fun j => ?_⟩
  fin_cases j <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin, sin_two_mul, cos_two_mul']
  · constructor
    · linear_combination Complex.exp (p.1 * Complex.I) * (cos p.2.re : ℂ) * hsc
    · linear_combination Complex.exp (p.1 * Complex.I) * (sin p.2.re : ℂ) * hsc
  · constructor
    · linear_combination (p.2.im : ℂ) * (cos p.2.re : ℂ) * hsc
    · linear_combination (p.2.im : ℂ) * (sin p.2.re : ℂ) * hsc

/-- The cylinder is a Lagrangian immersion for the standard Kähler forms. -/
theorem windingCylinder_isLagrangian (c : ℝ) (hc : 0 < c) :
    IsLagrangianImmersion resolvedConifoldTangent (ResolvedConifoldTest.standardForm c)
      windingCylinder := by
  refine isLagrangianImmersion_resolvedConifold
    (ResolvedConifoldTest.standardForm_isKahlerForm c hc) contDiff_windingCylinder
    windingCylinder_mem (fun p => (injective_iff_map_eq_zero _).2 fun u hu => ?_) fun p u v => ?_
  · rw [fderiv_windingCylinder] at hu
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 hu
    have hsc := sin_sq_add_cos_sq p.2.re
    have n0 := congrFun h1 0
    have n2 := congrFun h1 2
    simp at n0 n2
    have ha : u.2.re = 0 := by
      rcases n0 with n0 | n0
      · rcases n2 with n2 | n2
        · exact absurd (sin_sq_add_cos_sq (2 * p.2.re)) (by simp [n0, n2])
        · exact n2
      · exact n0
    have e00 := congrFun (congrFun h2 0) 0
    have e01 := congrFun (congrFun h2 0) 1
    have e10 := congrFun (congrFun h2 1) 0
    have e11 := congrFun (congrFun h2 1) 1
    simp [ha, -Complex.ofReal_cos, -Complex.ofReal_sin] at e00 e01 e10 e11
    have ht : u.1 = 0 := by
      rcases e00 with e | e
      · exact e
      · rcases e10 with e' | e'
        · exact e'
        · simp [e, e'] at hsc
    have hb : u.2.im = 0 := by
      rcases e01 with e | e
      · exact e
      · rcases e11 with e' | e'
        · exact e'
        · simp [e, e'] at hsc
    exact Prod.ext ht (Complex.ext ha hb)
  · rw [fderiv_windingCylinder, fderiv_windingCylinder]
    simp [ResolvedConifoldTest.standardForm, ResolvedConifoldTest.coneForm_apply,
      ResolvedConifoldTest.areaForm_apply, windingCylinder, Fin.sum_univ_two,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
    ring

/-- `Ω` on a frame in which only the middle vector moves the line. -/
theorem holomorphicVolume_middle {n u : Fin 3 → ℝ} (W V : Fin 2 → Fin 2 → ℂ) {e : Fin 2 → ℂ}
    (he : lineProjection n *ᵥ e = e) (l : ℂ) :
    holomorphicVolume (n, W) ![(0, fun i => ![l * e i, 0]), (u, V), (0, fun i => ![0, e i])] =
      -(l * (e ⬝ᵥ ((!![0, 1; -1, 0] * lineProjectionDeriv u) *ᵥ e))) := by
  have h0 : (fun _ : Fin 2 => (0 : ℂ)) = 0 := rfl
  have hl : lineProjection n *ᵥ (fun i => l * e i) = l • e := by
    rw [show (fun i => l * e i) = l • e from rfl, Matrix.mulVec_smul, he]
  rw [holomorphicVolume, ResolvedConifoldTest.sum_perm_three]
  simp [ResolvedConifoldTest.lineProjectionDeriv_zero, Equiv.swap_apply_def, he, h0, hl,
    smul_dotProduct]

/-- On the cylinder the value of `Ω` turns once around. -/
theorem holomorphicVolume_windingCylinder (p : ℝ × ℂ) :
    holomorphicVolume (windingCylinder p) ![fderiv ℝ windingCylinder p (1, 0),
      fderiv ℝ windingCylinder p (0, 1), fderiv ℝ windingCylinder p (0, Complex.I)] =
        -(Complex.exp (p.1 * Complex.I) * Complex.I) := by
  have hsc : (cos p.2.re : ℂ) ^ 2 + (sin p.2.re : ℂ) ^ 2 = 1 := by
    exact_mod_cast cos_sq_add_sin_sq p.2.re
  let e : Fin 2 → ℂ := ![(cos p.2.re : ℂ), sin p.2.re]
  have he : lineProjection (windingCylinder p).1 *ᵥ e = e := by
    funext i
    fin_cases i <;> simp [e, windingCylinder, lineProjection, Matrix.mulVec, dotProduct,
      sin_two_mul, cos_two_mul', -Complex.ofReal_cos, -Complex.ofReal_sin]
    · linear_combination (cos p.2.re : ℂ) / 2 * hsc
    · linear_combination (sin p.2.re : ℂ) / 2 * hsc
  have h0 : fderiv ℝ windingCylinder p (1, 0) =
      (0, fun i => ![Complex.exp (p.1 * Complex.I) * Complex.I * e i, 0]) := by
    rw [fderiv_windingCylinder]
    refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
    · fin_cases i <;> simp
    · fin_cases i <;> fin_cases j <;> simp [e] <;> ring
  have h2 : fderiv ℝ windingCylinder p (0, Complex.I) = (0, fun i => ![0, e i]) := by
    rw [fderiv_windingCylinder]
    refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
    · fin_cases i <;> simp
    · fin_cases i <;> fin_cases j <;> simp [e]
  rw [h0, h2, fderiv_windingCylinder,
    show windingCylinder p = ((windingCylinder p).1, (windingCylinder p).2) from rfl,
    holomorphicVolume_middle _ _ he]
  simp [e, lineProjectionDeriv, dotProduct, Matrix.mulVec, Matrix.mul_apply, sin_two_mul,
    cos_two_mul', -Complex.ofReal_cos, -Complex.ofReal_sin]
  linear_combination ((cos p.2.re : ℂ) ^ 2 + (sin p.2.re : ℂ) ^ 2 + 1) * hsc

/-- A Lagrangian of the resolved conifold, periodic in the first variable, whose phase winds once:
it has no zero Maslov class. -/
theorem windingCylinder_not_hasZeroMaslovClass :
    IsLagrangianImmersion resolvedConifoldTangent (ResolvedConifoldTest.standardForm 1)
        windingCylinder ∧
      (∀ t v, windingCylinder (t + 2 * π, v) = windingCylinder (t, v)) ∧
      ¬ HasZeroMaslovClass windingCylinder := by
  refine ⟨windingCylinder_isLagrangian 1 one_pos, fun t v => ?_, ?_⟩
  · simp [windingCylinder, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]
  rintro ⟨-, -, -, θ, hθ, hper, h⟩
  have hint : ∀ t : ℝ, ∃ n : ℤ, θ (t, 0) - t + π / 2 = n * (2 * π) := by
    intro t
    obtain ⟨-, h2⟩ := h (t, 0)
    rw [holomorphicVolume_windingCylinder (t, 0)] at h2
    simp [Complex.norm_exp] at h2
    rw [show -(Complex.exp (t * Complex.I) * Complex.I) =
      Complex.exp ((t - π / 2 : ℝ) * Complex.I) by
        push_cast
        rw [sub_mul, Complex.exp_sub]
        simp [Complex.exp_mul_I]] at h2
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2.symm
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    linarith
  choose n hn using hint
  have hcont : Continuous n := by
    refine Int.isClosedEmbedding_coe_real.toIsEmbedding.continuous_iff.2 ?_
    have : ((fun z : ℤ => (z : ℝ)) ∘ n) = fun t => (θ (t, 0) - t + π / 2) / (2 * π) := by
      funext t
      simp [hn]
    rw [this]
    fun_prop
  have := PreconnectedSpace.constant inferInstance hcont (x := 0) (y := 0 + 2 * π)
  have h0 := hn 0
  have h1 := hn (0 + 2 * π)
  rw [hper, ← this] at h1
  linarith [Real.pi_pos]

open StatementNotions.HolomorphicVolumeForm in
/-- **The Maslov class may be measured by any volume form**: for each smooth three-form of the
resolved conifold that is complex linear and nowhere zero on tangent vectors, the phase on a solid
torus has a periodic lift exactly when that of `Ω` has one. -/
theorem hasZeroMaslovClass_iff_of_volumeForm
    {Ω' : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 3]→L[ℝ] ℂ} (hs : ContDiff ℝ ∞ Ω')
    (hJ : ∀ x ∈ resolvedConifold, ∀ u ∈ resolvedConifoldTangent x,
      ∀ v ∈ resolvedConifoldTangent x, ∀ w ∈ resolvedConifoldTangent x,
        Ω' x ![complexStructure x u, v, w] = Complex.I * Ω' x ![u, v, w])
    (h0 : ∀ x ∈ resolvedConifold, ∃ u ∈ resolvedConifoldTangent x,
      ∃ v ∈ resolvedConifoldTangent x, ∃ w ∈ resolvedConifoldTangent x, Ω' x ![u, v, w] ≠ 0)
    (i : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    HasZeroMaslovClass i ↔
      ContDiff ℝ ∞ i ∧ (∀ x, i x ∈ resolvedConifold) ∧ (∀ t v, i (t + 2 * π, v) = i (t, v)) ∧
      ∃ θ : ℝ × ℂ → ℝ, Continuous θ ∧ (∀ t v, θ (t + 2 * π, v) = θ (t, v)) ∧
        ∀ x, ∃ r : ℝ, 0 < r ∧ Ω' (i x) ![fderiv ℝ i x (1, 0), fderiv ℝ i x (0, 1),
          fderiv ℝ i x (0, Complex.I)] = r * Complex.exp (θ x * Complex.I) := by
  refine and_congr_right fun hi => and_congr_right fun hX => and_congr_right fun hp => ?_
  obtain ⟨g, hg, hg0, hgΩ⟩ := exists_ratio hs hJ h0
  obtain ⟨L, hL, hLp, hLg⟩ := exists_periodic_log hg hg0 hi.continuous hX hp
  have hval : ∀ x, Ω' (i x) ![fderiv ℝ i x (1, 0), fderiv ℝ i x (0, 1),
      fderiv ℝ i x (0, Complex.I)] = Complex.exp (L x) * holomorphicVolume (i x)
        ![fderiv ℝ i x (1, 0), fderiv ℝ i x (0, 1), fderiv ℝ i x (0, Complex.I)] := fun x => by
    have hT := fun u => fderiv_mem_resolvedConifoldTangent (hi.differentiable (by simp) x)
      (Filter.Eventually.of_forall hX) u
    rw [hLg]
    refine hgΩ _ (hX x) _ fun k => ?_
    fin_cases k
    exacts [hT _, hT _, hT _]
  have hexp : ∀ x, Complex.exp (L x) =
      (Real.exp (L x).re : ℂ) * Complex.exp ((L x).im * Complex.I) := fun x => by
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  constructor
  · rintro ⟨θ, hθ, hθp, h⟩
    refine ⟨fun x => (L x).im + θ x, by fun_prop, fun t v => by simp only [hθp, hLp], fun x =>
      ⟨_, mul_pos (Real.exp_pos (L x).re) (norm_pos_iff.2 (h x).1), ?_⟩⟩
    rw [hval, hexp, (h x).2]
    push_cast
    rw [add_mul, Complex.exp_add]
    simp
    ring
  · rintro ⟨θ, hθ, hθp, h⟩
    refine ⟨fun x => θ x - (L x).im, by fun_prop, fun t v => by simp only [hθp, hLp], fun x => ?_⟩
    obtain ⟨r, hr, he⟩ := h x
    obtain ⟨s, hs, hΩ⟩ : ∃ s : ℝ, 0 < s ∧ holomorphicVolume (i x) ![fderiv ℝ i x (1, 0),
        fderiv ℝ i x (0, 1), fderiv ℝ i x (0, Complex.I)] =
          s * Complex.exp ((θ x - (L x).im : ℝ) * Complex.I) := by
      refine ⟨r / Real.exp (L x).re, by positivity, mul_left_cancel₀ (Complex.exp_ne_zero (L x)) ?_⟩
      rw [← hval, he, hexp, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      push_cast
      field_simp [Complex.exp_ne_zero]
    simp only [hΩ]
    exact ⟨by simp [hs.ne', Complex.exp_ne_zero], by simp [Complex.norm_exp, abs_of_pos hs]⟩

open StatementNotions.HolomorphicVolumeForm in
/-- **Every continuous phase is periodic** on a solid torus of zero Maslov class, not only one. -/
theorem phase_periodic_of_hasZeroMaslovClass {i : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (h : HasZeroMaslovClass i) {θ : ℝ × ℂ → ℝ} (hθ : Continuous θ)
    (e : ∀ x, ∃ r : ℝ, 0 < r ∧ holomorphicVolume (i x) ![fderiv ℝ i x (1, 0),
      fderiv ℝ i x (0, 1), fderiv ℝ i x (0, Complex.I)] = r * Complex.exp (θ x * Complex.I))
    (t : ℝ) (v : ℂ) : θ (t + 2 * π, v) = θ (t, v) := by
  obtain ⟨-, -, -, θ₀, h₀, hp, hΩ⟩ := h
  have hexp : ∀ x, Complex.exp (θ x * Complex.I) = Complex.exp (θ₀ x * Complex.I) := fun x => by
    obtain ⟨r, hr, he⟩ := e x
    have h2 := (hΩ x).2
    rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      norm_of_nonneg hr.le] at h2
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h2
  have hd := sub_eq_sub_of_exp_eq (L := fun x => θ x * Complex.I) (M := fun x => θ₀ x * Complex.I)
    (by fun_prop) (by fun_prop) hexp (t + 2 * π, v) (t, v)
  rw [hp, sub_left_inj] at hd
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hd

open scoped Manifold in
/-- **The Lagrangian of a knot has zero Maslov class**: every knot of the three-sphere has a
Lagrangian solid torus in the resolved conifold with end on its unit conormal. -/
theorem exists_knot_hasZeroMaslovClass
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ i, IsProperSolidTorus i ∧
      IsLagrangianImmersion resolvedConifoldTangent (ResolvedConifoldTest.standardForm 1) i ∧
      IsAsymptoticToConeInConifold
        (unitConormal fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))) i ∧ HasZeroMaslovClass i := by
  obtain ⟨i, -, -, -, h1, -, h2, h3, h4, -⟩ := exists_knotTorus
    (ResolvedConifoldTest.standardForm_isKahlerForm 1 one_pos)
    (ResolvedConifoldTest.standardForm_isAsymptotic 1) K
  exact ⟨i, h1, h2, h4, h3⟩

/-- Without a sphere there is no class of the sphere: the sphere modulo its equator is not
generated by the empty set and a disc. -/
theorem emptySphere_not_isGenerated :
    ¬ IsGeneratedBySphereAndDisc sphere₂ ∅ (Set.range equatorMap) (Set.empty_subset _)
      range_equatorMap_subset := by
  rintro ⟨e, g, b, -, he, -, -⟩
  have := AlgebraicTopology.relativeHomology.subsingleton_of_subset (R := ℤ)
    (Set.empty_subset (∅ : Set (EuclideanSpace ℝ (Fin 3)))) (subset_refl _) 2
  rw [Subsingleton.elim g 0, map_zero, map_zero] at he
  exact zero_ne_one (congrArg Prod.fst he)

/-- Two disjoint spheres: rank two on the first sphere and a second class, but no disc. -/
theorem twoSpheres_not_isGenerated :
    ¬ IsGeneratedBySphereAndDisc
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∪
        Metric.sphere (EuclideanSpace.single 0 3) 1)
      (Metric.sphere 0 1) ∅ Set.subset_union_left (Set.empty_subset _) := by
  rintro ⟨e, g, b, -, -, -, hb⟩
  have hE : Subsingleton
      ((singularChainComplexB ℤ ↥(∅ : Set (EuclideanSpace ℝ (Fin 3)))).homology 1) := by
    have : IsEmpty (TopCat.of ↥(∅ : Set (EuclideanSpace ℝ (Fin 3)))) := ⟨fun x => x.2⟩
    have h0 : CategoryTheory.Limits.IsZero
        ((singularChainComplexB ℤ ↥(∅ : Set (EuclideanSpace ℝ (Fin 3)))).X 1) :=
      (CategoryTheory.Limits.IsZero.iff_id_eq_zero _).2 (SSet.chainComplex_hom_ext fun x =>
        isEmptyElim ((TopCat.toSSetObjEquiv _ _ x) (stdSimplex.vertex 0)))
    exact ModuleCat.isZero_iff_subsingleton.1
      ((CategoryTheory.ShortComplex.exact_iff_isZero_homology _).1
        (((singularChainComplexB ℤ ↥(∅ : Set (EuclideanSpace ℝ (Fin 3)))).sc 1).exact_of_isZero_X₂
          h0))
  exact zero_ne_one (hb.1 (Subsingleton.elim ((fun k : ℤ => k • _) 0) ((fun k : ℤ => k • _) 1)))

/-- A circle at distance four from the origin. -/
def farCircle : Set (EuclideanSpace ℝ (Fin 3)) :=
  (fun x => x + EuclideanSpace.single 2 4) '' Set.range equatorMap

/-- The sphere with a far circle, modulo the equator and that circle: the two generators are
there and the boundary of the second does not generate the loops of the smaller space. -/
theorem sphere_farCircle_not_isGenerated :
    ¬ IsGeneratedBySphereAndDisc (sphere₂ ∪ farCircle) sphere₂ (Set.range equatorMap ∪ farCircle)
      Set.subset_union_left (Set.union_subset_union_left farCircle range_equatorMap_subset) := by
  let τ := Homeomorph.addRight (EuclideanSpace.single (2 : Fin 3) (4 : ℝ))
  have hemb : Topology.IsEmbedding (fun x => τ (equatorMap x)) :=
    τ.isEmbedding.comp equatorMap_isEmbedding
  have hr : farCircle = Set.range fun x => τ (equatorMap x) := by
    rw [farCircle, ← Set.range_comp]
    rfl
  have hC : IsClosed farCircle := by
    rw [hr]
    exact (isCompact_range hemb.continuous).isClosed
  have hd : Disjoint sphere₂ farCircle := by
    rw [Set.disjoint_left]
    rintro _ hs ⟨_, ⟨x, rfl⟩, rfl⟩
    have h := (PiLp.norm_apply_le _ 2).trans_eq (mem_sphere_zero_iff_norm.1 hs)
    simp [equatorMap] at h
  have : Nontrivial ((singularChainComplexB ℤ ↥farCircle).homology 1) := by
    let C := ModuleCat.of ℤ (ULift.{0} ℤ)
    obtain ⟨ψ⟩ := nonempty_singularHomology_sphere_linearEquiv C (d := 1) one_ne_zero
    let f := (Homeomorph.setCongr hr).trans hemb.toHomeomorph.symm
    exact ((singularHomologyLinearEquivOfHomotopyEquiv C 1 f.toHomotopyEquiv).trans
      (ψ.trans (ULift.moduleEquiv : C ≃ₗ[ℤ] ℤ))).toEquiv.nontrivial
  exact not_isGeneratedBySphereAndDisc_union Metric.isClosed_sphere hC hd _ _

/-- The limit of an asymptotic solid torus is a torus. -/
theorem nonempty_homeomorph_torus
    {Λ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
    {i : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (h : IsAsymptoticToCone Λ i) : Nonempty (Circle × Circle ≃ₜ Λ) := by
  obtain ⟨-, -, -, -, -, -, -, -, Z, -, hZ, hper, -, hinj, -, -, rfl, -⟩ := h
  have hq : IsOpenQuotientMap Circle.exp :=
    ⟨fun z => ⟨_, Circle.exp_arg z⟩, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
  let e : C(ℝ × ℝ, Circle × Circle) := Circle.exp.prodMap Circle.exp
  have he : Topology.IsQuotientMap e := (hq.prodMap hq).isQuotientMap
  let g : C(ℝ × ℝ, Set.range Z) := ⟨fun x => ⟨Z x, x, rfl⟩, hZ.continuous.subtype_mk _⟩
  have hg : Function.FactorsThrough g e := fun x y hxy => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst hxy)
    obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd hxy)
    have h₁ : ∀ b, Function.Periodic (fun a => Z (a, b)) (2 * π) := fun b a => (hper a b).1
    have h₂ : ∀ a, Function.Periodic (fun b => Z (a, b)) (2 * π) := fun a b => (hper a b).2
    refine Subtype.ext (show Z (x.1, x.2) = Z (y.1, y.2) from ?_)
    rw [hk, hl]
    exact ((h₁ _).int_mul k _).trans ((h₂ _).int_mul l _)
  let F : C(Circle × Circle, Set.range Z) := he.lift g hg
  have hF : ∀ x, (F (e x)).1 = Z x := fun x =>
    congrArg Subtype.val (DFunLike.congr_fun (he.lift_comp g hg) x)
  have hb : Function.Bijective F := by
    refine ⟨fun x y hxy => ?_, fun ⟨_, x, hx⟩ => ⟨e x, Subtype.ext ((hF x).trans hx)⟩⟩
    obtain ⟨a, rfl⟩ := he.surjective x
    obtain ⟨b, rfl⟩ := he.surjective y
    obtain ⟨k, l, hk, hl⟩ := hinj a b ((hF a).symm.trans ((congrArg Subtype.val hxy).trans (hF b)))
    exact Prod.ext (Circle.exp_eq_exp.2 ⟨k, by simp [← hk]⟩)
      (Circle.exp_eq_exp.2 ⟨l, by simp [← hl]⟩)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hb) F.continuous⟩

/-- A continuous function on a torus whose zero at `p` is isolated keeps its sign near `p`. -/
theorem not_frequently_lt_of_torus {f : Circle × Circle → ℝ} (hf : Continuous f)
    {p : Circle × Circle} (h₀ : f p = 0) (h : ∀ᶠ q in 𝓝 p, f q = 0 → q = p)
    (hpos : ∃ᶠ q in 𝓝 p, 0 < f q) : ¬ ∃ᶠ q in 𝓝 p, f q < 0 := by
  intro hneg
  let e : ℂ → Circle × Circle := fun z => (p.1 * Circle.exp z.re, p.2 * Circle.exp z.im)
  have he : Continuous e := by fun_prop
  have he₀ : e 0 = p := by simp [e]
  have hmap : Filter.map e (𝓝 0) = 𝓝 p := by
    have h₁ : ∀ c : Circle, Filter.map (fun a => c * Circle.exp a) (𝓝 0) = 𝓝 c := fun c => by
      simpa [Function.comp_def] using ((Homeomorph.mulLeft c).isLocalHomeomorph.comp
        isLocalHomeomorph_circleExp).map_nhds_eq 0
    have h₂ := Complex.equivRealProdCLM.toHomeomorph.map_nhds_eq 0
    rw [show e = Prod.map (fun a => p.1 * Circle.exp a) (fun a => p.2 * Circle.exp a) ∘
      Complex.equivRealProdCLM.toHomeomorph from rfl, ← Filter.map_map, h₂]
    change Filter.map _ (𝓝 ((0 : ℝ), (0 : ℝ))) = _
    rw [nhds_prod_eq, ← Filter.prod_map_map_eq', h₁, h₁, ← nhds_prod_eq]
  rw [← hmap, Filter.frequently_map] at hpos hneg
  rw [← hmap, Filter.eventually_map] at h
  have hinj : ∀ᶠ z in 𝓝 (0 : ℂ), e z = p → z = 0 := by
    obtain ⟨U, hU, h0, hi⟩ := isLocalHomeomorph_circleExp.isLocallyInjective 0
    have hre : ∀ᶠ z : ℂ in 𝓝 0, z.re ∈ U :=
      Complex.continuous_re.continuousAt.eventually_mem (hU.mem_nhds h0)
    have him : ∀ᶠ z : ℂ in 𝓝 0, z.im ∈ U :=
      Complex.continuous_im.continuousAt.eventually_mem (hU.mem_nhds h0)
    filter_upwards [hre, him] with z hz hz' hez
    exact Complex.ext (hi hz h0 (by simpa [e] using congrArg Prod.fst hez))
      (hi hz' h0 (by simpa [e] using congrArg Prod.snd hez))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (h.and hinj)
  let G : ℝ × ℝ → ℝ := fun x => f (e (x.1 * Complex.exp (x.2 * Complex.I)))
  have hG : Continuous G := by fun_prop
  have hS : IsPreconnected (Set.Ioo 0 ε ×ˢ (Set.univ : Set ℝ)) :=
    isPreconnected_Ioo.prod isPreconnected_univ
  have hpolar : ∀ z : ℂ, dist z 0 < ε → f (e z) ≠ 0 →
      ∃ x ∈ Set.Ioo 0 ε ×ˢ (Set.univ : Set ℝ), G x = f (e z) := fun z hz hne =>
    ⟨(‖z‖, Complex.arg z), ⟨⟨norm_pos_iff.2 fun h0 => hne (by rw [h0, he₀, h₀]), by simpa using hz⟩,
      trivial⟩, by simp only [G, Complex.norm_mul_exp_arg_mul_I]⟩
  obtain ⟨z, hz, hzε⟩ := (hpos.and_eventually (Metric.ball_mem_nhds 0 hε)).exists
  obtain ⟨w, hw, hwε⟩ := (hneg.and_eventually (Metric.ball_mem_nhds 0 hε)).exists
  obtain ⟨x, hx, hxz⟩ := hpolar z hzε hz.ne'
  obtain ⟨y, hy, hyw⟩ := hpolar w hwε hw.ne
  obtain ⟨u, hu, hu₀⟩ := hS.intermediate_value hy hx hG.continuousOn
    ⟨(hyw.trans_lt hw).le, (hz.trans_eq hxz.symm).le⟩
  have hu1 : ‖(u.1 : ℂ) * Complex.exp (u.2 * Complex.I)‖ = u.1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hu.1.1.le]
  obtain ⟨h1, h2⟩ := hb (y := u.1 * Complex.exp (u.2 * Complex.I)) (by
    rw [dist_zero_right, hu1]; exact hu.1.2)
  exact hu.1.1.ne' (by rw [← hu1, h2 (h1 hu₀), norm_zero])

/-- Viviani's curve on the sphere, which passes twice through `(1, 0, 0, 0)`. -/
def viviani (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[cos t ^ 2, cos t * sin t, sin t, 0]

/-- The covector over Viviani's curve with the coordinates `a`, `b` in a frame of unit normals. -/
def vivianiNormal (t a b : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[0, 0, 0, a] + (b / √(1 + cos t ^ 2)) •
    !₂[sin t ^ 3, -(cos t * (1 + sin t ^ 2)), cos t ^ 2, 0]

/-- The unit conormal of Viviani's curve. -/
def vivianiTorus (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  (viviani x.1, vivianiNormal x.1 (cos x.2) (sin x.2))

/-- They are unit covectors that vanish on the velocity of the curve. -/
theorem range_vivianiTorus_subset : Set.range vivianiTorus ⊆ unitConormal viviani := by
  rintro _ ⟨⟨t, φ⟩, rfl⟩
  have h1 : √(1 + cos t ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  have h2 : √(1 + cos t ^ 2) ^ 2 = 1 + cos t ^ 2 := sq_sqrt (by positivity)
  have hc := hasDerivAt_cos t
  have hs := hasDerivAt_sin t
  have hd : HasDerivAt viviani !₂[-(2 * cos t * sin t), cos t ^ 2 - sin t ^ 2, cos t, 0] t := by
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.2 fun i => ?_)
    fin_cases i
    · exact (hc.pow 2).congr_deriv (by simp)
    · exact (hc.mul hs).congr_deriv (by simp; ring)
    · exact hs
    · exact hasDerivAt_const t 0
  refine ⟨⟨⟨?_, ?_⟩, t, rfl, ?_⟩, ?_⟩
  · rw [EuclideanSpace.norm_eq, sqrt_eq_one]
    simp [vivianiTorus, viviani, Fin.sum_univ_four]
    nlinarith [sin_sq_add_cos_sq t]
  · simp [vivianiTorus, viviani, vivianiNormal, PiLp.inner_apply, Fin.sum_univ_four]
    ring
  · rw [hd.deriv]
    simp [vivianiTorus, vivianiNormal, PiLp.inner_apply, Fin.sum_univ_four]
    linear_combination -(cos t * sin t ^ 2 * (sin φ / √(1 + cos t ^ 2))) * sin_sq_add_cos_sq t
  · refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp [vivianiTorus, vivianiNormal, Fin.sum_univ_four]
    field_simp
    rw [h2, show cos t ^ 4 = (cos t ^ 2) ^ 2 by ring, cos_sq', cos_sq' φ]
    ring


/-- The unit covectors normal to a closed curve with a double point form no torus, so they are not
the limit of a solid torus. -/
theorem viviani_not_isAsymptoticToCone
    (i : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    ¬ IsAsymptoticToCone (Set.range vivianiTorus) i := by
  intro h
  obtain ⟨e⟩ := nonempty_homeomorph_torus h
  let f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ := fun z =>
    z.1 1 * z.1 2 - z.2 1 * z.2 2
  have hf : Continuous f := by fun_prop
  have hval : ∀ x : ℝ × ℝ, f (vivianiTorus x) = cos x.1 *
      (sin x.1 ^ 2 + sin x.2 ^ 2 * cos x.1 ^ 2 * (1 + sin x.1 ^ 2) / (1 + cos x.1 ^ 2)) :=
      fun x => by
    have h1 : (0 : ℝ) < 1 + cos x.1 ^ 2 := by positivity
    have h2 : √(1 + cos x.1 ^ 2) ^ 2 = 1 + cos x.1 ^ 2 := sq_sqrt h1.le
    have h3 : √(1 + cos x.1 ^ 2) ≠ 0 := (sqrt_pos.2 h1).ne'
    have h4 := h1.ne'
    simp only [f, vivianiTorus, viviani, vivianiNormal]
    simp
    field_simp
    rw [h2]
  have hc : Continuous vivianiTorus := by
    have h1 : ∀ t : ℝ, √(1 + cos t ^ 2) ≠ 0 := fun t => (sqrt_pos.2 (by positivity)).ne'
    unfold vivianiTorus viviani vivianiNormal
    fun_prop (disch := simp [h1])
  have hπ : vivianiTorus (π, 0) = vivianiTorus (0, 0) := by
    simp [vivianiTorus, viviani, vivianiNormal]
  let P : Set.range vivianiTorus := ⟨vivianiTorus (0, 0), (0, 0), rfl⟩
  have hcurve : ∀ t : ℝ, vivianiTorus (t, 0) = vivianiTorus (0, 0) → Filter.Tendsto
      (fun φ => e.symm ⟨vivianiTorus (t, φ), (t, φ), rfl⟩) (𝓝[>] 0) (𝓝 (e.symm P)) := fun t ht => by
    have h1 : Continuous fun φ => e.symm ⟨vivianiTorus (t, φ), (t, φ), rfl⟩ :=
      e.symm.continuous.comp ((hc.comp (by fun_prop)).subtype_mk _)
    refine (h1.tendsto' 0 _ ?_).mono_left nhdsWithin_le_nhds
    exact congrArg e.symm (Subtype.ext ht)
  refine not_frequently_lt_of_torus (f := fun q => f (e q)) (p := e.symm P) (by fun_prop)
    ?_ ?_ ?_ ?_
  · simp [P, hval]
  · have h1 : ∀ᶠ q in 𝓝 (e.symm P), 0 < (e q).1.1 0 :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by
        simp [P, vivianiTorus, viviani, vivianiNormal])
    have h2 : ∀ᶠ q in 𝓝 (e.symm P), 0 < (e q).1.2 3 :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by
        simp [P, vivianiTorus, viviani, vivianiNormal])
    filter_upwards [h1, h2] with q hq hq' hq₀
    rw [← e.symm_apply_apply q]
    refine congrArg e.symm (Subtype.ext ?_)
    obtain ⟨x, hx⟩ := (e q).2
    simp only [← hx, hval] at hq hq' hq₀ ⊢
    simp [vivianiTorus, viviani, vivianiNormal] at hq hq'
    have h3 : 0 ≤ sin x.2 ^ 2 * cos x.1 ^ 2 * (1 + sin x.1 ^ 2) / (1 + cos x.1 ^ 2) := by positivity
    have h4 := (mul_eq_zero.1 hq₀).resolve_left (fun h => by simp [h] at hq)
    have hs : sin x.1 = 0 := by nlinarith [sq_nonneg (sin x.1)]
    have hs' : sin x.2 = 0 := by
      rw [hs] at h4
      have h5 : 1 + cos x.1 ^ 2 ≠ 0 := by positivity
      simpa [hq.ne', h5] using h4
    have hcos : cos x.1 ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq x.1]
    have hcos' : cos x.2 = 1 := by nlinarith [sin_sq_add_cos_sq x.2]
    simp [P, vivianiTorus, viviani, vivianiNormal, hs, hs', hcos, hcos']
  · refine (hcurve 0 rfl).frequently (Filter.Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT pi_pos] with φ hφ
    simpa [hval] using pow_pos (sin_pos_of_pos_of_lt_pi hφ.1 hφ.2) 2
  · refine (hcurve π hπ).frequently (Filter.Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT pi_pos] with φ hφ
    simpa [hval] using pow_pos (sin_pos_of_pos_of_lt_pi hφ.1 hφ.2) 2

/-- A closed curve on the sphere with cusps at `t = 0` and `t = π`, the spherical nephroid. -/
def nephroid (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[cos t * (1 + 2 * sin t ^ 2) / 2, sin t ^ 3, √3 / 2 * cos t, 0]

/-- A field of unit normals of the nephroid. -/
def nephroidNormal (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[-(sin t * (1 + 2 * cos t ^ 2) / 2), cos t ^ 3, √3 / 2 * sin t, 0]

/-- The unit covectors of the normal planes of the nephroid. -/
def nephroidTorus (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  (nephroid x.1, cos x.2 • EuclideanSpace.single 3 1 + sin x.2 • nephroidNormal x.1)

/-- They are unit covectors that vanish on the velocity of the curve. -/
theorem range_nephroidTorus_subset : Set.range nephroidTorus ⊆ unitConormal nephroid := by
  rintro _ ⟨⟨t, φ⟩, rfl⟩
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hc := hasDerivAt_cos t
  have hs := hasDerivAt_sin t
  have hd : HasDerivAt nephroid !₂[2 * sin t * cos t ^ 2 - sin t * (1 + 2 * sin t ^ 2) / 2,
      3 * sin t ^ 2 * cos t, -(√3 / 2 * sin t), 0] t := by
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.2 fun i => ?_)
    fin_cases i
    · exact ((hc.mul (((hs.pow 2).const_mul 2).const_add 1)).div_const 2).congr_deriv
        (by simp; ring)
    · exact (hs.pow 3).congr_deriv (by simp)
    · exact (hc.const_mul (√3 / 2)).congr_deriv (by simp)
    · exact hasDerivAt_const t 0
  refine ⟨⟨⟨?_, ?_⟩, t, rfl, ?_⟩, ?_⟩
  · rw [EuclideanSpace.norm_eq, sqrt_eq_one]
    simp [nephroidTorus, nephroid, Fin.sum_univ_four, mul_pow, div_pow, cos_sq']
    ring
  · simp [nephroidTorus, nephroid, nephroidNormal, PiLp.inner_apply, Fin.sum_univ_four]
    linear_combination sin φ * sin t * cos t / 4 * h3 -
      sin φ * sin t * cos t / 2 * sin_sq_add_cos_sq t
  · rw [hd.deriv]
    simp [nephroidTorus, nephroidNormal, PiLp.inner_apply, Fin.sum_univ_four]
    linear_combination sin φ * sin t ^ 2 * ((1 + 2 * cos t ^ 2) / 2 * sin_sq_add_cos_sq t -
      1 / 4 * h3)
  · refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp [nephroidTorus, nephroidNormal, Fin.sum_univ_four, mul_pow, div_pow]
    rw [show (cos t ^ 3) ^ 2 = (cos t ^ 2) ^ 3 by ring, cos_sq', cos_sq' φ]
    ring

/-- The unit covectors of the normal planes of a closed curve with a cusp are a torus, but no
submanifold: an immersion onto them would have at the cusp a differential of rank one.  So they are
not the limit of a solid torus. -/
theorem nephroid_not_isAsymptoticToCone
    (i : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    ¬ IsAsymptoticToCone (Set.range nephroidTorus) i := by
  rintro ⟨-, -, -, -, -, -, -, -, Z, -, hZ, -, himm, -, -, -, hr, -⟩
  obtain ⟨x₀, hx₀⟩ : nephroidTorus (0, 0) ∈ Set.range Z := hr ▸ Set.mem_range_self _
  have hc : ∀ x, ∃ y, nephroidTorus y = Z x := fun x => by
    have : Z x ∈ Set.range nephroidTorus := hr ▸ Set.mem_range_self x
    exact this
  have h3 : 0 < √3 := by positivity
  have h3' : 1 ≤ √3 := one_le_sqrt.2 (by norm_num)
  have hd := (hZ.differentiable (by simp) x₀).hasFDerivAt
  -- a function with a strict minimum at the cusp
  let G : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    -((EuclideanSpace.proj 2).comp (ContinuousLinearMap.fst ℝ _ _) +
      (EuclideanSpace.proj 3).comp (ContinuousLinearMap.snd ℝ _ _))
  have hG : ∀ y, G (nephroidTorus y) - G (nephroidTorus (0, 0)) =
      √3 / 2 * (1 - cos y.1) + (1 - cos y.2) := fun y => by
    simp [G, nephroidTorus, nephroid, nephroidNormal]
    ring
  have hG0 : G.comp (fderiv ℝ Z x₀) = 0 := by
    refine IsLocalMin.hasFDerivAt_eq_zero (f := G ∘ Z) (Filter.Eventually.of_forall fun x => ?_)
      (G.hasFDerivAt.comp x₀ hd)
    obtain ⟨y, hy⟩ := hc x
    have := hG y
    simp only [Function.comp_apply, hx₀, ← hy]
    nlinarith [cos_le_one y.1, cos_le_one y.2]
  have key : ∀ l : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ,
      (∀ y, |l (nephroidTorus y) - l (nephroidTorus (0, 0))| ≤
        5 * (√3 / 2 * (1 - cos y.1) + (1 - cos y.2))) → l.comp (fderiv ℝ Z x₀) = 0 := by
    intro l hl
    refine (l.hasFDerivAt.comp x₀ hd).unique ?_
    have h1 := (G.hasFDerivAt.comp x₀ hd)
    rw [hG0] at h1
    have h2 := h1.isLittleO
    refine HasFDerivAt.of_isLittleO ?_
    refine (Asymptotics.IsBigO.of_bound 5
      (Filter.Eventually.of_forall fun x => ?_)).trans_isLittleO h2
    obtain ⟨y, hy⟩ := hc x
    have h4 := hl y
    rw [← hG y] at h4
    simpa [hx₀, ← hy] using h4.trans (by gcongr; exact le_abs_self _)
  have hb : ∀ y : ℝ × ℝ, 0 ≤ 1 - cos y.1 ∧ 0 ≤ 1 - cos y.2 ∧ sin y.1 ^ 2 ≤ 2 * (1 - cos y.1) ∧
      sin y.2 ^ 2 ≤ 2 * (1 - cos y.2) ∧ 1 - cos y.1 ≤ 2 * (√3 / 2 * (1 - cos y.1)) := fun y => by
    have h1 := cos_le_one y.1
    have h2 := cos_le_one y.2
    refine ⟨by linarith, by linarith, ?_, ?_, by nlinarith⟩
    · nlinarith [sin_sq_add_cos_sq y.1]
    · nlinarith [sin_sq_add_cos_sq y.2]
  have k₁ (k : Fin 4) : ((EuclideanSpace.proj k).comp (ContinuousLinearMap.fst ℝ _ _) :
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).comp (fderiv ℝ Z x₀) = 0 := by
    refine key _ fun y => ?_
    obtain ⟨b1, b2, b3, b4, b5⟩ := hb y
    have h5 := mul_nonneg (abs_nonneg (sin y.1)) (sub_nonneg.2 (abs_sin_le_one y.1))
    have h6 := sq_abs (sin y.1)
    fin_cases k <;> simp [nephroidTorus, nephroid]
    · have h7 := mul_nonneg (sq_nonneg (sin y.1)) b1
      have h8 := mul_nonneg (sq_nonneg (sin y.1)) (neg_le_iff_add_nonneg.1 (neg_one_le_cos y.1))
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have h7 := mul_nonneg h5 (abs_nonneg (sin y.1))
      linarith
    · exact abs_le.2 ⟨by linarith, by linarith⟩
    · linarith
  have k₂ (k : Fin 4) (hk : k ≠ 1) : ((EuclideanSpace.proj k).comp (ContinuousLinearMap.snd ℝ _ _) :
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).comp (fderiv ℝ Z x₀) = 0 := by
    refine key _ fun y => ?_
    obtain ⟨b1, b2, b3, b4, b5⟩ := hb y
    have h5 := sq_nonneg (|sin y.1| - |sin y.2|)
    have h6 := sq_abs (sin y.1)
    have h7 := sq_abs (sin y.2)
    fin_cases k <;> simp [nephroidTorus, nephroidNormal] at hk ⊢
    · have h8 : |sin y.1 * (1 + 2 * cos y.1 ^ 2) / 2| ≤ 2 * |sin y.1| := by
        rw [mul_div_assoc, abs_mul, mul_comm]
        gcongr
        exact abs_le.2 ⟨by nlinarith [sq_nonneg (cos y.1)], by nlinarith [cos_sq_le_one y.1]⟩
      nlinarith [abs_nonneg (sin y.2)]
    · have h8 : |√3 / 2| ≤ 1 := by
        rw [abs_of_pos (by positivity)]
        nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      have h9 := mul_le_mul_of_nonneg_right h8 (abs_nonneg (sin y.1))
      nlinarith [abs_nonneg (sin y.2)]
    · exact abs_le.2 ⟨by linarith, by linarith⟩
  have hz : ∀ u, (fderiv ℝ Z x₀ u).2 1 = 0 → u = 0 := fun u hu => by
    refine (injective_iff_map_eq_zero _).1 (himm x₀) u (Prod.ext ?_ ?_)
    · ext k
      exact DFunLike.congr_fun (k₁ k) u
    · ext k
      by_cases hk : k = 1
      · rw [hk]; exact hu
      · exact DFunLike.congr_fun (k₂ k hk) u
  have e1 := hz ((fderiv ℝ Z x₀ (0, 1)).2 1, -(fderiv ℝ Z x₀ (1, 0)).2 1) (by
    have : ∀ a b : ℝ, fderiv ℝ Z x₀ (a, b) = a • fderiv ℝ Z x₀ (1, 0) + b • fderiv ℝ Z x₀ (0, 1) :=
      fun a b => by rw [← map_smul, ← map_smul, ← map_add]; simp
    rw [this]
    simp
    ring)
  rw [Prod.mk_eq_zero] at e1
  have e2 := hz (0, 1) e1.1
  simp at e2

end

end ConifoldTransition.SolidTorusTest

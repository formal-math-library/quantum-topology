/-
Tests of the topological recursion on a compact Riemann surface.
-/
import Canon.Analysis.Complex.TopologicalRecursion.BergmanKernel
import Canon.Analysis.Complex.TopologicalRecursion.EynardOrantin
import Canon.Lemmas.FurtherTheory.ArctanCurve.Forms
import Canon.Lemmas.FurtherTheory.ArctanCurve.Values
import Canon.Lemmas.FurtherTheory.FigureEightCurve.SpectralCurve
import Canon.Lemmas.FurtherTheory.TorusRoot.Curve
import Canon.Lemmas.Supplements.EynardOrantin.EvenQuotient
import Canon.Lemmas.FurtherNotions.FigureEightComplete
import Canon.Lemmas.FurtherNotions.LogCurve.SquareTorusConstant
import Canon.Lemmas.StatementNotions.EynardOrantin.Airy
import Canon.Lemmas.StatementNotions.EynardOrantin.Classical
import Canon.Lemmas.StatementNotions.EynardOrantin.Parabola
import Canon.Lemmas.StatementNotions.EynardOrantin.Polynomial
import Canon.Lemmas.StatementNotions.EynardOrantin.Sphere
import Canon.Lemmas.ComplementaryLemmas.KTwo.Arctan
import Canon.Lemmas.ComplementaryLemmas.KTwo.Dilogarithm
import Canon.Lemmas.ComplementaryLemmas.KTwo.FigureEight
import Canon.Lemmas.FurtherNotions.TrefoilCurve

/-!
# The topological recursion on a compact Riemann surface

* two meromorphic functions that separate the points define a spectral curve if and only if `du` has
  simple zeros, at which `v` is regular and `dv` is not zero; they satisfy an irreducible polynomial
  equation; a spectral curve for `x` and `y` is one for their logarithms;
* the Bergman kernel is the one normalised on the `A` cycles, and the denominator of the recursion
  kernel is not zero;
* the forms are determined by the cycles and by `du`, `dv`; the branch of `log ℓ` matters for
  `ω^0_1` alone, and there it adds a multiple of `2πi du`;
* `ω^0_3` has its known value and is symmetric; in genus zero the forms are the invariants of the
  affine recursion, which on the Airy curve are its correlation functions;
* the curve of the figure-eight knot, a curve on the sphere with the values of its forms, and one on
  a torus;
* no spectral curve has a double zero of `du`, or a zero of `ℓ` or of `dv` at a ramification point,
  and on none is `ℓ` the zero function;
* the A-spectral curves are spectral curves with a marked point and a torsion symbol: the curve of
  the figure-eight knot with its complete structure is one, and there is one of genus zero, while
  the curve of the trefoil knot and one whose symbol is not torsion are none.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold OnePoint Real

namespace EynardOrantin.Sanity

section General

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g d : ℕ} {x ℓ : X → ℂ} {A B : Fin g → ℝ → X}

/-- Two meromorphic functions that separate almost all points, `ℓ` not being the zero function, define
a spectral curve if and only if the zeros of `du` are simple, `v` is regular there and `dv` is not
zero. -/
theorem nonempty_iff (hAB : IsMarking A B)
    (hm : ∀ a, MeromorphicAt (x ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a) ∧
      MeromorphicAt (ℓ ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a))
    (hi : ∃ s : Set X, s.Finite ∧ InjOn (fun a => (x a, ℓ a)) sᶜ)
    (hℓ : ∃ a, AnalyticAt ℂ (ℓ ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a) ∧ ℓ a ≠ 0) :
    Nonempty (SpectralCurve x ℓ A B d) ↔ ∀ a,
      0 < meromorphicOrderAt (chartCoeff (fun p => dlog x p / d) a) (extChartAt 𝓘(ℂ) a a) →
        deriv (chartCoeff (fun p => dlog x p / d) a) (extChartAt 𝓘(ℂ) a a) ≠ 0 ∧
          AnalyticAt ℂ (ℓ ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a) ∧ ℓ a ≠ 0 ∧
            dlog ℓ a ≠ 0 :=
  nonempty_spectralCurve_iff hAB hm hi hℓ

/-- A spectral curve for `x` and `y` is one for `(log x) / d` and `log y`, if `y` is not the zero
function and has no zero at a branch point. -/
theorem nonempty_of_classical (C : ClassicalSpectralCurve X) (hd : (d : ℂ) ≠ 0)
    (hAB : IsMarking A B)
    (hx : ∀ a, MeromorphicNFAt (C.x ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a))
    (hy : ∀ a, IsBranchPoint C.x a → C.x a ≠ 0 → C.y a ≠ 0)
    (h₀ : ∃ a, AnalyticAt ℂ (C.y ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a) ∧ C.y a ≠ 0) :
    Nonempty (SpectralCurve C.x C.y A B d) :=
  Supplements.ExponentialCurve.nonempty_of_classical C hd hAB hx hy h₀

/-- **Knots**: the geometric component of an A-polynomial is a spectral curve if and only if its
ramification points are simple, `v` is regular there and `dv` is not zero. -/
theorem nonempty_iff_of_isGeometricCurve
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {c : X}
    (hK : Knot.IsGeometricCurve K x ℓ c) (hAB : IsMarking A B) :
    Nonempty (SpectralCurve x ℓ A B) ↔ ∀ a,
      0 < meromorphicOrderAt (chartCoeff (fun p => dlog x p / 2) a) (extChartAt 𝓘(ℂ) a a) →
        deriv (chartCoeff (fun p => dlog x p / 2) a) (extChartAt 𝓘(ℂ) a a) ≠ 0 ∧
          AnalyticAt ℂ (ℓ ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a) ∧ ℓ a ≠ 0 ∧
            dlog ℓ a ≠ 0 :=
  nonempty_spectralCurve_iff hAB
    (fun a => ⟨(hK.meromorphic a).1.meromorphicAt, (hK.meromorphic a).2.meromorphicAt⟩)
    (hK.injOn.imp fun _ hs => ⟨hs.1, fun _ ha _ hb h =>
      hs.2 ha hb (Prod.ext (Prod.ext_iff.1 h).2 (Prod.ext_iff.1 h).1)⟩)
    (exists_regular_of_ne_zero (hK.meromorphic c).2 (by
      obtain ⟨y, μ, l, ρ, -, -, -, -, hl, h⟩ := hK.deforms_faithful
      rw [← h.self_of_nhds.2.2.1, hl]
      exact neg_ne_zero.2 one_ne_zero))

variable (S : SpectralCurve x ℓ A B d)

/-- Two spectral curves with the same functions and cycles have the same forms. -/
theorem form_unique (S' : SpectralCurve x ℓ A B d) {h n : ℕ} (hn : 2 ≤ 2 * h + n) {p : Fin n → X}
    (hp : ∀ i, p i ∉ S.ramification) (hp' : Function.Injective p) : S'.form h n p = S.form h n p :=
  SpectralCurve.form_congr one_ne_zero (one_smul _ _).symm (one_smul _ _).symm hn hp fun _ => hp'

/-- The functions `log x` and `log ℓ` may be exchanged for `2 log x` and `(log ℓ) / 2`. -/
theorem form_sq {y : X → ℂ} (hy : dlog ℓ = (2 : ℂ) • dlog y) {x' : X → ℂ}
    (hx' : dlog x' = (2 : ℂ) • dlog x) (S' : SpectralCurve x' y A B d) {h n : ℕ}
    (hn : 3 ≤ 2 * h + n)
    {p : Fin n → X} (hp : ∀ i, p i ∉ S.ramification) : S'.form h n p = S.form h n p :=
  SpectralCurve.form_congr two_ne_zero hx' hy (by omega) hp fun e => by omega

/-- Another value `v` of `log ℓ` adds an integral multiple of `2πi du` to `ω^0_1 = v du`. -/
theorem form_zero_one {p : X} {v : ℂ} (hv : Complex.exp v = ℓ p) :
    ∃ k : ℤ, v * S.du p = S.form 0 1 (fun _ => p) + k * (2 * π * Complex.I * S.du p) := by
  obtain ⟨k, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (hv.trans (Complex.exp_log (hv ▸ Complex.exp_ne_zero v)).symm)
  exact ⟨k, by rw [SpectralCurve.form]; ring⟩

/-- The recursion gives no number for a surface without points: the value there is `0`. -/
theorem form_of_isEmpty {h n : ℕ} (hn : n = 0) (p : Fin n → X) : S.form h n p = 0 := by
  subst hn
  rw [SpectralCurve.form]

/-- The other forms do not depend on `ω^0_1`: they are the same for every choice of `v`. -/
theorem form_eq_of_recursion {ω : (h n : ℕ) → (Fin n → X) → ℂ}
    (h2 : ∀ p, ω 0 2 p = S.bergman (p 0) (p 1))
    (hω : ∀ h n p, 2 ≤ 2 * h + n → ω h (n + 1) p = ∑ a ∈ S.ramification, residue (fun z =>
      S.kernel a (p 0) z * deriv (S.conj a) z * chartCoeff₂ (fun q q' =>
        (if h = 0 then 0 else ω (h - 1) (n + 2) (Fin.cons q (Fin.cons q' (Fin.tail p)))) +
        ∑ k : Fin (h + 1), ∑ J : Finset (Fin n),
          if (k.1 = 0 ∧ J = ∅) ∨ (k.1 = h ∧ J = Finset.univ) then 0 else
            ω k (J.card + 1) (Fin.cons q (J.subtuple (Fin.tail p))) *
              ω (h - k) (Jᶜ.card + 1) (Fin.cons q' (Jᶜ.subtuple (Fin.tail p))))
        a z (S.conj a z)) (extChartAt 𝓘(ℂ) a a)) {h n : ℕ} (hn : 1 ≤ 2 * h + n)
    (p : Fin (n + 1) → X) : ω h (n + 1) p = S.form h (n + 1) p := by
  induction hL : 2 * h + n using Nat.strong_induction_on generalizing h n with
  | _ L ih =>
  by_cases h1 : h = 0 ∧ n = 1
  · obtain ⟨rfl, rfl⟩ := h1
    rw [h2, SpectralCurve.form]
  rw [hω h n p (by omega), SpectralCurve.form.eq_4 _ _ _ _ (fun _ h h' => by omega)
    (fun _ h h' _ => h1 ⟨h, by omega⟩)]
  simp only [← Finset.card_eq_zero (s := (_ : Finset (Fin n))), ← Finset.card_eq_iff_eq_univ,
    Fintype.card_fin, dite_eq_ite]
  congr! 8 with a _ z q q'
  · exact ite_congr rfl (fun _ => rfl) fun h0 => ih _ (by omega) (by omega) _ rfl
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun J _ =>
      ite_congr rfl (fun _ => rfl) fun h0 => ?_
    have hk := k.isLt
    have hJ : J.card + Jᶜ.card = n := by simp
    rw [ih _ (by omega) (by omega) _ rfl, ih _ (by omega) (by omega) _ rfl]

/-- They stay the same if a constant is added to `v = log ℓ`, that is, if `ℓ` is multiplied by
one. -/
theorem exists_form_const_mul {c : ℂ} (hc : c ≠ 0) :
    ∃ S' : SpectralCurve x (fun p => c * ℓ p) A B d, ∀ {h n : ℕ} {p : Fin n → X}, 2 ≤ 2 * h + n →
      (∀ i, p i ∉ S.ramification) → Function.Injective p → S'.form h n p = S.form h n p := by
  have hd : dlog (fun p => c * ℓ p) = dlog ℓ := funext fun p =>
    logDeriv_const_mul _ c hc
  refine ⟨{ S with
    meromorphic := fun p => ⟨(S.meromorphic p).1, (MeromorphicAt.const c _).mul (S.meromorphic p).2⟩
    exists_finite_injOn := S.exists_finite_injOn.imp fun s hs => ⟨hs.1, fun a ha b hb h =>
      hs.2 ha hb (Prod.ext (Prod.ext_iff.1 h).1 (mul_left_cancel₀ hc (Prod.ext_iff.1 h).2))⟩
    exists_irreducible := exists_irreducible (fun p => (S.meromorphic p).1) fun p =>
      (MeromorphicAt.const c _).mul (S.meromorphic p).2
    exists_regular := S.exists_regular.imp fun a ha =>
      ⟨analyticAt_const.mul ha.1, mul_ne_zero hc ha.2⟩
    regular := fun a ha => ⟨analyticAt_const.mul (S.regular a ha).1,
      mul_ne_zero hc (S.regular a ha).2⟩
    deriv_ne_zero := fun a ha => by
      change deriv (fun z => c * (ℓ ∘ (extChartAt 𝓘(ℂ) a).symm) z) _ ≠ 0
      rw [deriv_const_mul_field]
      exact mul_ne_zero hc (S.deriv_ne_zero a ha) }, fun hn hp hp' =>
    SpectralCurve.form_congr one_ne_zero (one_smul _ _).symm ((one_smul _ _).trans hd).symm hn hp
      fun _ => hp'⟩

/-- The Bergman kernel is the one normalised on the `A` cycles: its integrals over them are zero,
and those over the `B` cycles are `2πi` times the holomorphic forms dual to the `A` cycles. -/
theorem integralAlong_bergman {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hη : IsPeriodData A B η τ) (i : Fin g) {p : X} (hA : ∀ i, p ∉ range (A i))
    (hB : ∀ i, p ∉ range (B i)) : integralAlong (S.bergman p) (A i) = 0 ∧
      integralAlong (S.bergman p) (B i) = 2 * π * Complex.I * η i p :=
  ⟨S.isNormalised.integralAlong_eq_zero i p (hA i),
    FurtherTheory.Marking.integralAlong_cycleB hη S.isNormalised i hA hB⟩

/-- Near a ramification point `v` differs at conjugate points: the recursion kernel has no zero in
its denominator. -/
theorem eventually_denominator_ne_zero {a : X} (ha : a ∈ S.ramification) :
    ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) a a), chartIntegral S.dv a (S.conj a z) z ≠ 0 :=
  SpectralCurve.eventually_chartIntegral_ne_zero ha

/-- At a ramification point the differential of `v` is not zero, so that the values of the forms
have no zero in their denominators. -/
theorem dv_ne_zero {a : X} (ha : a ∈ S.ramification) : S.dv a ≠ 0 :=
  S.dv_ne_zero ha

/-- The form `ω^0_3`. -/
theorem form_zero_three {p : Fin 3 → X} (hp : ∀ i, p i ∉ S.ramification) : S.form 0 3 p =
      ∑ a ∈ S.ramification, S.bergman (p 0) a * S.bergman (p 1) a * S.bergman (p 2) a /
        (deriv (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a) * S.dv a) :=
  SpectralCurve.form_zero_three (fun _ => S.dv_ne_zero) hp

/-- It is symmetric. -/
theorem form_zero_three_symm {p : Fin 3 → X} (hp : ∀ i, p i ∉ S.ramification)
    (σ : Equiv.Perm (Fin 3)) : S.form 0 3 (p ∘ σ) = S.form 0 3 p := by
  rw [form_zero_three S hp, form_zero_three S (p := p ∘ σ) fun i => hp (σ i)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := Equiv.prod_comp σ fun i => S.bergman (p i) a
  rw [Fin.prod_univ_three, Fin.prod_univ_three] at h
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, h]

end General

section Sphere

open Canon.Models.RiemannSphereOnePoint FurtherTheory

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- On the sphere the forms are, in the affine coordinate, the invariants of a spectral curve of
genus zero. -/
theorem isGenusZeroInvariants_form {g d : ℕ} {x ℓ : OnePoint ℂ → ℂ}
    {A B : Fin g → ℝ → OnePoint ℂ} (S : SpectralCurve x ℓ A B d) {R : Finset ℂ}
    (h : (S.ramification : Set (OnePoint ℂ)) = (↑) '' (R : Set ℂ)) :
    IsGenusZeroInvariants (fun s => S.du s) (fun s => S.dv s) R (fun a => S.conj a)
      fun h n p => S.form h n fun i => (p i : OnePoint ℂ) := by
  have hR : Sphere.ramification S = R := Finset.coe_injective (by
    rw [Sphere.ramification, Finset.coe_preimage, h, OnePoint.coe_injective.preimage_image])
  rw [← hR]
  exact Sphere.isGenusZeroInvariants_form (fun h1 => by
    have h2 : (∞ : OnePoint ℂ) ∈ (S.ramification : Set (OnePoint ℂ)) := h1
    rw [h] at h2
    obtain ⟨z, -, hz⟩ := h2
    exact OnePoint.coe_ne_infty z hz) fun _ => S.dv_ne_zero

/-- The same functions give a spectral curve of genus zero in `ℂ* × ℂ*`, whose differentials are the
forms up to the powers of `d` that come from `u = (log x) / d`. -/
theorem exists_genusZeroCurve {g d : ℕ} {x ℓ : OnePoint ℂ → ℂ} {A B : Fin g → ℝ → OnePoint ℂ}
    (S : SpectralCurve x ℓ A B d) (h : ∞ ∉ S.ramification) :
    ∃ C : FurtherNotions.TopologicalRecursion.GenusZeroCurve,
      C.X = (fun s : ℂ => x s) ∧ C.Y = (fun s : ℂ => ℓ s) ∧ ∀ h n (p : Fin n → ℂ),
        C.form h n p = d ^ (2 - 2 * (h : ℤ) - n) * S.form h n fun i => (p i : OnePoint ℂ) :=
  Sphere.exists_genusZeroCurve h fun _ => S.dv_ne_zero

/-- The invariants of the curve `x = s²`, `y = s` of genus zero are the correlation functions of
`TopologicalRecursion.SpectralCurve` times the differentials `dx`. -/
theorem eq_correlator (κ : Matrix (Fin airySpectralCurve.genus) (Fin airySpectralCurve.genus) ℂ)
    {σ : ℂ → ℂ → ℂ} {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ}
    (h : IsGenusZeroInvariants (fun s => 2 * s) (fun _ => 1) {0} σ ω) {g n : ℕ} (hn : 2 ≤ 2 * g + n)
    {p : Fin (n + 1) → ℂ} (hp : ∀ i, p i ≠ 0) :
    ω g (n + 1) p = (∏ i, 2 * p i) * airySpectralCurve.correlator κ g n p :=
  eq_airyCorrelator κ h g n (by omega) p hp fun e => by omega

/-- The functions `m² = (s² - i) / (1 - i s²)` and `ℓ = (1 - i s) / (s - i)` make the sphere a
spectral curve, with the Bergman kernel `ds dt / (s - t)²`, two ramification points and these values
of its recursion kernel and its forms. -/
theorem exists_arctanCurve :
    ∃ S : SpectralCurve
        (fun p => p.elim Complex.I fun s => (s ^ 2 - Complex.I) / (1 - Complex.I * s ^ 2))
        (fun p => p.elim (-Complex.I) fun s => (1 - Complex.I * s) / (s - Complex.I))
        (Fin.elim0 : Fin 0 → ℝ → OnePoint ℂ) Fin.elim0,
      (∀ s t : ℂ, S.bergman s t = 1 / (s - t) ^ 2) ∧
        (∀ p, p ∈ S.ramification ↔ p = (0 : ℂ) ∨ p = ∞) ∧
        S.conj (0 : ℂ) = Neg.neg ∧ S.kernel (0 : ℂ) (2 : ℂ) 1 = -1 / (3 * π) ∧
        S.form 0 3 (fun _ => (2 : ℂ)) = -63 / 256 ∧ S.form 1 1 (fun _ => (2 : ℂ)) = -67 / 512 := by
  refine ⟨ArctanCurve.curve, fun _ _ => rfl, fun p => by simp [ArctanCurve.curve,
    ArctanCurve.ramification], rfl, ?_, ?_, ?_⟩
  · show -(1 / 2) * ((1 - -1) * ∫ t in (0 : ℝ)..1, chartCoeff (SphereForms.bergman (2 : ℂ))
      (0 : ℂ) (-1 + (t : ℂ) * (1 - -1))) / ((1 - -1) * (∫ t in (0 : ℝ)..1,
        chartCoeff (dlog ArctanCurve.ℓ) (0 : ℂ) (-1 + (t : ℂ) * (1 - -1))) *
          chartCoeff (fun p => dlog ArctanCurve.x p / 2) (0 : ℂ) 1) = _
    rw [ArctanCurve.integral_bergman, ArctanCurve.integral_dlog_ℓ, SphereForms.chartCoeff_coe,
      ArctanCurve.dlog_x_one]
    have := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have := Complex.I_ne_zero
    field_simp
    norm_num [Complex.I_sq]
  · exact (ArctanCurve.form_zero_three fun _ => two_ne_zero).trans (by norm_num)
  · exact (ArctanCurve.form_one_one two_ne_zero).trans (by norm_num)

/-- There is no spectral curve where `u` is ramified of order three, as at `s = 0` for
`x = 1 + s³`. -/
theorem isEmpty_cubic {ℓ : OnePoint ℂ → ℂ} {g : ℕ} {A B : Fin g → ℝ → OnePoint ℂ} :
    IsEmpty (SpectralCurve (fun p => p.elim 0 fun s => 1 + s ^ 3) ℓ A B) := ⟨fun S => by
  have h1 := (S.mem_ramification _).2 ((Parabola.pos_iff three_ne_zero _).2 ⟨rfl, by simp⟩)
  have h2 : deriv (chartCoeff (fun p => dlog (Parabola.x 3) p / 2) ((0 : ℂ) : OnePoint ℂ))
    (extChartAt 𝓘(ℂ) ((0 : ℂ) : OnePoint ℂ) (0 : ℂ)) ≠ 0 :=
      (S.isDeckInvolution_conj _ h1).2.2.2.2.2.2
  rw [Parabola.chartCoeff_du, SphereForms.extChartAt_coe] at h2
  refine h2 (HasDerivAt.deriv ?_)
  exact ((((hasDerivAt_pow 2 (0 : ℂ)).const_mul ((3 : ℕ) : ℂ)).div
    ((hasDerivAt_pow 3 (0 : ℂ)).const_add 1) (by simp)).div_const 2).congr_deriv (by simp)⟩

/-- There is none where `ℓ` has a zero at a ramification point, as `ℓ = s` for `x = 1 + s²`. -/
theorem isEmpty_parabola {g : ℕ} {A B : Fin g → ℝ → OnePoint ℂ} :
    IsEmpty (SpectralCurve (fun p => p.elim 0 fun s => 1 + s ^ 2) (fun p => p.elim 0 fun s => s)
      A B) := ⟨fun S =>
  (S.regular (0 : ℂ) ((S.mem_ramification _).2
    ((Parabola.pos_iff two_ne_zero _).2 ⟨rfl, one_lt_two⟩))).2 rfl⟩

/-- There is none where `dv` has a zero at a ramification point, as for `x = 1 + s²` and
`ℓ = 1 + s³`, which map the sphere onto a curve with a cusp. -/
theorem isEmpty_cusp {g : ℕ} {A B : Fin g → ℝ → OnePoint ℂ} :
    IsEmpty (SpectralCurve (fun p => p.elim 0 fun s => 1 + s ^ 2)
      (fun p => p.elim 0 fun s => 1 + s ^ 3) A B) := ⟨fun S =>
  S.deriv_ne_zero (0 : ℂ) ((S.mem_ramification _).2
    ((Parabola.pos_iff two_ne_zero _).2 ⟨rfl, one_lt_two⟩)) (by
      rw [SphereForms.extChartAt_coe]
      exact ((hasDerivAt_pow 3 (0 : ℂ)).const_add 1).deriv.trans (by simp))⟩

/-- There is none where `ℓ` is the zero function, so that `v = log ℓ` has no value. -/
theorem isEmpty_zero {g d : ℕ} {x : OnePoint ℂ → ℂ} {A B : Fin g → ℝ → OnePoint ℂ} :
    IsEmpty (SpectralCurve x (fun _ => 0) A B d) :=
  ⟨fun S => S.exists_regular.elim fun _ h => h.2 rfl⟩

/-- There is none whose functions do not separate the points, as `s²` and `1` do not. -/
theorem isEmpty_const {g : ℕ} {A B : Fin g → ℝ → OnePoint ℂ} :
    IsEmpty (SpectralCurve (fun p => p.elim 0 fun s => s ^ 2) (fun _ => 1) A B) := ⟨fun S => by
  obtain ⟨s, hs, hinj⟩ := S.exists_finite_injOn
  have h1 : (((↑) : ℂ → OnePoint ℂ) ⁻¹' s).Finite := hs.preimage OnePoint.coe_injective.injOn
  obtain ⟨z, hz⟩ := ((h1.union (h1.preimage neg_injective.injOn)).union
    (finite_singleton 0)).infinite_compl.nonempty
  simp only [mem_compl_iff, mem_union, mem_preimage, mem_singleton_iff, not_or] at hz
  have h2 : (z : OnePoint ℂ) = (-z : ℂ) := hinj hz.1.1 hz.1.2 (Prod.ext (by simp) rfl)
  exact hz.2 (self_eq_neg.1 (OnePoint.coe_injective h2))⟩

/-- There is none with a function that is not meromorphic, such as the conjugate of `s` to the left
of the imaginary axis. -/
theorem isEmpty_conj {g : ℕ} {A B : Fin g → ℝ → OnePoint ℂ} :
    IsEmpty (SpectralCurve (fun p => p.elim 0 fun s => 1 + s)
      (fun p => p.elim 1 fun s => if s.re < 0 then starRingEnd ℂ s else 1) A B) := by
  refine ⟨fun S => ?_⟩
  have h0 : MeromorphicAt (fun s : ℂ => if s.re < 0 then starRingEnd ℂ s else 1) (-1) := by
    rw [← SphereForms.extChartAt_coe (-1)]
    exact (S.meromorphic (-1 : ℂ)).2
  have h1 : MeromorphicAt (fun s : ℂ => starRingEnd ℂ s) (-1) :=
    h0.congr (mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset
      ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds (show (-1 : ℂ).re < 0 by simp))
      fun _ h => if_pos h))
  obtain ⟨s, hs⟩ := h1.eventually_analyticAt.exists
  set L := fderiv ℂ (fun s : ℂ => starRingEnd ℂ s) s
  have h2 : L.restrictScalars ℝ = (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
    (hs.differentiableAt.hasFDerivAt.restrictScalars ℝ).unique Complex.conjCLE.hasFDerivAt
  have h3 : L 1 = 1 := by simpa using DFunLike.congr_fun h2 1
  have h4 : L Complex.I = -Complex.I := by simpa using DFunLike.congr_fun h2 Complex.I
  have h5 := L.map_smul Complex.I 1
  rw [smul_eq_mul, mul_one, h3, h4, smul_eq_mul, mul_one] at h5
  exact Complex.I_ne_zero (neg_eq_self.1 h5)

end Sphere

section FigureEight

open FurtherTheory.FigureEightCurve

/-- **The figure-eight knot**: the geometric component of its A-polynomial is a curve of genus one,
and with suitable cycles it is a spectral curve. -/
theorem exists_figureEight :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : RiemannSurface X)
      (_ : CompactSpace X) (_ : ConnectedSpace X) (x ℓ : X → ℂ) (c : X) (A B : Fin 1 → ℝ → X),
      Knot.IsGeometricCurve Knot.figureEight.toSphere x ℓ c ∧ Nonempty (SpectralCurve x ℓ A B) :=
  let ⟨A, B, hAB⟩ := exists_isMarking
  ⟨Surface, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, meridianSq,
    longitude, complete, A, B, FurtherNotions.FigureEightComplete.isGeometricCurve,
    nonempty_spectralCurve hAB⟩

/-- With the complete hyperbolic structure as marked point this curve is an A-spectral curve. -/
theorem exists_isASpectralPoint_figureEight :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : RiemannSurface X)
      (_ : CompactSpace X) (_ : ConnectedSpace X) (x ℓ : X → ℂ) (c : X) (A B : Fin 1 → ℝ → X),
      Knot.IsGeometricCurve Knot.figureEight.toSphere x ℓ c ∧ Nonempty (SpectralCurve x ℓ A B) ∧
        ComplementaryLemmas.IsASpectralPoint x ℓ 2 c :=
  let ⟨A, B, hAB⟩ := exists_isMarking
  ⟨Surface, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, meridianSq,
    longitude, complete, A, B, FurtherNotions.FigureEightComplete.isGeometricCurve,
    nonempty_spectralCurve hAB, ComplementaryLemmas.isASpectralPoint_figureEight⟩

end FigureEight

section ASpectral

/-- On an A-spectral curve the tame symbols of `m ^ d` and `ℓ` are roots of unity: at a point where
these functions have the orders `i` and `j` it is the limit of `(-1) ^ (i j) (m ^ d) ^ j / ℓ ^ i`.
-/
theorem exists_tendsto_of_isASpectralPoint {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] {g d : ℕ} {x ℓ : X → ℂ}
    {A B : Fin g → ℝ → X} (S : SpectralCurve x ℓ A B d) {c : X}
    (hc : ComplementaryLemmas.IsASpectralPoint x ℓ d c) {p : X} {i j : ℤ}
    (hi : meromorphicOrderAt (x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) = i)
    (hj : meromorphicOrderAt (ℓ ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) = j) :
    ∃ ζ : ℂ, IsOfFinOrder ζ ∧
      Tendsto (fun q => (-1) ^ (i * j) * (x q ^ j / ℓ q ^ i)) (𝓝[≠] p) (𝓝 ζ) := by
  obtain ⟨-, -, -, F, _, _, a, b, h, hab⟩ := hc
  exact h.exists_tendsto hab (fun p _ => (S.meromorphic p).1) (fun p _ => (S.meromorphic p).2) hi hj

open FurtherTheory Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- At the point `s = 1` of this curve `m² = ℓ = 1`, but the symbol is not torsion: no point makes
it an A-spectral curve. -/
theorem not_isASpectralPoint_arctanCurve :
    Nonempty (SpectralCurve ArctanCurve.x ArctanCurve.ℓ ArctanCurve.noCycles ArctanCurve.noCycles) ∧
      ArctanCurve.x (1 : ℂ) = 1 ∧ ArctanCurve.ℓ (1 : ℂ) = 1 ∧
      ∀ d c, ¬ ComplementaryLemmas.IsASpectralPoint ArctanCurve.x ArctanCurve.ℓ d c := by
  have h : ∀ z : ℂ, z.im = -1 → z / z = 1 := fun z hz => div_self fun h => by simp [h] at hz
  refine ⟨⟨ArctanCurve.curve⟩, ?_, ?_, ComplementaryLemmas.not_isASpectralPoint_arctanCurve⟩
  · show ((1 : ℂ) ^ 2 - Complex.I) / (1 - Complex.I * 1 ^ 2) = 1
    rw [one_pow, mul_one]
    exact h _ (by simp)
  · show (1 - Complex.I * 1) / (1 - Complex.I) = 1
    rw [mul_one]
    exact h _ (by simp)

open FurtherNotions in
/-- The curve `ℓ m⁶ = -1` of the trefoil knot is a spectral curve with a torsion symbol, but no
A-spectral curve: these are not of the form `ℓ m ^ k = ± 1`. -/
theorem not_isASpectralPoint_trefoilCurve :
    Nonempty (SpectralCurve TrefoilCurve.x TrefoilCurve.ℓ ArctanCurve.noCycles
      ArctanCurve.noCycles) ∧
      ∀ c, ¬ ComplementaryLemmas.IsASpectralPoint TrefoilCurve.x TrefoilCurve.ℓ 2 c := by
  refine ⟨⟨TrefoilCurve.curve⟩, fun c hc =>
    hc.2.2.1 6 ((toFinite {((0 : ℂ) : OnePoint ℂ), ∞}).subset ?_)⟩
  rintro p ⟨m, hm, h⟩
  induction p using OnePoint.rec with
  | infty => simp
  | coe z =>
    refine Or.inl (congrArg _ (by_contra fun hz => h ?_))
    have h1 : m ^ 2 = z := hm
    have h2 : TrefoilCurve.ℓ (z : OnePoint ℂ) = -(z ^ 3)⁻¹ := rfl
    have h3 : m ^ (6 : ℤ) = z ^ 3 := by
      rw [← h1]
      norm_cast
      ring
    rw [h2, h3, neg_mul, inv_mul_cancel₀ (pow_ne_zero 3 hz), neg_one_sq]

open ComplementaryLemmas in
/-- **Genus zero**: with `t = (1 + i s) / 2` the functions `m² = t (1 - t) = (1 + s²) / 4` and
`ℓ = t³` make the sphere an A-spectral curve, as the relation of Steinberg holds for `t` and
`1 - t`.  At the marked point `s = √3` it is `m² = 1` and `ℓ = -1`. -/
theorem isASpectralPoint_dilogarithmCurve :
    Nonempty (SpectralCurve (DilogarithmCurve.x (1 / 4)) DilogarithmCurve.ℓ ArctanCurve.noCycles
      ArctanCurve.noCycles) ∧
      IsASpectralPoint (DilogarithmCurve.x (1 / 4)) DilogarithmCurve.ℓ 2 DilogarithmCurve.point :=
  ⟨⟨{ meromorphic := DilogarithmCurve.meromorphic _
      exists_finite_injOn := DilogarithmCurve.exists_finite_injOn (by norm_num)
      exists_irreducible := exists_irreducible
        (fun p => (DilogarithmCurve.meromorphic (1 / 4) p).1)
        fun p => (DilogarithmCurve.meromorphic (1 / 4) p).2
      exists_regular := ⟨(0 : ℂ), DilogarithmCurve.regular (by simp [DilogarithmCurve.ramification])⟩
      isMarking := Sphere.isMarking _ _
      bergman := SphereForms.bergman
      isNormalised := SphereForms.isNormalised _
      ramification := DilogarithmCurve.ramification
      mem_ramification := DilogarithmCurve.mem_ramification_iff (by norm_num) (by norm_num)
      conj := fun _ z => -z
      isDeckInvolution_conj := fun _ =>
        DilogarithmCurve.isDeckInvolution (by norm_num) (by norm_num)
      regular := fun _ => DilogarithmCurve.regular
      deriv_ne_zero := fun _ => DilogarithmCurve.deriv_ℓ_ne_zero }⟩,
    DilogarithmCurve.isASpectralPoint_two⟩

end ASpectral

section Torus

open TopologicalRecursion.SquareTorusCurve Manifold Manifold.SquareTorus EynardOrantin.Torus
open FurtherTheory

attribute [local instance] riemannSurface

/-- **Genus one**: on the torus `ℂ / L` of the lattice `L = ℤ + iℤ`, with the projection `q` and a
horizontal and a vertical cycle, a multiple `m²` of `℘ - ℘ (1 / 2)` and the inverse `ℓ` of its
translate by `i / 4` give a spectral curve.  It has two ramification points, and its Bergman kernel
is `℘ (z - w) + π`. -/
theorem exists_torusCurve (L : PeriodPair) (h1 : L.ω₁ = 1) (h2 : L.ω₂ = Complex.I) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : RiemannSurface X)
      (_ : CompactSpace X) (_ : ConnectedSpace X) (q : ℂ → X) (x ℓ : X → ℂ) (c : ℂ)
      (S : SpectralCurve x ℓ (fun (_ : Fin 1) (t : ℝ) => q (3 / 4 * Complex.I + t))
        fun _ t => q (1 / 4 + t * Complex.I)),
      Function.Surjective q ∧ (∀ z w, q z = q w ↔ z - w ∈ L.lattice) ∧
        (∀ p, ⇑(extChartAt 𝓘(ℂ) p).symm = q) ∧
        (∀ z ∉ L.lattice, x (q z) = (L.weierstrassP z - L.weierstrassP (1 / 2)) / c) ∧
        (∀ z, ℓ (q z) = (x (q (z - Complex.I / 4)))⁻¹) ∧
        (∀ p, p ∈ S.ramification ↔ p = q (Complex.I / 2) ∨ p = q ((1 + Complex.I) / 2)) ∧
        ∀ z w, S.bergman (q z) (q w) = L.weierstrassP (z - w) + π := by
  classical
  obtain rfl : L = periods := by
    cases L
    cases h1
    cases h2
    rfl
  have hA : cycleA (3 / 4) = fun (_ : Fin 1) (t : ℝ) => proj (3 / 4 * Complex.I + t) := by
    funext i t
    simp [cycleA, loop]
  have hB : cycleB (1 / 4) = fun (_ : Fin 1) (t : ℝ) => proj (1 / 4 + t * Complex.I) := by
    funext i t
    simp [cycleB, loop]
  refine ⟨SquareTorus, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    proj, ?_⟩
  rw [← hA, ← hB]
  refine ⟨_, _, TorusRoot.scale, TorusRoot.curve, fun q => ⟨_, proj_lift q⟩, fun z w => ?_,
    fun p => ?_, fun z hz => TorusRoot.x_proj hz, fun z => ?_, fun p => ?_, fun z w => ?_⟩
  · rw [mem_lattice_iff, TorusRoot.proj_sub, sub_eq_zero]
  · simpa using chartAt_symm p
  · rw [TorusRoot.proj_sub]
    rfl
  · have h : ∀ z : ℂ, (z - 1 / 2).im = 1 / 2 → proj (1 / 2) ≠ proj z := fun z hz h => by
      obtain ⟨a, b, he⟩ := exists_int_of_proj_eq h
      rw [he] at hz
      have h1 : ((2 * b : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
        simp at hz
        push_cast
        linarith
      have := Int.cast_injective h1
      omega
    show p ∈ TorusRoot.ramification ↔ _
    rw [TorusRoot.ramification, halfPeriods, Finset.erase_insert_eq_erase,
      Finset.erase_eq_of_notMem]
    · simp
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h _ (by simp), h _ (by simp)⟩
  · show periods.weierstrassP (lift (proj z) - lift (proj w)) + -SquareTorus.constantC = _
    rw [FurtherNotions.SquareTorus.constantC_eq, neg_neg, add_left_inj]
    refine (periodic_of_proj_eq (fun z l => periods.weierstrassP_add_coe z l) ?_).symm
    rw [TorusRoot.proj_sub, TorusRoot.proj_sub, proj_lift, proj_lift]

end Torus

end EynardOrantin.Sanity

namespace Supplements.SpectralCurveSanity

open EynardOrantin

section General

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g d : ℕ} {x ℓ : X → ℂ} {A B : Fin g → ℝ → X}

/-- The number `d` in `u = (log x) / d` is not zero. -/
theorem exponent_ne_zero (S : SpectralCurve x ℓ A B d) : d ≠ 0 :=
  ExponentialCurve.exponent_ne_zero S

/-- The forms are those of `u = log m` for every power `x = m ^ d` that separates the points with
`ℓ`. -/
theorem form_pow {m : X → ℂ} (S : SpectralCurve m ℓ A B 1)
    (S' : SpectralCurve (fun p => m p ^ d) ℓ A B d)
    (hm : ∀ p, MeromorphicNFAt (m ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)) {h n : ℕ}
    (hn : 3 ≤ 2 * h + n) {p : Fin n → X} (hp : ∀ i, p i ∉ S.ramification) :
    S'.form h n p = S.form h n p :=
  ExponentialCurve.form_pow S (mul_one d).symm S' hm (by omega) hp fun e => by omega

end General

section Sphere

open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- **An equation that is even in `m`**: the functions `m = s³ - 3 s` and `ℓ = s² - 4` with
`m² = (ℓ + 4) (ℓ + 1)²` make the sphere a spectral curve.  The function `m²` does not separate the
points `s` and `-s`, and a second sphere with the coordinate `ℓ`, of which the first is a double
cover, is the spectral curve for `m²` and `ℓ`. -/
theorem exists_evenCurves {A B : Fin 0 → ℝ → OnePoint ℂ} :
    ∃ (S₁ : SpectralCurve (fun p => p.elim 0 fun s => s ^ 3 - 3 * s)
        (fun p => p.elim 0 fun s => s ^ 2 - 4) A B 1)
      (S₂ : SpectralCurve (fun p => p.elim 0 fun t => (t + 4) * (t + 1) ^ 2)
        (fun p => p.elim 0 fun t => t) A B)
      (f : OnePoint ℂ → OnePoint ℂ), f ∞ = ∞ ∧ (∀ s : ℂ, f s = (s ^ 2 - 4 : ℂ)) ∧
        ∀ p, p ∈ S₁.ramification ↔ f p ∈ S₂.ramification := by
  obtain ⟨S₁, S₂, -, -, h⟩ := EvenCurve.exists_curves (A := A) (B := B)
  exact ⟨S₁, S₂, EvenCurve.cover, rfl, fun _ => rfl, fun p => (h p).2.2⟩

/-- The first sphere is no spectral curve for `m²` and `ℓ`. -/
theorem isEmpty_evenCurve_sq {g d : ℕ} {A B : Fin g → ℝ → OnePoint ℂ} :
    IsEmpty (SpectralCurve (fun p => (p.elim 0 fun s => s ^ 3 - 3 * s) ^ 2)
      (fun p => p.elim 0 fun s => s ^ 2 - 4) A B d) :=
  EvenCurve.isEmpty_sq

end Sphere

end Supplements.SpectralCurveSanity

end

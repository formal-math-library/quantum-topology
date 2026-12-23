/-
Tests for the spectral curves of genus zero.
-/
import Canon.Analysis.Complex.TopologicalRecursion.GenusZero.Sanity
import Canon.Lemmas.FurtherNotions.TopologicalRecursion.FiniteZeros
import Canon.Lemmas.FurtherNotions.TopologicalRecursion.LinearCurve
import Canon.Lemmas.FurtherNotions.TopologicalRecursion.Meromorphic
import Canon.Lemmas.FurtherNotions.TopologicalRecursion.QuadraticCurve
import Canon.Lemmas.FurtherNotions.TopologicalRecursion.ThreePoints
import Canon.Lemmas.StatementNotions.TorusKnotCurve.Exists
import Canon.Lemmas.TopologicalRecursion.Reparametrise
import Canon.Models.RiemannSphereOnePoint
import Canon.FurtherNotions.TopologicalRecursion.GenusZeroCurve
import Canon.Lemmas.FurtherNotions.TopologicalRecursion.SecondFunction

/-!
# Tests for the spectral curves of genus zero

* The curves of torus knots exist, with the ramification points, the annulus function and the
  amplitude of genus one of the page.
* The curve `X = s (2 - s)`, `Y = s` exists, with its ramification point, its differentials `dx`,
  `dy` and its `ω₁,₁`, and the curve `X = c s` without ramification points.
* The functions `X` and `Y` are meromorphic functions on the Riemann sphere, and it is proved which
  of them have a curve.
* The functions `dx` and `dy` are the derivatives of `log X` and `log Y`, and the ramification
  points are the zeros of `dx`, but no zeros or poles of `X`.
* The functions `X` and `Y` determine the ramification points and the stable differentials, and
  conjugate points are those with the same value of `X`; a multiple of the coordinate gives the
  curve again.
* The stable differentials do not depend on the coordinate of the projective line, and they do not
  change if `Y` is multiplied by a power of `X`.
* The differential `ω₀,₃` of every curve, by its ramification points.
* There is no curve with `X` constant, with `X` or `Y` an exponential function, with a ramification
  point that is not simple or lies at infinity, or with `dY / Y = 0` at a ramification point.
-/

namespace FurtherNotions.TopologicalRecursion.Sanity

open Filter _root_.TopologicalRecursion Canon.Models.RiemannSphereOnePoint FurtherNotions.Recursion
open scoped Topology

/-- **An example**: the curve `X = s (2 - s)`, `Y = s`, with its only ramification point. -/
theorem exists_quadratic : ∃ S : GenusZeroCurve, S.X = (fun s => s * (2 - s)) ∧ S.Y = id ∧
    S.ramification = {1} := by
  obtain ⟨ω, h⟩ := QuadraticCurve.exists_invariants
  exact ⟨⟨fun s => s * (2 - s), id, _, _, {1}, _, ω,
    meromorphicOn_charts (fun a => by fun_prop) (by fun_prop),
    meromorphicOn_charts MeromorphicAt.id (by fun_prop), rfl, rfl, h⟩, rfl, rfl, rfl⟩

/-- The functions of such curves are the meromorphic functions on the Riemann sphere. -/
theorem isMeromorphic_coe_iff {f : OnePoint ℂ → ℂ} :
    IsMeromorphic (fun s => f s) ↔ RiemannSurface.MeromorphicOn f Set.univ := by
  have h (z : ℂ) : RiemannSurface.MeromorphicAt f z ↔ MeromorphicAt (fun s : ℂ => f s) z := by
    change MeromorphicAt (f ∘ chartZero.symm) (chartZero z) ↔ _
    rw [chartZero_coe]
    rfl
  have h' : RiemannSurface.MeromorphicAt f OnePoint.infty ↔
      MeromorphicAt (fun w : ℂ => f (w⁻¹ : ℂ)) 0 := by
    change MeromorphicAt (f ∘ chartInfty.symm) (chartInfty OnePoint.infty) ↔ _
    rw [chartInfty_apply, sphereInv_infty, chartZero_coe]
    refine MeromorphicAt.meromorphicAt_congr ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [Function.comp_apply, chartInfty_symm_apply, sphereInv_coe_of_ne hw]
  exact isMeromorphic_iff.trans ⟨fun hf x _ => x.rec (h'.2 hf.2) fun z => (h z).2 (hf.1 z),
    fun hf => ⟨fun z => (h z).1 (hf z trivial), h'.1 (hf _ trivial)⟩⟩

/-- The recursion is the one for `dX / X` and `dY / Y`. -/
theorem isGenusZeroInvariants_logDeriv (S : GenusZeroCurve) :
    IsGenusZeroInvariants (logDeriv S.X) (logDeriv S.Y) S.ramification S.conj S.form :=
  S.dx_eq ▸ S.dy_eq ▸ S.isGenusZeroInvariants

/-- Its differentials are logarithmic derivatives. -/
theorem quadratic_dx_dy {S : GenusZeroCurve} (hX : S.X = fun s => s * (2 - s)) (hY : S.Y = id) :
    S.dx 3 = 4 / 3 ∧ S.dy 3 = 1 / 3 := by
  rw [S.dx_eq, S.dy_eq, hX, hY, QuadraticCurve.logDeriv_X, logDeriv_apply]
  norm_num

/-- Its differential `ω₁,₁` at the point `1 + u`. -/
theorem quadratic_one_one {S : GenusZeroCurve} (hX : S.X = fun s => s * (2 - s)) (hY : S.Y = id)
    {u : ℂ} (hu : u ≠ 0) : S.form 1 1 (fun _ => 1 + u) = (4 / (3 * u ^ 2) - 1 / u ^ 4) / 16 :=
  QuadraticCurve.apply_one_one (hX ▸ hY ▸ isGenusZeroInvariants_logDeriv S) hu

/-- Its differential `ω₀,₃` at the points `1 + u`, `1 + v` and `1 + w`, the residue of the two
products of bidifferentials. -/
theorem quadratic_zero_three {S : GenusZeroCurve} (hX : S.X = fun s => s * (2 - s)) (hY : S.Y = id)
    {u v w : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    S.form 0 3 ![1 + u, 1 + v, 1 + w] = -1 / (2 * u ^ 2 * v ^ 2 * w ^ 2) :=
  QuadraticCurve.apply_zero_three (hX ▸ hY ▸ isGenusZeroInvariants_logDeriv S) hu hv hw

/-- Its differential `ω₁,₂` at the points `1 + u` and `1 + v`: here the bracket has `ω₀,₃` and the
products of `ω₀,₂` and `ω₁,₁`.  It is symmetric in the two points. -/
theorem quadratic_one_two {S : GenusZeroCurve} (hX : S.X = fun s => s * (2 - s)) (hY : S.Y = id)
    {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) : S.form 1 2 ![1 + u, 1 + v] =
      (5 / (u ^ 6 * v ^ 2) + 3 / (u ^ 4 * v ^ 4) + 5 / (u ^ 2 * v ^ 6) - 8 / (u ^ 4 * v ^ 2) -
        8 / (u ^ 2 * v ^ 4) + 3 / (u ^ 2 * v ^ 2)) / 32 :=
  QuadraticCurve.apply_one_two (hX ▸ hY ▸ isGenusZeroInvariants_logDeriv S) hu hv

/-- Where `X` and `Y` avoid the negative half-line, `dx` and `dy` are the derivatives of `log X` and
`log Y`. -/
theorem hasDerivAt_log {S : GenusZeroCurve} {s : ℂ} :
    (DifferentiableAt ℂ S.X s → S.X s ∈ Complex.slitPlane →
      HasDerivAt (fun t => Complex.log (S.X t)) (S.dx s) s) ∧
    (DifferentiableAt ℂ S.Y s → S.Y s ∈ Complex.slitPlane →
      HasDerivAt (fun t => Complex.log (S.Y t)) (S.dy s) s) :=
  ⟨S.dx_eq ▸ fun h => h.hasDerivAt.clog, S.dy_eq ▸ fun h => h.hasDerivAt.clog⟩

/-- At the zeros and poles of `X` the differential `dx` has the value `0`. -/
theorem dx_eq_zero {S : GenusZeroCurve} {s : ℂ} (h : S.X s = 0 ∨ ¬ DifferentiableAt ℂ S.X s) :
    S.dx s = 0 := by
  rw [S.dx_eq, logDeriv_apply]
  rcases h with h | h
  · rw [h, div_zero]
  · rw [deriv_zero_of_not_differentiableAt h, zero_div]

/-- The ramification points are the zeros of `dx`, and `dy` is holomorphic and not zero there. -/
theorem mem_ramification_iff {S : GenusZeroCurve} (a : ℂ) :
    (a ∈ S.ramification ↔ AnalyticAt ℂ S.dx a ∧ S.dx a = 0) ∧
      (a ∈ S.ramification → AnalyticAt ℂ S.dy a ∧ S.dy a ≠ 0) :=
  ⟨S.isGenusZeroInvariants.1.1 a, S.isGenusZeroInvariants.1.2.1 a⟩

/-- At a ramification point the function `X` has neither a zero nor a pole. -/
theorem meromorphicOrderAt_X_eq_zero {S : GenusZeroCurve} {a : ℂ} (ha : a ∈ S.ramification) :
    meromorphicOrderAt S.X a = 0 := by
  obtain ⟨-, -, -, -, h1, -, h2⟩ := (isGenusZeroInvariants_logDeriv S).2.1 a ha
  by_contra h0
  by_cases ht : meromorphicOrderAt S.X a = ⊤
  · have h3 : logDeriv S.X =ᶠ[𝓝[≠] a] fun _ => 0 :=
      (logDeriv_congr_nhdsNE (g := fun _ => 0) (meromorphicOrderAt_eq_top_iff.1 ht)).trans
        (Eventually.of_forall fun z => by simp [logDeriv_apply])
    have h4 := (h1.frequently_eq_iff_eventually_eq analyticAt_const).1 h3.frequently
    exact h2 ((EventuallyEq.deriv_eq h4).trans (deriv_const _ _))
  · have h3 := h1.meromorphicOrderAt_nonneg
    rw [meromorphicOrderAt_logDeriv_eq_neg_one ((isMeromorphic_iff.1 S.isMeromorphic_X).1 a) h0 ht]
      at h3
    exact absurd h3 (by decide)

/-- **A curve without ramification points**: `X = c s`, with any second function. -/
theorem exists_linear {c : ℂ} (hc : c ≠ 0) {Y : ℂ → ℂ} (hY : IsMeromorphic Y) :
    ∃ S : GenusZeroCurve, S.X = (fun s => c * s) ∧ S.Y = Y ∧ S.ramification = ∅ :=
  GenusZeroCurve.exists_linear hc hY

/-- The functions `X` and `Y` determine the ramification points and the stable differentials. -/
theorem form_unique {S S' : GenusZeroCurve} (hX : S.X = S'.X) (hY : S.Y = S'.Y) :
    S.ramification = S'.ramification ∧ ∀ g n, 2 ≤ 2 * g + n → ∀ p : Fin (n + 1) → ℂ,
      (∀ i, p i ∉ S.ramification) → S.form g (n + 1) p = S'.form g (n + 1) p := by
  have h := isGenusZeroInvariants_logDeriv S
  have h' := isGenusZeroInvariants_logDeriv S'
  rw [← hX, ← hY] at h'
  have hR : S.ramification = S'.ramification := Finset.ext fun a => (h.1.1 a).trans (h'.1.1 a).symm
  refine ⟨hR, fun g n hn p hp => ?_⟩
  rw [← hR] at h'
  exact h.apply_eq h' (fun a ha => (h.2.1 a ha).eventually_eq (h'.2.1 a ha)) g n (by omega) p hp
    fun e => absurd e (by omega)

/-- **The differential `ω₀,₃` of every curve**: a sum over the ramification points, each with double
poles in the three points. -/
theorem form_zero_three (S : GenusZeroCurve) {p : Fin 3 → ℂ} (hp : ∀ i, p i ∉ S.ramification) :
    S.form 0 3 p = ∑ a ∈ S.ramification,
      1 / (deriv S.dx a * S.dy a * ((p 0 - a) * (p 1 - a) * (p 2 - a)) ^ 2) :=
  Recursion.apply_zero_three S.isGenusZeroInvariants hp

/-- Near a ramification point the conjugation takes a point to the other one with the same `X`. -/
theorem X_conj {S : GenusZeroCurve} {a : ℂ} (ha : a ∈ S.ramification) (hX : AnalyticAt ℂ S.X a)
    (h0 : S.X a ≠ 0) : ∀ᶠ z in 𝓝[≠] a, S.conj a z ≠ z ∧ S.X (S.conj a z) = S.X z := by
  have h := (isGenusZeroInvariants_logDeriv S).2.1 a ha
  have h1 : deriv S.X a = 0 := (div_eq_zero_iff.1 h.2.2.2.2.2.1).resolve_right h0
  have h2 : deriv (deriv S.X) a ≠ 0 := fun e => h.2.2.2.2.2.2 <| by
    rw [logDeriv, deriv_div hX.deriv.differentiableAt hX.differentiableAt h0, e, h1]
    simp
  exact ((Recursion.isDeckInvolution_logDeriv_iff hX h0 h1 h2).1 h).2.2

/-- A function is meromorphic on the line in every multiple of the coordinate. -/
theorem isMeromorphic_comp_mul {f : ℂ → ℂ} (h : IsMeromorphic f) (k : ℂ) :
    IsMeromorphic fun s => f (k * s) := by
  rw [isMeromorphic_iff] at h ⊢
  refine ⟨fun a => (h.1 (k * a)).comp_analyticAt (by fun_prop), ?_⟩
  have h1 : MeromorphicAt (fun w => f w⁻¹) (k⁻¹ * 0) := by rw [mul_zero]; exact h.2
  have h2 : (fun w => f w⁻¹) ∘ (fun w => k⁻¹ * w) = fun w => f (k * w⁻¹) :=
    funext fun w => by simp [mul_comm]
  exact h2 ▸ h1.comp_analyticAt (g := fun w => k⁻¹ * w) (by fun_prop)

/-- **Another coordinate**: the curve in the coordinate `s / k`, with its differentials. -/
theorem exists_comp_mul (S : GenusZeroCurve) {k : ℂ} (hk : k ≠ 0) :
    ∃ S' : GenusZeroCurve, S'.X = (fun s => S.X (k * s)) ∧ S'.Y = (fun s => S.Y (k * s)) ∧
      ∀ g n p, S'.form g n p = k ^ n * S.form g n fun i => k * p i := by
  have h (f : ℂ → ℂ) : logDeriv (fun s => f (k * s)) = fun s => k * logDeriv f (k * s) :=
    funext fun s => by
      rw [logDeriv_apply, logDeriv_apply, deriv_comp_mul_left, smul_eq_mul, mul_div_assoc]
  have h1 := (isGenusZeroInvariants_logDeriv S).rescale hk one_ne_zero 0
  simp only [one_mul, zero_mul, add_zero, one_zpow, mul_one, ← h] at h1
  exact ⟨⟨_, _, _, _, _, _, _, isMeromorphic_comp_mul S.isMeromorphic_X k,
    isMeromorphic_comp_mul S.isMeromorphic_Y k, rfl, rfl, h1⟩, rfl, rfl, fun g n p => rfl⟩

/-- A logarithmic derivative in another coordinate. -/
theorem logDeriv_comp_analytic (f : ℂ → ℂ) {ψ : ℂ → ℂ} {s : ℂ} (hψ : AnalyticAt ℂ ψ s)
    (hψ' : deriv ψ s ≠ 0) : logDeriv (fun s => f (ψ s)) s = logDeriv f (ψ s) * deriv ψ s := by
  by_cases hf : DifferentiableAt ℂ f (ψ s)
  · exact logDeriv_comp hf hψ.differentiableAt
  · rw [logDeriv_eq_zero_of_not_differentiableAt f _ hf, zero_mul]
    obtain ⟨φ, hφ, hφs, -, -, hr⟩ := exists_localInverse hψ hψ'
    refine logDeriv_eq_zero_of_not_differentiableAt _ s fun h => hf ?_
    rw [← hφs] at h
    exact (h.comp _ hφ.differentiableAt).congr_of_eventuallyEq
      (hr.mono fun t ht => (congrArg f ht).symm)

/-- **Which functions have a curve**: two meromorphic functions `X` and `Y` on the projective line
are those of a spectral curve exactly if the zeros of `dX / X` are simple, `dY / Y` is regular and
not zero there, and none of them lies at infinity. -/
theorem exists_curve_iff {X Y : ℂ → ℂ} (hX : IsMeromorphic X) (hY : IsMeromorphic Y) :
    (∃ S : GenusZeroCurve, S.X = X ∧ S.Y = Y) ↔
      (∀ a, AnalyticAt ℂ (logDeriv X) a → logDeriv X a = 0 →
        deriv (logDeriv X) a ≠ 0 ∧ AnalyticAt ℂ (logDeriv Y) a ∧ logDeriv Y a ≠ 0) ∧
      ¬ Tendsto (fun s => s ^ 2 * logDeriv X s) (Bornology.cobounded ℂ) (𝓝 0) := by
  constructor
  · rintro ⟨S, rfl, rfl⟩
    have h := isGenusZeroInvariants_logDeriv S
    exact ⟨fun a h1 h2 => have ha := (h.1.1 a).2 ⟨h1, h2⟩
      ⟨(h.2.1 a ha).2.2.2.2.2.2, h.1.2.1 a ha⟩, h.1.2.2⟩
  · rintro ⟨h, hi⟩
    have hX' := isMeromorphic_iff.1 hX
    have hinf : MeromorphicAt (fun w => logDeriv X w⁻¹) 0 := by
      refine (hX'.2.logDeriv.mul (g := fun w => -w ^ 2) (by fun_prop)).congr ?_
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
      have h1 := logDeriv_comp_analytic X (analyticAt_inv hw) (by simp [hw])
      rw [deriv_inv] at h1
      rw [Pi.mul_apply, h1]
      field_simp
    have hR := finite_zeros (fun a => (hX'.1 a).logDeriv) hinf (fun a h1 h2 => (h a h1 h2).1) hi
    have hR' a (ha : a ∈ hR.toFinset) := hR.mem_toFinset.1 ha
    choose! σ hσ using fun a ha =>
      exists_isDeckInvolution (hR' a ha).1 (hR' a ha).2 (h a (hR' a ha).1 (hR' a ha).2).1
    exact ⟨⟨X, Y, _, _, hR.toFinset, σ, _, hX, hY, rfl, rfl, isGenusZeroInvariants_pointInvariant
      (fun a ha => (hR' a ha).1) (fun a ha => (h a (hR' a ha).1 (hR' a ha).2).2.1) hσ
      (fun a => hR.mem_toFinset) (fun a ha => (h a (hR' a ha).1 (hR' a ha).2).2.2) hi⟩, rfl, rfl⟩

/-- **Another coordinate** of the projective line: two curves whose functions agree, the first
coordinate being `(α s + β) / (γ s + δ)` in terms of the second, have the same differentials. -/
theorem form_mobius {S S' : GenusZeroCurve} {α β γ δ : ℂ} (hdet : α * δ - β * γ ≠ 0)
    (hX : S'.X = fun s => S.X ((α * s + β) / (γ * s + δ)))
    (hY : S'.Y = fun s => S.Y ((α * s + β) / (γ * s + δ)))
    (hR : ∀ a ∈ S.ramification, α - γ * a ≠ 0) (hR' : ∀ a ∈ S'.ramification, γ * a + δ ≠ 0)
    {g n : ℕ} (hgn : 2 ≤ 2 * g + n) {p : Fin (n + 1) → ℂ} (hp : ∀ i, p i ∉ S'.ramification)
    (hpole : ∀ i, γ * p i + δ ≠ 0) : S'.form g (n + 1) p =
      (∏ i, (α * δ - β * γ) / (γ * p i + δ) ^ 2) *
        S.form g (n + 1) fun i => (α * p i + β) / (γ * p i + δ) := by
  have h (f : ℂ → ℂ) (s : ℂ) (hs : γ * s + δ ≠ 0) :
      logDeriv (fun s => f ((α * s + β) / (γ * s + δ))) s =
        logDeriv f ((α * s + β) / (γ * s + δ)) * ((α * δ - β * γ) / (γ * s + δ) ^ 2) := by
    have h1 := (hasDerivAt_mobius (α := α) (β := β) hs).deriv
    rw [← h1]
    exact logDeriv_comp_analytic f (analyticAt_mobius hs)
      (h1 ▸ div_ne_zero hdet (pow_ne_zero 2 hs))
  exact _root_.TopologicalRecursion.Sanity.invariants_mobius S.isGenusZeroInvariants
    S'.isGenusZeroInvariants hdet
    (fun s hs => by rw [S'.dx_eq, S.dx_eq, hX]; exact h S.X s hs)
    (fun s hs => by rw [S'.dy_eq, S.dy_eq, hY]; exact h S.Y s hs) hR hR' hgn hp hpole

/-- **The second function** matters up to powers of the first: to multiply `Y` by a power of `X`
changes no ramification point and no stable differential. -/
theorem form_mul_zpow {S S' : GenusZeroCurve} (m : ℤ) (hX : S'.X = S.X)
    (hY : S'.Y = fun s => S.Y s * S.X s ^ m) (hX0 : ∀ a, ∀ᶠ s in 𝓝[≠] a, S.X s ≠ 0)
    (hY0 : ∀ a, ∀ᶠ s in 𝓝[≠] a, S.Y s ≠ 0) :
    S'.ramification = S.ramification ∧ ∀ g n, 2 ≤ 2 * g + n → ∀ p : Fin (n + 1) → ℂ,
      (∀ i, p i ∉ S.ramification) → S'.form g (n + 1) p = S.form g (n + 1) p := by
  have hdy : ∀ a, ∀ᶠ s in 𝓝[≠] a, S'.dy s = 1 * S.dy s + (m : ℂ) * S.dx s := fun a => by
    filter_upwards [hX0 a, hY0 a,
      ((isMeromorphic_iff.1 S.isMeromorphic_X).1 a).eventually_analyticAt,
      ((isMeromorphic_iff.1 S.isMeromorphic_Y).1 a).eventually_analyticAt] with s hx hy hx' hy'
    rw [one_mul, S'.dy_eq, S.dy_eq, S.dx_eq, hY, logDeriv_mul (g := fun s => S.X s ^ m) s hy
      (zpow_ne_zero m hx) hy'.differentiableAt (hx'.differentiableAt.zpow (Or.inl hx)),
      logDeriv_fun_zpow hx'.differentiableAt]
  have h := S.isGenusZeroInvariants
  have h' := S'.isGenusZeroInvariants
  have hdx : S'.dx = S.dx := by rw [S'.dx_eq, S.dx_eq, hX]
  rw [hdx] at h'
  have hR : S'.ramification = S.ramification :=
    Finset.ext fun a => (h'.1.1 a).trans (h.1.1 a).symm
  rw [hR] at h'
  -- a multiple of `dx` in `dy` has no difference at conjugate points
  have h2 : IsGenusZeroInvariants S.dx S.dy S.ramification S'.conj S'.form := by
    refine ⟨h.1, h'.2.1, h'.2.2.1, fun g n hgn p hp => ?_⟩
    obtain ⟨v, hv, hval⟩ := h'.2.2.2 g n hgn p hp
    refine ⟨v, fun a ha => ?_, hval⟩
    refine (hv a ha).congr ?_
    have hxa := ((h.1.1 a).1 ha).1
    have hya := (h.1.2.1 a ha).1
    have hA : AnalyticAt ℂ (fun s => 1 * S.dy s + (m : ℂ) * S.dx s) a :=
      (analyticAt_const.fun_mul hya).fun_add (analyticAt_const.fun_mul hxa)
    have hl := ((h'.1.2.1 a ha).1.frequently_eq_iff_eventually_eq hA).1 (hdy a).frequently
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hl
    have hσ := h'.2.1 a ha
    have hlim := hσ.2.1.continuousAt.tendsto
    rw [hσ.1] at hlim
    have hpair : Tendsto (fun z => (z, S'.conj a z)) (𝓝 a) (𝓝 (a, a)) :=
      tendsto_id.prodMk_nhds hlim
    filter_upwards [mem_nhdsWithin_of_mem_nhds hσ.eventually_valueDiff_eq_zero,
      mem_nhdsWithin_of_mem_nhds
        (hpair.eventually (eventually_valueDiff_linear hya hxa 1 (m : ℂ))),
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hε),
      mem_nhdsWithin_of_mem_nhds (hlim.eventually_mem (Metric.ball_mem_nhds a hε))]
      with z e1 e2 e3 e4
    have e1' : valueDiff S.dx z (S'.conj a z) = 0 := e1
    have e2' : valueDiff (fun s => 1 * S.dy s + (m : ℂ) * S.dx s) z (S'.conj a z) =
      1 * valueDiff S.dy z (S'.conj a z) + (m : ℂ) * valueDiff S.dx z (S'.conj a z) := e2
    have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        S'.conj a z + (t : ℂ) * (z - S'.conj a z) ∈ Metric.ball a ε := fun t ht => by
      rw [Set.uIcc_of_le zero_le_one] at ht
      simpa [Complex.real_smul] using (convex_ball a ε).add_smul_sub_mem e4 e3 ht
    have e5 : valueDiff S'.dy z (S'.conj a z) =
        valueDiff (fun s => 1 * S.dy s + (m : ℂ) * S.dx s) z (S'.conj a z) := by
      simp only [valueDiff]
      congr 1
      exact intervalIntegral.integral_congr fun t ht => hb (Metric.mem_ball.1 (hseg t ht))
    have e : valueDiff S'.dy z (S'.conj a z) = valueDiff S.dy z (S'.conj a z) := by
      rw [e5, e2', e1', mul_zero, add_zero, one_mul]
    simp only [kernel, e]
  refine ⟨hR, fun g n hn p hp => ?_⟩
  exact h2.apply_eq h (fun a ha => (h2.2.1 a ha).eventually_eq (h.2.1 a ha)) g n (by omega) p hp
    fun e => absurd e (by omega)

/-! ### The curves of torus knots -/

section TorusKnot

open Homfly.TorusKnot

variable {P Q : ℕ} {γ δ : ℤ} {l : ℂˣ} {S : GenusZeroCurve}

/-- **The curve of the page**, the one of the torus knot `T(P, Q)`, exists for generic `λ = l²`. -/
theorem exists_torusKnot (hP : 0 < P) (hQ : 0 < Q) (h : (P : ℤ) * δ - Q * γ = 1)
    (hl : (l : ℂ) ^ 2 ≠ 1)
    (hD : ((Q : ℂ) * (1 - (l : ℂ) ^ 2) - P * (1 + (l : ℂ) ^ 2)) ^ 2 -
      4 * (l : ℂ) ^ 2 * (P : ℂ) ^ 2 ≠ 0) :
    ∃ S : GenusZeroCurve, S.X = spectralX P Q l ∧ S.Y = spectralY γ δ l :=
  exists_genusZeroCurve hP hQ hl hD fun h' => by linarith

/-- **The branch points of the page**: in the coordinate `w / s` the ramification points are
`q₊` and `q₋`, with the square root `r`. -/
theorem torusKnot_ramification (hP : 0 < P) (hQ : 0 < Q) (hl : (l : ℂ) ^ 2 ≠ 1)
    (hX : S.X = spectralX P Q l) {r : ℂ} (hr : r ^ 2 = ((l : ℂ) ^ 2 - 1) *
      (((l : ℂ) ^ 2 - 1) * Q ^ 2 + 2 * ((l : ℂ) ^ 2 + 1) * Q * P + ((l : ℂ) ^ 2 - 1) * P ^ 2))
    (w : ℂ) : S.ramification.image (fun s => w / s) =
      {w * (r + ((l : ℂ) ^ 2 - 1) * Q + (l : ℂ) ^ 2 * P + P) / (2 * P),
        w * (-r + ((l : ℂ) ^ 2 - 1) * Q + (l : ℂ) ^ 2 * P + P) / (2 * P)} :=
  _root_.TopologicalRecursion.Sanity.torusKnot_ramificationPoints hP hQ hl
    (hX ▸ isGenusZeroInvariants_logDeriv S) w hr

end TorusKnot

/-! ### What is no such curve -/

/-- There is no curve with `X` constant. -/
theorem X_ne_const (S : GenusZeroCurve) (c : ℂ) : S.X ≠ fun _ => c := fun h => by
  have h0 : logDeriv S.X = fun _ => 0 := by
    rw [h]
    exact funext fun s => by simp [logDeriv_apply]
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset S.ramification
  exact ha (((isGenusZeroInvariants_logDeriv S).1.1 a).2 (h0 ▸ ⟨analyticAt_const, rfl⟩))

/-- There is no curve with `X` the exponential function, which is not meromorphic at infinity. -/
theorem X_ne_exp (S : GenusZeroCurve) : S.X ≠ Complex.exp := fun h =>
  not_meromorphicAt_exp_inv (h ▸ (isMeromorphic_iff.1 S.isMeromorphic_X).2)

/-- The second function is meromorphic at infinity too: it is not the exponential function. -/
theorem Y_ne_exp (S : GenusZeroCurve) : S.Y ≠ Complex.exp := fun h =>
  not_meromorphicAt_exp_inv (h ▸ (isMeromorphic_iff.1 S.isMeromorphic_Y).2)

/-- There is no curve with a ramification point of order three. -/
theorem X_ne_cube (S : GenusZeroCurve) : S.X ≠ fun s => 1 + s ^ 3 := fun h => by
  have h0 : logDeriv S.X = fun s => 3 * s ^ 2 / (1 + s ^ 3) := by
    rw [h]
    exact funext fun s => by simp [logDeriv_apply]
  have h1 : AnalyticAt ℂ (fun s : ℂ => 3 * s ^ 2 / (1 + s ^ 3)) 0 := by fun_prop (disch := simp)
  have h := isGenusZeroInvariants_logDeriv S
  have h2 := (h.2.1 0 ((h.1.1 0).2 (h0 ▸ ⟨h1, by simp⟩))).2.2.2.2.2.2
  rw [h0] at h2
  refine h2 ?_
  rw [deriv_fun_div (by fun_prop) (by fun_prop) (by simp)]
  simp

/-- There is no curve with a ramification point at infinity. -/
theorem X_ne_ramified_infinity (S : GenusZeroCurve) : S.X ≠ fun s => 1 + (s ^ 2)⁻¹ := fun h => by
  refine (isGenusZeroInvariants_logDeriv S).1.2.2 ?_
  have hc : ContinuousAt (fun w : ℂ => -2 * w / (1 + w ^ 2)) 0 := by fun_prop (disch := simp)
  have h1 := hc.tendsto.comp (tendsto_inv₀_cobounded (α := ℂ))
  rw [mul_zero, zero_div] at h1
  refine h1.congr' ?_
  filter_upwards [Bornology.eventually_ne_cobounded 0] with s hs
  have h2 : HasDerivAt (fun s : ℂ => 1 + (s ^ 2)⁻¹) (-(2 * s) / (s ^ 2) ^ 2) s := by
    simpa using ((hasDerivAt_pow 2 s).fun_inv (pow_ne_zero 2 hs)).const_add 1
  rw [h, logDeriv_apply, h2.deriv, Function.comp_apply]
  field_simp

/-- There is no curve with `dY / Y = 0` at a ramification point. -/
theorem Y_ne_X (S : GenusZeroCurve) (h : S.X = fun s => s * (2 - s)) : S.Y ≠ S.X := fun h' => by
  have h1 := (QuadraticCurve.mem_iff 1).1 (Finset.mem_singleton_self 1)
  rw [← h] at h1
  have h2 := isGenusZeroInvariants_logDeriv S
  exact (h' ▸ h2.1.2.1 1 ((h2.1.1 1).2 h1)).2 h1.2

end FurtherNotions.TopologicalRecursion.Sanity

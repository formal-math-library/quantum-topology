/-
Tests for the mirror curve of a torus-knot brane.
-/
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotMirrorCurve
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.Annulus
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.AnnulusForm
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.AnnulusPotential
import Canon.Analysis.Complex.TopologicalRecursion.Potential.Sanity
import Canon.Homfly.TorusKnotCurve
import Canon.Lemmas.Homfly.TorusKnot.Curve
import Canon.Lemmas.FurtherNotions.AnnulusForm
import Canon.Lemmas.TopologicalRecursion.PotentialSeries
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Tests for the mirror curve

* the point lies on the curve and `V` is the only solution; values of `V` and `X`;
* the ramification points; `dy` as a rational function, a value, and `dy` at a ramification point;
* the curve of Brini, Eynard and Mariño at `λ = 1/q` with the labels exchanged and `s = -q U`;
* a coordinate `ρ` exists for every `(P, Q)` and `q`, and the others are `ρ (ζ η)` for the `Q`-th
  roots of unity `ζ`; the identity and the zero function are none on the curves where they should
  not be;
* the disc potential along `η ↦ exp η - 1` at `q = 0` is `η`; the annulus potential is `0` for
  linear coordinates and, for `η + η²` at `(1, i/2)`, minus the integral of `1 / (1 + η₁ + η₂)²`,
  which is not `0`;
* at `q = 1` the disc potential vanishes; its coefficients for `P = 0`, `Q = 1`, and those at the
  windings one and two along the coordinate of the curve with `P = Q = 1`; the numbers `B_(0,1)` as
  the coefficients of its divisible part for every coprime `P`, `Q`;
* along that coordinate the annulus potential in closed integrand; the double pole drops out of
  the page's form `C`;
* the form `C` of the mirror curve as a sum over its two ramification points;
  `(η₁ ∂₁ + η₂ ∂₂) W₀,₂ = Q ∫∫ C`; the annulus theorem for the invariants of the brane holds with
  `W₀,₂` and fails with `∫∫ C`;
* the divisible part of a monomial, its uniqueness, and the averaging over roots of unity.
-/

namespace GromovWitten.TorusKnotBrane.MirrorSanity

open Filter TopologicalRecursion
open scoped Topology

/-- The point lies on the curve, and no other `V` does. -/
theorem mirrorV_iff {q U : ℂ} (h : 1 + q * U ≠ 0) (V : ℂ) :
    1 + U + V + q * U * V = 0 ↔ V = mirrorV q U := by
  rw [mirrorV, eq_div_iff h]
  constructor <;> intro h' <;> linear_combination h'

/-- Values: `(0, -1)` is on the curve, at `q = 0` one has `V = -1 - U`, at `q = 1` it is `-1`. -/
theorem mirrorV_values (q U : ℂ) :
    mirrorV q 0 = -1 ∧ mirrorV 0 U = -1 - U ∧ (1 + U ≠ 0 → mirrorV 1 U = -1) := by
  refine ⟨by simp [mirrorV], by simp [mirrorV]; ring, fun h => ?_⟩
  rw [mirrorV, one_mul, neg_div, div_self h]

/-- A value for `P = 1`, `Q = 2`, `q = 3`, `U = 1`: `1 · (-1/2)`. -/
theorem mirrorX_value : mirrorX 1 2 3 1 = -(1 / 2) ∧ mirrorX 2 1 0 1 = 4 := by
  constructor <;> norm_num [mirrorX, mirrorV]

/-- A negative exponent: for `P = -1`, `Q = 2`, `q = 0`, `U = 1` the value is `1 · (-2)⁻¹`. -/
theorem mirrorX_neg : mirrorX (-1) 2 0 1 = -(1 / 2) := by
  norm_num [mirrorX, mirrorV]

/-- A value that sees the exponent of `U`: for `P = 1`, `Q = 2`, `q = 0`, `U = 2` it is
`4 · (-3)`. -/
theorem mirrorX_two : mirrorX 1 2 0 2 = -12 := by
  norm_num [mirrorX, mirrorV]

/-- The derivative of `log V`. -/
theorem logDeriv_mirrorV {q U : ℂ} (h1 : 1 + U ≠ 0) (h2 : 1 + q * U ≠ 0) :
    logDeriv (mirrorV q) U = 1 / (1 + U) - q / (1 + q * U) := by
  have hd : HasDerivAt (mirrorV q)
      ((-1 * (1 + q * U) - -(1 + U) * (q * 1)) / (1 + q * U) ^ 2) U :=
    (((hasDerivAt_id U).const_add 1).fun_neg).fun_div
      (((hasDerivAt_id U).const_mul q).const_add 1) h2
  rw [logDeriv_apply, hd.deriv, mirrorV]
  field_simp
  ring

/-- **The ramification points**: off the zeros and poles the derivative of `X` vanishes at the roots
of `q Q U² + (P + Q + q (Q - P)) U + Q`. -/
theorem deriv_mirrorX_eq_zero_iff (P Q : ℤ) {q U : ℂ} (h0 : U ≠ 0) (h1 : 1 + U ≠ 0)
    (h2 : 1 + q * U ≠ 0) : deriv (mirrorX P Q q) U = 0 ↔
      q * Q * U ^ 2 + (P + Q + q * (Q - P)) * U + Q = 0 := by
  have hV : mirrorV q U ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h2
  have hd : DifferentiableAt ℂ (mirrorV q) U := by
    unfold mirrorV
    fun_prop (disch := assumption)
  have hX : mirrorX P Q q U ≠ 0 := mul_ne_zero (zpow_ne_zero _ h0) (zpow_ne_zero _ hV)
  have hl : logDeriv (mirrorX P Q q) U =
      (q * Q * U ^ 2 + (P + Q + q * (Q - P)) * U + Q) / (U * (1 + U) * (1 + q * U)) := by
    refine (logDeriv_mul (f := fun t => t ^ Q) (g := fun t => mirrorV q t ^ P) U
      (zpow_ne_zero _ h0) (zpow_ne_zero _ hV) (differentiableAt_zpow.2 (Or.inl h0))
      (hd.zpow (Or.inl hV))).trans ?_
    have h3 : 1 + U * q ≠ 0 := by rwa [mul_comm]
    rw [logDeriv_zpow, logDeriv_fun_zpow hd, logDeriv_mirrorV h1 h2]
    field_simp
    ring
  rw [logDeriv_apply, div_eq_div_iff hX (by simp [h0, h1, h2])] at hl
  constructor <;> intro h
  · simpa [h, hX] using hl.symm
  · simpa [h, h0, h1, h2] using hl

/-- Off the zeros and poles `dy = -γ/U - δ (1/(1+U) - q/(1+qU))`. -/
theorem mirrorDy_rational (γ δ : ℤ) {q U : ℂ} (h0 : U ≠ 0) (h1 : 1 + U ≠ 0) (h2 : 1 + q * U ≠ 0) :
    mirrorDy γ δ q U = -(γ / U + δ * (1 / (1 + U) - q / (1 + q * U))) := by
  have hV : mirrorV q U ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h2
  have hd : DifferentiableAt ℂ (mirrorV q) U := by
    unfold mirrorV
    fun_prop (disch := assumption)
  rw [mirrorDy, logDeriv_mul (f := fun t => t ^ γ) (g := fun t => mirrorV q t ^ δ) U
    (zpow_ne_zero _ h0) (zpow_ne_zero _ hV) (differentiableAt_zpow.2 (Or.inl h0))
    (hd.zpow (Or.inl hV)), logDeriv_zpow, logDeriv_fun_zpow hd, logDeriv_mirrorV h1 h2]

/-- For `γ = 0`, `δ = 1`, `q = 0` at `U = 1`: `dy = -1/2`. -/
theorem mirrorDy_value : mirrorDy 0 1 0 1 = -(1 / 2) := by
  rw [mirrorDy_rational 0 1 one_ne_zero (by norm_num) (by norm_num)]
  norm_num

/-- At a zero of `d log X` on the curve one has `P · dy = 1 / U`: `y` is regular there and its
differential is not zero. -/
theorem mirrorDy_at_ramification {P Q : ℕ} {γ δ : ℤ} (hdet : (Q : ℤ) * δ - (P : ℤ) * γ = 1)
    {q U : ℂ} (h0 : U ≠ 0) (h1 : 1 + U ≠ 0) (h2 : 1 + q * U ≠ 0)
    (hU : (Q : ℂ) / U + P * (1 / (1 + U) - q / (1 + q * U)) = 0) :
    (P : ℂ) * mirrorDy γ δ q U = 1 / U := by
  have hd : (Q : ℂ) * δ - (P : ℂ) * γ = 1 := by exact_mod_cast hdet
  rw [mirrorDy_rational γ δ h0 h1 h2]
  linear_combination -(δ : ℂ) * hU + hd / U

/-- The curve of Brini, Eynard and Mariño with `λ = 1/q`, exchanged labels and `s = -q U`. -/
theorem mirror_eq_page {q : ℂ} {l : ℂˣ} (hl : (l : ℂ) ^ 2 * q = 1) (P Q : ℕ) (U : ℂ) :
    mirrorV q U = -Homfly.TorusKnot.conifoldV l (-(q * U)) ∧
      Homfly.TorusKnot.spectralX Q P l (-(q * U)) * (l : ℂ) ^ (P + Q) =
        (-1) ^ (P + Q) * mirrorX P Q q U := by
  have hV : mirrorV q U = -Homfly.TorusKnot.conifoldV l (-(q * U)) := by
    rw [mirrorV, Homfly.TorusKnot.conifoldV,
      show 1 - (l : ℂ) ^ 2 * -(q * U) = 1 + U by linear_combination U * hl, sub_neg_eq_add, neg_div]
  refine ⟨hV, ?_⟩
  have hll : (l : ℂ) ^ ((Q : ℤ) - P) * (l : ℂ) ^ (P + Q) = ((l : ℂ) ^ 2) ^ Q := by
    rw [← zpow_natCast, ← zpow_add₀ l.ne_zero, ← pow_mul, ← zpow_natCast]
    congr 1
    push_cast
    ring
  have hX : Homfly.TorusKnot.spectralX Q P l (-(q * U)) =
      (l : ℂ) ^ ((Q : ℤ) - P) * (-(q * U)) ^ Q *
        Homfly.TorusKnot.conifoldV l (-(q * U)) ^ P := rfl
  rw [hX, mirrorX, zpow_natCast, zpow_natCast, hV, neg_pow (Homfly.TorusKnot.conifoldV l _),
    neg_pow (q * U)]
  calc (l : ℂ) ^ ((Q : ℤ) - P) * ((-1) ^ Q * (q * U) ^ Q) *
        Homfly.TorusKnot.conifoldV l (-(q * U)) ^ P * (l : ℂ) ^ (P + Q)
      = ((l : ℂ) ^ ((Q : ℤ) - P) * (l : ℂ) ^ (P + Q)) * q ^ Q * (-1) ^ Q * U ^ Q *
          Homfly.TorusKnot.conifoldV l (-(q * U)) ^ P := by ring
    _ = _ := by
      have e1 : (-1 : ℂ) ^ P * (-1) ^ P = 1 := by rw [← mul_pow]; norm_num
      rw [hll, ← mul_pow, hl, one_pow, one_mul, pow_add, show (-1 : ℂ) ^ P * (-1) ^ Q *
        (U ^ Q * ((-1) ^ P * Homfly.TorusKnot.conifoldV l (-(q * U)) ^ P)) =
          ((-1 : ℂ) ^ P * (-1) ^ P) * ((-1) ^ Q * U ^ Q *
            Homfly.TorusKnot.conifoldV l (-(q * U)) ^ P) by ring, e1, one_mul]

/-- A coordinate exists for every integer `P`, every `q` and every positive `Q`. -/
theorem exists_isMirrorCoordinate (P : ℤ) {Q : ℕ} (hQ : 0 < Q) (q : ℂ) :
    ∃ ρ, IsMirrorCoordinate P Q q ρ := by
  have hv : AnalyticAt ℂ (fun U : ℂ => (-(1 + U) / (1 + q * U)) ^ P) 0 :=
    AnalyticAt.zpow (by fun_prop (disch := simp)) (by simp)
  obtain ⟨r, hr, hr0, hrP⟩ := exists_analyticAt_root hv (by simp [zpow_ne_zero]) hQ.ne'
  have hξ : HasDerivAt (fun s => s * r s) (1 * r 0 + 0 * deriv r 0) 0 :=
    (hasDerivAt_id (0 : ℂ)).fun_mul hr.differentiableAt.hasDerivAt
  obtain ⟨S, hS, hS0, hS1, -, hSr⟩ := exists_localInverse (τ := fun s => s * r s)
    (analyticAt_id.mul hr) (by simpa [hξ.deriv] using hr0)
  simp only [zero_mul] at hS hS0 hS1 hSr
  refine ⟨S, hQ, hS, hS0, by simpa [hS1, hξ.deriv] using hr0, ?_⟩
  filter_upwards [hSr] with z hz
  rw [mirrorX, zpow_natCast, mirrorV, ← hrP (S z), ← mul_pow, hz]

/-- A function with `g 0 = 0` that is differentiable at `0` and has the `Q`-th power `η^Q` is the
multiplication by a `Q`-th root of unity. -/
theorem eventually_eq_root_mul {g : ℂ → ℂ} {c : ℂ} {Q : ℕ} (hQ : 0 < Q) (h0 : g 0 = 0)
    (hg : HasDerivAt g c 0) (h : ∀ᶠ η in 𝓝 0, g η ^ Q = η ^ Q) :
    c ^ Q = 1 ∧ ∀ᶠ η in 𝓝 0, g η = c * η := by
  have hs : ∀ᶠ η in 𝓝[≠] 0, slope g 0 η ^ Q = 1 := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with η hη hη0
    rw [slope_def_field, h0, sub_zero, sub_zero, div_pow, hη, div_self (pow_ne_zero _ hη0)]
  have hlim := hasDerivAt_iff_tendsto_slope.1 hg
  have hc : c ^ Q = 1 := tendsto_nhds_unique_of_eventuallyEq (hlim.pow Q) tendsto_const_nhds hs
  let S := (Polynomial.nthRootsFinset Q (1 : ℂ)).erase c
  have hS : (S : Set ℂ)ᶜ ∈ 𝓝 c := S.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp [S])
  refine ⟨hc, (eventually_nhdsWithin_iff.1 (hs.and (hlim hS))).mono fun η hη => ?_⟩
  rcases eq_or_ne η 0 with rfl | hη0
  · rw [h0, mul_zero]
  · obtain ⟨h1, h2⟩ := hη hη0
    have h3 : slope g 0 η = c := by
      by_contra hne
      exact h2 (Finset.mem_erase.2 ⟨hne, (Polynomial.mem_nthRootsFinset hQ 1).2 h1⟩)
    rw [← h3, slope_def_field, h0, sub_zero, sub_zero, div_mul_cancel₀ _ hη0]

/-- **The coordinates differ by the choice of the root**: with `ρ` the functions `ρ (ζ η)` for the
`Q`-th roots of unity `ζ` are coordinates, and no others. -/
theorem isMirrorCoordinate_iff {P : ℤ} {Q : ℕ} {q : ℂ} {ρ ρ' : ℂ → ℂ}
    (hρ : IsMirrorCoordinate P Q q ρ) : IsMirrorCoordinate P Q q ρ' ↔
      ∃ ζ : ℂ, ζ ^ Q = 1 ∧ ∀ᶠ η in 𝓝 0, ρ' η = ρ (ζ * η) := by
  obtain ⟨hQ, ha, h0, h1, hX⟩ := hρ
  constructor
  · rintro ⟨-, ha', h0', h1', hX'⟩
    have hs := ha.hasStrictDerivAt
    let g := hs.localInverse ρ _ 0 h1
    have hright : ∀ᶠ x in 𝓝 0, ρ (g x) = x := by
      simpa only [h0] using hs.eventually_right_inverse h1
    have hg : HasDerivAt g (deriv ρ 0)⁻¹ 0 := by
      simpa only [h0] using (hs.to_localInverse h1).hasDerivAt
    have hg0 : g 0 = 0 := by
      have := (hs.eventually_left_inverse h1).self_of_nhds
      rwa [h0] at this
    have hlim : Tendsto ρ' (𝓝 0) (𝓝 0) := by simpa only [h0'] using ha'.continuousAt.tendsto
    have hglim : Tendsto (g ∘ ρ') (𝓝 0) (𝓝 0) := by
      have := hg.continuousAt.tendsto.comp hlim
      rwa [hg0] at this
    have hd : HasDerivAt (g ∘ ρ') ((deriv ρ 0)⁻¹ * deriv ρ' 0) 0 :=
      HasDerivAt.comp 0 (by rwa [h0']) ha'.differentiableAt.hasDerivAt
    have hr : ∀ᶠ η in 𝓝 0, ρ (g (ρ' η)) = ρ' η := hlim.eventually hright
    obtain ⟨hc, h⟩ := eventually_eq_root_mul hQ (by simp [h0', hg0]) hd <| by
      filter_upwards [hr, hX', hglim.eventually hX] with η e1 e2 e3
      rw [← e2, ← e1]
      exact e3.symm
    exact ⟨_, hc, by filter_upwards [hr, h] with η e1 e2 using by rw [← e1]; exact congrArg ρ e2⟩
  · rintro ⟨ζ, hζ, h⟩
    have hζ0 : ζ ≠ 0 := fun e => by simp [e, hQ.ne'] at hζ
    have hlim : Tendsto (fun η => ζ * η) (𝓝 0) (𝓝 0) :=
      (continuous_const.mul continuous_id).tendsto' _ _ (mul_zero _)
    refine ⟨hQ, AnalyticAt.congr (AnalyticAt.fun_comp (by rwa [id, mul_zero])
      (analyticAt_const.fun_mul analyticAt_id)) (h.mono fun η e => e.symm),
      by rw [h.self_of_nhds, mul_zero, h0], ?_, ?_⟩
    · rw [EventuallyEq.deriv_eq h, deriv_comp_mul_left ζ ρ, mul_zero, smul_eq_mul]
      exact mul_ne_zero hζ0 h1
    · filter_upwards [h, hlim.eventually hX] with η e1 e2
      rw [e1, e2, mul_pow, hζ, one_mul]

/-- On the curve with `P = 0`, `Q = 1` the coordinate is `U` itself, on that with `P = Q = 1`,
`q = 1` it is `-U`; there the identity is no coordinate, and nowhere is the zero function. -/
theorem isMirrorCoordinate_examples (q : ℂ) :
    IsMirrorCoordinate 0 1 q id ∧ IsMirrorCoordinate 1 1 1 (fun η => -η) ∧
      ¬ IsMirrorCoordinate 1 1 1 id ∧ ∀ P Q, ¬ IsMirrorCoordinate P Q q fun _ => 0 := by
  have hne : ∀ᶠ η in 𝓝 (0 : ℂ), 1 + η ≠ 0 ∧ 1 + -η ≠ 0 :=
    ((Continuous.continuousAt (by fun_prop)).eventually_ne (by simp)).and
      ((Continuous.continuousAt (by fun_prop)).eventually_ne (by simp))
  refine ⟨⟨one_pos, analyticAt_id, rfl, by simp, by simp [mirrorX]⟩,
    ⟨one_pos, analyticAt_id.neg, neg_zero, by simp, ?_⟩, fun h => ?_,
    fun P Q h => h.2.2.2.1 (by simp)⟩
  · filter_upwards [hne] with η hη
    rw [mirrorX, Nat.cast_one, zpow_one, zpow_one, (mirrorV_values 1 (-η)).2.2 hη.2]
    ring
  · have h4 := (h.2.2.2.2.and hne).filter_mono (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    obtain ⟨η, ⟨h5, h6, -⟩, h7⟩ := (h4.and eventually_mem_nhdsWithin).exists
    rw [id_eq, mirrorX, Nat.cast_one, zpow_one, zpow_one, (mirrorV_values 1 η).2.2 h6] at h5
    exact h7 (show η = 0 by linear_combination -(1 / 2 : ℂ) * h5)

/-- On the segment the inner integrand of the disc potential along `exp - 1` is constant. -/
theorem diskPotential_exp (η : Fin 1 → ℂ) :
    diskPotential 0 (fun t => Complex.exp t - 1) η = η 0 := by
  have h1 : (fun t : Fin 1 → ℂ =>
      logDeriv (mirrorV 0) (Complex.exp (t 0) - 1) * deriv (fun t => Complex.exp t - 1) (t 0)) =
      fun _ => 1 := by
    funext t
    rw [logDeriv_mirrorV (by simp [Complex.exp_ne_zero]) (by simp), deriv_sub_const,
      Complex.deriv_exp]
    simp [Complex.exp_ne_zero]
  have hinner : (fun s : Fin 1 → ℂ => -potential (fun t : Fin 1 → ℂ =>
      logDeriv (mirrorV 0) (Complex.exp (t 0) - 1) * deriv (fun t => Complex.exp t - 1) (t 0)) s /
        s 0) = fun s => if s 0 = 0 then 0 else -1 := by
    funext s
    rw [h1, PotentialSanity.potential_one, Fin.prod_univ_one]
    split_ifs with h <;> simp [h]
  rw [diskPotential, hinner]
  rcases eq_or_ne (η 0) 0 with h | h
  · rw [PotentialSanity.potential_eq_zero _ h, h, neg_zero]
  · have hae : ∀ᵐ t : Fin 1 → ℝ ∂MeasureTheory.volume.restrict (Set.Icc 0 1),
        (if (t 0 : ℂ) * η 0 = 0 then 0 else -1 : ℂ) = -1 := by
      refine MeasureTheory.ae_restrict_of_ae ?_
      have h0 : MeasureTheory.volume {t : Fin 1 → ℝ | t 0 = 0} = 0 := by
        have : {t : Fin 1 → ℝ | t 0 = 0} = {0} := by
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact ⟨fun h => funext fun i => by rw [Subsingleton.elim i 0, h]; rfl,
            fun h => by rw [h]; rfl⟩
        rw [this]
        exact MeasureTheory.measure_singleton 0
      filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.1 h0] with t (ht : ¬ t 0 = 0)
      simp [ht, h]
    have hone := PotentialSanity.potential_one η
    simp only [potential, Fin.prod_univ_one] at hone ⊢
    rw [MeasureTheory.integral_congr_ae hae]
    rw [show (∫ _t in Set.Icc (0 : Fin 1 → ℝ) 1, (-1 : ℂ)) =
      -∫ _t in Set.Icc (0 : Fin 1 → ℝ) 1, (1 : ℂ) from MeasureTheory.integral_neg _, mul_neg, hone,
      neg_neg]

/-- At `q = 1` the coordinate `V` is constant and the disc potential vanishes. -/
theorem diskPotential_one (ρ : ℂ → ℂ) (η : Fin 1 → ℂ) : diskPotential 1 ρ η = 0 := by
  have h : ∀ U, logDeriv (mirrorV 1) U = 0 := fun U => by
    by_cases hU : 1 + U = 0
    · simp [logDeriv_apply, mirrorV, hU]
    · rw [logDeriv_mirrorV hU (by simpa using hU)]
      simp
  simp [diskPotential, potential, h]

/-- If the differential of `log V` along `ρ` has the coefficients `b`, the disc potential has
the coefficient `b (w - 1) / w²` at `η^w`. -/
theorem hasDivisiblePart_diskPotential {Q : ℕ} {q : ℂ} {ρ : ℂ → ℂ} {b : ℕ → ℂ}
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun k => b k * z ^ k)
      (logDeriv (mirrorV q) (ρ z) * deriv ρ z)) :
    HasDivisiblePart Q (diskPotential q ρ) fun μ : Fin 1 → ℕ =>
      b (Q * μ 0 - 1) / ((Q * μ 0 : ℕ) : ℂ) ^ 2 := by
  set u : ℂ → ℂ := fun z => logDeriv (mirrorV q) (ρ z) * deriv ρ z
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h
  have hscale : ∀ η : Fin 1 → ℂ, dist η 0 < r → ∀ t ∈ Set.Icc (0 : Fin 1 → ℝ) 1,
      dist (fun i => (t i : ℂ) * η i) 0 < r := fun η hη t ht => by
    refine lt_of_le_of_lt ?_ hη
    rw [dist_zero_right, dist_zero_right, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht.1 i)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ht.2 i)).trans (norm_le_pi_norm η i)
  have hu : ∀ η : Fin 1 → ℂ, dist η 0 < r →
      HasSum (fun e : Fin 1 → ℕ => b (e 0) * ∏ i, η i ^ e i) (u (η 0)) := fun η hη =>
    ((Equiv.funUnique (Fin 1) ℕ).hasSum_iff.2
      (hball ((dist_le_pi_dist η 0 0).trans_lt hη))).congr_fun fun e => by simp
  have hinner := hasSum_potential_of_hasSum (f := fun t : Fin 1 → ℂ => u (t 0))
    (b := fun e => b (e 0))
    (by filter_upwards [Metric.ball_mem_nhds (0 : Fin 1 → ℂ) hr] with η hη
        exact (hu η hη).summable)
    (by filter_upwards [Metric.ball_mem_nhds (0 : Fin 1 → ℂ) hr] with η hη _
        exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc fun t ht =>
          hu _ (hscale η hη t ht))
  set c : (Fin 1 → ℕ) → ℂ := fun e => -(b (e 0) / ((e 0 : ℂ) + 1)) with hcdef
  set I : (Fin 1 → ℂ) → ℂ := potential fun t => u (t 0)
  have hquot : ∀ᶠ η in 𝓝 (0 : Fin 1 → ℂ), η 0 ≠ 0 →
      HasSum (fun e => c e * ∏ i, η i ^ e i) (-I η / η 0) := by
    filter_upwards [hinner] with η hη h0
    have hinj : Function.Injective fun (e : Fin 1 → ℕ) (i : Fin 1) => e i + 1 :=
      fun e e' h => funext fun i => Nat.succ_injective (congrFun h i)
    have h := (hinj.hasSum_iff fun e he => by
      rw [if_neg fun h => he ⟨fun i => e i - 1, funext fun i => ?_⟩, zero_mul]
      have := h i
      show e i - 1 + 1 = e i
      omega).2 hη
    refine (h.neg.div_const (η 0)).congr_fun fun e => ?_
    simp [hcdef]
    field_simp
    ring
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hquot
  have hcη : ∀ᶠ η in 𝓝 (0 : Fin 1 → ℂ), Summable fun e => c e * ∏ i, η i ^ e i := by
    filter_upwards [Metric.ball_mem_nhds (0 : Fin 1 → ℂ) hε] with η hη
    by_cases h0 : η 0 = 0
    · refine summable_of_ne_finset_zero (s := {0}) fun e he => ?_
      rw [Finset.mem_singleton] at he
      have : e 0 ≠ 0 := fun h => he (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
      simp [h0, this]
    · exact (hb hη h0).summable
  have houter := hasSum_potential_of_hasSum (f := fun s : Fin 1 → ℂ => -I s / s 0) hcη (by
    filter_upwards [Metric.ball_mem_nhds (0 : Fin 1 → ℂ) (lt_min hε hr)] with η hη hne
    filter_upwards [MeasureTheory.ae_restrict_of_ae
        (MeasureTheory.Measure.ae_ne MeasureTheory.volume (0 : Fin 1 → ℝ)),
      MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht htI
    refine hb (lt_of_le_of_lt ?_ (hη.trans_le (min_le_left _ _)))
      (mul_ne_zero (Complex.ofReal_ne_zero.2 fun e => ht (funext fun i => ?_)) (hne 0))
    · rw [dist_zero_right, dist_zero_right, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (htI.1 i)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (htI.2 i)).trans (norm_le_pi_norm η i)
    · rw [Subsingleton.elim i 0]
      exact e)
  refine ⟨fun e => b (e 0 - 1) / (e 0 : ℂ) ^ 2, ?_, fun μ => by simp⟩
  filter_upwards [houter] with η hη
  refine hη.neg.congr_fun fun e => ?_
  simp only [Fin.forall_fin_one, Fin.prod_univ_one, hcdef]
  rcases Nat.eq_zero_or_pos (e 0) with h | h
  · simp [h]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero h.ne'
    simp [hk]
    field_simp

/-- On the curve with `P = 0`, `Q = 1`, whose coordinate is `U`, the disc potential has the
coefficients `(-1)^(w-1) (1 - q^w) / w²`. -/
theorem diskPotential_series (q : ℂ) :
    HasDivisiblePart 1 (diskPotential q id) fun μ : Fin 1 → ℕ =>
      (-1) ^ (μ 0 + 1) * (1 - q ^ μ 0) / (μ 0 : ℂ) ^ 2 := by
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun k => (-1) ^ k * (1 - q ^ (k + 1)) * z ^ k)
      (logDeriv (mirrorV q) (id z) * deriv id z) := by
    filter_upwards [(Continuous.tendsto' (f := fun z : ℂ => ‖z‖) (by fun_prop) 0 0
        (by simp)).eventually_lt_const zero_lt_one,
      (Continuous.tendsto' (f := fun z : ℂ => ‖q * z‖) (by fun_prop) 0 0
        (by simp)).eventually_lt_const zero_lt_one] with z h1 h2
    have hne : ∀ y : ℂ, ‖y‖ < 1 → 1 + y ≠ 0 := fun y hy e => by
      rw [eq_neg_of_add_eq_zero_right e, norm_neg, norm_one] at hy
      exact lt_irrefl _ hy
    have g1 := hasSum_geometric_of_norm_lt_one (ξ := -z) (by rwa [norm_neg])
    have g2 := (hasSum_geometric_of_norm_lt_one (ξ := -(q * z)) (by rwa [norm_neg])).mul_left q
    have h := g1.sub g2
    rw [sub_neg_eq_add, sub_neg_eq_add, ← div_eq_mul_inv, ← one_div] at h
    simp only [id_eq, deriv_id, mul_one, logDeriv_mirrorV (hne z h1) (hne _ h2)]
    refine h.congr_fun fun k => ?_
    rw [neg_pow z, neg_pow (q * z)]
    ring
  convert hasDivisiblePart_diskPotential (Q := 1) hb using 2 with μ
  rcases Nat.eq_zero_or_pos (μ 0) with h | h
  · simp [h]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero h.ne'
    simp [hk]
    ring

/-- Along the coordinate of the curve with `P = Q = 1` the disc has the coefficients `q - 1` at
winding one and `-(3 - 4 q + q²) / 4` at winding two. -/
theorem diskPotential_curve_one_one (q : ℂ) {ρ : ℂ → ℂ} (hρ : IsMirrorCoordinate 1 1 q ρ) :
    ∃ a, HasDivisiblePart 1 (diskPotential q ρ) a ∧ a ![1] = q - 1 ∧
      a ![2] = -(3 - 4 * q + q ^ 2) / 4 := by
  obtain ⟨-, hρa, hρ0, -, hρX⟩ := hρ
  have hlim : Tendsto ρ (𝓝 0) (𝓝 0) := by simpa [hρ0] using hρa.continuousAt.tendsto
  have hgood : ∀ᶠ U in 𝓝 (0 : ℂ), 1 + U ≠ 0 ∧ 1 + q * U ≠ 0 :=
    ((by fun_prop : ContinuousAt (fun U : ℂ => 1 + U) 0).eventually_ne (by simp)).and
      ((by fun_prop : ContinuousAt (fun U : ℂ => 1 + q * U) 0).eventually_ne (by simp))
  have hX : ∀ᶠ z in 𝓝 0, ρ z * (1 + ρ z) + z * (1 + q * ρ z) = 0 := by
    filter_upwards [hρX, hlim.eventually hgood] with z hz hne
    simp only [mirrorX, mirrorV, Nat.cast_one, zpow_one] at hz
    rw [mul_div_assoc', div_eq_iff hne.2] at hz
    linear_combination -hz
  have hρd : AnalyticAt ℂ (deriv ρ) 0 := hρa.deriv
  have e1 : ∀ᶠ z in 𝓝 0,
      deriv ρ z * (1 + 2 * ρ z) + (1 + q * ρ z) + z * (q * deriv ρ z) = 0 := by
    filter_upwards [hX.eventually_nhds, hρa.eventually_analyticAt] with z hz ha
    have h1 := ha.differentiableAt.hasDerivAt
    have h2 := ((h1.fun_mul (h1.const_add 1)).fun_add
      ((hasDerivAt_id z).fun_mul ((h1.const_mul q).const_add 1)))
    have h3 := h2.congr_of_eventuallyEq (f₁ := fun _ => 0) (hz.mono fun w hw => hw.symm)
    have := h3.unique (hasDerivAt_const z (0 : ℂ))
    simp only [id, one_mul] at this
    linear_combination this
  have d1 : deriv ρ 0 = -1 := by
    have := e1.self_of_nhds
    simp [hρ0] at this
    linear_combination this
  have d2 : deriv (deriv ρ) 0 = 2 * q - 2 := by
    have h1 := hρa.differentiableAt.hasDerivAt
    have h1' := hρd.differentiableAt.hasDerivAt
    have h2 := ((h1'.fun_mul ((h1.const_mul 2).const_add 1)).fun_add
      ((h1.const_mul q).const_add 1)).fun_add ((hasDerivAt_id (0 : ℂ)).fun_mul (h1'.const_mul q))
    have h3 := h2.congr_of_eventuallyEq (f₁ := fun _ => 0) (e1.mono fun w hw => hw.symm)
    have := h3.unique (hasDerivAt_const (0 : ℂ) (0 : ℂ))
    simp only [id, hρ0, d1] at this
    linear_combination this
  set u : ℂ → ℂ := fun z => (1 / (1 + ρ z) - q / (1 + q * ρ z)) * deriv ρ z
  have hu : AnalyticAt ℂ u 0 := by
    simp only [u]
    fun_prop (disch := simp [hρ0])
  have u1 : deriv u 0 = -3 + 4 * q - q ^ 2 := by
    have h1 := hρa.differentiableAt.hasDerivAt
    have h2 := (((h1.const_add 1).fun_inv (by simp [hρ0])).fun_sub
      ((((h1.const_mul q).const_add 1).fun_inv (by simp [hρ0])).const_mul q)).fun_mul
      hρd.differentiableAt.hasDerivAt
    rw [show u = fun z => ((1 + ρ z)⁻¹ - q * (1 + q * ρ z)⁻¹) * deriv ρ z from
      funext fun z => by simp [u, div_eq_mul_inv], h2.deriv, hρ0, d1, d2]
    ring
  refine ⟨_, hasDivisiblePart_diskPotential
    (b := fun k => PowerSeries.coeff k (taylorSeries u)) ?_, ?_, ?_⟩
  · filter_upwards [hasSum_taylorSeries hu, hlim.eventually hgood] with z hz hne
    rwa [logDeriv_mirrorV hne.1 hne.2]
  · simp [taylorSeries, u, hρ0, d1]
  · norm_num [taylorSeries, iteratedDeriv_one, u1]
    ring

/-- For linear coordinates the potential of the bidifferential vanishes. -/
theorem bidifferentialPotential_linear (c : ℂ) (hc : c ≠ 0) (η : Fin 2 → ℂ) :
    bidifferentialPotential (fun t => c * t) η = 0 := by
  have h : (fun t : Fin 2 → ℂ => deriv (fun t => c * t) (t 0) * deriv (fun t => c * t) (t 1) /
      (c * t 0 - c * t 1) ^ 2 - 1 / (t 0 - t 1) ^ 2) = fun _ => 0 := by
    funext t
    have hd : ∀ x : ℂ, deriv (fun t : ℂ => c * t) x = c := fun x => by simp
    simp only [hd]
    rcases eq_or_ne (t 0) (t 1) with e | e
    · simp [e]
    · have := sub_ne_zero.2 e
      rw [show c * t 0 - c * t 1 = c * (t 0 - t 1) by ring]
      field_simp
      ring
  rw [bidifferentialPotential, h]
  simp [potential]

/-- For `η + η²` the regularised bidifferential is `-1 / (1 + η₁ + η₂)²`. -/
theorem annulus_integrand {a b : ℂ} (h : a ≠ b) (h' : 1 + a + b ≠ 0) :
    deriv (fun t : ℂ => t + t ^ 2) a * deriv (fun t : ℂ => t + t ^ 2) b /
        ((a + a ^ 2) - (b + b ^ 2)) ^ 2 - 1 / (a - b) ^ 2 = -(1 / (1 + a + b) ^ 2) := by
  have hd : ∀ x : ℂ, deriv (fun t : ℂ => t + t ^ 2) x = 1 + 2 * x := fun x => by simp
  have hab := sub_ne_zero.2 h
  rw [hd, hd, show a + a ^ 2 - (b + b ^ 2) = (a - b) * (1 + a + b) by ring]
  field_simp
  ring

/-- For `η + η²` at `(1, i/2)` the potential of the bidifferential is minus the integral of
`1 / (1 + η₁ + η₂)²`, and it is not `0`. -/
theorem bidifferentialPotential_quadratic :
    bidifferentialPotential (fun t => t + t ^ 2) ![1, Complex.I / 2] =
        -potential (fun t => 1 / (1 + t 0 + t 1) ^ 2) ![1, Complex.I / 2] ∧
      bidifferentialPotential (fun t => t + t ^ 2) ![1, Complex.I / 2] ≠ 0 := by
  set η : Fin 2 → ℂ := ![1, Complex.I / 2]
  set f : (Fin 2 → ℝ) → ℂ := fun t => 1 / (1 + (t 0 : ℂ) + (t 1 : ℂ) * (Complex.I / 2)) ^ 2 with hf
  have hz : ∀ t ∈ Set.Icc (0 : Fin 2 → ℝ) 1,
      1 + (t 0 : ℂ) + (t 1 : ℂ) * (Complex.I / 2) ≠ 0 := fun t ht e => by
    have := congrArg Complex.re e
    simp at this
    have := ht.1 0
    simp at this
    linarith
  have hF : potential (fun t => 1 / (1 + t 0 + t 1) ^ 2) η =
      Complex.I / 2 * ∫ t in Set.Icc (0 : Fin 2 → ℝ) 1, f t := by
    simp [potential, η, hf, Fin.prod_univ_two]
  have hA : bidifferentialPotential (fun t => t + t ^ 2) η =
      -(Complex.I / 2 * ∫ t in Set.Icc (0 : Fin 2 → ℝ) 1, f t) := by
    rw [bidifferentialPotential, potential, ← mul_neg, ← MeasureTheory.integral_neg]
    simp only [η, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one]
    congr 1
    refine MeasureTheory.integral_congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.1
      (MeasureTheory.measure_singleton (0 : Fin 2 → ℝ))] with t ht htI
    refine annulus_integrand (fun e => ht ?_) ?_
    · have h1 := congrArg Complex.re e
      have h2 := congrArg Complex.im e
      simp at h1 h2
      exact funext fun i => by fin_cases i <;> simp [h1, h2]
    · simpa [add_assoc] using hz t htI
  refine ⟨by rw [hA, hF], ?_⟩
  rw [hA, neg_ne_zero]
  refine mul_ne_zero (by simp) fun h0 => ?_
  have hcont : ContinuousOn f (Set.Icc (0 : Fin 2 → ℝ) 1) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun t ht => pow_ne_zero 2 (hz t ht)
  have hint : MeasureTheory.IntegrableOn f (Set.Icc (0 : Fin 2 → ℝ) 1) :=
    hcont.integrableOn_compact isCompact_Icc
  have hlow : ∀ t ∈ Set.Icc (0 : Fin 2 → ℝ) 1, (12 / 289 : ℝ) ≤ (f t).re := fun t ht => by
    have a0 := ht.1 0
    have a1 := ht.1 1
    have b0 := ht.2 0
    have b1 := ht.2 1
    simp at a0 a1 b0 b1
    set x := 1 + t 0 with hx
    set y := t 1 / 2 with hy
    have hre : (f t).re = (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2 := by
      have : 1 + (t 0 : ℂ) + (t 1 : ℂ) * (Complex.I / 2) = (x : ℂ) + (y : ℂ) * Complex.I := by
        simp [hx, hy]
        ring
      simp only [hf, this, one_div, Complex.inv_re, Complex.normSq_apply, sq, Complex.mul_re,
        Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [hre, le_div_iff₀ (by positivity)]
    have h3 : x ^ 2 + y ^ 2 ≤ 17 / 4 := by nlinarith
    have h4 : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    have h5 : (x ^ 2 + y ^ 2) ^ 2 ≤ 289 / 16 := by nlinarith
    nlinarith
  have h1 : ∫ t in Set.Icc (0 : Fin 2 → ℝ) 1, (12 / 289 : ℝ) ≤
      ∫ t in Set.Icc (0 : Fin 2 → ℝ) 1, (f t).re :=
    MeasureTheory.setIntegral_mono_on
      (MeasureTheory.integrableOn_const isCompact_Icc.measure_lt_top.ne) hint.re measurableSet_Icc
      hlow
  have h2 : ∫ t in Set.Icc (0 : Fin 2 → ℝ) 1, (f t).re =
      (∫ t in Set.Icc (0 : Fin 2 → ℝ) 1, f t).re := integral_re hint
  rw [h2, h0, MeasureTheory.setIntegral_const] at h1
  simp [MeasureTheory.Measure.real, Real.volume_Icc_pi] at h1
  linarith

/-- The page's `C` differentiates `η₁ η₂ B` along the common scaling of `η₁, η₂`, that is along
`x₁ + x₂` for `x = -Q log η`, and there the double pole drops out.  Along `x₁ - x₂`, the sign
printed on the page, the double pole would stay. -/
theorem annulus_doublePole_scaling :
    (∀ (B : ℂ → ℂ → ℂ) (a b : ℂ), a ≠ b →
      deriv (fun s => s * a * (s * b) * B (s * a) (s * b)) 1 =
        deriv (fun s => s * a * (s * b) * (B (s * a) (s * b) - 1 / (s * a - s * b) ^ 2)) 1) ∧
      deriv (fun s : ℂ => s * 2 * (s⁻¹ * 1) / (s * 2 - s⁻¹ * 1) ^ 2) 1 ≠ 0 := by
  refine ⟨fun B a b h => ?_, ?_⟩
  · have hev : (fun s => s * a * (s * b) * B (s * a) (s * b)) =ᶠ[𝓝 (1 : ℂ)] fun s =>
        s * a * (s * b) * (B (s * a) (s * b) - 1 / (s * a - s * b) ^ 2) + a * b / (a - b) ^ 2 := by
      filter_upwards [eventually_ne_nhds (one_ne_zero (α := ℂ))] with s hs
      have := sub_ne_zero.2 h
      rw [← mul_sub s]
      field_simp
      ring
    rw [hev.deriv_eq, deriv_add_const]
  · have hs := hasDerivAt_id (1 : ℂ)
    have hi := (hs.fun_inv one_ne_zero).mul_const (1 : ℂ)
    have h := ((hs.mul_const 2).fun_mul hi).fun_div
      (((hs.mul_const 2).fun_sub hi).fun_pow 2) (by norm_num [id])
    simp only [id] at h
    rw [h.deriv]
    norm_num

/-- **The branch of the root**: the coordinate `ρ (ζ η)` with a root of unity `ζ` has the annulus
potential of `ρ` at `ζ η₁, ζ η₂`. -/
theorem annulusPotential_root {P : ℤ} {Q : ℕ} {q ζ : ℂ} {ρ : ℂ → ℂ} (hζ : ζ ^ Q = 1)
    (hρ : IsMirrorCoordinate P Q q ρ) (hρ' : IsMirrorCoordinate P Q q fun η => ρ (ζ * η))
    (η : Fin 2 → ℂ) :
    annulusPotential ⟨fun η => ρ (ζ * η), hρ'⟩ η = annulusPotential ⟨ρ, hρ⟩ fun i => ζ * η i := by
  have hζ0 : ζ ≠ 0 := fun e => by simp [e, hρ.1.ne'] at hζ
  have hd : ∀ x : ℂ, deriv (fun η => ρ (ζ * η)) x = ζ * deriv ρ (ζ * x) := fun x => by
    rw [deriv_comp_mul_left ζ ρ, smul_eq_mul]
  simp only [annulusPotential, bidifferentialPotential, potential, Fin.prod_univ_two, hd]
  rw [show ζ * η 0 * (ζ * η 1) = η 0 * η 1 * ζ ^ 2 by ring, mul_assoc (η 0 * η 1),
    ← MeasureTheory.integral_const_mul (ζ ^ 2)]
  congr 2
  funext t
  rw [mul_left_comm (t 0 : ℂ), mul_left_comm (t 1 : ℂ), ← mul_sub ζ, mul_pow]
  rcases eq_or_ne ((t 0 : ℂ) * η 0 - t 1 * η 1) 0 with e | e
  · rw [e]
    ring
  · field_simp

/-- Along the coordinate of the curve with `P = Q = 1` the annulus potential is the integral of
`(1 - q) dρ(η₁) dρ(η₂) / (1 + ρ(η₁) + ρ(η₂) + q ρ(η₁) ρ(η₂))²`. -/
theorem annulusPotential_curve_one_one (q : ℂ) {ρ : ℂ → ℂ} (hρ : IsMirrorCoordinate 1 1 q ρ) :
    ∀ᶠ η in 𝓝 (0 : Fin 2 → ℂ), η 0 ≠ 0 →
      annulusPotential ⟨ρ, hρ⟩ η = potential (fun t => (1 - q) * (deriv ρ (t 0) * deriv ρ (t 1)) /
        (1 + ρ (t 0) + ρ (t 1) + q * (ρ (t 0) * ρ (t 1))) ^ 2) η := by
  obtain ⟨-, hρa, hρ0, -, hρX⟩ := hρ
  have hlim : Tendsto ρ (𝓝 0) (𝓝 0) := by simpa [hρ0] using hρa.continuousAt.tendsto
  have hgood : ∀ᶠ U in 𝓝 (0 : ℂ), 1 + q * U ≠ 0 :=
    (by fun_prop : ContinuousAt (fun U : ℂ => 1 + q * U) 0).eventually_ne (by simp)
  have h0 : ∀ i : Fin 2, Tendsto (fun t : Fin 2 → ℂ => t i) (𝓝 0) (𝓝 0) := fun i =>
    (continuous_apply i).tendsto' _ _ rfl
  have hX : ∀ᶠ z in 𝓝 0, 1 + q * ρ z ≠ 0 ∧ ρ z * (1 + ρ z) + z * (1 + q * ρ z) = 0 := by
    filter_upwards [hρX, hlim.eventually hgood] with z hz hne
    simp only [mirrorX, mirrorV, Nat.cast_one, zpow_one, pow_one] at hz
    rw [mul_div_assoc', div_eq_iff hne] at hz
    exact ⟨hne, by linear_combination -hz⟩
  have hF : ∀ᶠ t in 𝓝 (0 : Fin 2 → ℂ),
      1 + ρ (t 0) + ρ (t 1) + q * (ρ (t 0) * ρ (t 1)) ≠ 0 := by
    have h1 := hlim.comp (h0 0)
    have h2 := hlim.comp (h0 1)
    refine (((tendsto_const_nhds (x := (1 : ℂ))).add h1).add h2).add
      ((h1.mul h2).const_mul q) |>.eventually_ne ?_
    simp
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 <| ((h0 0).eventually
    ((hX.and hρa.eventually_analyticAt).and hX.eventually_nhds)).and <| ((h0 1).eventually
    ((hX.and hρa.eventually_analyticAt).and hX.eventually_nhds)).and hF
  filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℂ) hr] with η hη hη0
  have hae : ∀ᵐ t : Fin 2 → ℝ, (t 0 : ℂ) * η 0 ≠ (t 1 : ℂ) * η 1 := by
    set L : (Fin 2 → ℝ) →ₗ[ℝ] ℂ := (LinearMap.proj 0).smulRight (η 0) -
      (LinearMap.proj 1).smulRight (η 1)
    have hne : LinearMap.ker L ≠ ⊤ := fun e => hη0 <| by
      have : (Pi.single 0 1 : Fin 2 → ℝ) ∈ LinearMap.ker L := e ▸ Submodule.mem_top
      simpa [L, Complex.real_smul] using this
    rw [MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null (fun t ht => ?_)
      (MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _ hne)
    simp only [Set.mem_ofPred_eq, not_not] at ht
    simp [L, Complex.real_smul, ht]
  simp only [annulusPotential, bidifferentialPotential, potential]
  congr 1
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [MeasureTheory.ae_restrict_of_ae hae,
    MeasureTheory.ae_restrict_mem measurableSet_Icc] with t hne ht
  have hd : dist (fun i => (t i : ℂ) * η i) 0 < r := by
    refine lt_of_le_of_lt ?_ hη
    rw [dist_zero_right, dist_zero_right, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht.1 i)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ht.2 i)).trans (norm_le_pi_norm η i)
  obtain ⟨⟨⟨⟨ha, hXa⟩, hAa⟩, hna⟩, ⟨⟨⟨hb, hXb⟩, hAb⟩, hnb⟩, hne'⟩ := hball hd
  have key : ∀ z : ℂ, AnalyticAt ℂ ρ z →
      (∀ᶠ w in 𝓝 z, 1 + q * ρ w ≠ 0 ∧ ρ w * (1 + ρ w) + w * (1 + q * ρ w) = 0) →
      deriv ρ z * (1 + 2 * ρ z + z * q) = -(1 + q * ρ z) := fun z hz hev => by
    have h1 := hz.differentiableAt.hasDerivAt
    have h2 := ((h1.fun_mul (h1.const_add 1)).fun_add
      ((hasDerivAt_id z).fun_mul ((h1.const_mul q).const_add 1)))
    have h3 := h2.congr_of_eventuallyEq (f₁ := fun _ => 0) (hev.mono fun w hw => hw.2.symm)
    have := h3.unique (hasDerivAt_const z (0 : ℂ))
    simp only [id, one_mul] at this
    linear_combination this
  have da := key _ hAa hna
  have db := key _ hAb hnb
  generalize deriv ρ ((t 0 : ℂ) * η 0) = A at *
  generalize deriv ρ ((t 1 : ℂ) * η 1) = B at *
  generalize ρ ((t 0 : ℂ) * η 0) = u at *
  generalize ρ ((t 1 : ℂ) * η 1) = v at *
  generalize (t 0 : ℂ) * η 0 = x at *
  generalize (t 1 : ℂ) * η 1 = y at *
  have hx : x = -(u * (1 + u)) / (1 + q * u) := by
    rw [eq_div_iff ha]; linear_combination hXa
  have hy : y = -(v * (1 + v)) / (1 + q * v) := by
    rw [eq_div_iff hb]; linear_combination hXb
  have hxy := sub_ne_zero.2 hne
  have huv : u - v ≠ 0 := fun e => hxy (by rw [hx, hy, sub_eq_zero.1 e, sub_self])
  have hAu : A * (1 + 2 * u + q * u ^ 2) = -(1 + q * u) ^ 2 := by
    linear_combination (1 + q * u) * da - A * q * hXa
  have hBv : B * (1 + 2 * v + q * v ^ 2) = -(1 + q * v) ^ 2 := by
    linear_combination (1 + q * v) * db - B * q * hXb
  have hxy' : (x - y) * ((1 + q * u) * (1 + q * v)) =
      -((u - v) * (1 + u + v + q * (u * v))) := by
    linear_combination (1 + q * v) * hXa - (1 + q * u) * hXb
  have hinv : 1 / (x - y) ^ 2 =
      A * B * ((1 + 2 * u + q * u ^ 2) * (1 + 2 * v + q * v ^ 2)) /
        ((u - v) * (1 + u + v + q * (u * v))) ^ 2 := by
    rw [div_eq_div_iff (pow_ne_zero 2 hxy) (pow_ne_zero 2 (mul_ne_zero huv hne')), one_mul,
      ← neg_sq, ← hxy']
    linear_combination -(B * (1 + 2 * v + q * v ^ 2) * (x - y) ^ 2) * hAu +
      (1 + q * u) ^ 2 * (x - y) ^ 2 * hBv
  rw [hinv]
  generalize hF' : 1 + u + v + q * (u * v) = F at *
  field_simp
  rw [← hF']
  ring

/-- A monomial: `η⁴` has the divisible part `δ_(μ,2)` for `Q = 2`, `η³` has none. -/
theorem hasDivisiblePart_monomial :
    HasDivisiblePart (n := 1) 2 (fun η => η 0 ^ 4) (fun μ => if μ 0 = 2 then 1 else 0) ∧
      HasDivisiblePart (n := 1) 2 (fun η => η 0 ^ 3) (fun _ => 0) := by
  constructor
  · refine ⟨fun e => if e 0 = 4 then 1 else 0, Eventually.of_forall fun η => ?_, fun μ => ?_⟩
    · convert hasSum_single (fun _ : Fin 1 => 4) fun e he => ?_ using 1
      · simp
      · have : e 0 ≠ 4 := fun h => he (funext fun i => by rw [Subsingleton.elim i 0, h])
        simp [this]
    · beta_reduce
      split_ifs <;> first | rfl | omega
  · refine ⟨fun e => if e 0 = 3 then 1 else 0, Eventually.of_forall fun η => ?_, fun μ => ?_⟩
    · convert hasSum_single (fun _ : Fin 1 => 3) fun e he => ?_ using 1
      · simp
      · have : e 0 ≠ 3 := fun h => he (funext fun i => by rw [Subsingleton.elim i 0, h])
        simp [this]
    · beta_reduce
      rw [if_neg (show ¬ 2 * μ 0 = 3 by omega)]

/-- Without variables the divisible part is the constant, and no other number. -/
theorem hasDivisiblePart_iff_of_isEmpty (Q : ℕ) (c : ℂ) (a : (Fin 0 → ℕ) → ℂ) :
    HasDivisiblePart Q (fun _ => c) a ↔ a default = c := by
  constructor
  · rintro ⟨cf, h, ha⟩
    have h1 := (h.self_of_nhds).tsum_eq
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h1
    rw [tsum_eq_single default fun e he => absurd (Subsingleton.elim e default) he] at h1
    rw [ha, ← h1]
    exact congrArg cf (Subsingleton.elim _ _)
  · intro h
    refine ⟨fun _ => c, Eventually.of_forall fun η => ?_, fun μ => by
      rw [Subsingleton.elim μ default, h]⟩
    simp

/-- The divisible part is determined by the function. -/
theorem hasDivisiblePart_unique {n Q : ℕ} {W : (Fin n → ℂ) → ℂ} {a b : (Fin n → ℕ) → ℂ}
    (ha : HasDivisiblePart Q W a) (hb : HasDivisiblePart Q W b) : a = b := by
  obtain ⟨c, hc, hac⟩ := ha
  obtain ⟨c', hc', hbc⟩ := hb
  have h := coeff_eq_zero_of_hasSum (c := fun e => c e - c' e) (by
    filter_upwards [hc, hc'] with η h h'
    simpa [sub_mul] using h.sub h')
  funext μ
  rw [hac, hbc]
  exact sub_eq_zero.1 (congrFun h fun i => Q * μ i)

/-- `η⁴` has a divisible part that is not `0`. -/
theorem not_hasDivisiblePart_monomial :
    ¬ HasDivisiblePart (n := 1) 2 (fun η => η 0 ^ 4) (fun _ => 0) := fun h => by
  simpa using congrFun (hasDivisiblePart_unique h hasDivisiblePart_monomial.1) fun _ => 2

/-- In two variables each exponent is read by itself and in order: `η₀² η₁⁴` gives the index
`(1, 2)` and not zero, and `η₀ η₁` gives nothing. -/
theorem hasDivisiblePart_two :
    HasDivisiblePart (n := 2) 2 (fun η => η 0 ^ 2 * η 1 ^ 4)
        (fun μ => if μ = ![1, 2] then 1 else 0) ∧
      HasDivisiblePart (n := 2) 2 (fun η => η 0 * η 1) (fun _ => 0) ∧
      ¬ HasDivisiblePart (n := 2) 2 (fun η => η 0 ^ 2 * η 1 ^ 4) (fun _ => 0) := by
  have key : HasDivisiblePart (n := 2) 2 (fun η => η 0 ^ 2 * η 1 ^ 4)
      (fun μ => if μ = ![1, 2] then 1 else 0) := by
    refine ⟨fun e => if e = ![2, 4] then 1 else 0, Eventually.of_forall fun η => ?_, fun μ => ?_⟩
    · convert hasSum_single ![2, 4] fun e he => ?_ using 1
      · simp [Fin.prod_univ_two]
      · simp [he]
    · simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine if_congr ?_ rfl rfl
      omega
  refine ⟨key, ⟨fun e => if e = ![1, 1] then 1 else 0, Eventually.of_forall fun η => ?_,
    fun μ => ?_⟩, fun h => ?_⟩
  · convert hasSum_single ![1, 1] fun e he => ?_ using 1
    · simp [Fin.prod_univ_two]
    · simp [he]
  · beta_reduce
    rw [if_neg fun h => by have := congrFun h 0; simp at this]
  · simpa using congrFun (hasDivisiblePart_unique key h) ![1, 2]

/-- The averaging formula in one variable: the mean of `W` over the `Q`-th roots of unity is the
series of its divisible part in `η^Q`. -/
theorem hasDivisiblePart_average {Q : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q)
    {W : (Fin 1 → ℂ) → ℂ} {a : (Fin 1 → ℕ) → ℂ} (h : HasDivisiblePart Q W a) :
    ∀ᶠ η in 𝓝 (0 : Fin 1 → ℂ), HasSum (fun μ => a μ * (η 0 ^ Q) ^ μ 0)
      ((∑ k ∈ Finset.range Q, W fun i => ζ ^ k * η i) / Q) := by
  obtain ⟨cf, hcf, ha⟩ := h
  have hrot : ∀ k : ℕ, ∀ᶠ η in 𝓝 (0 : Fin 1 → ℂ),
      HasSum (fun e => cf e * ∏ i, (ζ ^ k * η i) ^ e i) (W fun i => ζ ^ k * η i) := fun k =>
    ((continuous_pi fun i => continuous_const.mul (continuous_apply i)).tendsto' _ _
      (funext fun i => mul_zero _)).eventually hcf
  filter_upwards [(Finset.range Q).eventually_all.2 fun k _ => hrot k] with η hη
  have hinj : Function.Injective fun (μ : Fin 1 → ℕ) i => Q * μ i := fun μ ν e =>
    funext fun i => Nat.eq_of_mul_eq_mul_left hQ (congrFun e i)
  have hsum := (hasSum_sum hη).div_const (Q : ℂ)
  have hnot : ∀ e : Fin 1 → ℕ, ¬Q ∣ e 0 →
      (∑ k ∈ Finset.range Q, cf e * ∏ i, (ζ ^ k * η i) ^ e i) = 0 := fun e he => by
    have h1 : ζ ^ e 0 ≠ 1 := fun e1 => he (hζ.dvd_of_pow_eq_one _ e1)
    have h2 : (ζ ^ e 0) ^ Q = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    simp only [Fin.prod_univ_one, mul_pow, ← pow_mul, mul_comm _ (e 0)]
    simp only [pow_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [geom_sum_eq h1, h2]
    simp
  refine ((hinj.hasSum_iff fun e he => ?_).2 hsum).congr_fun fun μ => ?_
  · rw [hnot e fun ⟨m, hm⟩ => he ⟨fun _ => m, funext fun i => by rw [Subsingleton.elim i 0, hm]⟩,
      zero_div]
  · have hk : ∀ k : ℕ, (ζ ^ k) ^ (Q * μ 0) = 1 := fun k => by
      rw [← pow_mul, show k * (Q * μ 0) = Q * (k * μ 0) by ring, pow_mul, hζ.pow_eq_one, one_pow]
    have hQ' : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
    simp only [Function.comp_apply, Fin.prod_univ_one, mul_pow, hk, one_mul, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ha]
    rw [pow_mul]
    field_simp

/-! ### The annulus theorem and the form `C` -/

/-- **The annulus potential and the form `C`**: `(η₁ ∂₁ + η₂ ∂₂) W₀,₂ = Q ∫∫ C`, the left side being
the derivative along the common scaling of `η₁` and `η₂`. -/
theorem annulusPotential_scaling {P : ℤ} {Q : ℕ} {q : ℂ} {ρ : ℂ → ℂ}
    (hρ : IsMirrorCoordinate P Q q ρ) :
    ∀ᶠ η in 𝓝 (0 : Fin 2 → ℂ), HasDerivAt (fun s => annulusPotential ⟨ρ, hρ⟩ fun i => s * η i)
      (Q * potential (FurtherTheory.TorusKnotBrane.scalingForm Q ρ) η) 1 :=
  FurtherTheory.TorusKnotBrane.eventually_deriv_annulusPotential hρ.2.1 hρ.2.2.1 hρ.2.2.2.1 hρ.1

/-- The same equation for the page's form `C = -(∂/∂x₁ + ∂/∂x₂) (ω₀,₂ / (dx₁ dx₂)) dx₁ dx₂` on the
mirror curve, where `x = -log X`, pulled back along the coordinate. -/
theorem annulusPotential_form {P : ℤ} {Q : ℕ} {q : ℂ} {ρ : ℂ → ℂ}
    (hρ : IsMirrorCoordinate P Q q ρ) :
    ∀ᶠ η in 𝓝 (0 : Fin 2 → ℂ), HasDerivAt (fun s => annulusPotential ⟨ρ, hρ⟩ fun i => s * η i)
      (Q * potential (fun t => FurtherNotions.AnnulusForm.form (fun U => -logDeriv (mirrorX P Q q) U)
        (ρ (t 0)) (ρ (t 1)) * (deriv ρ (t 0) * deriv ρ (t 1))) η) 1 :=
  FurtherNotions.AnnulusForm.eventually_hasDerivAt_annulusPotential hρ

/-- The page's formula for `C`: for `P = Q = 1` and `q = 4` the ramification points are the roots
of `4 U² + 2 U + 1`, and `C` is the sum of `dU₁ dU₂ / (x'' (c) (U₁ - c)² (U₂ - c)²)` over them. -/
theorem form_value {a b u v : ℂ} (hab : a ≠ b) (h1 : a + b = -(1 / 2)) (h2 : a * b = 1 / 4)
    (hu : u * (1 + u) * (1 + 4 * u) ≠ 0) (hv : v * (1 + v) * (1 + 4 * v) ≠ 0)
    (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) (huv : u ≠ v) :
    FurtherNotions.AnnulusForm.form (fun U => -logDeriv (mirrorX 1 1 4) U) u v =
      1 / (deriv (fun U => -logDeriv (mirrorX 1 1 4) U) a * ((u - a) * (v - a)) ^ 2) +
        1 / (deriv (fun U => -logDeriv (mirrorX 1 1 4) U) b * ((u - b) * (v - b)) ^ 2) := by
  have hN : ∀ U : ℂ, 4 * U ^ 2 + 2 * U + 1 = 4 * ((U - a) * (U - b)) := fun U => by
    linear_combination 4 * U * h1 - 4 * h2
  have hne : ∀ c : ℂ, 4 * c ^ 2 + 2 * c + 1 = 0 → c * (1 + c) * (1 + 4 * c) ≠ 0 := fun c hc e => by
    rcases mul_eq_zero.1 e with e | e
    · rcases mul_eq_zero.1 e with e | e
      · simp [e] at hc
      · rw [eq_neg_of_add_eq_zero_right e] at hc
        norm_num at hc
    · have h3 : (3 : ℂ) = 0 := by linear_combination 4 * hc - (4 * c + 1) * e
      norm_num at h3
  refine FurtherNotions.AnnulusForm.form_eq_add (by norm_num) hab (fun U => ?_) hu hv
    (hne a (by rw [hN]; ring)) (hne b (by rw [hN]; ring)) hua hub hva hvb huv
  push_cast
  linear_combination hN U

/-- **The disc theorem**: for small `q` the divisible part of `W₀,₁` has the coefficients
`∑_d B_(0,1) (w, d) q^d` at the exponents `w = Q μ`, where `B_(0,1) (w, d)` is
`∏_(m=1)^(w-1) (m - d + P w / Q) / (w d! (w-d)!)` up to the sign `(-1)^((P+Q)μ-d-1)`; `Q` times them
are the disc invariants of the brane. -/
theorem diskPotential_coefficients {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℂ, q ≠ 0 → ‖q‖ < ε → ∀ ρ, IsMirrorCoordinate P Q q ρ →
      ∃ a, HasDivisiblePart Q (diskPotential q ρ) a ∧ ∀ μ : ℕ, 0 < μ →
        a (fun _ => μ) = (∑ d ∈ Finset.range (Q * μ + 1), (-1) ^ ((P + Q) * μ + d + 1) *
          (∏ m ∈ Finset.Icc 1 (Q * μ - 1), ((m : ℂ) - d + P * μ)) /
            (Q * μ * (d.factorial * (Q * μ - d).factorial)) * q ^ d) ∧
        Q * a (fun _ => μ) =
          ∑ d ∈ Finset.range (Q * μ + 1), ((openInvariant P Q 0 d ![μ] : ℚ) : ℂ) * q ^ d := by
  obtain ⟨ε, hε, h⟩ :=
    FurtherTheory.TorusKnotBrane.exists_hasDivisiblePart_diskPotential hP hQ hPQ
  refine ⟨ε, hε, fun q hq0 hq ρ hρ => ?_⟩
  obtain ⟨a, ha, hw⟩ := h q hq0 hq ρ hρ
  refine ⟨a, ha, fun μ hμ => ?_⟩
  have hv := hw fun _ => ⟨μ, hμ⟩
  have he : (fun _ : Fin 1 => μ) = ![μ] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  simp only [PNat.mk_coe, he] at hv
  simp only [he]
  have hQ' : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
  refine ⟨mul_left_cancel₀ hQ' (hv.trans ?_), hv⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [FurtherTheory.TorusKnotBrane.openInvariant_disc hP hQ hPQ hμ
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd))]
  push_cast
  have h1 : ∀ m : ℕ, (P : ℂ) * μ - d + m = m - d + P * μ := fun m => by ring
  simp only [h1]
  field_simp

/-- **The annulus theorem**: for small `q` the coefficients of the divisible part of `-Q² W₀,₂` are
the polynomials in `q` of the annulus invariants of the brane. -/
theorem annulusPotential_invariants {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℂ, q ≠ 0 → ‖q‖ < ε → (∃ ρ, IsMirrorCoordinate P Q q ρ) ∧
      ∀ ρ, ∀ hρ : IsMirrorCoordinate P Q q ρ, ∃ a, HasDivisiblePart Q (annulusPotential ⟨ρ, hρ⟩) a ∧
        ∀ w : Fin 2 → ℕ+, -(Q : ℂ) ^ 2 * a (fun i => w i) =
          ∑ d ∈ Finset.range (Q * (w 0 + w 1) + 1),
            openInvariant P Q 0 d (fun i => w i) * q ^ d :=
  FurtherTheory.TorusKnotBrane.exists_hasDivisiblePart_annulusPotential hP hQ hPQ

/-- **The integral of `C` is not the annulus potential**: for `P = Q = 1` the annulus invariants of
windings `1, 1` add up to `-1 + q`, which is minus the coefficient of `η₁ η₂` in `W₀,₂`, while
`∫∫ C` has twice that coefficient. -/
theorem scalingForm_one_one :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℂ, q ≠ 0 → ‖q‖ < ε → ∀ ρ, ∀ hρ : IsMirrorCoordinate 1 1 q ρ,
      ∃ a c, HasDivisiblePart 1 (annulusPotential ⟨ρ, hρ⟩) a ∧
        HasDivisiblePart 1 (potential (FurtherTheory.TorusKnotBrane.scalingForm 1 ρ)) c ∧
        -a ![1, 1] = -1 + q ∧ -c ![1, 1] = 2 * (-1 + q) := by
  obtain ⟨ε, hε, h⟩ := annulusPotential_invariants (P := 1) (Q := 1) one_pos one_pos (by norm_num)
  refine ⟨ε, hε, fun q hq0 hq ρ hρ => ?_⟩
  obtain ⟨a, ha, hw⟩ := (h q hq0 hq).2 ρ (by exact_mod_cast hρ)
  have hv := hw fun _ => 1
  have he : (fun _ : Fin 2 => ((1 : ℕ+) : ℕ)) = ![1, 1] := by ext i; fin_cases i <;> rfl
  have hd : ∀ d, openInvariant 1 1 0 d ![1, 1] = if d = 0 then -1 else if d = 1 then 1 else 0 :=
    fun d => by
      rw [FurtherTheory.TorusKnotBrane.openInvariant_annulus one_pos one_pos (by norm_num) one_pos
        one_pos]
      rcases d with _ | _ | d <;>
        norm_num [FurtherTheory.TorusKnotBrane.ratioPoly, Finset.sum_range_succ,
          Polynomial.coeff_monomial]
  simp only [he, hd] at hv
  norm_num [Finset.sum_range_succ] at hv
  refine ⟨a, _, ha, FurtherTheory.TorusKnotBrane.hasDivisiblePart_scalingForm one_pos hρ.2.1
    hρ.2.2.1 hρ.2.2.2.1 ha, hv, ?_⟩
  norm_num
  linear_combination 2 * hv

end GromovWitten.TorusKnotBrane.MirrorSanity

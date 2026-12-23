/-
The Borel resummation conjecture of Gukov and Manolescu, as we read and formalise it, has a
counterexample in Lean.
-/
import Canon.Lemmas.GukovManolescu.BorelResummation
import Canon.Lemmas.FurtherNotions.GukovManolescu.Proofs.NoRay

/-!
# The Borel resummation conjecture as printed

Gukov and Manolescu conjecture that for every knot the Borel resummation of the series
`∑ P_k(x) Δ(x)^{-(2k+1)} h^k` is a series `f_K(x, q)` with integral coefficients.  They resum the
coefficient of each power of `x` in the symmetric expansion, a series in `h`.  For one mirror image
of the knot `5₂` there is no such series in `q`, with integral coefficients or not.

* `GukovManolescu.boundaryCoeff_one_eq_sub`: the coefficients of `F_K = (x^{1/2} - x^{-1/2}) f_K`
  from those of `f_K`.
* `GukovManolescu.not_forall_exists_borelResummation`: the conjecture fails as we read it.

Garoufalidis, Gu, Mariño and Wheeler made this point first, in *Resurgence of Chern–Simons theory at
the trivial flat connection* (arXiv 2111.04763).
-/

open Filter LaurentPolynomial Set
open scoped Manifold LaurentPolynomial Topology

open ConjectureProofs.GukovManolescu

namespace GukovManolescu

/-- The doubling of exponents. -/
noncomputable def doubleEmbedding : ℤ ↪o ℤ :=
  OrderEmbedding.ofMapLEIff (fun a => 2 * a) fun a b => by
    show 2 * a ≤ 2 * b ↔ a ≤ b
    omega

/-- A Laurent series in `T` with `T²` in place of `T`. -/
noncomputable def doubleSeries : LaurentSeries ℚ →+* LaurentSeries ℚ :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (2 : ℤ)) doubleEmbedding.injective fun _ _ =>
    doubleEmbedding.le_iff_le

theorem coeff_doubleSeries (f : LaurentSeries ℚ) (j : ℤ) :
    (doubleSeries f).coeff (2 * j) = f.coeff j :=
  HahnSeries.embDomain_coeff (f := doubleEmbedding)

theorem doubleSeries_single (k : ℤ) (a : ℚ) :
    doubleSeries (HahnSeries.single k a) = HahnSeries.single (2 * k) a :=
  HahnSeries.embDomain_single (f := doubleEmbedding)

theorem expansionAtOrigin_doubleT (p : ℚ[T;T⁻¹]) :
    expansionAtOrigin (doubleT p) = doubleSeries (expansionAtOrigin p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T k a =>
    rw [doubleT_C_mul_T, expansionAtOrigin_C_mul_T, expansionAtOrigin_C_mul_T, doubleSeries_single]

theorem expansionAtOrigin_T (k : ℤ) :
    expansionAtOrigin (T k) = HahnSeries.single k (1 : ℚ) := by
  rw [← expansionAtOrigin_C_mul_T, map_one, one_mul]

/-- The coefficient at `x^{1/2}` of the balanced expansion of `(x^{1/2} - x^{-1/2}) R(x)` is the
difference of those of `R` at `x^0` and `x^1`. -/
theorem boundaryCoeff_one_eq_sub (Δ : ℤ[T;T⁻¹]) (P : ℕ → ℚ[T;T⁻¹]) (k : ℕ) :
    boundaryCoeff Δ P k 1 =
      balancedExpansion (P k)
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ ^ (2 * k + 1)) 0 -
      balancedExpansion (P k)
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ ^ (2 * k + 1)) 1 := by
  have hΔ : eval₂ ((C : ℚ →+* ℚ[T;T⁻¹]).comp (Int.castRingHom ℚ)) (isUnit_T 2).unit Δ =
      doubleT (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ) := by
    induction Δ using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T m a =>
      rw [← single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single, single_eq_C_mul_T,
        single_eq_C_mul_T, doubleT, eval₂_C_mul_T, eval₂_C_mul_T]
      rfl
  rw [boundaryCoeff, hΔ, ← doubleT, ← map_pow doubleT]
  set b := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ ^ (2 * k + 1)
  have h0 : ∀ f : LaurentSeries ℚ, (doubleSeries f).coeff 0 = f.coeff 0 := fun f => by
    simpa using coeff_doubleSeries f 0
  have h1 : ∀ f : LaurentSeries ℚ, (doubleSeries f).coeff 2 = f.coeff 1 := fun f => by
    simpa using coeff_doubleSeries f 1
  have h2 : ∀ f : LaurentSeries ℚ, (doubleSeries f).coeff (-2) = f.coeff (-1) := fun f => by
    simpa using coeff_doubleSeries f (-1)
  simp only [balancedExpansion, map_mul, map_sub, invert_T, doubleT_invert,
    expansionAtOrigin_doubleT, expansionAtOrigin_T, mul_div_assoc, ← map_div₀ doubleSeries]
  simp only [sub_mul, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul]
  simp only [neg_neg, neg_zero, sub_self, show (1 : ℤ) - -1 = 2 by norm_num,
    show (-1 : ℤ) - 1 = -2 by norm_num, h0, h1, h2]
  ring

/-- A series in `q` whose terms are summable at `q = e^h` for all `h < 0` near `0` converges in the
unit disc, as its exponents are bounded below. -/
theorem convergesInUnitDisc_of_eventually_summable {f : HahnSeries ℚ ℚ}
    (hf : ∀ᶠ h : ℝ in 𝓝[<] 0, Summable fun e : ℚ => (f.coeff e : ℝ) * Real.exp (e * h)) :
    ConvergesInUnitDisc f := by
  refine AdditionalLemmas.KnotSeries.convergesInUnitDisc_of_summable fun x hx => ?_
  obtain ⟨y, hy, hxy, hy0⟩ := (hf.and (Ioo_mem_nhdsLT hx)).exists
  refine Summable.of_norm_bounded (hy.norm.mul_right (Real.exp (f.order * (x - y)))) fun e => ?_
  by_cases he : f.coeff e = 0
  · simp [he]
  have h1 : (f.order : ℝ) ≤ e := by exact_mod_cast HahnSeries.order_le_of_coeff_ne_zero he
  rw [norm_mul, norm_mul, mul_assoc, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  nlinarith

/-- **The Borel resummation conjecture of Gukov and Manolescu, as we formalise it, fails in Lean.**
We read it as saying that for every knot, with Alexander polynomial `Δ` and Melvin–Morton–Rozansky
polynomials `P_k`, the Borel resummation of `∑ P_k(x) Δ(x)^{-(2k+1)} h^k` is a series
`f_K(x, q) = ∑ f_j(q) x^j`, `q = e^h`, with integral coefficients up to a monomial.  Here the coefficient of `x^j` in the symmetric expansion, a
series in `h`, is resummed.  For some knot there are no such series `f_j` in rational powers of `q`,
even with rational coefficients, and whichever rays are used: the value `f_j(e^h)`, for `h < 0` near
`0`, may be the mean of the Borel sums along any two rays, equal or not, at angles `θ(h)` and
`θ'(h)` less than `π / 2` to the direction of `h`.

See more: gukov-manolescu-two-variable-series p.6 -/
theorem not_forall_exists_borelResummation :
    ¬ ∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      ∀ (Δ : ℤ[T;T⁻¹]) (P : ℕ → ℚ[T;T⁻¹]), MelvinMorton.IsRozanskyExpansion K Δ P →
        ∃ (f : ℤ → HahnSeries ℚ ℚ) (θ θ' : ℝ → ℝ), ∀ j : ℤ, ∀ᶠ h : ℝ in 𝓝[<] 0,
          |θ h| < Real.pi / 2 ∧ |θ' h| < Real.pi / 2 ∧
          ∃ s s' : ℂ,
            (PowerSeries.mk fun k => (balancedExpansion (P k)
              (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ ^ (2 * k + 1)) j : ℂ)
              ).HasBorelSumAlong h (θ h) s ∧
            (PowerSeries.mk fun k => (balancedExpansion (P k)
              (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ ^ (2 * k + 1)) j : ℂ)
              ).HasBorelSumAlong h (θ' h) s' ∧
            HasSum (fun e : ℚ => ((f j).coeff e : ℂ) * Complex.exp (e * h)) ((s + s') / 2) := by
  intro hall
  obtain ⟨K, Δ, P, S, hP, -, hS, hno⟩ := FurtherNotions.BorelRay.exists_knot_forall_ray
  obtain ⟨f, θ, θ', hf⟩ := hall K Δ P hP
  set a : ℤ → PowerSeries ℂ := fun j => PowerSeries.mk fun k => (balancedExpansion (P k)
    (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ ^ (2 * k + 1)) j : ℂ) with ha
  have hser : (PowerSeries.mk fun k => (boundaryCoeff Δ P k 1 : ℂ)) = a 0 + (-1 : ℂ) • a 1 := by
    ext k
    simp [ha, boundaryCoeff_one_eq_sub, sub_eq_add_neg]
  set F : HahnSeries ℚ ℚ := (2 : ℚ) • (f 0 - f 1) with hF
  have key : ∀ᶠ h : ℝ in 𝓝[<] 0,
      HasSum (fun e : ℚ => (F.coeff e : ℝ) * Real.exp (e * h)) (2 * S h) := by
    filter_upwards [hf 0, hf 1, self_mem_nhdsWithin] with h
      ⟨hθ, hθ', s, s', h1, h2, h3⟩ ⟨_, _, t, t', k1, k2, k3⟩ hh
    have e1 := PowerSeries.LogLaplace.sum_unique (hS h (θ h) hh hθ) (hser ▸
      AdditionalLemmas.BorelSum.add h1 (FurtherProofs.StokesIntegrality.hasBorelSumAlong_smul (-1) k1))
    have e2 := PowerSeries.LogLaplace.sum_unique (hS h (θ' h) hh hθ') (hser ▸
      AdditionalLemmas.BorelSum.add h2 (FurtherProofs.StokesIntegrality.hasBorelSumAlong_smul (-1) k2))
    have h4 := (h3.sub k3).mul_left (2 : ℂ)
    rw [← Complex.hasSum_ofReal]
    have h5 : 2 * ((s + s') / 2 - (t + t') / 2) = ((2 * S h : ℝ) : ℂ) := by
      push_cast
      linear_combination -e1 - e2
    rw [h5] at h4
    refine h4.congr_fun fun e => ?_
    simp only [hF, HahnSeries.coeff_smul, HahnSeries.coeff_sub, smul_eq_mul]
    push_cast
    ring
  have hconv : ConvergesInUnitDisc F :=
    convergesInUnitDisc_of_eventually_summable (key.mono fun h hh => hh.summable)
  obtain ⟨l, hl, H⟩ := (nhdsLT_basis (0 : ℝ)).eventually_iff.1 key
  obtain ⟨h, hh, hne⟩ := hno F hconv (-l) (neg_pos.2 hl)
  rw [neg_neg] at hh
  exact hne (by rw [evalExp_eq_tsum_exp, (H hh).tsum_eq])

end GukovManolescu

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.

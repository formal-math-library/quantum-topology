/-
Tests of the function `H(K; u)` of a knot.
-/
import Canon.ColoredJones.Potential
import Canon.ColoredJones.FigureEightPotential
import Canon.Hyperbolic.FigureEightVolume
import Canon.Knot.FigureEight
import Canon.Knot.Torus
import Canon.NumberTheory.IrrationalityMeasure
import Canon.Lemmas.ColoredJones.DeformedRoot
import Canon.Lemmas.ColoredJones.FigureEightExplicit
import Canon.Lemmas.ColoredJones.FigureEightRational
import Canon.Lemmas.ColoredJones.FigureEightSides
import Canon.Lemmas.ColoredJones.LogAlong
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Canon.Lemmas.MelvinMorton.ColourExpansion

/-!
# Tests of the function `H(K; u)` of a knot and of the number `v`

* `ColoredJones.IsDeformedPotential K u h` holds for at most one `h`
  (`isDeformedPotential_unique`); where it holds and `u ≠ -2πi`, the absolute values
  `|J_N(K; exp ((u + 2πi)/N))|` grow at the rate `Re (h / (u + 2πi))`
  (`tendsto_log_norm_of_isDeformedPotential`); it holds with `h = (u + 2πi) L` when the quotients
  `J_{N+1}/J_N` tend to `exp L` and `|Im L| < π` (`isDeformedPotential_of_tendsto_div`); isotopic
  knots have the same function (`isDeformedPotential_iff_of_isotopic`); and on an open set as in
  the source `H(K; ·)` is a function (`existsUnique_isDeformedPotential`).
* Values: `H(O; u) = 0` for the unknot `O` and every `u` (`isDeformedPotential_unknot`); a value
  `H(T(a, b); 0)` of a torus knot is a real number, as its polynomials do not grow exponentially
  (`im_eq_zero_of_isDeformedPotential_torusKnot`); for the figure-eight knot `E`,
  `H(E; 0) = i · 6 Λ(π/3) = 2.0298… i`, the volume of its complement
  (`isDeformedPotential_figureEight_zero`, `isDeformedPotential_figureEight_zero_bounds`), so
  that `0` is not `H(E; 0)`; `H(E; u) = 0` for `|u + 2πi| ≤ 1/4`; and
  `H(E; 2πi (a - 1)) = i Vol(y) - 2πy` with `y = π|a - 1|`, for `a` near `1` irrational of finite
  irrationality measure and the volume function `Vol(y)` of the knot on its A-polynomial curve
  (`isDeformedPotential_figureEight_imaginary`).
* `ColoredJones.volumeFunction K u` is `Im H(u) - Re u Im (dH/du)` inside the domain of `H`
  (`volumeFunction_eq`), and `Im H(K; u)` for `Re u = 0` (`volumeFunction_of_re_eq_zero`); it is
  `0` for the unknot, for the torus knots at `u = 0` and for the figure-eight knot near `-2πi`; for
  the figure-eight knot at `u = 0` it is `6 Λ(π/3) = 2.0298…`, the volume of the complement
  (`volumeFunction_figureEight_zero`), although `H(E; ·)` is not a continuous function on a
  neighbourhood of `0` (`not_continuousAt_potential_figureEight_zero`): a value `H(E; 2πi/n)` is
  real for `n ≥ 26`.
* For small `u` off the imaginary axis the function `H(E; ·)` of the figure-eight knot is defined
  and holomorphic, and the volume function is given by it and its derivative
  (`exists_volumeFunction_figureEight_eq`); on the axis it is defined at the numbers `2πi (a - 1)`
  as above, and the volume function is `Vol(y)` there (`volumeFunction_figureEight_imaginary`); on
  all these numbers the volume function is continuous at `0`
  (`continuousWithinAt_volumeFunction_figureEight`).
* For the figure-eight knot the function is the function `H(u)` of
  `ColoredJones.figureEightPotential` (`isDeformedPotential_figureEight_iff`).
-/

namespace ColoredJones

namespace PotentialSanity

open scoped Manifold

open Filter Topology Real

/-! ### Properties -/

/-- Property. There is at most one value `H(K; u)`. -/
theorem isDeformedPotential_unique
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {u h h' : ℂ}
    (h1 : IsDeformedPotential K u h) (h2 : IsDeformedPotential K u h') : h = h' := by
  obtain ⟨L, hL, rfl⟩ := h1
  obtain ⟨L', hL', rfl⟩ := h2
  rw [tendsto_nhds_unique hL.2 hL'.2]

/-- Property. Where `h` is the value `H(K; u)` and `u ≠ -2πi`, the absolute values
`|J_N(K; exp ((u + 2πi)/N))|` of the values of the coloured Jones polynomials of `K` grow at the
rate `Re (h / (u + 2πi))`. -/
theorem tendsto_log_norm_of_isDeformedPotential
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {u h : ℂ}
    (hh : IsDeformedPotential K u h) (hu : u + 2 * π * Complex.I ≠ 0) :
    Tendsto
      (fun N : ℕ =>
        Real.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp ((u + 2 * π * Complex.I) / N / 4)) (Complex.exp_ne_zero _))
          (ofLink K N)‖ / N)
      atTop (𝓝 (h / (u + 2 * π * Complex.I)).re) := by
  obtain ⟨L, hL, rfl⟩ := hh
  rw [mul_div_cancel_left₀ _ hu]
  exact Complex.tendsto_log_norm_of_tendsto_sum_log_div hL.1 hL.2

/-- Property. If the quotients `J_{N+1}/J_N` of the values `J_N(K; exp ((u + 2πi)/N))` tend to
`exp L` and `|Im L| < π`, then `H(K; u) = (u + 2πi) L`: the imaginary part of the limit is the
angle by which the argument of `J_N` turns at each step. -/
theorem isDeformedPotential_of_tendsto_div
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {u L : ℂ}
    (hL : |L.im| < π)
    (h : Tendsto (fun N : ℕ => deformedValue K u (N + 1) / deformedValue K u N) atTop
      (𝓝 (Complex.exp L))) :
    IsDeformedPotential K u ((u + 2 * π * Complex.I) * L) :=
  ⟨L, Complex.tendsto_sum_log_div_of_tendsto_div hL h, rfl⟩

/-- Property. Isotopic knots of the 3-sphere have the same function `H`. -/
theorem isDeformedPotential_iff_of_isotopic
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB K') (u h : ℂ) : IsDeformedPotential K u h ↔ IsDeformedPotential K' u h := by
  have e : deformedValue K u = deformedValue K' u := funext fun N => by
    rw [deformedValue, deformedValue, MelvinMorton.ofLink_eq_of_isotopic hK]
  simp only [IsDeformedPotential, IsDeformedLimit, e]

/-- Property. Let `U` be an open set as in the source: every `u` of `U` has a `u`-deformed
limit of the coloured Jones polynomials of `K`.  Then `H(K; ·)` is a function on `U`: every `u`
of `U` has exactly one value `H(K; u)`. -/
theorem existsUnique_isDeformedPotential
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {U : Set ℂ}
    (_hU : IsOpen U) (hlim : ∀ u ∈ U, ∃ L : ℂ, IsDeformedLimit K u L) {u : ℂ} (hu : u ∈ U) :
    ∃! h : ℂ, IsDeformedPotential K u h := by
  obtain ⟨L, hL⟩ := hlim u hu
  exact ⟨_, ⟨L, hL, rfl⟩, fun h' hh' => isDeformedPotential_unique hh' ⟨L, hL, rfl⟩⟩

/-! ### Knots whose polynomials do not grow -/

/-- Value. `H(O; u) = 0` for the unknot `O` and every `u`: its polynomials are `1`. -/
theorem isDeformedPotential_unknot (u : ℂ) : IsDeformedPotential Knot.unknot.toSphere u 0 := by
  have hval : ∀ N : ℕ, 1 ≤ N → deformedValue Knot.unknot.toSphere u N = 1 := fun N hN => by
    rw [deformedValue, MelvinMorton.ofLink_unknot N hN, map_one]
  refine ⟨0, ?_, by rw [mul_zero]⟩
  rw [IsDeformedLimit, IsDeformedLimit.isLogLimit_iff_of_re_pos
    ((eventually_ge_atTop 1).mono fun N hN => by rw [hval N hN]; norm_num)]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [hval N hN, Complex.log_one, zero_div]

/-- Value. For coprime `a, b ≥ 2` and a knot `K` of the 3-sphere isotopic to the torus knot
`T(a, b)`: a value `H(K; 0)` is a real number.  The coloured Jones polynomials of a torus knot do
not grow exponentially at `q = exp (2πi/N)`, as its complement has no hyperbolic piece, so that
the limit is purely imaginary. -/
theorem im_eq_zero_of_isDeformedPotential_torusKnot (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : Int.gcd (a : ℤ) (b : ℤ) = 1)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB (Knot.torusKnot a b h)) {h' : ℂ} (hh : IsDeformedPotential K 0 h') :
    h'.im = 0 := by
  have key := (eventually_ne_zero_and_tendsto_ofLink_torusKnot a b ha hb h hK).2
  obtain ⟨L, hL, rfl⟩ := hh
  have h1 := Complex.tendsto_log_norm_of_tendsto_sum_log_div hL.1 hL.2
  have h2 : Tendsto (fun N : ℕ => Real.log ‖deformedValue K 0 N‖ / N) atTop (𝓝 0) := by
    simpa only [deformedValue, zero_add] using key
  have hre : L.re = 0 := tendsto_nhds_unique h1 h2
  simp [Complex.mul_im, hre]

/-! ### The figure-eight knot -/

/-- Value. For a knot `K` of the 3-sphere isotopic to the figure-eight knot,
`H(K; 0) = i Vol(S³ ∖ K)`, where `Vol(S³ ∖ K) = 6 Λ(π/3)` is the volume of the complement: the
volume conjecture for the figure-eight knot. -/
theorem isDeformedPotential_figureEight_zero
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    IsDeformedPotential K 0 (Complex.I * ((6 * Hyperbolic.lobachevsky (π / 3) : ℝ) : ℂ)) := by
  refine ⟨_, isDeformedLimit_figureEight_zero hK, ?_⟩
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
  push_cast
  field_simp
  ring

/-- Value. For a knot `K` of the 3-sphere isotopic to the figure-eight knot the number `H(K; 0)`
is purely imaginary, and its imaginary part lies between `2.02986` and `2.02992`. -/
theorem isDeformedPotential_figureEight_zero_bounds
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) {h : ℂ} (hh : IsDeformedPotential K 0 h) :
    h.re = 0 ∧ 2.02986 < h.im ∧ h.im < 2.02992 := by
  rw [isDeformedPotential_unique hh (isDeformedPotential_figureEight_zero hK)]
  have hb := Hyperbolic.six_mul_lobachevsky_pi_div_three_bounds
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  constructor
  · ring
  · constructor <;> linarith [hb.1, hb.2]

/-- Non-example. The number `0`, which is `H(O; 0)` for the unknot, is not `H(E; 0)` for the
figure-eight knot `E`: its coloured Jones polynomials grow exponentially at `q = exp (2πi/N)`. -/
theorem not_isDeformedPotential_figureEight_zero_zero :
    ¬ IsDeformedPotential Knot.figureEight.toSphere 0 0 := by
  intro h
  have hb := isDeformedPotential_figureEight_zero_bounds (Knot.Link.IsotopicB.refl _) h
  norm_num at hb

/-- Value. For a knot `K` of the 3-sphere isotopic to the figure-eight knot, `H(K; u) = 0` for
`|u + 2πi| ≤ 1/4`: there the polynomials are taken at `q = exp (ε/N)` with `|ε| ≤ 1/4`, where
their values stay within `1/3` of `1`. -/
theorem isDeformedPotential_figureEight_of_norm_le
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) {u : ℂ}
    (hu : ‖u + 2 * π * Complex.I‖ ≤ 1 / 4) : IsDeformedPotential K u 0 :=
  ⟨0, isDeformedLimit_figureEight_of_norm_le hK hu, by rw [mul_zero]⟩

/-- Value. For `|a - 1| ≤ 1/10`, with `a = 1` or `a` irrational of finite irrationality measure,
`u = 2πi (a - 1)` on the imaginary axis, and a knot `K` of the 3-sphere isotopic to the
figure-eight knot: `H(K; u) = i Vol(y) - 2πy`, where `Vol(y)` is the volume function of the knot on
its A-polynomial curve at `y = π|a - 1|`. -/
theorem isDeformedPotential_figureEight_imaginary
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) {a : ℝ} (ha : |a - 1| ≤ 1 / 10)
    (h : a = 1 ∨ Real.HasFiniteIrrationalityMeasure a) :
    IsDeformedPotential K (2 * π * (a - 1) * Complex.I)
      (Hyperbolic.figureEightVolume (π * |a - 1|) * Complex.I - 2 * π ^ 2 * |a - 1|) := by
  obtain ⟨L, hL, hL'⟩ := ComplementaryLemmas.FigureEight.exists_isLogLimit_habiroSum_imaginary ha h
  refine ⟨L, ?_, hL'.symm⟩
  have hval : deformedValue K (2 * π * (a - 1) * Complex.I) =
      ComplementaryLemmas.FigureEight.habiroSum (2 * π * (a - 1) * Complex.I) :=
    funext fun N => eval₂_ofLink_figureEight_eq_sum_prod hK N _
  rwa [IsDeformedLimit, hval]

/-- Property. For a knot `K` of the 3-sphere isotopic to the figure-eight knot, `H(K; u)` is the
function `H(u)` of the figure-eight knot, the first number of the pair
`ColoredJones.figureEightPotential u`, defined from the formula of Habiro and Le for the coloured
Jones polynomials of the knot: the number `h` is `H(K; u)` if and only if the limit `L(u)`
exists and `h = H(u)`. -/
theorem isDeformedPotential_figureEight_iff
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) (u h : ℂ) :
    IsDeformedPotential K u h ↔
      (∃ L : ℂ, figureEightPotential.HasLimit u L) ∧ (figureEightPotential u).1 = h := by
  have e : deformedValue K u = figureEightPotential.deformedValue u :=
    funext fun N => eval₂_ofLink_figureEight_eq_sum_prod hK N _
  have hlim : ∀ {L : ℂ}, figureEightPotential.HasLimit u L →
      figureEightPotential.limit u = L := fun {L} hL => by
    have hex : ∃ L : ℂ, figureEightPotential.HasLimit u L := ⟨L, hL⟩
    rw [figureEightPotential.limit, dif_pos hex]
    exact tendsto_nhds_unique hex.choose_spec.2 hL.2
  constructor
  · rintro ⟨L, hL, rfl⟩
    have hL' : figureEightPotential.HasLimit u L := by
      rw [IsDeformedLimit, e] at hL
      exact hL
    refine ⟨⟨L, hL'⟩, ?_⟩
    show (u + 2 * π * Complex.I) * figureEightPotential.limit u = _
    rw [hlim hL']
  · rintro ⟨⟨L, hL⟩, rfl⟩
    refine ⟨L, ?_, ?_⟩
    · rw [IsDeformedLimit, e]
      exact hL
    · show (u + 2 * π * Complex.I) * figureEightPotential.limit u = _
      rw [hlim hL]

/-! ### The volume function -/

/-- Value. The function `ColoredJones.volumeFunction.potential` takes the value `H(K; u)` where
there is one. -/
theorem potential_eq
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {u h : ℂ}
    (hh : IsDeformedPotential K u h) : volumeFunction.potential K u = h := by
  have hex : ∃ h, IsDeformedPotential K u h := ⟨h, hh⟩
  rw [volumeFunction.potential, dif_pos hex]
  exact isDeformedPotential_unique hex.choose_spec hh

/-- Property. On an open set `U` on which a function `H` has the values `H(K; ·)`, at a point `u`
where `H` has the derivative `H'`: `Vol(K; u) = Im H(u) - π Re u - Re u Im H' + π Re u`, that is
`Im H(u) - Re u Im (dH/du)`, as `v = 2 dH/du - 2πi`. -/
theorem volumeFunction_eq
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {U : Set ℂ}
    (hU : IsOpen U) {H : ℂ → ℂ} (hH : ∀ w ∈ U, IsDeformedPotential K w (H w)) {u H' : ℂ}
    (hu : u ∈ U) (hd : HasDerivAt H H' u) :
    volumeFunction K u = (H u).im - u.re * H'.im := by
  have e : ∀ w ∈ U, volumeFunction.potential K w = H w := fun w hw => potential_eq (hH w hw)
  have hd' : HasDerivAt (volumeFunction.potential K) H' u :=
    hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hu) e)
  have hmem : u ∈ interior {w | ∃ h, IsDeformedPotential K w h} :=
    interior_maximal (show U ⊆ {w | ∃ h, IsDeformedPotential K w h} from
      fun w hw => ⟨H w, hH w hw⟩) hU hu
  rw [volumeFunction, if_pos ⟨⟨H u, hH u hu⟩, fun _ => ⟨hmem, hd'.differentiableAt⟩⟩,
    volumeFunction.ofPotential, hd'.deriv, e u hu]
  simp
  ring

/-- Value. For `Re u = 0` the volume function is `Im H(K; u)`, whatever the derivative of `H(K; ·)`
is: the last two terms of the formula vanish. -/
theorem volumeFunction_of_re_eq_zero
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {u h : ℂ}
    (hu : u.re = 0) (hh : IsDeformedPotential K u h) : volumeFunction K u = h.im := by
  rw [volumeFunction, if_pos ⟨⟨h, hh⟩, fun hne => absurd hu hne⟩, volumeFunction.ofPotential,
    potential_eq hh, hu]
  ring

/-- Value outside the domain of the source. The volume function is `0` where `H(K; u)` is not
defined. -/
theorem volumeFunction_of_not_exists
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {u : ℂ}
    (h : ¬ ∃ h, IsDeformedPotential K u h) : volumeFunction K u = 0 :=
  if_neg fun h' => h h'.1

/-- Value. For a knot `K` of the 3-sphere isotopic to the figure-eight knot the volume function at
`u = 0`, the parameter of the complete hyperbolic structure, is `6 Λ(π/3)`, the volume of the
complement of the knot. -/
theorem volumeFunction_figureEight_zero
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    volumeFunction K 0 = 6 * Hyperbolic.lobachevsky (π / 3) := by
  rw [volumeFunction_of_re_eq_zero Complex.zero_re (isDeformedPotential_figureEight_zero hK)]
  simp

/-- Value. For a knot `K` of the 3-sphere isotopic to the figure-eight knot the volume function at
`u = 0` lies between `2.02986` and `2.02992`. -/
theorem volumeFunction_figureEight_zero_bounds
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    2.02986 < volumeFunction K 0 ∧ volumeFunction K 0 < 2.02992 := by
  rw [volumeFunction_of_re_eq_zero Complex.zero_re (isDeformedPotential_figureEight_zero hK)]
  exact (isDeformedPotential_figureEight_zero_bounds hK
    (isDeformedPotential_figureEight_zero hK)).2

/-- **The volume function near the complete structure.** Value. Near `0` there is a holomorphic
function `G` such that for small `u` with `Re u ≥ 0` and a knot `K` of the 3-sphere isotopic to the
figure-eight knot the volume function is `Im G(u) - Re u Im (dG/du)`; to the right of the imaginary
axis `G` is `H(K; ·)`.  The volume function has the same value at `u` and at its mirror image `-ū`
in the axis.  On the axis the numbers are `0` and the `iy` for which `1 + y / 2π` is irrational of
finite irrationality measure. -/
theorem exists_volumeFunction_figureEight_eq : ∃ ε > 0, ∃ G G' : ℂ → ℂ,
    (∀ u, ‖u‖ < ε → HasDerivAt G (G' u) u) ∧
    G 0 = ((6 * Hyperbolic.lobachevsky (π / 3) : ℝ) : ℂ) * Complex.I ∧ G' 0 = π * Complex.I ∧
    ∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      K.IsotopicB Knot.figureEight.toSphere → ∀ u : ℂ, ‖u‖ < ε →
        (u.re = 0 → u = 0 ∨ Real.HasFiniteIrrationalityMeasure (1 + u.im / (2 * π))) →
        (0 ≤ u.re → volumeFunction K u = (G u).im - u.re * (G' u).im) ∧
        (u.re < 0 → volumeFunction K u = volumeFunction K (-starRingEnd ℂ u)) := by
  obtain ⟨ε, hε, G, G', h1, h2, h3, -, h5⟩ := ComplementaryLemmas.FigureEight.exists_isLogLimit_habiroSum
  refine ⟨ε, hε, G, G', h1, h2, h3, fun K hK => ?_⟩
  have hval : ∀ {w h : ℂ},
      (∃ L, IsDeformedLimit.IsLogLimit (ComplementaryLemmas.FigureEight.habiroSum w) L ∧
        (w + 2 * π * Complex.I) * L = h) → IsDeformedPotential K w h := by
    rintro w h ⟨L, hL, rfl⟩
    have e : deformedValue K w = ComplementaryLemmas.FigureEight.habiroSum w :=
      funext fun N => eval₂_ofLink_figureEight_eq_sum_prod hK N _
    exact ⟨L, by rwa [IsDeformedLimit, e], rfl⟩
  have key : ∀ w : ℂ, ‖w‖ < ε → 0 < w.re → volumeFunction K w = (G w).im - w.re * (G' w).im :=
    fun w hw hw0 => volumeFunction_eq ((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_re)) (fun w' (hw' : ‖w'‖ < ε ∧ 0 < w'.re) =>
        hval ((h5 w' hw'.1 fun h => absurd h hw'.2.ne').1 (Or.inl hw'.2))) ⟨hw, hw0⟩ (h1 w hw)
  refine fun u hu ha => ⟨fun hu0 => ?_, fun hu0 => ?_⟩
  · rcases hu0.lt_or_eq with hu0 | hu0
    · exact key u hu hu0
    · have hm : -starRingEnd ℂ u = u := Complex.ext (by simp [← hu0]) (by simp)
      rw [← hu0, zero_mul, sub_zero]
      rcases le_or_gt 0 u.im with h | h
      · exact volumeFunction_of_re_eq_zero hu0.symm (hval ((h5 u hu ha).1 (Or.inr ⟨hu0.symm, h⟩)))
      · rw [volumeFunction_of_re_eq_zero hu0.symm
          (hval ((h5 u hu ha).2 (Or.inr ⟨hu0.symm, h⟩))), hm]
        simp
  · have hm : ‖-starRingEnd ℂ u‖ < ε := by rwa [norm_neg, Complex.norm_conj]
    rw [key _ hm (by simpa using hu0), volumeFunction_eq ((isOpen_lt continuous_norm
      continuous_const).inter (isOpen_lt Complex.continuous_re continuous_const))
      (fun w' (hw' : ‖w'‖ < ε ∧ w'.re < 0) =>
        hval ((h5 w' hw'.1 fun h => absurd h hw'.2.ne).2 (Or.inl hw'.2))) ⟨hu, hu0⟩
      (ComplementaryLemmas.FigureEight.hasDerivAt_mirror (h1 _ hm))]
    simp

/-- Property. The volume function of the figure-eight knot is continuous at the complete hyperbolic
structure, where its value is the volume of the complement of the knot, on the parameters off the
imaginary axis and those numbers `iy` of the axis for which `1 + y / 2π` is irrational of finite
irrationality measure. -/
theorem continuousWithinAt_volumeFunction_figureEight
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    ContinuousWithinAt (volumeFunction K)
      {w | w.re = 0 → w = 0 ∨ Real.HasFiniteIrrationalityMeasure (1 + w.im / (2 * π))} 0 := by
  obtain ⟨ε, hε, G, G', h1, h2, -, h⟩ := exists_volumeFunction_figureEight_eq
  have hball : ∀ᶠ w : ℂ in 𝓝 0, ‖w‖ < ε :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using hε)
  have hd : DifferentiableOn ℂ G {w | ‖w‖ < ε} := fun w hw =>
    (h1 w hw).differentiableAt.differentiableWithinAt
  have hc : ContinuousAt G' 0 :=
    (((hd.deriv (isOpen_lt continuous_norm continuous_const)).continuousOn).continuousAt
      hball).congr (hball.mono fun w hw => (h1 w hw).deriv)
  have hF : Tendsto (fun w : ℂ => (G w).im - w.re * (G' w).im) (𝓝 0) (𝓝 (volumeFunction K 0)) := by
    have h3 := ((Complex.continuous_im.tendsto _).comp (h1 0 (by simpa using hε)).continuousAt).sub
      (((Complex.continuous_re.tendsto (0 : ℂ))).mul ((Complex.continuous_im.tendsto _).comp hc))
    rw [(h K hK 0 (by simpa using hε) fun _ => Or.inl rfl).1 le_rfl]
    exact h3
  have hm : Tendsto (fun w : ℂ => -starRingEnd ℂ w) (𝓝 0) (𝓝 0) := by
    have h4 : Continuous fun w : ℂ => -starRingEnd ℂ w := Complex.continuous_conj.neg
    simpa using h4.tendsto 0
  rw [ContinuousWithinAt, tendsto_iff_eventually]
  intro P hP
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hF.eventually hP),
    mem_nhdsWithin_of_mem_nhds ((hF.comp hm).eventually hP), mem_nhdsWithin_of_mem_nhds hball,
    self_mem_nhdsWithin] with w hw hw' hwε hw0
  rcases lt_or_ge w.re 0 with h0 | h0
  · rw [(h K hK w hwε hw0).2 h0, (h K hK _ (by rwa [norm_neg, Complex.norm_conj])
      fun h => absurd h (by simpa using h0.ne)).1 (by simpa using h0.le)]
    exact hw'
  · rw [(h K hK w hwε hw0).1 h0]
    exact hw

/-- Value. For `|a - 1| ≤ 1/10`, with `a = 1` or `a` irrational of finite irrationality measure,
and a knot `K` of the 3-sphere isotopic to the figure-eight knot: at `u = 2πi (a - 1)` the volume
function is `Vol(y)`, the volume of the incomplete hyperbolic structure of the complement whose
meridian has the eigenvalue `exp (iy)`, with `y = π|a - 1|`. -/
theorem volumeFunction_figureEight_imaginary
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) {a : ℝ} (ha : |a - 1| ≤ 1 / 10)
    (h : a = 1 ∨ Real.HasFiniteIrrationalityMeasure a) :
    volumeFunction K (2 * π * (a - 1) * Complex.I) =
      Hyperbolic.figureEightVolume (π * |a - 1|) := by
  have hre : (2 * π * (a - 1) * Complex.I : ℂ).re = 0 := by
    have e : (2 * π * (a - 1) * Complex.I : ℂ) = ((2 * π * (a - 1) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
  have him : (2 * π ^ 2 * |a - 1| : ℂ).im = 0 := by
    have e : (2 * π ^ 2 * |a - 1| : ℂ) = ((2 * π ^ 2 * |a - 1| : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [e, Complex.ofReal_im]
  rw [volumeFunction_of_re_eq_zero hre (isDeformedPotential_figureEight_imaginary hK ha h),
    Complex.sub_im, him, Complex.im_ofReal_mul, Complex.I_im, mul_one, sub_zero]

/-- Value. For a knot `K` of the 3-sphere isotopic to the figure-eight knot and `n ≥ 26` a value
`H(K; 2πi/n)` is a real number: along the multiples `N` of `n + 1` the coloured Jones polynomials
do not grow at this parameter. -/
theorem im_eq_zero_of_isDeformedPotential_two_pi_I_div
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) {n : ℕ} (hn : 26 ≤ n) {h : ℂ}
    (hh : IsDeformedPotential K (2 * π * Complex.I / n) h) : h.im = 0 := by
  obtain ⟨L, hL, rfl⟩ := hh
  exact ComplementaryLemmas.ColoredJones.im_eq_zero_of_isDeformedLimit_two_pi_I_div hK hn hL

/-- Non-example. For a knot `K` of the 3-sphere isotopic to the figure-eight knot, `H(K; ·)` is not
a continuous function on a neighbourhood of `0`: it is not defined at some parameters `2πi/n`, or
has real values there, while `H(K; 0)` is `i` times the volume of the complement. -/
theorem not_continuousAt_potential_figureEight_zero
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    ¬ (0 ∈ interior {w | ∃ h, IsDeformedPotential K w h} ∧
      ContinuousAt (volumeFunction.potential K) 0) := by
  rintro ⟨h0, hc⟩
  refine ComplementaryLemmas.ColoredJones.not_continuousAt_of_isDeformedLimit hK ?_ hc
  filter_upwards [mem_interior_iff_mem_nhds.1 h0] with w ⟨h, hh⟩
  obtain ⟨L, hL, hL'⟩ := id hh
  exact ⟨L, hL, (potential_eq hh).trans hL'⟩

/-- Value. For coprime `a, b ≥ 2` and a knot `K` of the 3-sphere isotopic to the torus knot
`T(a, b)` the volume function is `0` at `u = 0`: the complement has no hyperbolic piece. -/
theorem volumeFunction_torusKnot_zero (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : Int.gcd (a : ℤ) (b : ℤ) = 1)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB (Knot.torusKnot a b h)) : volumeFunction K 0 = 0 := by
  by_cases hex : ∃ h, IsDeformedPotential K 0 h
  · obtain ⟨h', hh⟩ := hex
    rw [volumeFunction_of_re_eq_zero Complex.zero_re hh]
    exact im_eq_zero_of_isDeformedPotential_torusKnot a b ha hb h hK hh
  · exact volumeFunction_of_not_exists hex

/-- Value. The volume function of the unknot is `0` at every `u`. -/
theorem volumeFunction_unknot (u : ℂ) : volumeFunction Knot.unknot.toSphere u = 0 := by
  rw [volumeFunction_eq isOpen_univ (H := fun _ => 0) (fun w _ => isDeformedPotential_unknot w)
    (Set.mem_univ u) (hasDerivAt_const u 0)]
  simp

/-- Value. For `H(u) = i c + a u²` with real `c` and complex `a` the formula of `Vol` gives
`c + Im (a u²) - 2 Re u Im (a u)`: at `u = 0` it is `c`, as for `H(K; 0) = i Vol(S³ ∖ K)`. -/
theorem volumeFunction_ofPotential_quadratic (c : ℝ) (a u : ℂ) :
    volumeFunction.ofPotential (fun w => Complex.I * c + a * w ^ 2) u =
      c + (a * u ^ 2).im - 2 * u.re * (a * u).im := by
  have hd : HasDerivAt (fun w : ℂ => Complex.I * c + a * w ^ 2) (a * (2 * u)) u := by
    simpa using ((hasDerivAt_pow 2 u).const_mul a).const_add (Complex.I * (c : ℂ))
  rw [volumeFunction.ofPotential, hd.deriv]
  simp
  ring

/-- Value. For `|u + 2πi| < 1/4` the volume function of the figure-eight knot is `0`, as
`H(E; ·)` vanishes there. -/
theorem volumeFunction_figureEight_of_norm_lt {u : ℂ}
    (hu : ‖u + 2 * π * Complex.I‖ < 1 / 4) :
    volumeFunction Knot.figureEight.toSphere u = 0 := by
  rw [volumeFunction_eq (U := {w : ℂ | ‖w + 2 * π * Complex.I‖ < 1 / 4})
    (isOpen_lt (by fun_prop) continuous_const) (H := fun _ => 0)
    (fun w hw => isDeformedPotential_figureEight_of_norm_le (Knot.Link.IsotopicB.refl _)
      (le_of_lt hw)) hu (hasDerivAt_const u 0)]
  simp

end PotentialSanity

end ColoredJones

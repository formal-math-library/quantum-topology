import Canon.Casson.Basic
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.HomologySphere.Sanity
import Canon.Lemmas.Manifold3.SurgeryOfHomologySphere
import Canon.Lemmas.Alexander.ConwayNormalized
import Canon.Lemmas.Knot.TorusKnotFraming
import Canon.Lemmas.Knot.TorusKnotTubeOrientation
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph

/-!
# Tests for the characterisation of the Casson invariant

No function is shown here to be a Casson invariant: that one exists is Casson's theorem.  The
tests are consequences of the three clauses, the values that they force on the surgeries on the
trefoil, and functions that fail them.

* The arithmetic of the surgery formula, on the two helper relations of the definition: which
  coefficient comes first, and the jump for the polynomials of the unknot (`0`), the trefoil
  (`1`) and the figure-eight knot (`-1`), and for every symmetric polynomial.
* Unfolded form: a function is a Casson invariant exactly when it is invariant, vanishes on
  the 3-sphere and satisfies `2 * (lam N - lam N') = Δ''(1)` for the surgeries with coefficients
  `1/(n + 1)` and `1/n`, the form in which Casson's theorem states the three properties.
* Values: a Casson invariant vanishes on the 3-sphere with its standard orientation and with the
  opposite one.
* Consequences of the surgery formula: the jump between consecutive surgeries does not depend on
  the integer `n`; two steps give `Δ''(1)`; two Casson invariants have the same jumps, so they
  agree on a surgered sphere as soon as they agree on the previous one; a knot in the 3-sphere
  with two consecutive surgeries equal to the 3-sphere has `Δ''(1) = 0`.
* The sign matters: if a function and its negative both satisfy the clauses, then `Δ''(1) = 0`
  for every knot to which the surgery formula applies.
* Values: on the integral homology sphere obtained from the 3-sphere by surgery with coefficient
  `1/m` on the trefoil, a Casson invariant takes the value `m`; such a homology sphere exists for
  every integer `m`.
* The surgery with coefficient `+1` on the trefoil is a homology sphere that is not homeomorphic
  to the 3-sphere, and the value there is `1`.
* A function that satisfies the first step: the function that is `0` on the spaces homeomorphic
  to the 3-sphere and `1` on all others satisfies the surgery formula for the trefoil between the
  coefficients `1/0` and `1/1`, in the order and with the factor of the definition: every surgery
  with coefficient `1/0` is a 3-sphere, no surgery with coefficient `1/1` is one, and
  `2 * (1 - 0)` is the second derivative of `T - 1 + T⁻¹` at `1`.
* Every knot of a homology sphere: the surgeries with coefficient `1/n` in a zero-framed tube are
  homology spheres, so the surgery clause asks nothing of them, and twice the difference of a
  Casson invariant on the surgery and on the given homology sphere is `n * Δ''(1)`; on the
  3-sphere twice the value on the surgery is `n * Δ''(1)`.
* Non-examples: constant functions other than zero; the zero function; the double and the
  negative of a Casson invariant, so that the factor and the sign of the surgery formula matter.

The tests are written with four abbreviations, declared here: `Invariant`, the type of the
functions to which `Casson.IsCassonInvariant` applies; `HomologySphere`, an oriented integral
homology 3-sphere as one object; `Invariant.value`, the value of such a function on such an
object; and `IsSurgery M T n N`, the oriented Dehn surgery with coefficient `1/n` in a tube of a
knot.
-/

namespace Casson.Sanity

open scoped Manifold ContDiff LaurentPolynomial

/-- The functions that assign an integer to every oriented integral homology 3-sphere: the type
of the argument of `Casson.IsCassonInvariant`. -/
abbrev Invariant : Type 1 :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M],
    Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ

/-- An oriented integral homology 3-sphere as one object: a Hausdorff smooth manifold charted on
`ℝ³`, an orientation of it, and the fact that it is an integral homology sphere. -/
structure HomologySphere where
  /-- The underlying manifold. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) carrier]
  [isManifold : IsManifold (𝓡 3) ∞ carrier]
  /-- The orientation. -/
  orientation : Manifold.Orientation (𝓡 3) carrier
  /-- The manifold is an integral homology sphere. -/
  isIntegralHomologySphere : Manifold3.IsIntegralHomologySphere (𝓡 3) carrier

instance (S : HomologySphere) : TopologicalSpace S.carrier := S.topologicalSpace

instance (S : HomologySphere) : T2Space S.carrier := S.t2Space

instance (S : HomologySphere) : ChartedSpace (EuclideanSpace ℝ (Fin 3)) S.carrier :=
  S.chartedSpace

instance (S : HomologySphere) : IsManifold (𝓡 3) ∞ S.carrier := S.isManifold

/-- The value of the function `lam` on the oriented integral homology sphere `S`. -/
abbrev Invariant.value (lam : Invariant) (S : HomologySphere) : ℤ :=
  lam S.carrier S.orientation S.isIntegralHomologySphere

/-- The oriented homology sphere `N` is obtained from `M` by oriented Dehn surgery with
coefficient `1/n` in the tube `T` of a knot of `M`. -/
abbrev IsSurgery (M : HomologySphere) {K : Knot.Link (𝓡 3) M.carrier 1} (T : Knot.Tube K)
    (n : ℤ) (N : HomologySphere) : Prop :=
  Manifold3.IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => n) N.orientation

/-- The 3-sphere with its standard orientation. -/
noncomputable abbrev sphere : HomologySphere :=
  ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold.sphereOrientation 3,
    Manifold3.isIntegralHomologySphere_sphere⟩

variable {lam lam' : Invariant}

/-! ### The arithmetic of the surgery formula -/

/-- The coefficients `1/1` and `1/0` of the first step of the surgery formula are consecutive,
in this order: the value on the surgery with coefficient `1/0` is subtracted from the value on
the surgery with coefficient `1/1`. -/
theorem isConsecutive_one_zero : IsCassonInvariant.IsConsecutive 1 0 :=
  rfl

/-- The order of the two coefficients matters: `0` and `1` are not consecutive in this order. -/
theorem not_isConsecutive_zero_one : ¬ IsCassonInvariant.IsConsecutive 0 1 := by
  unfold IsCassonInvariant.IsConsecutive
  decide

/-- Every integer is the smaller one of exactly one pair of consecutive integers. -/
theorem existsUnique_isConsecutive (n : ℤ) : ∃! m : ℤ, IsCassonInvariant.IsConsecutive m n :=
  ⟨n + 1, rfl, fun _ h => h⟩

/-- The second derivative of the normalised Alexander polynomial `T - 1 + T⁻¹` of the trefoil
takes the value `2` at `T = 1`. -/
theorem secondDerivative_trefoil :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (LaurentPolynomial.derivative
      (LaurentPolynomial.derivative
        (LaurentPolynomial.T 1 - 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]))) = 2 := by
  simp [LaurentPolynomial.derivative_TB, LaurentPolynomial.derivative_one, map_ofNat]

/-- The trefoil: for the polynomial `T - 1 + T⁻¹` the jump of the surgery formula is `1`. -/
theorem isSurgeryJump_trefoil (n : ℤ) :
    IsCassonInvariant.IsSurgeryJump
      (LaurentPolynomial.T 1 - 1 + LaurentPolynomial.T (-1)) (n + 1) n := by
  unfold IsCassonInvariant.IsSurgeryJump
  rw [secondDerivative_trefoil]
  ring

/-- The trefoil: two equal values do not satisfy the jump relation of `T - 1 + T⁻¹`. -/
theorem not_isSurgeryJump_trefoil_self (a : ℤ) :
    ¬ IsCassonInvariant.IsSurgeryJump
      (LaurentPolynomial.T 1 - 1 + LaurentPolynomial.T (-1)) a a := by
  unfold IsCassonInvariant.IsSurgeryJump
  rw [secondDerivative_trefoil]
  omega

/-- The unknot: for the polynomial `1` the jump of the surgery formula is `0`. -/
theorem isSurgeryJump_one_iff (a b : ℤ) : IsCassonInvariant.IsSurgeryJump 1 a b ↔ a = b := by
  unfold IsCassonInvariant.IsSurgeryJump
  rw [LaurentPolynomial.derivative_one, map_zero, map_zero]
  omega

/-- The figure-eight knot: for the polynomial `-T + 3 - T⁻¹` the jump of the surgery formula is
`-1`, the opposite of the jump of the trefoil. -/
theorem isSurgeryJump_figureEight (n : ℤ) :
    IsCassonInvariant.IsSurgeryJump
      (-LaurentPolynomial.T 1 + 3 - LaurentPolynomial.T (-1)) n (n + 1) := by
  have h3 : LaurentPolynomial.derivative (3 : ℤ[T;T⁻¹]) = 0 := by
    rw [show (3 : ℤ[T;T⁻¹]) = LaurentPolynomial.C 3 from (map_ofNat LaurentPolynomial.C 3).symm,
      LaurentPolynomial.derivative_C]
  unfold IsCassonInvariant.IsSurgeryJump
  simp [LaurentPolynomial.derivative_TB, LaurentPolynomial.derivative_one, h3, map_ofNat]

/-- For a polynomial that is unchanged by `T ↦ T⁻¹`, `a₀ + ∑_{n > 0} aₙ (T ^ n + T ^ (-n))`, the
jump of the surgery formula is `∑_{n > 0} n² aₙ`. -/
theorem isSurgeryJump_iff_of_invert_eq {Δ : ℤ[T;T⁻¹]} (hΔ : LaurentPolynomial.invert Δ = Δ)
    (a b : ℤ) :
    IsCassonInvariant.IsSurgeryJump Δ a b ↔
      a - b = Δ.coeff.sum fun n c => if 0 < n then n ^ 2 * c else 0 := by
  unfold IsCassonInvariant.IsSurgeryJump
  rw [LaurentPolynomial.eval₂_one_derivative_derivative_of_invert_eq hΔ]
  omega

/-- The jump relation determines the first value from the second, and every second value has a
first one: the second derivative of an integral Laurent polynomial is even at `1`. -/
theorem existsUnique_isSurgeryJump (Δ : ℤ[T;T⁻¹]) (b : ℤ) :
    ∃! a : ℤ, IsCassonInvariant.IsSurgeryJump Δ a b := by
  obtain ⟨c, hc⟩ := LaurentPolynomial.even_eval₂_one_derivative_derivative Δ
  refine ⟨b + c, ?_, fun a ha => ?_⟩
  · unfold IsCassonInvariant.IsSurgeryJump
    rw [hc]
    ring
  · unfold IsCassonInvariant.IsSurgeryJump at ha
    rw [hc] at ha
    omega

/-! ### The three clauses -/

/-- A Casson invariant takes the same value on two oriented homology spheres that are related by
an orientation-preserving diffeomorphism. -/
theorem eq_of_preserves (h : IsCassonInvariant lam) (M N : HomologySphere)
    (f : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f) :
    lam.value M = lam.value N :=
  h.1 M.carrier M.orientation M.isIntegralHomologySphere N.carrier N.orientation
    N.isIntegralHomologySphere f hf

/-- A Casson invariant vanishes on the 3-sphere with its standard orientation. -/
theorem sphere_eq_zero (h : IsCassonInvariant lam) :
    lam (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
      Manifold3.isIntegralHomologySphere_sphere = 0 :=
  h.2.1 _ _

/-- A Casson invariant vanishes on the 3-sphere with the orientation opposite to the standard
one. -/
theorem sphere_neg_eq_zero (h : IsCassonInvariant lam) :
    lam (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (-Manifold.sphereOrientation 3)
      Manifold3.isIntegralHomologySphere_sphere = 0 :=
  h.2.1 _ _

/-- The surgery formula of a Casson invariant, for one knot, one tube and one integer. -/
theorem surgery_formula (h : IsCassonInvariant lam) (M N N' : HomologySphere)
    {K : Knot.Link (𝓡 3) M.carrier 1} {T : Knot.Tube K} {n : ℤ} {Δ : ℤ[T;T⁻¹]}
    (hT : T.IsZeroFramed) (h1 : IsSurgery M T (n + 1) N) (h0 : IsSurgery M T n N')
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) :
    2 * (lam.value N - lam.value N') =
      LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
        (LaurentPolynomial.derivative (LaurentPolynomial.derivative Δ)) :=
  h.2.2 M.carrier M.orientation M.isIntegralHomologySphere K T (n + 1) n N.carrier N.orientation
    N.isIntegralHomologySphere N'.carrier N'.orientation N'.isIntegralHomologySphere Δ hT rfl
    h1 h0 hΔ

/-- Unfolded form.  A function is a Casson invariant exactly when it has the three properties in
the form in which Casson's theorem states them: it is invariant under orientation-preserving
diffeomorphisms, it vanishes on the 3-sphere, and `2 * (lam N - lam N') = Δ''(1)` whenever `N`
and `N'` are obtained by surgery with the coefficients `1/(n + 1)` and `1/n` along a knot with
a zero-framed tube and normalised Alexander polynomial `Δ`. -/
theorem isCassonInvariant_iff : IsCassonInvariant lam ↔
    (∀ (M N : HomologySphere) (f : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier),
        M.orientation.Preserves N.orientation f → lam.value M = lam.value N) ∧
      (∀ (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (h : Manifold3.IsIntegralHomologySphere (𝓡 3)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        lam (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o h = 0) ∧
      ∀ (M N N' : HomologySphere) (K : Knot.Link (𝓡 3) M.carrier 1) (T : Knot.Tube K) (n : ℤ)
        (Δ : ℤ[T;T⁻¹]),
        T.IsZeroFramed → IsSurgery M T (n + 1) N → IsSurgery M T n N' →
        Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
        2 * (lam.value N - lam.value N') =
          LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
            (LaurentPolynomial.derivative (LaurentPolynomial.derivative Δ)) := by
  constructor
  · intro h
    exact ⟨eq_of_preserves h, h.2.1, fun M N N' K T n Δ hT s1 s0 hΔ =>
      surgery_formula h M N N' hT s1 s0 hΔ⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h2, ?_⟩
    · intro M _ _ _ _ o hM N _ _ _ _ o' hN f hf
      exact h1 ⟨M, o, hM⟩ ⟨N, o', hN⟩ f hf
    · intro M _ _ _ _ o hM K T m n N _ _ _ _ oN hN N' _ _ _ _ oN' hN' Δ hT hmn s1 s0 hΔ
      have hmn' : m = n + 1 := hmn
      subst hmn'
      exact h3 ⟨M, o, hM⟩ ⟨N, oN, hN⟩ ⟨N', oN', hN'⟩ K T n Δ hT s1 s0 hΔ

/-! ### Consequences of the surgery formula -/

/-- The jump of a Casson invariant between two consecutive surgeries along a knot is the same
for all pairs of consecutive coefficients `1/(n + 1)`, `1/n` and `1/(m + 1)`, `1/m`. -/
theorem jump_eq_jump (h : IsCassonInvariant lam) (M A A' B B' : HomologySphere)
    {K : Knot.Link (𝓡 3) M.carrier 1} {T : Knot.Tube K} {n m : ℤ} {Δ : ℤ[T;T⁻¹]}
    (hT : T.IsZeroFramed)
    (a1 : IsSurgery M T (n + 1) A) (a0 : IsSurgery M T n A')
    (b1 : IsSurgery M T (m + 1) B) (b0 : IsSurgery M T m B')
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) :
    lam.value A - lam.value A' = lam.value B - lam.value B' := by
  have e1 := surgery_formula h M A A' hT a1 a0 hΔ
  have e2 := surgery_formula h M B B' hT b1 b0 hΔ
  omega

/-- Two steps of the surgery formula: the values of a Casson invariant on the surgeries with
coefficients `1/(n + 2)` and `1/n` along a knot differ by `Δ''(1)`. -/
theorem two_steps (h : IsCassonInvariant lam) (M A B C : HomologySphere)
    {K : Knot.Link (𝓡 3) M.carrier 1} {T : Knot.Tube K} {n : ℤ} {Δ : ℤ[T;T⁻¹]}
    (hT : T.IsZeroFramed)
    (a : IsSurgery M T n A) (b : IsSurgery M T (n + 1) B) (c : IsSurgery M T (n + 1 + 1) C)
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) :
    lam.value C - lam.value A =
      LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
        (LaurentPolynomial.derivative (LaurentPolynomial.derivative Δ)) := by
  have e1 := surgery_formula h M B A hT b a hΔ
  have e2 := surgery_formula h M C B hT c b hΔ
  omega

/-- Two Casson invariants that agree on the surgery with coefficient `1/n` along a knot agree on
the surgery with coefficient `1/(n + 1)`: the step of the proof that a Casson invariant is
unique. -/
theorem eq_of_eq_of_surgery (h : IsCassonInvariant lam) (h' : IsCassonInvariant lam')
    (M N N' : HomologySphere)
    {K : Knot.Link (𝓡 3) M.carrier 1} {T : Knot.Tube K} {n : ℤ} {Δ : ℤ[T;T⁻¹]}
    (hT : T.IsZeroFramed) (h1 : IsSurgery M T (n + 1) N) (h0 : IsSurgery M T n N')
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ)
    (heq : lam.value N' = lam'.value N') : lam.value N = lam'.value N := by
  have e1 := surgery_formula h M N N' hT h1 h0 hΔ
  have e2 := surgery_formula h' M N N' hT h1 h0 hΔ
  omega

/-- If there is a Casson invariant, then a knot in an integral homology sphere for which the
surgeries with two consecutive coefficients `1/(n + 1)` and `1/n` both give the 3-sphere has
`Δ''(1) = 0`. -/
theorem secondDerivative_eq_zero_of_sphere_surgeries (h : IsCassonInvariant lam)
    (M : HomologySphere) {K : Knot.Link (𝓡 3) M.carrier 1} {T : Knot.Tube K} {n : ℤ}
    {o₁ o₀ : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {Δ : ℤ[T;T⁻¹]} (hT : T.IsZeroFramed)
    (h1 : Manifold3.IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => n + 1) o₁)
    (h0 : Manifold3.IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => n) o₀)
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
      (LaurentPolynomial.derivative (LaurentPolynomial.derivative Δ)) = 0 := by
  have e := surgery_formula h M ⟨_, o₁, Manifold3.isIntegralHomologySphere_sphere⟩
    ⟨_, o₀, Manifold3.isIntegralHomologySphere_sphere⟩ hT h1 h0 hΔ
  have e₁ := h.2.1 o₁ Manifold3.isIntegralHomologySphere_sphere
  have e₀ := h.2.1 o₀ Manifold3.isIntegralHomologySphere_sphere
  simp only [Invariant.value] at e
  omega

/-! ### The sign matters -/

/-- If a function and its negative both satisfy the clauses of a Casson invariant, then
`Δ''(1) = 0` for every knot to which the surgery formula applies.  So the clauses distinguish
a function from its negative as soon as one jump is not zero. -/
theorem secondDerivative_eq_zero_of_neg (h : IsCassonInvariant lam)
    (hneg : IsCassonInvariant fun M _ _ _ _ o hM => -lam M o hM) (M N N' : HomologySphere)
    {K : Knot.Link (𝓡 3) M.carrier 1} {T : Knot.Tube K} {n : ℤ} {Δ : ℤ[T;T⁻¹]}
    (hT : T.IsZeroFramed) (h1 : IsSurgery M T (n + 1) N) (h0 : IsSurgery M T n N')
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
      (LaurentPolynomial.derivative (LaurentPolynomial.derivative Δ)) = 0 := by
  have e1 := surgery_formula h M N N' hT h1 h0 hΔ
  have e2 := surgery_formula hneg M N N' hT h1 h0 hΔ
  simp only [Invariant.value] at e1 e2
  omega

/-! ### Non-examples -/

/-- A constant function with a value other than zero is not a Casson invariant: it does not
vanish on the 3-sphere. -/
theorem not_isCassonInvariant_const {c : ℤ} (hc : c ≠ 0) :
    ¬ IsCassonInvariant fun _ _ _ _ _ _ _ => c := fun h =>
  hc (h.2.1 (Manifold.sphereOrientation 3) Manifold3.isIntegralHomologySphere_sphere)

/-! ### The surgeries on the trefoil -/

/-- Along the trefoil in the 3-sphere, a Casson invariant goes up by `1` from the surgery with
coefficient `1/n` to the surgery with coefficient `1/(n + 1)`: half of the second derivative of
`T - 1 + T⁻¹` at `1` is `1`. -/
theorem trefoil_surgery_succ (h : IsCassonInvariant lam) (h23 : Int.gcd 2 3 = 1) {m n : ℤ}
    (hmn : m = n + 1) (N N' : HomologySphere)
    (h1 : IsSurgery sphere (Knot.TorusKnotTube.tube 2 3 h23 (-(2 * 3))) m N)
    (h0 : IsSurgery sphere (Knot.TorusKnotTube.tube 2 3 h23 (-(2 * 3))) n N') :
    lam.value N = lam.value N' + 1 := by
  subst hmn
  have hΔ := (Alexander.isAlexanderPolynomial_torusKnot_two_three_and_isConwayNormalized_iff h23
    (LaurentPolynomial.T 1 - 1 + LaurentPolynomial.T (-1))).2 rfl
  have e := surgery_formula h sphere N N' (Knot.TorusKnotTube.isZeroFramed_tube 2 3 h23) h1 h0
    hΔ
  rw [secondDerivative_trefoil] at e
  omega

/-- **Values on the surgeries on the trefoil.**  A Casson invariant takes the value `m` on every
oriented integral homology sphere obtained from the 3-sphere by surgery with coefficient `1/m` on
the trefoil `T(2, 3)`, measured in its zero-framed tube: the value `0` for `m = 0`, where the
3-sphere itself is such a surgery, and one more at each step.  For `m = 1` this is the value `1`
of the Casson invariant on the surgery with coefficient `+1` on the trefoil. -/
theorem trefoil_surgery_eq (h : IsCassonInvariant lam) (h23 : Int.gcd 2 3 = 1) (m : ℤ) :
    ∀ N : HomologySphere,
      IsSurgery sphere (Knot.TorusKnotTube.tube 2 3 h23 (-(2 * 3))) m N → lam.value N = m := by
  have hex := Manifold3.exists_isOrientedDehnSurgery_torusKnot_and_isIntegralHomologySphere 2 3 h23
  obtain ⟨N₁, _, _, _, _, oN₁, hs₁, hN₁⟩ := hex 1
  have e₁ : lam.value ⟨N₁, oN₁, hN₁⟩ = 1 := by
    have e := trefoil_surgery_succ h h23 (m := 1) (n := 0) rfl ⟨N₁, oN₁, hN₁⟩ sphere hs₁
      (Manifold3.isOrientedDehnSurgery_one_zero _ _
        (Knot.TorusKnotTube.preservesOrientation_tube 2 3 h23 _))
    have e₀ : lam.value sphere = 0 := sphere_eq_zero h
    omega
  induction m using Int.induction_on with
  | zero =>
    intro N hs
    have e := trefoil_surgery_succ h h23 (m := 1) (n := 0) rfl ⟨N₁, oN₁, hN₁⟩ N hs₁ hs
    omega
  | succ k ih =>
    intro N hs
    obtain ⟨N₀, _, _, _, _, oN₀, hs₀, hN₀⟩ := hex k
    have e := trefoil_surgery_succ h h23 rfl N ⟨N₀, oN₀, hN₀⟩ hs hs₀
    have e₀ := ih ⟨N₀, oN₀, hN₀⟩ hs₀
    omega
  | pred k ih =>
    intro N hs
    obtain ⟨N₀, _, _, _, _, oN₀, hs₀, hN₀⟩ := hex (-k)
    have e := trefoil_surgery_succ h h23 (m := -k) (n := -k - 1) (by ring) ⟨N₀, oN₀, hN₀⟩ N hs₀ hs
    have e₀ := ih ⟨N₀, oN₀, hN₀⟩ hs₀
    omega

/-- **A homology sphere other than the 3-sphere with Casson invariant `1`.**  The surgery with
coefficient `1` on the trefoil exists; it is an oriented integral homology sphere that is not
simply connected, so it is not homeomorphic to the 3-sphere, and every Casson invariant takes
the value `1` on it. -/
theorem exists_trefoil_surgery_not_simplyConnectedSpace_and_eq_one (h : IsCassonInvariant lam)
    (h23 : Int.gcd 2 3 = 1) :
    ∃ N : HomologySphere,
      IsSurgery sphere (Knot.TorusKnotTube.tube 2 3 h23 (-(2 * 3))) 1 N ∧
        ¬ SimplyConnectedSpace N.carrier ∧
        IsEmpty (N.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
        lam.value N = 1 := by
  obtain ⟨N, _, _, _, _, oN, hs, hN, hsc, hne⟩ :=
    Manifold3.exists_isOrientedDehnSurgery_trefoil_not_simplyConnectedSpace h23
  exact ⟨⟨N, oN, hN⟩, hs, hsc, hne, trefoil_surgery_eq h h23 1 ⟨N, oN, hN⟩ hs⟩

/-! ### A function that satisfies the first step -/

open Classical in
/-- **The first step on the trefoil, for an explicit function.**  Take the function that is `0`
on the spaces homeomorphic to the 3-sphere and `1` on all others.  Let `N` and `N'` be obtained
from the 3-sphere by oriented Dehn surgery on the trefoil `T(2, 3)`, in its zero-framed tube,
with coefficients `1/m` and `1/n`, where `m` and `n` are among `0` and `1` and are consecutive
in the sense of the surgery formula.  Then the values on `N` and `N'` satisfy the jump relation
for the polynomial `T - 1 + T⁻¹` of the trefoil.  The only admitted pair is `m = 1`, `n = 0`:
every surgery with coefficient `1/0` is homeomorphic to the 3-sphere, no surgery with
coefficient `1/1` is, and `2 * (1 - 0) = 2`.  With the opposite order of the coefficients, with
another factor, or with another derivative the relation fails for this function. -/
theorem trefoil_sphere_indicator_first_step (h23 : Int.gcd 2 3 = 1) (m n : ℤ)
    (hm : m = 0 ∨ m = 1) (hn : n = 0 ∨ n = 1)
    (N : Type) [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (oN : Manifold.Orientation (𝓡 3) N)
    (N' : Type) [TopologicalSpace N'] [T2Space N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
    [IsManifold (𝓡 3) ∞ N'] (oN' : Manifold.Orientation (𝓡 3) N')
    (h1 : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
      (Knot.TorusKnotTube.tube 2 3 h23 (-(2 * 3))) (fun _ => 1) (fun _ => m) oN)
    (h0 : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
      (Knot.TorusKnotTube.tube 2 3 h23 (-(2 * 3))) (fun _ => 1) (fun _ => n) oN')
    (hmn : IsCassonInvariant.IsConsecutive m n) :
    IsCassonInvariant.IsSurgeryJump (LaurentPolynomial.T 1 - 1 + LaurentPolynomial.T (-1))
      (if Nonempty (N ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) then 0 else 1)
      (if Nonempty (N' ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) then 0 else 1) := by
  obtain ⟨rfl, rfl⟩ : m = 1 ∧ n = 0 := by
    unfold IsCassonInvariant.IsConsecutive at hmn
    omega
  rw [if_neg fun ⟨f⟩ => (Manifold3.IsOrientedDehnSurgery.isEmpty_homeomorph_sphere_trefoil h23
      (p := fun _ => 1) (q := fun _ => 1) h1 (by simp)).false f,
    if_pos (h0.nonempty_homeomorph (Manifold3.isOrientedDehnSurgery_one_zero _ _
      (Knot.TorusKnotTube.preservesOrientation_tube 2 3 h23 _)))]
  unfold IsCassonInvariant.IsSurgeryJump
  rw [secondDerivative_trefoil]
  norm_num

/-! ### Every knot of a homology sphere -/

/-- **The surgeries of the surgery formula are homology spheres.**  A manifold obtained from an
integral homology sphere by oriented Dehn surgery with coefficient `1 / n` along a zero-framed
tube of a knot is an integral homology sphere.  So the surgery clause of a Casson invariant
holds for all such surgeries `N` and `N'`: nothing is asked of them beyond the surgery, and the
values of the invariant are taken with the proofs that this fact provides. -/
theorem surgery_formula_of_isOrientedDehnSurgery (h : IsCassonInvariant lam)
    (M : HomologySphere) {K : Knot.Link (𝓡 3) M.carrier 1} {T : Knot.Tube K} {n : ℤ}
    {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    {N' : Type} [TopologicalSpace N'] [T2Space N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
    [IsManifold (𝓡 3) ∞ N'] {oN' : Manifold.Orientation (𝓡 3) N'} {Δ : ℤ[T;T⁻¹]}
    (hT : T.IsZeroFramed)
    (h1 : Manifold3.IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => n + 1) oN)
    (h0 : Manifold3.IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => n) oN')
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) :
    2 * (lam N oN (h1.isIntegralHomologySphere_of_isIntegralHomologySphere
          M.isIntegralHomologySphere hT (Or.inl rfl)) -
        lam N' oN' (h0.isIntegralHomologySphere_of_isIntegralHomologySphere
          M.isIntegralHomologySphere hT (Or.inl rfl))) =
      LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
        (LaurentPolynomial.derivative (LaurentPolynomial.derivative Δ)) :=
  surgery_formula h M
    ⟨N, oN, h1.isIntegralHomologySphere_of_isIntegralHomologySphere
      M.isIntegralHomologySphere hT (Or.inl rfl)⟩
    ⟨N', oN', h0.isIntegralHomologySphere_of_isIntegralHomologySphere
      M.isIntegralHomologySphere hT (Or.inl rfl)⟩ hT h1 h0 hΔ

/-- **The Casson invariant of the surgeries on a knot of a homology sphere.**  Let `K` be a knot
in an oriented integral homology sphere `M` with a zero-framed tube `T` that preserves the
orientation, and let `Δ` be its normalised Alexander polynomial.  On every oriented homology
sphere `N` obtained by the surgery with coefficient `1 / n` along `T`, a Casson invariant
satisfies `2 * (lam N - lam M) = n * Δ''(1)`: the surgery formula is applied `|n|` times,
starting from `M`, which is the surgery with coefficient `1 / 0`, and all the surgeries used on
the way exist and are homology spheres. -/
theorem two_mul_sub_eq_mul_of_surgery (h : IsCassonInvariant lam) (M : HomologySphere)
    {K : Knot.Link (𝓡 3) M.carrier 1} (T : Knot.Tube K)
    (hT : T.IsZeroFramed) (hTo : T.PreservesOrientation M.orientation)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) (n : ℤ) :
    ∀ N : HomologySphere, IsSurgery M T n N →
      2 * (lam.value N - lam.value M) = n * LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
        (LaurentPolynomial.derivative (LaurentPolynomial.derivative Δ)) := by
  have hex := Manifold3.exists_isOrientedDehnSurgery_of_isIntegralHomologySphere
    M.isIntegralHomologySphere M.orientation T hT hTo
  obtain ⟨N₁, _, _, _, _, oN₁, hs₁, hN₁⟩ := hex 1
  have hs₁' : IsSurgery M T ((0 : ℤ) + 1) ⟨N₁, oN₁, hN₁⟩ := by
    rwa [zero_add]
  have e₁ := surgery_formula h M ⟨N₁, oN₁, hN₁⟩ M hT hs₁'
    (Manifold3.isOrientedDehnSurgery_one_zero _ T hTo) hΔ
  induction n using Int.induction_on with
  | zero =>
    intro N hs
    have e := surgery_formula h M ⟨N₁, oN₁, hN₁⟩ N hT hs₁' hs hΔ
    omega
  | succ k ih =>
    intro N hs
    obtain ⟨N₀, _, _, _, _, oN₀, hs₀, hN₀⟩ := hex k
    have e := surgery_formula h M N ⟨N₀, oN₀, hN₀⟩ hT hs hs₀ hΔ
    have e₀ := ih ⟨N₀, oN₀, hN₀⟩ hs₀
    linarith
  | pred k ih =>
    intro N hs
    obtain ⟨N₀, _, _, _, _, oN₀, hs₀, hN₀⟩ := hex (-k)
    have hs₀' : IsSurgery M T ((-(k : ℤ) - 1) + 1) ⟨N₀, oN₀, hN₀⟩ := by
      rwa [sub_add_cancel]
    have e := surgery_formula h M ⟨N₀, oN₀, hN₀⟩ N hT hs₀' hs hΔ
    have e₀ := ih ⟨N₀, oN₀, hN₀⟩ hs₀
    linarith

/-- **The Casson invariant of the surgeries on a knot of the 3-sphere.**  Let `K` be a knot in
the 3-sphere with a zero-framed tube `T` that preserves the orientation, and let `Δ` be its
normalised Alexander polynomial.  On every oriented homology sphere `N` obtained by the surgery
with coefficient `1 / n` along `T`, twice a Casson invariant is `n * Δ''(1)`. -/
theorem two_mul_eq_mul_of_surgery_sphere (h : IsCassonInvariant lam)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    (hT : T.IsZeroFramed) (hTo : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) (n : ℤ)
    (N : HomologySphere) (hs : IsSurgery sphere T n N) :
    2 * lam.value N = n * LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
      (LaurentPolynomial.derivative (LaurentPolynomial.derivative Δ)) := by
  have e := two_mul_sub_eq_mul_of_surgery h sphere T hT hTo hΔ n N hs
  have e₀ : lam.value sphere = 0 := sphere_eq_zero h
  linarith

/-! ### Non-examples from the trefoil -/

/-- The zero function is not a Casson invariant: the surgery formula forces the value `1` on the
surgery with coefficient `+1` on the trefoil, an integral homology sphere that exists. -/
theorem not_isCassonInvariant_zero : ¬ IsCassonInvariant fun _ _ _ _ _ _ _ => 0 := fun h => by
  obtain ⟨N, _, _, _, _, oN, hs, hN⟩ :=
    Manifold3.exists_isOrientedDehnSurgery_torusKnot_and_isIntegralHomologySphere 2 3 rfl 1
  exact zero_ne_one (trefoil_surgery_eq h rfl 1 ⟨N, oN, hN⟩ hs)

/-- The double of a Casson invariant is not a Casson invariant: the factor in the surgery
formula matters. -/
theorem not_isCassonInvariant_two_mul (h : IsCassonInvariant lam) :
    ¬ IsCassonInvariant fun M _ _ _ _ o hM => 2 * lam M o hM := fun h' => by
  obtain ⟨N, _, _, _, _, oN, hs, hN⟩ :=
    Manifold3.exists_isOrientedDehnSurgery_torusKnot_and_isIntegralHomologySphere 2 3 rfl 1
  have e := trefoil_surgery_eq h rfl 1 ⟨N, oN, hN⟩ hs
  have e' := trefoil_surgery_eq h' rfl 1 ⟨N, oN, hN⟩ hs
  simp only [Invariant.value] at e e'
  omega

/-- The negative of a Casson invariant is not a Casson invariant: the sign in the surgery
formula matters. -/
theorem not_isCassonInvariant_neg (h : IsCassonInvariant lam) :
    ¬ IsCassonInvariant fun M _ _ _ _ o hM => -lam M o hM := fun h' => by
  obtain ⟨N, _, _, _, _, oN, hs, hN⟩ :=
    Manifold3.exists_isOrientedDehnSurgery_torusKnot_and_isIntegralHomologySphere 2 3 rfl 1
  have e := trefoil_surgery_eq h rfl 1 ⟨N, oN, hN⟩ hs
  have e' := trefoil_surgery_eq h' rfl 1 ⟨N, oN, hN⟩ hs
  simp only [Invariant.value] at e e'
  omega

end Casson.Sanity

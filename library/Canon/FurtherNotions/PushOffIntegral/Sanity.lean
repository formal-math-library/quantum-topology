/-
Tests for `Canon.FurtherNotions.PushOffIntegral`: the limit is unique, it is one in the usual topology
of a finite-dimensional space, and its value for the round unknot with its framings.
-/
import Canon.Kontsevich.Framed.Sanity
import Canon.Kontsevich.PreliminaryFramed.Sanity
import Canon.Knot.SelfLinking.Sanity
import Canon.Lemmas.Kontsevich.FramedLimit.LevelFraming
import Canon.Lemmas.Kontsevich.FramedLimit.Limit
import Canon.Lemmas.FurtherNotions.FramedIntegral.Functionals
import Canon.Lemmas.FurtherNotions.PushOffIntegral.FirstTerm
import Canon.Lemmas.FurtherNotions.PushOffIntegral.Refutation
import Canon.Lemmas.FurtherNotions.PushOffIntegral.ShearedCopies
import Canon.FurtherNotions.FramedIntegral
import Canon.FurtherNotions.PushOffIntegral
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tests for the framed Kontsevich integral as a limit

* A framed knot has at most one framed Kontsevich integral, and it begins with the diagram without
  chords.
* The convergence of all linear forms is convergence for the usual topology of the space of chord
  diagrams with a given number of chords.
* The integral depends on the curve and on the directions of the vectors of the framing only.
* The round unknot with a framing that makes `m` turns, the `m`-framed unknot: the integral is
  `exp (m Θ / 2)`, which is the value `Z(K) · exp (m Θ / 2)` of the library, and no series
  `exp (m' Θ / 2)` with `m' ≠ m`. A copy at a large distance does not give it.
* For a framed Morse knot the coefficient of `Θ` is half of the self-linking number.
* If the framing is horizontal to first order at the critical points of the height, the limit exists
  and is the value of the library; modulo isolated chords it is the Kontsevich integral, and
  isotopies that keep the number of critical points do not change it. Every framed Morse knot has
  such a framing, up to isotopy. For other framings, such as that of a vertical circle by its radii,
  the limit is not this value.
-/

namespace FurtherNotions

namespace PushOffIntegralSanity

open ChordDiagram Filter Kontsevich
open scoped Topology

variable {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {Z Z' : Space.Completed ℂ 1}

/-! ### The limit -/

/-- Two elements on which all linear forms agree are equal. -/
theorem eq_of_forall_form {x y : Space ℂ 1} (h : ∀ f : Space ℂ 1 →ₗ[ℂ] ℂ, f x = f y) : x = y :=
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun f => by
    rw [map_sub, h f, sub_self])

/-- A framed knot has at most one framed Kontsevich integral. -/
theorem unique (h : IsFramedKontsevichIntegral K Z) (h' : IsFramedKontsevichIntegral K Z') :
    Z = Z' :=
  funext fun m => Subtype.ext (eq_of_forall_form fun f => tendsto_nhds_unique (h m f) (h' m f))

/-- If the part with `m` chords of `Z(K, K_ε)` is the same for all small `ε`, it is that of the
framed Kontsevich integral. -/
theorem apply_eq_of_eventually_eq (h : IsFramedKontsevichIntegral K Z) {m : ℕ} {x : Space ℂ 1}
    (hx : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (preliminaryFramedIntegral K ε m : Space ℂ 1) = x) :
    (Z m : Space ℂ 1) = x :=
  eq_of_forall_form fun f => tendsto_nhds_unique (h m f)
    (tendsto_const_nhds.congr' (hx.mono fun _ he => congrArg f he.symm))

/-- The framed Kontsevich integral begins with the diagram without chords. -/
theorem apply_zero (h : IsFramedKontsevichIntegral K Z) : (Z 0 : Space ℂ 1) = 1 :=
  apply_eq_of_eventually_eq h
    (Eventually.of_forall (PreliminaryFramedSanity.preliminaryFramedIntegral_apply_zero K))

/-- The space of chord diagrams with `m` chords is finite-dimensional. -/
theorem finiteDimensional_degree (m : ℕ) : FiniteDimensional ℂ (Space.degree ℂ 1 m) :=
  FiniteDimensional.span_of_finite ℂ ((OnCircles.finite_order 1 m).image (Space.of ℂ))

/-- The limit is the one of the usual topology: for every topology that makes the space of chord
diagrams with `m` chords a Hausdorff topological vector space. -/
theorem iff_tendsto [∀ m, TopologicalSpace (Space.degree ℂ 1 m)]
    [∀ m, IsTopologicalAddGroup (Space.degree ℂ 1 m)] [∀ m, ContinuousSMul ℂ (Space.degree ℂ 1 m)]
    [∀ m, T2Space (Space.degree ℂ 1 m)] :
    IsFramedKontsevichIntegral K Z ↔
      ∀ m, Tendsto (fun ε => preliminaryFramedIntegral K ε m) (𝓝[>] (0 : ℝ)) (𝓝 (Z m)) := by
  have hfin := finiteDimensional_degree
  refine forall_congr' fun m => ⟨fun h => ?_, fun h f => ?_⟩
  · let b := Module.finBasis ℂ (Space.degree ℂ 1 m)
    let e := b.equivFun.toContinuousLinearEquiv
    refine (e.toHomeomorph.isInducing.tendsto_nhds_iff).2 (tendsto_pi_nhds.2 fun i => ?_)
    obtain ⟨f, hf⟩ := LinearMap.exists_extend (b.coord i)
    refine ((h f).congr fun ε => ?_).trans (le_of_eq (congrArg 𝓝 ?_))
    · exact LinearMap.congr_fun hf (preliminaryFramedIntegral K ε m)
    · exact LinearMap.congr_fun hf (Z m)
  · have hc : Continuous (f ∘ₗ (Space.degree ℂ 1 m).subtype) :=
      LinearMap.continuous_of_finiteDimensional _
    exact (hc.tendsto (Z m)).comp h

/-- The limit is the one of `ComparisonTheorems.FramedIntegral.IsFramedIntegral`, which is taken in the
module topology of the space of chord diagrams with `m` chords. -/
theorem iff_isFramedIntegral :
    IsFramedKontsevichIntegral K Z ↔ ComparisonTheorems.FramedIntegral.IsFramedIntegral K Z :=
  forall_congr' fun _ => ComparisonTheorems.FramedIntegral.tendsto_term_iff.symm

/-- The integral depends on the curve and on the directions of the vectors of the framing only. -/
theorem congr_directions (h : K.toFun = K'.toFun)
    (h' : ∀ t, ‖K.framing 0 t‖⁻¹ • K.framing 0 t = ‖K'.framing 0 t‖⁻¹ • K'.framing 0 t) :
    IsFramedKontsevichIntegral K Z ↔ IsFramedKontsevichIntegral K' Z := by
  have hs : K.shiftPoint = K'.shiftPoint := by
    funext ε t
    unfold Knot.FramedLink.shiftPoint
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_smul, mul_smul, h' t, h]
  have hc (ε : ℝ) (m : ℕ) (D : OnCircles 1) : preliminaryFramedIntegral.coefficient K ε m D =
      preliminaryFramedIntegral.coefficient K' ε m D := by
    unfold preliminaryFramedIntegral.coefficient preliminaryFramedIntegral.levels
      preliminaryFramedIntegral.IsRegularLevel preliminaryFramedIntegral.IsPair
      preliminaryFramedIntegral.pairForm preliminaryFramedIntegral.copy
    rw [hs, h]
  have ht (ε : ℝ) (m : ℕ) :
      preliminaryFramedIntegral.term K ε m = preliminaryFramedIntegral.term K' ε m := by
    unfold preliminaryFramedIntegral.term
    simp only [hc]
  exact forall₂_congr fun m f => tendsto_congr fun ε => congrArg f (ht ε m)

/-! ### The round unknot with its framings -/

/-- The framed Kontsevich integral of the round unknot with a framing that makes `m` turns is
`exp (m Θ / 2)`. -/
theorem isFramedKontsevichIntegral_turnRound (m : ℤ) :
    IsFramedKontsevichIntegral (ShearedUnknot.turnRound m) (framedIntegral.expTheta (m / 2)) := by
  intro d f
  have hm : 0 < 1 + |(m : ℝ)| := by positivity
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.2 hm)] with ε hε
  have h1 : ε * (1 + |(m : ℝ)|) < 1 := (lt_inv_mul_iff₀' hm).1 (by rw [mul_one]; exact hε.2)
  rw [ShearedUnknot.preliminaryFramedIntegral_turnRound m hε.1.ne' (by
    nlinarith [abs_nonneg (m : ℝ), hε.1, mul_nonneg hε.1.le (abs_nonneg (m : ℝ))])]

/-- For the round unknot with a framing that makes `m` turns the framed Kontsevich integral is the
value `Z(K) · exp (m Θ / 2)` of the library. -/
theorem isFramedKontsevichIntegral_turnRound_framedIntegral (m : ℤ) :
    IsFramedKontsevichIntegral (ShearedUnknot.turnRound m)
      (framedIntegral (ShearedUnknot.turnRound m).toLink fun _ => m) := by
  have h : framedIntegral (ShearedUnknot.turnRound m).toLink (fun _ => m) =
      framedIntegral.expTheta (m / 2) := FramedSanity.framedIntegral_roundUnknot fun _ => m
  rw [h]
  exact isFramedKontsevichIntegral_turnRound m

/-- Different multiples of `Θ` have different exponential series. -/
theorem expTheta_injective : Function.Injective framedIntegral.expTheta := by
  intro z z' h
  have h1 := congrArg (fun x : Space.Completed ℂ 1 => (x 1 : Space ℂ 1)) h
  change (z ^ 1 / ((1 : ℕ).factorial : ℂ)) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ 1 =
    (z' ^ 1 / ((1 : ℕ).factorial : ℂ)) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ 1 at h1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
  exact smul_left_injective ℂ (Space.of_ne_zero ℂ _) h1

/-- The framed Kontsevich integral depends on the framing: `exp (m' Θ / 2)` is not that of the round
unknot with a framing that makes `m ≠ m'` turns. -/
theorem not_isFramedKontsevichIntegral_turnRound {m m' : ℤ} (h : m ≠ m') :
    ¬ IsFramedKontsevichIntegral (ShearedUnknot.turnRound m)
      (framedIntegral.expTheta (m' / 2)) := by
  intro h'
  have h1 := expTheta_injective (unique (isFramedKontsevichIntegral_turnRound m) h')
  rw [div_left_inj' two_ne_zero, Int.cast_inj] at h1
  exact h h1

/-- The distance has to tend to zero: the integral of the round unknot and a copy at a distance
larger than its diameter is not the framed Kontsevich integral if the framing turns. -/
theorem not_isFramedKontsevichIntegral_of_two_lt {m : ℤ} (hm : m ≠ 0) {ε : ℝ} (hε : 2 < ε) :
    ¬ IsFramedKontsevichIntegral (ShearedUnknot.turnRound m)
      (preliminaryFramedIntegral (ShearedUnknot.turnRound m) ε) := by
  have h : preliminaryFramedIntegral (ShearedUnknot.turnRound m) ε =
      framedIntegral.expTheta ((0 : ℤ) / 2) := by
    rw [Int.cast_zero, zero_div]
    exact ShearedUnknot.preliminaryFramedIntegral_shearRound_of_lt _ _ hε
  rw [h]
  exact not_isFramedKontsevichIntegral_turnRound hm

/-! ### Framed Morse knots -/

/-- The coefficient of the diagram `Θ` with one chord is half of the self-linking number. -/
theorem apply_one (hK : K.toLink.IsMorse) {w : ℤ} (hw : K.IsSelfLinkingNumber w)
    (h : IsFramedKontsevichIntegral K Z) :
    (Z 1 : Space ℂ 1) = (w / 2 : ℂ) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) :=
  apply_eq_of_eventually_eq h (PushOff.eventually_apply_one hK hw)

/-- The round unknot with a framing that makes `m` turns is the unknot with the framing number `m`:
this is its self-linking number. -/
theorem isSelfLinkingNumber_turnRound (m : ℤ) :
    (ShearedUnknot.turnRound m).IsSelfLinkingNumber m := by
  obtain ⟨w, hw, -⟩ :=
    Knot.FramedLink.SelfLinkingSanity.existsUnique_isSelfLinkingNumber (ShearedUnknot.turnRound m)
  have h := apply_one (K := ShearedUnknot.turnRound m) isMorse_roundUnknot hw
    (isFramedKontsevichIntegral_turnRound m)
  rw [FramedSanity.expTheta_apply_one] at h
  have h1 := smul_left_injective ℂ (Space.of_ne_zero ℂ _) h
  rw [div_left_inj' two_ne_zero, Int.cast_inj] at h1
  exact h1 ▸ hw

/-- The framed knot `K` is Morse for the height, and its framing is horizontal to first order at the
critical points of the height. -/
def IsLevel (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  K.toLink.IsMorse ∧ ∀ x, deriv (K.toLink.height 0) x = 0 →
    K.framing 0 x 2 = 0 ∧ deriv (fun y => K.framing 0 y 2) x = 0

/-- For such a framed knot the framed Kontsevich integral is the value `Z(K) · exp (w Θ / 2)` of the
library, where `w` is the self-linking number. -/
theorem isFramedKontsevichIntegral_of_isLevel (hK : IsLevel K) {w : ℤ}
    (hw : K.IsSelfLinkingNumber w) :
    IsFramedKontsevichIntegral K (framedIntegral K.toLink fun _ => w) :=
  FramedLimit.tendsto_preliminaryFramedIntegral K hK.1 hK.2 hw

/-- Modulo the diagrams with an isolated chord it is then the Kontsevich integral of the knot. -/
theorem toReduced_of_isLevel (hK : IsLevel K) (h : IsFramedKontsevichIntegral K Z) :
    Space.Completed.toReduced ℂ 1 Z = integral K.toLink := by
  obtain ⟨w, hw, -⟩ := Knot.FramedLink.SelfLinkingSanity.existsUnique_isSelfLinkingNumber K
  rw [unique h (isFramedKontsevichIntegral_of_isLevel hK hw)]
  exact FramedSanity.toReduced_framedIntegral _ _

/-- It is then invariant under the isotopies of framed knots that keep the number of critical points
of the height. -/
theorem eq_of_isotopicB_of_isLevel (hK : IsLevel K) (hK' : IsLevel K') (h : K.IsotopicB K')
    (hc : numCritical K.toLink 0 = numCritical K'.toLink 0)
    (hZ : IsFramedKontsevichIntegral K Z) (hZ' : IsFramedKontsevichIntegral K' Z') : Z = Z' := by
  obtain ⟨w, hw, -⟩ := Knot.FramedLink.SelfLinkingSanity.existsUnique_isSelfLinkingNumber K
  have hw' := Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_of_isotopic h hw
  have hL := (Knot.FramedLink.SelfLinkingSanity.isotopic_iff_isSelfLinkingNumber.1 h).1
  rw [unique hZ (isFramedKontsevichIntegral_of_isLevel hK hw),
    unique hZ' (isFramedKontsevichIntegral_of_isLevel hK' hw'),
    ← FramedSanity.finalFramedIntegral_mul_pow K.toLink,
    ← FramedSanity.finalFramedIntegral_mul_pow K'.toLink, hc,
    FramedSanity.finalFramedIntegral_eq_of_isotopic_isMorse _ _ hK.1 hK'.1 hL]

/-- The limit exists on every framed Morse knot, after an isotopy of the framing. -/
theorem exists_isFramedKontsevichIntegral (hK : K.toLink.IsMorse) :
    ∃ K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1, K'.toLink = K.toLink ∧ K.IsotopicB K' ∧
      ∃ Z, IsFramedKontsevichIntegral K' Z := by
  obtain ⟨w, hw, -⟩ := Knot.FramedLink.SelfLinkingSanity.existsUnique_isSelfLinkingNumber K
  obtain ⟨K', h1, h2, h3, h4, -⟩ :=
    FramedLimit.exists_level_framing_isSelfLinkingNumber K hK hw one_pos
  exact ⟨K', h1, h2, _, isFramedKontsevichIntegral_of_isLevel ⟨h1 ▸ hK, h1 ▸ h4⟩ h3⟩

/-- It is not enough that the knot and its copies are Morse: the limit is not the value
`Z(K) · exp (w Θ / 2)` of the library, for any `w`, if `K` is the round circle in a vertical plane,
framed by its radii. The part with two crossing chords near the critical points does not vanish. -/
theorem not_isFramedKontsevichIntegral_radialRound (w : Fin 1 → ℤ) :
    ¬ IsFramedKontsevichIntegral PushOff.radialRound
      (framedIntegral PushOff.radialRound.toLink w) := fun h => by
  obtain ⟨f, hf⟩ := PushOff.exists_not_tendsto_radialRound
  exact hf w (h 2 f)

end PushOffIntegralSanity

end FurtherNotions

/-
Tests for `Canon.FurtherNotions.FramedIntegral`: uniqueness of the limit, the round unknot with every
framing number, and a framing for which the limit is another one.
-/
import Canon.FurtherNotions.FramedIntegral
import Canon.Kontsevich.Framed.Sanity
import Canon.Kontsevich.PreliminaryFramed.Sanity
import Canon.Knot.SelfLinking.Sanity
import Canon.Lemmas.Kontsevich.Pushoff.FramedLimit
import Canon.Lemmas.FurtherNotions.FramedIntegral.ConcentricFunctional
import Canon.Lemmas.FurtherNotions.FramedIntegral.Functionals
import Canon.Lemmas.FurtherNotions.FramedIntegral.ShearedCopies

/-!
# Tests for the framed Kontsevich integral as a limit

* The limit is taken in every degree and tested by linear functionals on chord diagrams; a framed
  knot has at most one framed Kontsevich integral, and it begins with the diagram without chords.
* The unknot with framing number `w`, for every integer `w`: the round circle whose horizontal
  framing makes `w` half turns on each half of the circle. Its framed Kontsevich integral is
  `exp (w Θ / 2)`, as in the source, and no other series. So the limit depends on the framing.
* For a Morse knot with a framing that is horizontal near the critical points, the limit is the
  series `Kontsevich.framedIntegral`. The coefficient of `Θ` is half the self-linking number, and
  the image among the unframed chord diagrams is the Kontsevich integral of the knot.
* For the round unknot with the radial framing, which is not horizontal, the limit is none of the
  series of the framing formula.
-/

namespace ComparisonTheorems.FramedIntegral

namespace Sanity

open ChordDiagram Filter Kontsevich Topology

variable {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {Z Z' : Space.Completed ℂ 1}

/-- The limit is taken in every degree, and there it is the limit of the values of all linear
functionals on chord diagrams. -/
theorem isFramedIntegral_iff :
    IsFramedIntegral K Z ↔ ∀ (m : ℕ) (φ : Space ℂ 1 →ₗ[ℂ] ℂ),
      Tendsto (fun ε => φ (preliminaryFramedIntegral K ε m)) (𝓝[>] 0) (𝓝 (φ (Z m))) :=
  forall_congr' fun _ => tendsto_term_iff

/-- A framed knot has at most one framed Kontsevich integral. -/
theorem isFramedIntegral_unique (h : IsFramedIntegral K Z) (h' : IsFramedIntegral K Z') : Z = Z' :=
  funext fun m => eq_of_tendsto_term (h m) (h' m)

/-- If in each degree the term of `Z(K, K_ε)` is that of `Z` for all small `ε > 0`, then `Z` is the
framed Kontsevich integral of `K`. -/
theorem isFramedIntegral_of_eventually_eq
    (h : ∀ m, ∀ᶠ ε in 𝓝[>] (0 : ℝ), preliminaryFramedIntegral K ε m = Z m) :
    IsFramedIntegral K Z :=
  isFramedIntegral_iff.2 fun m φ => tendsto_const_nhds.congr' <| by
    filter_upwards [h m] with ε hε
    rw [hε]

/-- The framed Kontsevich integral begins with the diagram without chords. -/
theorem isFramedIntegral_apply_zero (h : IsFramedIntegral K Z) : (Z 0 : Space ℂ 1) = 1 := by
  have h1 : Z 0 = (1 : Space.Completed ℂ 1) 0 := by
    refine eq_of_tendsto_term (h 0) (tendsto_term_iff.2 fun φ =>
      tendsto_const_nhds.congr fun ε => ?_)
    rw [PreliminaryFramedSanity.preliminaryFramedIntegral_apply_zero K ε,
      Space.Completed.one_apply, if_pos rfl]
  rw [h1, Space.Completed.one_apply, if_pos rfl]

/-- **The unknot with framing number `w`.** If the horizontal framing of the round unknot makes `w`
half turns on each half of the circle, then its framed Kontsevich integral is `exp (w Θ / 2)`. -/
theorem isFramedIntegral_turnRound (w : ℤ) :
    IsFramedIntegral (turnRound w) (framedIntegral.expTheta ((w : ℂ) / 2)) := by
  refine isFramedIntegral_of_eventually_eq fun m => ?_
  filter_upwards [eventually_preliminaryFramedIntegral_turnRound_apply w m] with ε h
  exact Subtype.ext h

/-- The framed Kontsevich integral of the round unknot with `w` turns is the series that the framing
formula gives for the framing number `w`, and there is no other. -/
theorem isFramedIntegral_turnRound_iff (w : ℤ) :
    IsFramedIntegral (turnRound w) Z ↔ Z = framedIntegral roundUnknot fun _ => w := by
  rw [FramedSanity.framedIntegral_roundUnknot]
  exact ⟨fun h => isFramedIntegral_unique h (isFramedIntegral_turnRound w), fun h => h ▸
    isFramedIntegral_turnRound w⟩

/-- The limit depends on the framing: the round unknot with `w` turns and the one with `w'` turns
have different framed Kontsevich integrals, unless `w = w'`. -/
theorem isFramedIntegral_turnRound_injective {w w' : ℤ} (h : IsFramedIntegral (turnRound w) Z)
    (h' : IsFramedIntegral (turnRound w') Z) : w = w' := by
  rw [isFramedIntegral_turnRound_iff] at h h'
  exact congrFun (FramedSanity.framedIntegral_knot_injective roundUnknot (h.symm.trans h')) 0

/-! ### Knots with a framing that is horizontal near the critical points -/

/-- For a Morse knot with a framing that is horizontal near the critical points of the height, the
limit is the series `Kontsevich.framedIntegral`, which the framing formula defines. -/
theorem isFramedIntegral_iff_eq_framedIntegral (hK : K.toLink.IsMorse)
    (hframing : ∀ s, deriv (fun u => K.toFun 0 u 2) s = 0 → ∀ᶠ u in 𝓝 s, K.framing 0 u 2 = 0)
    {w : ℤ} (hw : K.IsSelfLinkingNumber w) :
    IsFramedIntegral K Z ↔ Z = framedIntegral K.toLink fun _ => w := by
  have h : IsFramedIntegral K (framedIntegral K.toLink fun _ => w) :=
    isFramedIntegral_iff.2 (Pushoff.tendsto_preliminaryFramedIntegral K hK hframing hw)
  exact ⟨fun h' => isFramedIntegral_unique h' h, fun h' => h' ▸ h⟩

/-- **The unframed part.** For a Morse knot with a framing that is horizontal near the critical
points of the height, the image of the framed Kontsevich integral among the unframed chord diagrams
is the Kontsevich integral of the knot. -/
theorem toReduced_of_isFramedIntegral (hK : K.toLink.IsMorse)
    (hframing : ∀ s, deriv (fun u => K.toFun 0 u 2) s = 0 → ∀ᶠ u in 𝓝 s, K.framing 0 u 2 = 0)
    (h : IsFramedIntegral K Z) : Space.Completed.toReduced ℂ 1 Z = integral K.toLink := by
  obtain ⟨w, hw, -⟩ := Knot.FramedLink.SelfLinkingSanity.existsUnique_isSelfLinkingNumber K
  rw [(isFramedIntegral_iff_eq_framedIntegral hK hframing hw).1 h,
    FramedSanity.toReduced_framedIntegral]

/-- **The coefficient of `Θ`.** For a Morse knot with a framing that is horizontal near the critical
points of the height, the term of degree one of the framed Kontsevich integral is half the
self-linking number times the diagram `Θ` with one chord. -/
theorem isFramedIntegral_apply_one (hK : K.toLink.IsMorse)
    (hframing : ∀ s, deriv (fun u => K.toFun 0 u 2) s = 0 → ∀ᶠ u in 𝓝 s, K.framing 0 u 2 = 0)
    {w : ℤ} (hw : K.IsSelfLinkingNumber w) (h : IsFramedIntegral K Z) :
    (Z 1 : Space ℂ 1) = ((w : ℂ) / 2) • Space.of ℂ theta := by
  rw [(isFramedIntegral_iff_eq_framedIntegral hK hframing hw).1 h]
  exact FramedSanity.framedIntegral_knot_apply_one K.toLink fun _ => w

/-- The framing of `turnRound w` has the framing number `w`. -/
theorem isSelfLinkingNumber_turnRound (w : ℤ) : (turnRound w).IsSelfLinkingNumber w := by
  obtain ⟨w', hw, -⟩ := Knot.FramedLink.SelfLinkingSanity.existsUnique_isSelfLinkingNumber
    (turnRound w)
  have h := congrArg (Space.orderCount ℂ 1 1) (isFramedIntegral_apply_one isMorse_roundUnknot
    (fun _ _ => Eventually.of_forall fun _ => rfl) hw (isFramedIntegral_turnRound w))
  rw [FramedSanity.expTheta_apply_one, map_smul, map_smul, Space.orderCount_of,
    Space.orderCount_of, if_pos order_theta, if_pos OnCircles.order_theta, smul_eq_mul, mul_one,
    smul_eq_mul, mul_one, div_left_inj' two_ne_zero, Int.cast_inj] at h
  exact h ▸ hw

/-! ### A framing that is not horizontal -/

/-- The framing of the round unknot by its position vectors is not horizontal. There `Z(K, K_ε)`
does not tend to the series of the framing formula, for any framing number. -/
theorem not_isFramedIntegral_radialRound (w : ℤ) :
    ¬ IsFramedIntegral FurtherNotions.Concentric.radialRound
      (framedIntegral roundUnknot fun _ => w) := by
  intro h
  obtain ⟨φ, h1, h2⟩ := FurtherNotions.Concentric.exists_functional
  have h3 := (Complex.continuous_re.tendsto _).comp (isFramedIntegral_iff.1 h 2 φ)
  rw [h2, Complex.zero_re] at h3
  have h4 : (0 : ℝ) ≤ -(1 / (6400 * Real.pi ^ 2)) := by
    refine le_of_tendsto h3 ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
    exact h1 ε hε.1 hε.2
  have h5 : 0 < 1 / (6400 * Real.pi ^ 2) := by
    have := Real.pi_pos
    positivity
  linarith

end Sanity

end ComparisonTheorems.FramedIntegral

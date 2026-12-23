/-
Tests for `Canon.Kontsevich.PreliminaryFramed`: the degree zero part, the diagram of a pairing,
the levels, the round unknot with a framing that turns and with a constant framing, and the
agreement of the ingredients with those of the Kontsevich integral of a link.
-/
import Canon.Kontsevich.PreliminaryFramed
import Canon.Kontsevich.Integral
import Canon.Lemmas.Kontsevich.ShearPush
import Canon.Lemmas.ChordDiagram.Completion
import Canon.Lemmas.ChordDiagram.OrderCount
import Canon.Lemmas.ChordDiagram.EndpointsOrder

/-!
# Tests for the preliminary framed Kontsevich integral

* Degree zero: the coefficient of the diagram without chords is one, and the series begins with
  the unit of the algebra of chord diagrams, for every framed knot and every `ε`.
* The copy `K_ε` is the curve of the push-off of the framed knot, whenever that exists, and is
  the knot itself for `ε = 0`.
* The diagram of a pairing: one chord always gives the diagram `Θ` with one chord; two chords
  whose feet alternate give the diagram with two crossing chords, two chords side by side the
  other diagram with two chords; a chord whose two points have the same parameter is an isolated
  chord among the others.
* The levels: in degree one the regular levels, and for the round unknot in degree two the pairs
  of heights `1 > t₁ > t₂ > -1`; the two horizontal chords of the round unknot at two such
  heights do not cross.
* The round unknot `s ↦ (cos s, 0, sin s)` with the framing `(cos (π t / 4), sin (π t / 4), 0)`
  at the height `t`: its copy `K_ε`, the regular levels, the four pairs of each level, the signs
  and the forms `d log (z - z')`, and the term of degree one of `Z(K, K_ε)`, which is `Θ / 2` for
  `0 < ε < 2` and is not zero.
* The same unknot with the constant framing `(0, 1, 0)`: the term of degree one is zero. So the
  series depends on the framing.
* The sign, the complex coordinate and the slope of a point agree with those used for the
  Kontsevich integral of a link.
-/

namespace Kontsevich

namespace PreliminaryFramedSanity

open scoped Manifold

open ChordDiagram MeasureTheory

open Complex (I)

/-! ### Degree zero -/

/-- In degree zero the only diagram with a non-zero coefficient is the empty one, and its
coefficient is one. -/
theorem coefficient_zero (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (ε : ℝ)
    (D : OnCircles 1) :
    preliminaryFramedIntegral.coefficient K ε 0 D =
      if D = OnCircles.mk (fun _ => []) isCode_empty then 1 else 0 := by
  unfold preliminaryFramedIntegral.coefficient preliminaryFramedIntegral.levels
    preliminaryFramedIntegral.diagram
  rw [pow_zero, one_mul]
  exact pairing_integral_zero (preliminaryFramedIntegral.IsRegularLevel K ε)
    (preliminaryFramedIntegral.IsPair K ε)
    (fun q => preliminaryFramedIntegral.sign (K.toFun 0) q.1 *
      preliminaryFramedIntegral.sign (preliminaryFramedIntegral.copy K ε) q.2 *
      preliminaryFramedIntegral.pairForm K ε q)
    (fun P j b => ((0 : Fin 1), bif b then (P j).2 else (P j).1)) D

/-- The series `Z(K, K_ε)` of any framed knot begins with the unit of the algebra of chord
diagrams, the diagram without chords. -/
theorem preliminaryFramedIntegral_apply_zero (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (ε : ℝ) : (preliminaryFramedIntegral K ε 0 : Space ℂ 1) = 1 := by
  change preliminaryFramedIntegral.term K ε 0 = 1
  unfold preliminaryFramedIntegral.term
  have h0 : (OnCircles.mk (fun _ : Fin 1 => ([] : List ℕ)) isCode_empty).order = 0 := by
    rw [OnCircles.order_mk]
    simp
  rw [finsum_eq_single _ (OnCircles.mk (fun _ => []) isCode_empty)]
  · rw [finsum_eq_if, if_pos h0, coefficient_zero, if_pos rfl, one_smul, Space.one_eq_of]
  · intro D hD
    rw [coefficient_zero, if_neg hD, zero_smul, finsum_zero]

/-! ### The copy and the push-off -/

/-- The copy `K_ε` is the push-off of the framed knot: whenever a knot `K'` is the `ε`-push-off of
`K`, the copy is the curve that parametrises `K'`. -/
theorem copy_eq_of_isPushoff (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (ε : ℝ)
    (K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : K.IsPushoff ε K') : preliminaryFramedIntegral.copy K ε = K' 0 :=
  funext fun t => (h.2.1 t).symm

/-- The copy at the distance `0` is the knot itself. -/
theorem copy_zero (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    preliminaryFramedIntegral.copy K 0 = K.toFun 0 := by
  funext t
  show K.toFun 0 t + (0 / ‖K.framing 0 t‖) • K.framing 0 t = K.toFun 0 t
  rw [zero_div, zero_smul, add_zero]

/-! ### The diagram of a pairing -/

/-- With one chord the diagram of a pairing is the diagram `Θ` with one chord, whatever the two
points: a chord from a point to another point, or an isolated chord at one point. -/
theorem diagram_one (P : Fin 1 → ℝ × ℝ) : preliminaryFramedIntegral.diagram P = theta :=
  ofEndpoints_circle_one _

/-- The word of two chords on the circle: the names of the chords along the four feet, sorted
by their parameters. -/
theorem endpointWords_two (P : Fin 2 → ℝ × ℝ) (w : List ℕ)
    (h : List.map (fun x : Fin 2 × Bool => (x.1 : ℕ))
        (List.insertionSort
          (fun x y : Fin 2 × Bool =>
            (bif x.2 then (P x.1).2 else (P x.1).1) ≤ (bif y.2 then (P y.1).2 else (P y.1).1))
          [((0 : Fin 2), false), (0, true), (1, false), (1, true)]) = w) :
    endpointWords (fun (j : Fin 2) b => ((0 : Fin 1), bif b then (P j).2 else (P j).1)) =
      ![w] := by
  funext c
  rw [Subsingleton.elim c 0, ← h]
  simp [endpointWords, List.finRange_succ]

/-- Two chords whose feet alternate: a chord from the parameter `0` to the parameter `2` and a
chord from `1` to `3` give the diagram with two crossing chords. -/
theorem diagram_cross :
    preliminaryFramedIntegral.diagram ![((0 : ℝ), (2 : ℝ)), (1, 3)] =
      OnCircles.mk ![[0, 1, 0, 1]] (by decide) := by
  have hw := endpointWords_two ![((0 : ℝ), (2 : ℝ)), (1, 3)] [0, 1, 0, 1]
    (by norm_num [List.orderedInsert])
  unfold preliminaryFramedIntegral.diagram ofEndpoints
  congr 1

/-- Two chords side by side: a chord from the parameter `0` to the parameter `1` and a chord
from `2` to `3` give the diagram with two chords that do not cross. -/
theorem diagram_parallel :
    preliminaryFramedIntegral.diagram ![((0 : ℝ), (1 : ℝ)), (2, 3)] =
      OnCircles.mk ![[0, 0, 1, 1]] (by decide) := by
  have hw := endpointWords_two ![((0 : ℝ), (1 : ℝ)), (2, 3)] [0, 0, 1, 1]
    (by norm_num [List.orderedInsert])
  unfold preliminaryFramedIntegral.diagram ofEndpoints
  congr 1

/-- The chord runs from the point of `K` to the point of `K_ε`, and both feet count: the
pairings of `diagram_cross` and `diagram_parallel` have the same points of `K`, at the
parameters `0` and `1`, and different diagrams. -/
theorem diagram_cross_ne_parallel :
    preliminaryFramedIntegral.diagram ![((0 : ℝ), (2 : ℝ)), (1, 3)] ≠
      preliminaryFramedIntegral.diagram ![((0 : ℝ), (1 : ℝ)), (2, 3)] := by
  rw [diagram_cross, diagram_parallel]
  decide

/-- A chord whose point of `K_ε` comes from its own point of `K` is an isolated chord: with a
chord from the parameter `1` to the parameter `1` and a chord from `0` to `2`, the circle reads
the second chord, twice the first, then the second again. -/
theorem diagram_same_parameter :
    preliminaryFramedIntegral.diagram ![((1 : ℝ), (1 : ℝ)), (0, 2)] =
      OnCircles.mk ![[1, 0, 0, 1]] (by decide) := by
  have hw := endpointWords_two ![((1 : ℝ), (1 : ℝ)), (0, 2)] [1, 0, 0, 1]
    (by norm_num [List.orderedInsert])
  unfold preliminaryFramedIntegral.diagram ofEndpoints
  congr 1

/-- The diagram read in `diagram_same_parameter` has an isolated chord, and it is the diagram
with two chords that do not cross. -/
theorem hasIsolatedChord_same_parameter :
    (OnCircles.mk (k := 1) ![[1, 0, 0, 1]] (by decide)).HasIsolatedChord ∧
      OnCircles.mk (k := 1) ![[1, 0, 0, 1]] (by decide) =
        OnCircles.mk ![[0, 0, 1, 1]] (by decide) := by
  decide

/-- Two nested chords: a chord from the parameter `1` to the parameter `2` and a chord from `0`
to `3` give the diagram with two chords that do not cross. -/
theorem diagram_nested :
    preliminaryFramedIntegral.diagram ![((1 : ℝ), (2 : ℝ)), (0, 3)] =
      OnCircles.mk ![[0, 0, 1, 1]] (by decide) := by
  have hw := endpointWords_two ![((1 : ℝ), (2 : ℝ)), (0, 3)] [1, 0, 0, 1]
    (by norm_num [List.orderedInsert])
  have h : preliminaryFramedIntegral.diagram ![((1 : ℝ), (2 : ℝ)), (0, 3)] =
      OnCircles.mk ![[1, 0, 0, 1]] (by decide) := by
    unfold preliminaryFramedIntegral.diagram ofEndpoints
    congr 1
  rw [h]
  decide

/-- Two chords of the round circle at two heights `0 ≤ t₂ < t₁ < 1`, each from the rising to the
falling point of its height, do not cross: the feet of the lower chord lie on both sides of the
feet of the upper one. -/
theorem diagram_horizontal_chords {t₁ t₂ : ℝ} (h0 : 0 ≤ t₂) (h12 : t₂ < t₁) (h1 : t₁ < 1) :
    preliminaryFramedIntegral.diagram ![(upFoot t₁, downFoot t₁), (upFoot t₂, downFoot t₂)] =
      OnCircles.mk ![[0, 0, 1, 1]] (by decide) := by
  have hs : Real.arcsin t₂ < Real.arcsin t₁ :=
    Real.strictMonoOn_arcsin ⟨by linarith, by linarith⟩ ⟨by linarith, h1.le⟩ h12
  have hb := upFoot_lt_downFoot (h0.trans h12.le) h1
  have e1 : upFoot t₁ = Real.arcsin t₁ := if_pos (h0.trans h12.le)
  have e2 : upFoot t₂ = Real.arcsin t₂ := if_pos h0
  have ha : upFoot t₂ < upFoot t₁ := by rw [e1, e2]; exact hs
  have hc : downFoot t₁ < downFoot t₂ := by unfold downFoot; linarith
  have h : preliminaryFramedIntegral.diagram
      ![(upFoot t₁, downFoot t₁), (upFoot t₂, downFoot t₂)] =
        preliminaryFramedIntegral.diagram ![((1 : ℝ), (2 : ℝ)), (0, 3)] := by
    unfold preliminaryFramedIntegral.diagram
    refine ofEndpoints_congr (fun _ _ => rfl) fun j s j' s' _ => ?_
    fin_cases j <;> fin_cases j' <;> cases s <;> cases s' <;> simp <;>
      first | linarith | (constructor <;> intro <;> linarith)
  rw [h, diagram_nested]

/-! ### The levels -/

/-- In degree one the levels are the regular levels. -/
theorem mem_levels_one (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (ε : ℝ)
    (τ : Fin 1 → ℝ) :
    τ ∈ preliminaryFramedIntegral.levels K ε 1 ↔
      preliminaryFramedIntegral.IsRegularLevel K ε (τ 0) := by
  unfold preliminaryFramedIntegral.levels
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_one]
  exact ⟨fun h => h.2, fun h => ⟨Subsingleton.strictAnti τ, h⟩⟩

/-! ### The round unknot with a framing that makes a quarter turn -/

/-- The framed knot `quarterRound` is the round unknot. -/
theorem quarterRound_apply (s : ℝ) :
    quarterRound.toFun 0 s = !₂[Real.cos s, 0, Real.sin s] :=
  rfl

/-- The knot underlying `quarterRound` is in Morse position. -/
theorem isMorse_quarterRound : quarterRound.toLink.IsMorse :=
  isMorse_roundUnknot

/-- The framing of `quarterRound` at the point of height `t = sin s` is the horizontal unit
vector `(cos (π t / 4), sin (π t / 4), 0)`. -/
theorem quarterRound_framing (s : ℝ) :
    quarterRound.framing 0 s =
      !₂[Real.cos (Real.pi / 4 * Real.sin s), Real.sin (Real.pi / 4 * Real.sin s), 0] := by
  show shearField (Real.pi / 4) 0 s = _
  unfold shearField
  rw [zero_add]

/-- The copy `K_ε` of `quarterRound`: the circle sheared horizontally by the vector
`ε (cos (π t / 4), sin (π t / 4))` at the height `t`. -/
theorem copy_quarterRound_apply (ε s : ℝ) :
    preliminaryFramedIntegral.copy quarterRound ε s =
      !₂[Real.cos s + ε * Real.cos (Real.pi / 4 * Real.sin s),
        ε * Real.sin (Real.pi / 4 * Real.sin s), Real.sin s] := by
  show quarterRound.shiftPoint ε s = _
  rw [shiftPoint_quarterRound]
  unfold shearCurve
  rw [zero_add]

/-- The height of a point of the circle and of the corresponding point of its copy is the sine
of the parameter. -/
theorem height_quarterRound (ε s : ℝ) :
    preliminaryFramedIntegral.height (quarterRound.toFun 0) s = Real.sin s ∧
      preliminaryFramedIntegral.height (preliminaryFramedIntegral.copy quarterRound ε) s =
        Real.sin s := by
  refine ⟨rfl, ?_⟩
  show quarterRound.shiftPoint ε s 2 = _
  rw [shiftPoint_quarterRound]
  rfl

/-- The height on the circle `s ↦ (0, cos s, 1 + sin s)`. -/
theorem height_raisedCurve (s : ℝ) :
    preliminaryFramedIntegral.height raisedCurve s = 1 + Real.sin s :=
  rfl

/-- The complex coordinate of a point of the circle is the cosine of the parameter, and the
corresponding point of the copy is moved by `ε e^{i π t / 4}`, where `t` is its height. -/
theorem planar_quarterRound (ε s : ℝ) :
    preliminaryFramedIntegral.planar (quarterRound.toFun 0) s = Real.cos s ∧
      preliminaryFramedIntegral.planar (preliminaryFramedIntegral.copy quarterRound ε) s =
        Real.cos s + ε * Complex.exp (Real.pi / 4 * Real.sin s * I) := by
  constructor
  · exact congrFun pushPlanar_roundCurve s
  · show pushPlanar (quarterRound.shiftPoint ε) s = _
    rw [shiftPoint_quarterRound, pushPlanar_shearCurve]
    unfold shearChord
    push_cast
    rw [zero_add]

/-- The slope `dz / dt` of the circle at the point of parameter `s` is `-sin s / cos s`. -/
theorem slope_quarterRound (s : ℝ) :
    preliminaryFramedIntegral.slope (quarterRound.toFun 0) s = -Real.sin s / Real.cos s := by
  have h := pushSlope_roundCurve s
  rw [Complex.ofReal_neg] at h
  exact h

/-- The regular levels of `quarterRound` and its copy are the heights strictly between `-1` and
`1`. -/
theorem isRegularLevel_quarterRound_iff (ε t : ℝ) :
    preliminaryFramedIntegral.IsRegularLevel quarterRound ε t ↔ -1 < t ∧ t < 1 := by
  have h := pushLevel_shear_iff (Real.pi / 4) 0 ε t
  rw [← shiftPoint_quarterRound] at h
  exact h

/-- The levels of degree two of `quarterRound` are the pairs of heights `1 > t₁ > t₂ > -1`: the
second height lies below the first. -/
theorem mem_levels_quarterRound_two (ε : ℝ) (τ : Fin 2 → ℝ) :
    τ ∈ preliminaryFramedIntegral.levels quarterRound ε 2 ↔
      -1 < τ 1 ∧ τ 1 < τ 0 ∧ τ 0 < 1 := by
  have hτ : StrictAnti τ ↔ τ 1 < τ 0 := by
    rw [Fin.strictAnti_iff_succ_lt, Fin.forall_fin_one]
    rfl
  unfold preliminaryFramedIntegral.levels
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, isRegularLevel_quarterRound_iff, hτ]
  constructor
  · rintro ⟨h, ⟨-, h0⟩, h1, -⟩
    exact ⟨h1, h, h0⟩
  · rintro ⟨h1, h, h0⟩
    exact ⟨h, ⟨by linarith, h0⟩, h1, by linarith⟩

/-- The pair of heights `1/2 > 0` is a level of degree two of `quarterRound`, and the same
heights in increasing order are not, nor is a height taken twice: the part of degree two is an
integral over half of the square of the regular levels. -/
theorem levels_quarterRound_two_examples (ε : ℝ) :
    ![(1 / 2 : ℝ), 0] ∈ preliminaryFramedIntegral.levels quarterRound ε 2 ∧
      ![(0 : ℝ), 1 / 2] ∉ preliminaryFramedIntegral.levels quarterRound ε 2 ∧
      ![(0 : ℝ), 0] ∉ preliminaryFramedIntegral.levels quarterRound ε 2 := by
  simp only [mem_levels_quarterRound_two]
  norm_num

/-- At a regular level there are four pairs: the rising or the falling point of the circle with
the rising or the falling point of the copy. -/
theorem isPair_quarterRound_iff (ε t : ℝ) (h : -1 < t ∧ t < 1) (q : ℝ × ℝ) :
    preliminaryFramedIntegral.IsPair quarterRound ε t q ↔
      (q.1 = upFoot t ∨ q.1 = downFoot t) ∧ (q.2 = upFoot t ∨ q.2 = downFoot t) := by
  have h' := pushPair_shear_iff (Real.pi / 4) 0 ε h q
  rw [← shiftPoint_quarterRound] at h'
  exact h'

/-- The circle and its copy run upwards at their rising points and downwards at their falling
points. -/
theorem sign_quarterRound (ε t : ℝ) (h1 : -1 < t) (h2 : t < 1) :
    (preliminaryFramedIntegral.sign (quarterRound.toFun 0) (upFoot t) = 1 ∧
      preliminaryFramedIntegral.sign (quarterRound.toFun 0) (downFoot t) = -1) ∧
    (preliminaryFramedIntegral.sign (preliminaryFramedIntegral.copy quarterRound ε) (upFoot t)
        = 1 ∧
      preliminaryFramedIntegral.sign (preliminaryFramedIntegral.copy quarterRound ε)
        (downFoot t) = -1) := by
  show (pushSign roundCurve (upFoot t) = 1 ∧ pushSign roundCurve (downFoot t) = -1) ∧
    (pushSign (quarterRound.shiftPoint ε) (upFoot t) = 1 ∧
      pushSign (quarterRound.shiftPoint ε) (downFoot t) = -1)
  rw [shiftPoint_quarterRound]
  exact ⟨pushSign_of_height roundCurve_apply_two h1 h2,
    pushSign_of_height (shearCurve_apply_two _ _ ε) h1 h2⟩

/-- Along the pair of a point of the circle and its own copy the form `d log (z - z')` is
`i π / 4` times `dt`: the chord turns with the framing. -/
theorem pairForm_quarterRound_same (ε t : ℝ) (hε : ε ≠ 0) (h1 : -1 < t) (h2 : t < 1) :
    preliminaryFramedIntegral.pairForm quarterRound ε (upFoot t, upFoot t) = Real.pi / 4 * I ∧
      preliminaryFramedIntegral.pairForm quarterRound ε (downFoot t, downFoot t) =
        Real.pi / 4 * I := by
  have hu := pushForm_shear_up_up (Real.pi / 4) 0 hε h1 h2
  have hd := pushForm_shear_down_down (Real.pi / 4) 0 hε h1 h2
  rw [← shiftPoint_quarterRound] at hu hd
  push_cast at hu hd
  exact ⟨hu, hd⟩

/-- The coefficient of the diagram `Θ` with one chord in `Z(K, K_ε)` for `quarterRound` is
`1/2`, for every `0 < ε < 2`. -/
theorem coefficient_quarterRound_theta (ε : ℝ) (h0 : 0 < ε) (h2 : ε < 2) :
    preliminaryFramedIntegral.coefficient quarterRound ε 1 theta = 1 / 2 := by
  have hw : ∀ q : ℝ × ℝ, preliminaryFramedIntegral.sign (quarterRound.toFun 0) q.1 *
      preliminaryFramedIntegral.sign (preliminaryFramedIntegral.copy quarterRound ε) q.2 *
      preliminaryFramedIntegral.pairForm quarterRound ε q =
        pushWeight roundCurve (shearCurve (Real.pi / 4) 0 ε) q := by
    intro q
    rw [← shiftPoint_quarterRound]
    rfl
  unfold preliminaryFramedIntegral.coefficient preliminaryFramedIntegral.levels
    preliminaryFramedIntegral.diagram
  rw [shear_pairing_integral (Real.pi / 4) 0 ε 1 (-1)
    (shearDen_quarter_mem_slitPlane h0.ne' (by nlinarith))
    (preliminaryFramedIntegral.IsRegularLevel quarterRound ε)
    (preliminaryFramedIntegral.IsPair quarterRound ε)
    (fun q => preliminaryFramedIntegral.sign (quarterRound.toFun 0) q.1 *
      preliminaryFramedIntegral.sign (preliminaryFramedIntegral.copy quarterRound ε) q.2 *
      preliminaryFramedIntegral.pairForm quarterRound ε q)
    (isRegularLevel_quarterRound_iff ε)
    (fun t ht q => isPair_quarterRound_iff ε t ((isRegularLevel_quarterRound_iff ε t).1 ht) q)
    (fun t h1 h2 => by rw [hw, pushWeight_shear_up_up _ _ h0.ne' h1 h2, one_mul])
    (fun t h1 h2 => by rw [hw, pushWeight_shear_down_down _ _ h0.ne' h1 h2, one_mul])
    (fun t h1 h2 => by rw [hw, pushWeight_shear_up_down _ _ _ h1 h2]; ring)
    (fun t h1 h2 => by rw [hw, pushWeight_shear_down_up _ _ _ h1 h2]; ring),
    log_shearDen_quarter h0.ne']
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- The term of degree one of `Z(K, K_ε)` for `quarterRound` is half the diagram `Θ` with one
chord. -/
theorem preliminaryFramedIntegral_quarterRound_apply_one (ε : ℝ) (h0 : 0 < ε) (h2 : ε < 2) :
    (preliminaryFramedIntegral quarterRound ε 1 : Space ℂ 1) = (1 / 2 : ℂ) • Space.of ℂ theta := by
  change preliminaryFramedIntegral.term quarterRound ε 1 = _
  unfold preliminaryFramedIntegral.term
  rw [finsum_eq_single _ theta]
  · rw [finsum_eq_if, if_pos order_theta, coefficient_quarterRound_theta ε h0 h2]
  · intro D hD
    rw [finsum_eq_if, if_neg fun h => hD (eq_theta_of_order_eq_one h)]

/-- The term of degree one of `Z(K, K_ε)` for `quarterRound` is not zero: the isolated chord is
not killed. -/
theorem preliminaryFramedIntegral_quarterRound_apply_one_ne_zero (ε : ℝ) (h0 : 0 < ε)
    (h2 : ε < 2) : (preliminaryFramedIntegral quarterRound ε 1 : Space ℂ 1) ≠ 0 := by
  rw [preliminaryFramedIntegral_quarterRound_apply_one ε h0 h2]
  exact smul_ne_zero (by norm_num) (Space.of_ne_zero ℂ theta)

/-- The series `Z(K, K_ε)` for `quarterRound` is not the unit series. -/
theorem preliminaryFramedIntegral_quarterRound_ne_one (ε : ℝ) (h0 : 0 < ε) (h2 : ε < 2) :
    preliminaryFramedIntegral quarterRound ε ≠ 1 := by
  intro h
  apply preliminaryFramedIntegral_quarterRound_apply_one_ne_zero ε h0 h2
  rw [h, Space.Completed.one_apply, if_neg one_ne_zero]

/-! ### The round unknot with a constant framing -/

/-- The framed knot `flatRound` is the round unknot. -/
theorem flatRound_apply (s : ℝ) : flatRound.toFun 0 s = !₂[Real.cos s, 0, Real.sin s] :=
  rfl

/-- The framing of `flatRound` is the constant vector `(0, 1, 0)`. -/
theorem flatRound_framing (s : ℝ) : flatRound.framing 0 s = !₂[0, 1, 0] := by
  show shearField 0 (Real.pi / 2) s = _
  unfold shearField
  rw [zero_mul, add_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- The copy `K_ε` of `flatRound` is the circle moved by `ε` along the second axis. -/
theorem copy_flatRound_apply (ε s : ℝ) :
    preliminaryFramedIntegral.copy flatRound ε s = !₂[Real.cos s, ε, Real.sin s] := by
  show flatRound.shiftPoint ε s = _
  rw [shiftPoint_flatRound]
  unfold shearCurve
  rw [zero_mul, add_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, add_zero, mul_one]

/-- The coefficient of the diagram `Θ` in `Z(K, K_ε)` for `flatRound` is zero. -/
theorem coefficient_flatRound_theta (ε : ℝ) (h0 : ε ≠ 0) :
    preliminaryFramedIntegral.coefficient flatRound ε 1 theta = 0 := by
  have hw : ∀ q : ℝ × ℝ, preliminaryFramedIntegral.sign (flatRound.toFun 0) q.1 *
      preliminaryFramedIntegral.sign (preliminaryFramedIntegral.copy flatRound ε) q.2 *
      preliminaryFramedIntegral.pairForm flatRound ε q =
        pushWeight roundCurve (shearCurve 0 (Real.pi / 2) ε) q := by
    intro q
    rw [← shiftPoint_flatRound]
    rfl
  have hR : ∀ t, preliminaryFramedIntegral.IsRegularLevel flatRound ε t ↔ -1 < t ∧ t < 1 := by
    intro t
    have h := pushLevel_shear_iff 0 (Real.pi / 2) ε t
    rw [← shiftPoint_flatRound] at h
    exact h
  unfold preliminaryFramedIntegral.coefficient preliminaryFramedIntegral.levels
    preliminaryFramedIntegral.diagram
  rw [shear_pairing_integral 0 (Real.pi / 2) ε 1 (-1) (shearDen_flat_mem_slitPlane h0)
    (preliminaryFramedIntegral.IsRegularLevel flatRound ε)
    (preliminaryFramedIntegral.IsPair flatRound ε)
    (fun q => preliminaryFramedIntegral.sign (flatRound.toFun 0) q.1 *
      preliminaryFramedIntegral.sign (preliminaryFramedIntegral.copy flatRound ε) q.2 *
      preliminaryFramedIntegral.pairForm flatRound ε q)
    hR
    (fun t ht q => by
      have h' := pushPair_shear_iff 0 (Real.pi / 2) ε ((hR t).1 ht) q
      rw [← shiftPoint_flatRound] at h'
      exact h')
    (fun t h1 h2 => by rw [hw, pushWeight_shear_up_up _ _ h0 h1 h2, one_mul])
    (fun t h1 h2 => by rw [hw, pushWeight_shear_down_down _ _ h0 h1 h2, one_mul])
    (fun t h1 h2 => by rw [hw, pushWeight_shear_up_down _ _ _ h1 h2]; ring)
    (fun t h1 h2 => by rw [hw, pushWeight_shear_down_up _ _ _ h1 h2]; ring),
    log_shearDen_flat]
  simp

/-- The term of degree one of `Z(K, K_ε)` for `flatRound` is zero. -/
theorem preliminaryFramedIntegral_flatRound_apply_one (ε : ℝ) (h0 : ε ≠ 0) :
    (preliminaryFramedIntegral flatRound ε 1 : Space ℂ 1) = 0 := by
  change preliminaryFramedIntegral.term flatRound ε 1 = 0
  unfold preliminaryFramedIntegral.term
  rw [finsum_eq_single _ theta]
  · rw [finsum_eq_if, if_pos order_theta, coefficient_flatRound_theta ε h0, zero_smul]
  · intro D hD
    rw [finsum_eq_if, if_neg fun h => hD (eq_theta_of_order_eq_one h)]

/-- The series `Z(K, K_ε)` depends on the framing: the two framings of the round unknot give
different series. -/
theorem preliminaryFramedIntegral_quarterRound_ne_flatRound (ε : ℝ) (h0 : 0 < ε) (h2 : ε < 2) :
    preliminaryFramedIntegral quarterRound ε ≠ preliminaryFramedIntegral flatRound ε := by
  intro h
  apply preliminaryFramedIntegral_quarterRound_apply_one_ne_zero ε h0 h2
  rw [h, preliminaryFramedIntegral_flatRound_apply_one ε h0.ne']

/-! ### Agreement with the ingredients of the Kontsevich integral of a link -/

/-- The sign of a point of a component of a link is the sign used for the Kontsevich integral. -/
theorem sign_eq_integral_sign {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (p : Fin n × ℝ) : preliminaryFramedIntegral.sign (L p.1) p.2 = integral.sign L p :=
  rfl

/-- The complex coordinate of a point of a component of a link is the one used for the
Kontsevich integral. -/
theorem planar_eq_integral_planar {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (s : ℝ) : preliminaryFramedIntegral.planar (L i) s = integral.planar L i s :=
  rfl

/-- The slope of a component of a link is the one used for the Kontsevich integral. -/
theorem slope_eq_integral_slope {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (p : Fin n × ℝ) : preliminaryFramedIntegral.slope (L p.1) p.2 = integral.slope L p :=
  rfl

end PreliminaryFramedSanity

end Kontsevich

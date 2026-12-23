/-
Tests for `Canon.Knot.FramedPushoff`: the push-off of a framed knot.
-/
import Canon.Knot.FramedPushoff
import Canon.Knot.LinkingNumber
import Canon.Lemmas.Knot.UnitPushoff
import Canon.Lemmas.Knot.FramedTwistLinking

noncomputable section

namespace Knot

namespace FramedLink

namespace PushoffSanity

open scoped Manifold ContDiff

/-! ### The shifted points -/

/-- The shifted point is the point of the shifted component of the general theory of framed
links. -/
theorem shiftPoint_eq_shift (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (a t : ℝ) :
    K.shiftPoint a t = K.shift 0 a t := rfl

/-- A point is not moved by the distance `0`. -/
theorem shiftPoint_zero (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) :
    K.shiftPoint 0 t = K.toFun 0 t := by
  simp [shiftPoint]

/-- The shifted point lies at the distance `|a|` from the point of the knot: the length of the
vector of the framing plays no role. -/
theorem dist_shiftPoint (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (a t : ℝ) :
    dist (K.shiftPoint a t) (K.toFun 0 t) = |a| :=
  K.dist_shift 0 a t

/-- The shifted point lies on the line through the point of the knot in the direction of the
vector of the framing, on the side to which this vector points when `a > 0`. -/
theorem shiftPoint_sub (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (a t : ℝ) :
    ∃ c : ℝ, K.shiftPoint a t - K.toFun 0 t = c • K.framing 0 t ∧ (0 < a → 0 < c) := by
  refine ⟨a / ‖K.framing 0 t‖, by simp [shiftPoint], fun ha => ?_⟩
  exact div_pos ha (norm_pos_iff.2 (K.framing_ne_zero 0 t))

/-! ### First properties of the push-off -/

variable {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {ε : ℝ}
  {K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The push-off is the curve of the shifted points. -/
theorem apply_of_isPushoff (h : K.IsPushoff ε K') : K' 0 = K.shift 0 ε :=
  funext fun t => h.2.1 t

/-- **The push-off is unique**: for a given distance a framed knot has at most one push-off. -/
theorem isPushoff_unique
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : K.IsPushoff ε K₁) (h₂ : K.IsPushoff ε K₂) : K₁ = K₂ := by
  refine Link.ext fun i t => ?_
  rw [Subsingleton.elim i 0, h₁.2.1 t, h₂.2.1 t]

/-- **The push-off exists for small distances**: every framed knot in `ℝ³` has a push-off by
every small `ε > 0`. -/
theorem exists_pos_forall_exists_isPushoff (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsPushoff ε K' := by
  obtain ⟨ε₀, hε₀, hinj, hder⟩ := K.exists_pos_shift_band
  refine ⟨ε₀, hε₀, fun ε hε hle => ?_⟩
  have habs : ∀ a ∈ Set.Icc 0 ε, |a| ≤ ε₀ := fun a ha => by
    rw [abs_of_nonneg ha.1]
    exact ha.2.trans hle
  refine ⟨Link.ofContDiff (fun _ => K.shift 0 ε) (fun _ => K.contDiff_shift 0 ε)
    (fun _ => K.periodic_shift 0 ε) (fun _ t => hder 0 t ε (habs ε ⟨hε.le, le_rfl⟩))
    (fun i j s t h => ⟨Subsingleton.elim i j,
      (hinj 0 0 s t ε ε (habs ε ⟨hε.le, le_rfl⟩) (habs ε ⟨hε.le, le_rfl⟩) h).2.2⟩),
    hε, fun t => rfl, fun a ha b hb s t h => ?_⟩
  exact (hinj 0 0 s t a b (habs a ha) (habs b hb) h).2

/-- Every point of the push-off lies at the distance `ε` from the corresponding point of the
knot. -/
theorem dist_of_isPushoff (h : K.IsPushoff ε K') (t : ℝ) : dist (K' 0 t) (K.toFun 0 t) = ε := by
  rw [h.2.1 t, dist_shiftPoint, abs_of_pos h.1]

/-- **The push-off does not meet the knot.** -/
theorem ne_of_isPushoff (h : K.IsPushoff ε K') (s t : ℝ) : K' 0 s ≠ K.toFun 0 t := by
  intro hst
  rw [h.2.1 s, ← shiftPoint_zero K t] at hst
  have := (h.2.2 ε ⟨h.1.le, le_rfl⟩ 0 ⟨le_rfl, h.1.le⟩ s t hst).1
  exact h.1.ne' this

/-- The source's case: where the vector of the framing is a unit vector `v`, the point of the
knot is moved to `K t + ε v`. -/
theorem apply_of_isPushoff_of_norm_eq_one (h : K.IsPushoff ε K') {t : ℝ}
    (hv : ‖K.framing 0 t‖ = 1) : K' 0 t = K.toFun 0 t + ε • K.framing 0 t := by
  rw [h.2.1 t, shiftPoint, hv, div_one]

/-- **Only the direction of the framing matters**: multiplying the field by a positive function
does not change the push-offs. -/
theorem isPushoff_congr_of_framing_eq_smul {L : FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : ∀ t, L.toFun 0 t = K.toFun 0 t) (φ : ℝ → ℝ) (hφ : ∀ t, 0 < φ t)
    (hf : ∀ t, L.framing 0 t = φ t • K.framing 0 t) :
    L.IsPushoff ε K' ↔ K.IsPushoff ε K' := by
  have key : ∀ a t, L.shiftPoint a t = K.shiftPoint a t := fun a t =>
    congrFun (shift_eq_of_framing_eq_smul (L := K) (L' := L)
      (fun i t => by rw [Subsingleton.elim i 0]; exact hL t) (fun _ => φ) (fun _ t => hφ t)
      (fun i t => by rw [Subsingleton.elim i 0]; exact hf t) 0 a) t
  simp only [IsPushoff, key]

/-- The knot and its push-off are the two components of a link. -/
theorem exists_link_of_isPushoff (h : K.IsPushoff ε K') :
    ∃ P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2, P 0 = K.toFun 0 ∧ P 1 = K' 0 := by
  refine ⟨Link.ofContDiff ![K.toFun 0, K' 0] ?_ ?_ ?_ ?_, rfl, rfl⟩
  · intro i
    fin_cases i
    · exact K.toLink.contDiff 0
    · exact K'.contDiff 0
  · intro i
    fin_cases i
    · exact K.toLink.periodic 0
    · exact K'.periodic 0
  · intro i t
    fin_cases i
    · exact K.toLink.deriv_ne_zero 0 t
    · exact K'.deriv_ne_zero 0 t
  · intro i j s t hst
    fin_cases i <;> fin_cases j
    · exact ⟨rfl, (K.toLink.injective (i := 0) (j := 0) hst).2⟩
    · exact absurd hst.symm (ne_of_isPushoff h t s)
    · exact absurd hst (ne_of_isPushoff h s t)
    · exact ⟨rfl, (K'.injective (i := 0) (j := 0) hst).2⟩

/-! ### The linking number with the push-off -/

/-- **The linking number with the push-off is the self-linking number.**  For a framed knot `K`
in `ℝ³` there is an integer `m` such that, for small `ε > 0`, the Gauss linking integral of `K`
with the curve `t ↦ K t + ε • v t`, `v` the field, is `4π m`, and such that the Gauss linking
integral of `K` with every push-off of `K`, whatever its distance, is `4π m` too. -/
theorem exists_int_forall_linkingIntegral_of_isPushoff
    (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ m : ℤ,
      (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        linkingIntegral (K.toFun 0) (fun t => K.toFun 0 t + ε • K.framing 0 t) =
          4 * Real.pi * m) ∧
      ∀ (ε : ℝ) (K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
        K.IsPushoff ε K' → linkingIntegral (K.toFun 0) (K' 0) = 4 * Real.pi * m := by
  obtain ⟨k, ⟨ε₀, hε₀, h0⟩, h⟩ := K.exists_int_forall_linkingIntegral_shift
  refine ⟨k 0, ⟨ε₀, hε₀, fun ε hε hle => h0 ε hε hle 0⟩, fun ε K' hK' => ?_⟩
  rw [apply_of_isPushoff hK']
  refine h 0 ε hK'.1 fun a ha s t hst => ?_
  have h1 : K.shiftPoint 0 s = K.shiftPoint a t := by
    rw [shiftPoint_zero]
    exact hst
  exact ha.1.ne ((hK'.2.2 0 ⟨le_rfl, hK'.1.le⟩ a ⟨ha.1.le, ha.2⟩ s t h1).1)

/-- The same for the linking number of the library: in every link with the two components `K`
and a push-off of `K`, these have linking number `m`, the self-linking number of `K`. -/
theorem exists_int_forall_linkingNumber_of_isPushoff
    (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ m : ℤ,
      (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        linkingIntegral (K.toFun 0) (fun t => K.toFun 0 t + ε • K.framing 0 t) =
          4 * Real.pi * m) ∧
      ∀ (ε : ℝ) (K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2),
        K.IsPushoff ε K' → P 0 = K.toFun 0 → P 1 = K' 0 → P.linkingNumber 0 1 = m := by
  obtain ⟨m, h0, h⟩ := exists_int_forall_linkingIntegral_of_isPushoff K
  refine ⟨m, h0, fun ε K' P hK' hP0 hP1 => ?_⟩
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [Link.linkingNumber, if_neg (by decide), curveLinkingNumber, hP0, hP1, h ε K' hK',
    mul_div_cancel_left₀ _ hpi, round_intCast]

/-- **The framing is determined by the linking number with the push-off.**  Two framed knots in
`ℝ³`, each with a push-off, are isotopic as framed knots exactly when the knots are isotopic and
the Gauss linking integrals of the knots with their push-offs agree. -/
theorem isotopic_iff_of_isPushoff {K₁ K₂ : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {ε₁ ε₂ : ℝ}
    {K₁' K₂' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : K₁.IsPushoff ε₁ K₁') (h₂ : K₂.IsPushoff ε₂ K₂') :
    K₁.IsotopicB K₂ ↔ K₁.toLink.IsotopicB K₂.toLink ∧
      linkingIntegral (K₁.toFun 0) (K₁' 0) = linkingIntegral (K₂.toFun 0) (K₂' 0) := by
  obtain ⟨m₁, ⟨δ₁, hδ₁, hs₁⟩, hm₁⟩ := exists_int_forall_linkingIntegral_of_isPushoff K₁
  obtain ⟨m₂, ⟨δ₂, hδ₂, hs₂⟩, hm₂⟩ := exists_int_forall_linkingIntegral_of_isPushoff K₂
  rw [hm₁ ε₁ K₁' h₁, hm₂ ε₂ K₂' h₂, isotopic_iff_toLink_and_linkingIntegral_eq]
  refine and_congr_right fun _ => ⟨fun ⟨δ, hδ, hs⟩ => ?_, fun hm => ?_⟩
  · have hpos : 0 < min δ (min δ₁ δ₂) := lt_min hδ (lt_min hδ₁ hδ₂)
    have e := hs _ hpos (min_le_left _ _) 0
    have e1 := hs₁ _ hpos ((min_le_right _ _).trans (min_le_left _ _))
    have e2 := hs₂ _ hpos ((min_le_right _ _).trans (min_le_right _ _))
    exact e1.symm.trans (e.trans e2)
  · refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε hle i => ?_⟩
    rw [Subsingleton.elim i 0]
    exact (hs₁ ε hε (hle.trans (min_le_left _ _))).trans
      (hm.trans (hs₂ ε hε (hle.trans (min_le_right _ _))).symm)

/-- **A small push-off is a parallel copy**: for small distances the push-off of a framed knot
is isotopic, as a knot, to the knot itself. -/
theorem exists_pos_forall_isotopic_of_isPushoff (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (ε : ℝ) (K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
        ε ≤ ε₀ → K.IsPushoff ε K' → K'.IsotopicB K.toLink := by
  obtain ⟨ε₀, hε₀, h⟩ := K.exists_pos_forall_isotopic_of_shift
  refine ⟨ε₀, hε₀, fun ε K' hle hK' => h ε ?_ K' fun i t => ?_⟩
  · rw [abs_of_pos hK'.1]
    exact hle
  · rw [Subsingleton.elim i 0]
    exact hK'.2.1 t

/-! ### Circles -/

/-- The plane circle lies in the plane `z = 0`. -/
theorem unknotCurve_apply_two (t : ℝ) : unknotCurve t 2 = 0 := by
  simp [unknotCurve]

/-- **The push-offs of the plane circle along its radial field** are the concentric circles of
the radii `1 + ε`, for every `ε > 0`. -/
theorem isPushoff_radialCircle_iff :
    radialCircle.IsPushoff ε K' ↔ 0 < ε ∧ ∀ t, K' 0 t = (1 + ε) • unknotCurve t := by
  constructor
  · intro h
    exact ⟨h.1, fun t => (h.2.1 t).trans (shift_radialCircle ε t)⟩
  · rintro ⟨hε, h⟩
    refine ⟨hε, fun t => (h t).trans (shift_radialCircle ε t).symm, fun a ha b hb s t hst => ?_⟩
    have hst' : (1 + a) • unknotCurve s = (1 + b) • unknotCurve t := by
      rw [← shift_radialCircle, ← shift_radialCircle]
      exact hst
    obtain ⟨hab, hk⟩ := smul_unknotCurve_injective (by linarith [ha.1]) (by linarith [hb.1]) hst'
    exact ⟨by linarith, hk⟩

/-- The concentric circle of radius `1 + ε` is a push-off of the plane circle with its radial
field. -/
theorem isPushoff_radialCircle_roundCircle (hε : 0 < ε) :
    radialCircle.IsPushoff ε (roundCircle (1 + ε) 0 (by positivity)) :=
  isPushoff_radialCircle_iff.2 ⟨hε, fun t => by simp⟩

/-- **The length of the vectors of the field does not matter**: along twice the radial field the
push-offs of the plane circle are the circles of the radii `1 + ε` again, not `1 + 2 ε`. -/
theorem isPushoff_doubleCircle_iff :
    doubleCircle.IsPushoff ε K' ↔ 0 < ε ∧ ∀ t, K' 0 t = (1 + ε) • unknotCurve t := by
  rw [← isPushoff_radialCircle_iff]
  exact isPushoff_congr_of_framing_eq_smul (fun _ => rfl) (fun _ => 2) (fun _ => two_pos)
    fun _ => rfl

/-- **The push-offs of the plane circle along the vertical field**, its blackboard framing, are
its translates to the heights `ε > 0`. -/
theorem isPushoff_verticalCircle_iff :
    verticalCircle.IsPushoff ε K' ↔
      0 < ε ∧ ∀ t, K' 0 t = unknotCurve t + ε • EuclideanSpace.single 2 1 := by
  constructor
  · intro h
    exact ⟨h.1, fun t => (h.2.1 t).trans (shift_verticalCircle ε t)⟩
  · rintro ⟨hε, h⟩
    refine ⟨hε, fun t => (h t).trans (shift_verticalCircle ε t).symm, fun a ha b hb s t hst => ?_⟩
    have hst' : unknotCurve s + a • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) =
        unknotCurve t + b • EuclideanSpace.single 2 1 := by
      rw [← shift_verticalCircle, ← shift_verticalCircle]
      exact hst
    have h2 : a = b := by
      simpa [unknotCurve] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hst'
    subst h2
    exact ⟨rfl, unknotCurve_injective (add_right_cancel hst')⟩

/-- The translate of the plane circle to the height `ε` is a push-off of the plane circle with
its vertical field. -/
theorem isPushoff_verticalCircle_roundCircle (hε : 0 < ε) :
    verticalCircle.IsPushoff ε (roundCircle 1 ε one_ne_zero) :=
  isPushoff_verticalCircle_iff.2 ⟨hε, fun t => by simp⟩

/-- **The distance must be small.**  Along the field that points to the centre, the push-offs of
the plane circle are the circles of the radii `1 - ε` for `0 < ε < 1` only: at the distance `1`
the circle has shrunk to a point, and beyond it the segments to the shifted points all pass
through the centre. -/
theorem isPushoff_inwardCircle_iff :
    inwardCircle.IsPushoff ε K' ↔ 0 < ε ∧ ε < 1 ∧ ∀ t, K' 0 t = (1 - ε) • unknotCurve t := by
  constructor
  · intro h
    refine ⟨h.1, ?_, fun t => (h.2.1 t).trans (shift_inwardCircle ε t)⟩
    by_contra hlt
    have h1 : (1 : ℝ) ∈ Set.Icc 0 ε := ⟨zero_le_one, not_lt.1 hlt⟩
    have heq : inwardCircle.shiftPoint 1 0 = inwardCircle.shiftPoint 1 Real.pi := by
      rw [shiftPoint_eq_shift, shiftPoint_eq_shift, shift_inwardCircle, shift_inwardCircle]
      simp
    obtain ⟨k, hk⟩ := (h.2.2 1 h1 1 h1 0 Real.pi heq).2
    have hk' : ((2 * k + 1 : ℤ) : ℝ) * Real.pi = 0 := by
      push_cast
      linarith
    rcases mul_eq_zero.1 hk' with h0 | h0
    · have : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast h0
      omega
    · exact Real.pi_ne_zero h0
  · rintro ⟨hε, hε1, h⟩
    refine ⟨hε, fun t => (h t).trans (shift_inwardCircle ε t).symm, fun a ha b hb s t hst => ?_⟩
    have hst' : (1 - a) • unknotCurve s = (1 - b) • unknotCurve t := by
      rw [← shift_inwardCircle, ← shift_inwardCircle]
      exact hst
    obtain ⟨hab, hk⟩ := smul_unknotCurve_injective (by linarith [ha.2]) (by linarith [hb.2]) hst'
    exact ⟨by linarith, hk⟩

/-- The concentric circle of radius `1 - ε` is a push-off of the plane circle with the field that
points to the centre, for `0 < ε < 1`. -/
theorem isPushoff_inwardCircle_roundCircle (hε : 0 < ε) (hε1 : ε < 1) :
    inwardCircle.IsPushoff ε (roundCircle (1 - ε) 0 (by linarith)) :=
  isPushoff_inwardCircle_iff.2 ⟨hε, hε1, fun t => by simp⟩

/-- **A curve of shifted points that is not a push-off.**  Moving the points of the plane circle
by the distance `2` towards the centre gives the circle again, each point going to the opposite
one; this knot consists of the shifted points, but it is no push-off of the circle. -/
theorem not_isPushoff_inwardCircle_two :
    (∀ t, roundCircle (-1) 0 (by norm_num) 0 t = inwardCircle.shiftPoint 2 t) ∧
      ¬ inwardCircle.IsPushoff 2 (roundCircle (-1) 0 (by norm_num)) := by
  refine ⟨fun t => ?_, fun h => ?_⟩
  · rw [shiftPoint_eq_shift, shift_inwardCircle]
    simp
    norm_num
  · have := (isPushoff_inwardCircle_iff.1 h).2.1
    norm_num at this

/-! ### What is not a push-off -/

/-- There is no push-off by a distance `ε ≤ 0`. -/
theorem not_isPushoff_of_nonpos (hε : ε ≤ 0) : ¬ K.IsPushoff ε K' := fun h =>
  absurd h.1 (not_lt.2 hε)

/-- A knot is not a push-off of itself, whatever the framing. -/
theorem not_isPushoff_toLink : ¬ K.IsPushoff ε K.toLink := fun h =>
  ne_of_isPushoff h 0 0 rfl

/-! ### Self-linking numbers -/

/-- The plane circle is not linked with its push-offs along the radial field: the radial field is
the framing `0` of the unknot. -/
theorem linkingIntegral_of_isPushoff_radialCircle (h : radialCircle.IsPushoff ε K') :
    linkingIntegral (radialCircle.toFun 0) (K' 0) = 0 := by
  have e : K' 0 = radialCircle.pushoff 0 ε := by
    funext t
    rw [(isPushoff_radialCircle_iff.1 h).2 t, add_smul, one_smul]
    rfl
  rw [e]
  exact radialCircle.linkingIntegral_pushoff_eq_zero_of_flat 0 unknotCurve_apply_two
    unknotCurve_apply_two ε

/-- **A framing with self-linking number different from `0`.**  The plane circle is linked with
every push-off along the field that turns once around it. -/
theorem linkingIntegral_of_isPushoff_twistedUnknot (h : twistedUnknot.IsPushoff ε K') :
    linkingIntegral (twistedUnknot.toFun 0) (K' 0) < 0 := by
  obtain ⟨m, ⟨ε₀, hε₀, hs⟩, hm⟩ := exists_int_forall_linkingIntegral_of_isPushoff twistedUnknot
  rw [hm ε K' h, ← hs (min ε₀ 1) (lt_min hε₀ one_pos) (min_le_left _ _)]
  exact linkingIntegral_pushoff_twistedUnknot_neg 0 (lt_min hε₀ one_pos) (min_le_right _ _)

/-- **Every integer is the linking number of the unknot with a push-off.**  For every integer `m`
the plane circle has a framing for which push-offs exist and the Gauss linking integral of the
circle with each of them is `4π m`: the `m`-framed unknot. -/
theorem exists_framed_unknot_linkingIntegral_of_isPushoff (m : ℤ) :
    ∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1, K.toLink = unknot ∧
      (∃ (ε : ℝ) (K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
        K.IsPushoff ε K') ∧
      ∀ (ε : ℝ) (K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
        K.IsPushoff ε K' → linkingIntegral (K.toFun 0) (K' 0) = 4 * Real.pi * m := by
  refine ⟨radialCircle.twist fun _ => m, rfl, ?_, ?_⟩
  · obtain ⟨ε₀, hε₀, h⟩ := exists_pos_forall_exists_isPushoff (radialCircle.twist fun _ => m)
    exact ⟨ε₀, h ε₀ hε₀ le_rfl⟩
  · obtain ⟨m', ⟨ε₀, hε₀, hs⟩, hm'⟩ :=
      exists_int_forall_linkingIntegral_of_isPushoff (radialCircle.twist fun _ => m)
    obtain ⟨ε₁, hε₁, ht⟩ := radialCircle.exists_pos_forall_linkingIntegral_pushoff_twist fun _ => m
    have hpos : 0 < min ε₀ ε₁ := lt_min hε₀ hε₁
    have e1 := hs _ hpos (min_le_left _ _)
    have e2 := ht _ hpos (min_le_right _ _) 0
    rw [radialCircle.linkingIntegral_pushoff_eq_zero_of_flat 0 unknotCurve_apply_two
      unknotCurve_apply_two, zero_add] at e2
    intro ε K' hK'
    rw [hm' ε K' hK', ← e1]
    exact e2

end PushoffSanity

end FramedLink

end Knot

end

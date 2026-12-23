/-
Tests for `Canon.Knot.FramedRibbon`: the ribbon of a framed knot.
-/
import Canon.Knot.FramedRibbon
import Canon.Knot.FramedPushoff.Sanity
import Canon.Lemmas.Knot.RibbonBand

noncomputable section

namespace Knot

namespace FramedLink

namespace RibbonSanity

open scoped Manifold ContDiff

/-! ### The points of the band -/

/-- The point of the band is the point of the shifted component of the general theory of framed
links. -/
theorem bandPoint_eq_shift (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (a t : ℝ) :
    K.bandPoint a t = K.shift 0 a t := rfl

/-- The points of the band are the shifted points from which the push-offs are made. -/
theorem bandPoint_eq_shiftPoint (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (a t : ℝ) :
    K.bandPoint a t = K.shiftPoint a t := rfl

/-- The point `K.bandPoint a t` lies at the distance `|a|` from the point of the knot: the length
of the vectors of the framing plays no role. -/
theorem dist_bandPoint (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (a t : ℝ) :
    dist (K.bandPoint a t) (K.toFun 0 t) = |a| :=
  K.dist_shift 0 a t

variable {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {ε : ℝ}
  {B : Set (EuclideanSpace ℝ (Fin 3))}

/-- The ribbon of half-width `ε` is the band of half-width `ε` of the general theory. -/
theorem eq_band_of_isRibbon (h : K.IsRibbon ε B) : B = K.band 0 ε := h.2.2

/-! ### Existence and uniqueness -/

/-- **Every framed knot has ribbons**: for every small half-width `ε > 0` its band of half-width
`ε` is a ribbon. -/
theorem exists_pos_forall_isRibbon (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → K.IsRibbon ε (K.band 0 ε) := by
  obtain ⟨ε₀, hε₀, h⟩ := K.exists_pos_forall_band_injective
  exact ⟨ε₀, hε₀, fun ε hε hle => ⟨hε, h 0 ε hle, rfl⟩⟩

/-- A framed knot has at most one ribbon of a given half-width. -/
theorem isRibbon_unique {B' : Set (EuclideanSpace ℝ (Fin 3))} (h : K.IsRibbon ε B)
    (h' : K.IsRibbon ε B') : B = B' :=
  h.2.2.trans h'.2.2.symm

/-- **A ribbon determines its half-width.** -/
theorem width_unique {ε' : ℝ} (h : K.IsRibbon ε B) (h' : K.IsRibbon ε' B) : ε = ε' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact K.band_ne_of_lt 0 h.1.le hlt h'.2.1 ((eq_band_of_isRibbon h).symm.trans
      (eq_band_of_isRibbon h'))
  · exact K.band_ne_of_lt 0 h'.1.le hlt h.2.1 ((eq_band_of_isRibbon h').symm.trans
      (eq_band_of_isRibbon h))

/-- A narrower strip of a ribbon along the knot is a ribbon. -/
theorem isRibbon_of_le {ε' : ℝ} (h : K.IsRibbon ε B) (hε' : 0 < ε') (hle : ε' ≤ ε) :
    K.IsRibbon ε' (K.band 0 ε') :=
  ⟨hε', fun a ha b hb s t hst => h.2.1 a ⟨by linarith [ha.1], ha.2.trans hle⟩ b
    ⟨by linarith [hb.1], hb.2.trans hle⟩ s t hst, rfl⟩

/-- The ribbons of a framed knot are nested: a narrower one lies in a wider one. -/
theorem subset_of_isRibbon_of_le {ε' : ℝ} {B' : Set (EuclideanSpace ℝ (Fin 3))}
    (h : K.IsRibbon ε B) (h' : K.IsRibbon ε' B') (hle : ε ≤ ε') : B ⊆ B' := by
  rw [eq_band_of_isRibbon h, eq_band_of_isRibbon h']
  exact K.band_mono 0 hle

/-! ### The shape of a ribbon -/

/-- **The knot is the middle line of its ribbons.** -/
theorem range_subset_of_isRibbon (h : K.IsRibbon ε B) : Set.range (K.toFun 0) ⊆ B := by
  rw [eq_band_of_isRibbon h]
  exact K.range_subset_band 0 h.1.le

/-- A ribbon stays within the distance `ε` of the knot: it is a thin band around it. -/
theorem exists_dist_le_of_isRibbon (h : K.IsRibbon ε B) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ B) : ∃ t : ℝ, dist x (K.toFun 0 t) ≤ ε := by
  rw [h.2.2] at hx
  obtain ⟨a, ha, t, rfl⟩ := hx
  exact ⟨t, by rw [dist_bandPoint]; exact abs_le.2 ha⟩

/-- A ribbon is compact. -/
theorem isCompact_of_isRibbon (h : K.IsRibbon ε B) : IsCompact B := by
  rw [eq_band_of_isRibbon h]
  exact K.isCompact_band 0 ε

/-- A ribbon is connected. -/
theorem isConnected_of_isRibbon (h : K.IsRibbon ε B) : IsConnected B := by
  rw [eq_band_of_isRibbon h]
  exact K.isConnected_band 0 h.1.le

/-- **A ribbon is an annulus**: it is homeomorphic to the product of the circle `ℝ / 2π ℤ` and
the interval `[-1, 1]`. -/
theorem nonempty_homeomorph_of_isRibbon (h : K.IsRibbon ε B) :
    Nonempty (AddCircle (2 * Real.pi) × Set.Icc (-1 : ℝ) 1 ≃ₜ B) := by
  rw [eq_band_of_isRibbon h]
  exact K.nonempty_homeomorph_band 0 h.1 h.2.1

/-! ### The framing -/

/-- **Only the lines of the vectors of the framing matter**: the opposite field has the same
ribbons. -/
theorem isRibbon_negFramed : K.negFramed.IsRibbon ε B ↔ K.IsRibbon ε B := by
  have key : ∀ a t, K.negFramed.bandPoint a t = K.bandPoint (-a) t := fun a t =>
    K.shift_negFramed 0 a t
  have hneg : ∀ a : ℝ, a ∈ Set.Icc (-ε) ε → -a ∈ Set.Icc (-ε) ε := fun a ha =>
    ⟨by linarith [ha.2], by linarith [ha.1]⟩
  constructor
  · rintro ⟨hε, hinj, hB⟩
    refine ⟨hε, fun a ha b hb s t hst => ?_, ?_⟩
    · have := hinj (-a) (hneg a ha) (-b) (hneg b hb) s t (by rw [key, key, neg_neg, neg_neg]; exact hst)
      exact ⟨neg_injective this.1, this.2⟩
    · rw [hB]
      exact K.band_negFramed 0 ε
  · rintro ⟨hε, hinj, hB⟩
    refine ⟨hε, fun a ha b hb s t hst => ?_, ?_⟩
    · have := hinj (-a) (hneg a ha) (-b) (hneg b hb) s t (by rw [← key, ← key]; exact hst)
      exact ⟨neg_injective this.1, this.2⟩
    · rw [hB]
      exact (K.band_negFramed 0 ε).symm

/-- Multiplying the field by a positive function does not change the ribbons. -/
theorem isRibbon_congr_of_framing_eq_smul {L : FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : ∀ t, L.toFun 0 t = K.toFun 0 t) (φ : ℝ → ℝ) (hφ : ∀ t, 0 < φ t)
    (hf : ∀ t, L.framing 0 t = φ t • K.framing 0 t) :
    L.IsRibbon ε B ↔ K.IsRibbon ε B := by
  have key : ∀ a t, L.bandPoint a t = K.bandPoint a t := fun a t =>
    congrFun (shift_eq_of_framing_eq_smul (L := K) (L' := L)
      (fun i t => by rw [Subsingleton.elim i 0]; exact hL t) (fun _ => φ) (fun _ t => hφ t)
      (fun i t => by rw [Subsingleton.elim i 0]; exact hf t) 0 a) t
  simp only [IsRibbon, key]

/-! ### The edges of a ribbon and the push-offs -/

/-- **The edge of a ribbon is the push-off.**  If the edge `a = ε` of the ribbon of half-width
`ε` of a framed knot is a knot `K'`, then `K'` is the push-off of the framed knot by `ε`, and it
lies in the ribbon. -/
theorem isPushoff_of_isRibbon (h : K.IsRibbon ε B)
    {K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK' : ∀ t, K' 0 t = K.bandPoint ε t) :
    K.IsPushoff ε K' ∧ Set.range (K' 0) ⊆ B := by
  refine ⟨⟨h.1, hK', fun a ha b hb s t hst => h.2.1 a ⟨by linarith [ha.1, h.1], ha.2⟩ b
    ⟨by linarith [hb.1, h.1], hb.2⟩ s t hst⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [h.2.2]
  exact ⟨ε, ⟨by linarith [h.1], le_rfl⟩, t, hK' t⟩

/-- The other edge `a = -ε` is the push-off by `ε` for the opposite field. -/
theorem isPushoff_negFramed_of_isRibbon (h : K.IsRibbon ε B)
    {K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK' : ∀ t, K' 0 t = K.bandPoint (-ε) t) :
    K.negFramed.IsPushoff ε K' ∧ Set.range (K' 0) ⊆ B := by
  have h' := isRibbon_negFramed.2 h
  exact isPushoff_of_isRibbon h' fun t => (hK' t).trans (K.shift_negFramed 0 ε t).symm

/-- A push-off of a framed knot by a distance that is at most the half-width of a ribbon lies in
the ribbon. -/
theorem range_subset_of_isPushoff {ε' : ℝ} (h : K.IsRibbon ε B)
    {K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK' : K.IsPushoff ε' K') (hle : ε' ≤ ε) : Set.range (K' 0) ⊆ B := by
  rintro _ ⟨t, rfl⟩
  rw [h.2.2]
  exact ⟨ε', ⟨by linarith [h.1, hK'.1], hle⟩, t, hK'.2.1 t⟩

/-- **Thin ribbons have the two push-offs as edges.**  For every small `ε > 0` the band of
half-width `ε` of a framed knot is a ribbon, and it contains the push-off of the knot by `ε` and
the push-off by `ε` for the opposite field, which both exist. -/
theorem exists_pos_forall_isRibbon_isPushoff (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsRibbon ε (K.band 0 ε) ∧ K.IsPushoff ε K₁ ∧ K.negFramed.IsPushoff ε K₂ ∧
          Set.range (K₁ 0) ⊆ K.band 0 ε ∧ Set.range (K₂ 0) ⊆ K.band 0 ε := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_pos_forall_isRibbon K
  obtain ⟨ε₂, hε₂, h2⟩ := K.exists_pos_forall_exists_link_shift
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hle => ?_⟩
  have hR := h1 ε hε (hle.trans (min_le_left _ _))
  obtain ⟨K₁, hK₁⟩ := h2 ε (by rw [abs_of_pos hε]; exact hle.trans (min_le_right _ _))
  obtain ⟨K₂, hK₂⟩ := h2 (-ε) (by rw [abs_neg, abs_of_pos hε]; exact hle.trans (min_le_right _ _))
  have e1 := isPushoff_of_isRibbon hR (K' := K₁) fun t => hK₁ 0 t
  have e2 := isPushoff_negFramed_of_isRibbon hR (K' := K₂) fun t => hK₂ 0 t
  exact ⟨K₁, K₂, hR, e1.1, e2.1, e1.2, e2.2⟩

/-- **The ribbon carries the self-linking number.**  For a framed knot `K` there is an integer
`m`, its self-linking number, such that for small `ε > 0` the Gauss linking integral of `K` with
the curve `t ↦ K t + ε • v t`, `v` the field, is `4π m`, and such that in every ribbon of `K`
whose edge `a = ε` is a knot, the Gauss linking integral of the middle line with this edge is
`4π m` too. -/
theorem exists_int_forall_linkingIntegral_of_isRibbon
    (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ m : ℤ,
      (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        linkingIntegral (K.toFun 0) (fun t => K.toFun 0 t + ε • K.framing 0 t) =
          4 * Real.pi * m) ∧
      ∀ (ε : ℝ) (B : Set (EuclideanSpace ℝ (Fin 3)))
        (K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
        K.IsRibbon ε B → (∀ t, K' 0 t = K.bandPoint ε t) →
          linkingIntegral (K.toFun 0) (K' 0) = 4 * Real.pi * m := by
  obtain ⟨m, h0, h⟩ := PushoffSanity.exists_int_forall_linkingIntegral_of_isPushoff K
  exact ⟨m, h0, fun ε B K' hB hK' => h ε K' (isPushoff_of_isRibbon hB hK').1⟩

/-! ### Circles -/

/-- **The ribbons of the plane circle with its radial field** are the flat annuli between the
circles of the radii `1 - ε` and `1 + ε`, for `0 < ε < 1`; for `ε ≥ 1` the band closes up at the
centre and is no ribbon. -/
theorem isRibbon_radialCircle_iff :
    radialCircle.IsRibbon ε B ↔
      0 < ε ∧ ε < 1 ∧ B = {x | x 2 = 0 ∧ 1 - ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1 + ε} := by
  constructor
  · rintro ⟨hε, hinj, hB⟩
    have h1 : ε < 1 := by
      by_contra hlt
      have hm : (-1 : ℝ) ∈ Set.Icc (-ε) ε := ⟨by linarith [not_lt.1 hlt], by linarith⟩
      have heq : radialCircle.bandPoint (-1) 0 = radialCircle.bandPoint (-1) Real.pi := by
        rw [bandPoint_eq_shift, bandPoint_eq_shift, shift_radialCircle, shift_radialCircle]
        simp
      obtain ⟨k, hk⟩ := (hinj (-1) hm (-1) hm 0 Real.pi heq).2
      have hk' : ((2 * k + 1 : ℤ) : ℝ) * Real.pi = 0 := by
        push_cast
        linarith
      rcases mul_eq_zero.1 hk' with h0 | h0
      · have : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast h0
        omega
      · exact Real.pi_ne_zero h0
    exact ⟨hε, h1, hB.trans (band_radialCircle h1)⟩
  · rintro ⟨hε, h1, hB⟩
    refine ⟨hε, fun a ha b hb s t hst => ?_, hB.trans (band_radialCircle h1).symm⟩
    have hst' : (1 + a) • unknotCurve s = (1 + b) • unknotCurve t := by
      rw [← shift_radialCircle, ← shift_radialCircle]
      exact hst
    obtain ⟨hab, hk⟩ := smul_unknotCurve_injective (by linarith [ha.1]) (by linarith [hb.1]) hst'
    exact ⟨by linarith, hk⟩

/-- **The length of the vectors of the field does not matter**: along twice the radial field the
ribbon of half-width `ε` of the plane circle is the annulus between the radii `1 - ε` and `1 + ε`
again, not between `1 - 2 ε` and `1 + 2 ε`. -/
theorem isRibbon_doubleCircle_iff :
    doubleCircle.IsRibbon ε B ↔
      0 < ε ∧ ε < 1 ∧ B = {x | x 2 = 0 ∧ 1 - ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1 + ε} := by
  rw [← isRibbon_radialCircle_iff]
  exact isRibbon_congr_of_framing_eq_smul (fun _ => rfl) (fun _ => 2) (fun _ => two_pos)
    fun _ => rfl

/-- The field that points to the centre gives the same ribbons as the radial field. -/
theorem isRibbon_inwardCircle_iff :
    inwardCircle.IsRibbon ε B ↔
      0 < ε ∧ ε < 1 ∧ B = {x | x 2 = 0 ∧ 1 - ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1 + ε} := by
  rw [← isRibbon_radialCircle_iff]
  exact isRibbon_negFramed (K := radialCircle)

/-- **The ribbons of the plane circle with its vertical field**, its blackboard framing, are the
cylinders of height `2 ε` over the circle, for every `ε > 0`. -/
theorem isRibbon_verticalCircle_iff :
    verticalCircle.IsRibbon ε B ↔ 0 < ε ∧ B = {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ |x 2| ≤ ε} := by
  constructor
  · rintro ⟨hε, -, hB⟩
    exact ⟨hε, hB.trans (band_verticalCircle ε)⟩
  · rintro ⟨hε, hB⟩
    refine ⟨hε, fun a ha b hb s t hst => ?_, hB.trans (band_verticalCircle ε).symm⟩
    have hst' : unknotCurve s + a • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) =
        unknotCurve t + b • EuclideanSpace.single 2 1 := by
      rw [← shift_verticalCircle, ← shift_verticalCircle]
      exact hst
    have h2 : a = b := by
      simpa [unknotCurve] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hst'
    subst h2
    exact ⟨rfl, unknotCurve_injective (add_right_cancel hst')⟩

/-- **The ribbon shows the framing**: a ribbon of the plane circle with its radial field is never
a ribbon of the plane circle with its vertical field, although the knot is the same. -/
theorem not_isRibbon_verticalCircle_of_radialCircle {ε' : ℝ} (h : radialCircle.IsRibbon ε B) :
    ¬ verticalCircle.IsRibbon ε' B := by
  intro h'
  obtain ⟨hε, h1, hB⟩ := isRibbon_radialCircle_iff.1 h
  obtain ⟨-, hB'⟩ := isRibbon_verticalCircle_iff.1 h'
  have hn : ‖(1 + ε) • unknotCurve 0‖ = 1 + ε := by
    rw [norm_smul, norm_unknotCurve, mul_one, Real.norm_of_nonneg (by linarith)]
  have hmem : (1 + ε) • unknotCurve 0 ∈ B := by
    rw [hB]
    exact ⟨by simp [unknotCurve], by rw [hn]; linarith, hn.le⟩
  rw [hB'] at hmem
  have h0 := hmem.1
  simp [unknotCurve] at h0
  rcases h0 with h0 | h0 <;> linarith

/-- The ribbons of the plane circle with the field that turns once around it do not lie in the
plane of the circle. -/
theorem not_subset_plane_of_isRibbon_twistedUnknot (h : twistedUnknot.IsRibbon ε B) :
    ¬ ∀ x ∈ B, x 2 = 0 := by
  intro hB
  have hmem : twistedUnknot.bandPoint ε (Real.pi / 2) ∈ B := by
    rw [h.2.2]
    exact ⟨ε, ⟨by linarith [h.1], le_rfl⟩, _, rfl⟩
  have h2 := hB _ hmem
  have hn : ‖twistedUnknot.framing 0 (Real.pi / 2)‖ = 1 := by
    rw [twistedUnknot_framing, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp
  have h3 : (twistedUnknot.bandPoint ε (Real.pi / 2)) 2 = ε := by
    show (unknotCurve (Real.pi / 2) + (ε / ‖twistedUnknot.framing 0 (Real.pi / 2)‖) •
      twistedUnknot.framing 0 (Real.pi / 2)) 2 = ε
    rw [hn, twistedUnknot_framing]
    simp [unknotCurve]
  rw [h3] at h2
  exact h.1.ne' h2

/-! ### What is not a ribbon -/

/-- There is no ribbon of half-width `ε ≤ 0`. -/
theorem not_isRibbon_of_nonpos (hε : ε ≤ 0) : ¬ K.IsRibbon ε B := fun h =>
  absurd h.1 (not_lt.2 hε)

/-- **The knot itself is not a ribbon**: a ribbon has points off the knot. -/
theorem not_isRibbon_range : ¬ K.IsRibbon ε (Set.range (K.toFun 0)) := by
  intro h
  have hmem : K.bandPoint ε 0 ∈ Set.range (K.toFun 0) := by
    have hB := h.2.2
    rw [hB]
    exact ⟨ε, ⟨by linarith [h.1], le_rfl⟩, 0, rfl⟩
  obtain ⟨t, ht⟩ := hmem
  have h0 : K.bandPoint 0 t = K.bandPoint ε 0 := by
    rw [← ht]
    simp [bandPoint]
  have := (h.2.1 0 ⟨by linarith [h.1], h.1.le⟩ ε ⟨by linarith [h.1], le_rfl⟩ t 0 h0).1
  exact h.1.ne this

/-- **The knot is the middle line, not an edge**: the strip between the plane circle and a
larger concentric circle, which extends to one side of the circle only, is not a ribbon of the
circle with its radial field. -/
theorem not_isRibbon_radialCircle_oneSided {δ : ℝ} :
    ¬ radialCircle.IsRibbon ε {x | x 2 = 0 ∧ 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 + δ} := by
  intro h
  obtain ⟨hε, h1, hB⟩ := isRibbon_radialCircle_iff.1 h
  have hn : ‖(1 - ε) • unknotCurve 0‖ = 1 - ε := by
    rw [norm_smul, norm_unknotCurve, mul_one, Real.norm_of_nonneg (by linarith)]
  have hmem : (1 - ε) • unknotCurve 0 ∈
      {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ 1 - ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1 + ε} :=
    ⟨by simp [unknotCurve], hn.ge, by rw [hn]; linarith⟩
  rw [← hB] at hmem
  have h2 := hmem.2.1
  rw [hn] at h2
  linarith

/-- The disc of radius `2`, the band of half-width `1` of the plane circle with its radial field,
is not a ribbon of it: a ribbon is an annulus around the knot. -/
theorem not_isRibbon_radialCircle_disc :
    ¬ radialCircle.IsRibbon ε {x | x 2 = 0 ∧ ‖x‖ ≤ 2} := by
  intro h
  obtain ⟨hε, h1, hB⟩ := isRibbon_radialCircle_iff.1 h
  have hmem : (0 : EuclideanSpace ℝ (Fin 3)) ∈
      {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ ‖x‖ ≤ 2} := ⟨by simp, by simp⟩
  rw [hB] at hmem
  have h2 := hmem.2.1
  rw [norm_zero] at h2
  linarith

end RibbonSanity

end FramedLink

end Knot

end

/-
Reparametrising the segment of a side of a bordism between bordisms.
-/
import Canon.Lemmas.Bordism.Unoriented.SegmentTwist
import Canon.Lemmas.Bordism.Unoriented.TwoFaces

/-!
# Reparametrising the segment of a side

Let `X` be a bordism from the bordism `S` to the bordism `T`, both from `M` to `N`.  Its side
over `M` is a copy of the cylinder `[0, 1] × M`.  If `ℓ` is an increasing diffeomorphism of the
segment `[0, 1]` which is the identity near both ends, there is a diffeomorphism of `X` which,
near the side over `M`, moves the collar point over `(u, x)` to the collar point over
`(ℓ u, x)`, and which respects the collars of the source, of the target and of the other side.
So reading the side over `M` through `(u, x) ↦ (ℓ u, x)` does not change the class of `X`.

## Main results

* `Unoriented.BordismB.TwoBordism.exists_inTwist`, `exists_outTwist`: the diffeomorphism, for the
  side over `M` and for the side over `N`.
-/

open scoped Manifold ContDiff
open Set Function Manifold

namespace Unoriented

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedManifold m}

/-- A closed set which misses the bottom of a collar over a compact space misses the part of the
collar below some positive level. -/
theorem exists_forall_coord_lt_notMem {Y Z : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace Z] {f : EuclideanHalfSpace 1 × Y → Z} (hf : Continuous f) {K : Set Z}
    (hK : IsClosed K) (h0 : ∀ y, f (halfLineMk 0, y) ∉ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × Y, q.1.1 0 < ε → f q ∉ K := by
  have hU : IsOpen (f ⁻¹' Kᶜ) := hK.isOpen_compl.preimage hf
  have hsub : ({halfLineMk 0} : Set (EuclideanHalfSpace 1)) ×ˢ (univ : Set Y) ⊆ f ⁻¹' Kᶜ := by
    rintro ⟨p, y⟩ ⟨hp, -⟩
    rw [mem_singleton_iff] at hp
    subst hp
    exact h0 y
  obtain ⟨u, v, hu, -, hu0, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hU hsub
  have hpre : IsOpen (halfLineMk ⁻¹' u) := hu.preimage continuous_halfLineMk
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hpre 0 (hu0 rfl)
  refine ⟨ε, hε, fun q hq => ?_⟩
  have hq0 : 0 ≤ halfLineCoord q.1 := halfLineCoord_nonneg q.1
  have hmem : halfLineCoord q.1 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hq0]
    exact hq
  have hq1 : q.1 ∈ u := by
    have := hball hmem
    rwa [mem_preimage, halfLineMk_coord] at this
  exact huv (show (q.1, q.2) ∈ u ×ˢ v from ⟨hq1, hv (mem_univ _)⟩)

/-- The part of a collar over the cylinder on `A` with collar coordinate at most `r` and segment
coordinate in `[δ, 1 - δ]` is closed in a Hausdorff space. -/
theorem isClosed_image_segment_band {A : ClosedManifold m} {Z : Type*} [TopologicalSpace Z]
    [T2Space Z] {c : EuclideanHalfSpace 1 × (cylinder A).carrier → Z} (hc : Continuous c)
    (r δ : ℝ) :
    IsClosed (c '' {q | halfLineCoord q.1 ≤ r ∧ δ ≤ ((cylinderDiffeomorph A q.2).1 : ℝ) ∧
      ((cylinderDiffeomorph A q.2).1 : ℝ) ≤ 1 - δ}) := by
  have hu : Continuous fun q : EuclideanHalfSpace 1 × (cylinder A).carrier =>
      ((cylinderDiffeomorph A q.2).1 : ℝ) :=
    continuous_subtype_val.comp
      (continuous_fst.comp ((cylinderDiffeomorph A).continuous.comp continuous_snd))
  have hcl : IsClosed {q : EuclideanHalfSpace 1 × (cylinder A).carrier |
      halfLineCoord q.1 ≤ r ∧ δ ≤ ((cylinderDiffeomorph A q.2).1 : ℝ) ∧
        ((cylinderDiffeomorph A q.2).1 : ℝ) ≤ 1 - δ} :=
    (isClosed_le (continuous_halfLineCoord.comp continuous_fst) continuous_const).inter
      ((isClosed_le continuous_const hu).inter (isClosed_le hu continuous_const))
  have hsub : {q : EuclideanHalfSpace 1 × (cylinder A).carrier |
      halfLineCoord q.1 ≤ r ∧ δ ≤ ((cylinderDiffeomorph A q.2).1 : ℝ) ∧
        ((cylinderDiffeomorph A q.2).1 : ℝ) ≤ 1 - δ} ⊆
      {p : EuclideanHalfSpace 1 | halfLineCoord p ≤ r} ×ˢ (univ : Set (cylinder A).carrier) :=
    fun q hq => ⟨hq.1, mem_univ _⟩
  exact ((((isCompact_halfLineCoord_le r).prod isCompact_univ).of_isClosed_subset hcl
    hsub).image hc).isClosed

namespace TwoBordism

variable {S T : BordismB M N} (X : TwoBordism S T)

/-- **Reparametrising the segment of the side over `M`.**  Let `ℓ` be a map of the segment
`[0, 1]` given by a smooth function `L` with positive derivative which is the identity on
`(-∞, δ]` and on `[1 - δ, ∞)`, `δ > 0`.  There is a diffeomorphism of `X` which respects the
collars of the source and of the target near the boundary, fixes the collar of the side over
`N`, and moves the point `X.inCollar (t, c)`, for small `t`, to
`X.inCollar (t, cylinderMap M ℓ c)`; it fixes every point outside the part of the collar of the
side over `M` below some level `r`. -/
theorem exists_inTwist {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) (hL' : ∀ u, 0 < deriv L u) {δ : ℝ}
    (hδ : 0 < δ) (h0 : ∀ u, u ≤ δ → L u = u) (h1 : ∀ u, 1 - δ ≤ u → L u = u)
    {ℓ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hℓ : ∀ u, (ℓ u : ℝ) = L u) :
    ∃ (e : X.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ X.carrier)
      (ε : ℝ), 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
        e (X.sourceCollar p) = X.sourceCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
        e (X.targetCollar p) = X.targetCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < ε →
        e (X.inCollar p) = X.inCollar (p.1, cylinderMap M ℓ p.2)) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier,
        e (X.outCollar p) = X.outCollar p) ∧
      ∃ r : ℝ, ∀ y, y ∉ X.inCollar '' {q | halfLineCoord q.1 ≤ r} → e y = y := by
  obtain ⟨ε₁, hε₁, hsrc⟩ := X.exists_of_inCollar_eq_sourceCollar_zero
  obtain ⟨ε₂, hε₂, htgt⟩ := X.exists_of_inCollar_eq_targetCollar_zero
  set r : ℝ := min ε₁ ε₂ / 2 with hrdef
  have hr : 0 < r := by positivity
  have hr₁ : r < ε₁ := by
    have := min_le_left ε₁ ε₂
    have hpos : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
    rw [hrdef]
    linarith
  have hr₂ : r < ε₂ := by
    have := min_le_right ε₁ ε₂
    have hpos : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
    rw [hrdef]
    linarith
  obtain ⟨e, he₁, he₂⟩ := exists_segmentTwist_diffeomorph X.isLocalDiffeomorph_inCollar
    X.injective_inCollar hL hL' hδ.le h0 h1 hℓ hr
  set K : Set X.carrier := X.inCollar '' {q | halfLineCoord q.1 ≤ r ∧
    δ ≤ ((cylinderDiffeomorph M q.2).1 : ℝ) ∧ ((cylinderDiffeomorph M q.2).1 : ℝ) ≤ 1 - δ}
    with hKdef
  have hK : IsClosed K := isClosed_image_segment_band X.continuous_inCollar r δ
  -- the band misses the source face and the target face
  have hKs : ∀ p : S.carrier, X.sourceCollar (halfLineMk 0, p) ∉ K := by
    rintro p ⟨q, ⟨hq1, hq2, -⟩, hq⟩
    obtain ⟨x, hx, -⟩ := hsrc q.1 q.2 p (lt_of_le_of_lt hq1 hr₁) hq
    rw [hx, cylinderDiffeomorph_inCollar, _root_.BordismB.cylinderInCollar_fst] at hq2
    simp only [halfLineCoord_mk_of_nonneg le_rfl, _root_.BordismB.collarProfile_zero] at hq2
    exact absurd hδ (not_lt.2 hq2)
  have hKt : ∀ p : T.carrier, X.targetCollar (halfLineMk 0, p) ∉ K := by
    rintro p ⟨q, ⟨hq1, -, hq3⟩, hq⟩
    obtain ⟨x, hx, -⟩ := htgt q.1 q.2 p (lt_of_le_of_lt hq1 hr₂) hq
    rw [hx, cylinderDiffeomorph_outCollar, _root_.BordismB.cylinderOutCollar_fst] at hq3
    simp only [halfLineCoord_mk_of_nonneg le_rfl, _root_.BordismB.collarProfile_zero] at hq3
    linarith
  obtain ⟨εs, hεs, hs⟩ := exists_forall_coord_lt_notMem X.continuous_sourceCollar hK hKs
  obtain ⟨εt, hεt, ht⟩ := exists_forall_coord_lt_notMem X.continuous_targetCollar hK hKt
  refine ⟨e, min (min εs εt) (r / 2), lt_min (lt_min hεs hεt) (by positivity),
    fun p hp => he₂ _ (hs p (lt_of_lt_of_le hp ((min_le_left _ _).trans (min_le_left _ _)))),
    fun p hp => he₂ _ (ht p (lt_of_lt_of_le hp ((min_le_left _ _).trans (min_le_right _ _)))),
    fun p hp => he₁ p (lt_of_lt_of_le hp (min_le_right _ _)).le, fun p => he₂ _ ?_,
    r, fun y hy => he₂ y fun ⟨q, hq, hqy⟩ => hy ⟨q, hq.1, hqy⟩⟩
  rintro ⟨q, -, hq⟩
  exact X.inCollar_ne_outCollar q p hq

/-- **Reparametrising the segment of the side over `N`.**  The statement of
`Unoriented.BordismB.TwoBordism.exists_inTwist` for the other side: the diffeomorphism respects
the collars of the source and of the target near the boundary, fixes the collar of the side over
`M`, and moves the point `X.outCollar (t, c)`, for small `t`, to
`X.outCollar (t, cylinderMap N ℓ c)`; it fixes every point outside the part of the collar of the
side over `N` below some level `r`. -/
theorem exists_outTwist {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) (hL' : ∀ u, 0 < deriv L u) {δ : ℝ}
    (hδ : 0 < δ) (h0 : ∀ u, u ≤ δ → L u = u) (h1 : ∀ u, 1 - δ ≤ u → L u = u)
    {ℓ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hℓ : ∀ u, (ℓ u : ℝ) = L u) :
    ∃ (e : X.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ X.carrier)
      (ε : ℝ), 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
        e (X.sourceCollar p) = X.sourceCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
        e (X.targetCollar p) = X.targetCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier,
        e (X.inCollar p) = X.inCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, p.1.1 0 < ε →
        e (X.outCollar p) = X.outCollar (p.1, cylinderMap N ℓ p.2)) ∧
      ∃ r : ℝ, ∀ y, y ∉ X.outCollar '' {q | halfLineCoord q.1 ≤ r} → e y = y := by
  obtain ⟨ε₁, hε₁, hsrc⟩ := X.exists_of_outCollar_eq_sourceCollar_zero
  obtain ⟨ε₂, hε₂, htgt⟩ := X.exists_of_outCollar_eq_targetCollar_zero
  set r : ℝ := min ε₁ ε₂ / 2 with hrdef
  have hr : 0 < r := by positivity
  have hr₁ : r < ε₁ := by
    have := min_le_left ε₁ ε₂
    have hpos : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
    rw [hrdef]
    linarith
  have hr₂ : r < ε₂ := by
    have := min_le_right ε₁ ε₂
    have hpos : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
    rw [hrdef]
    linarith
  obtain ⟨e, he₁, he₂⟩ := exists_segmentTwist_diffeomorph X.isLocalDiffeomorph_outCollar
    X.injective_outCollar hL hL' hδ.le h0 h1 hℓ hr
  set K : Set X.carrier := X.outCollar '' {q | halfLineCoord q.1 ≤ r ∧
    δ ≤ ((cylinderDiffeomorph N q.2).1 : ℝ) ∧ ((cylinderDiffeomorph N q.2).1 : ℝ) ≤ 1 - δ}
    with hKdef
  have hK : IsClosed K := isClosed_image_segment_band X.continuous_outCollar r δ
  have hKs : ∀ p : S.carrier, X.sourceCollar (halfLineMk 0, p) ∉ K := by
    rintro p ⟨q, ⟨hq1, hq2, -⟩, hq⟩
    obtain ⟨x, hx, -⟩ := hsrc q.1 q.2 p (lt_of_le_of_lt hq1 hr₁) hq
    rw [hx, cylinderDiffeomorph_inCollar, _root_.BordismB.cylinderInCollar_fst] at hq2
    simp only [halfLineCoord_mk_of_nonneg le_rfl, _root_.BordismB.collarProfile_zero] at hq2
    exact absurd hδ (not_lt.2 hq2)
  have hKt : ∀ p : T.carrier, X.targetCollar (halfLineMk 0, p) ∉ K := by
    rintro p ⟨q, ⟨hq1, -, hq3⟩, hq⟩
    obtain ⟨x, hx, -⟩ := htgt q.1 q.2 p (lt_of_le_of_lt hq1 hr₂) hq
    rw [hx, cylinderDiffeomorph_outCollar, _root_.BordismB.cylinderOutCollar_fst] at hq3
    simp only [halfLineCoord_mk_of_nonneg le_rfl, _root_.BordismB.collarProfile_zero] at hq3
    linarith
  obtain ⟨εs, hεs, hs⟩ := exists_forall_coord_lt_notMem X.continuous_sourceCollar hK hKs
  obtain ⟨εt, hεt, ht⟩ := exists_forall_coord_lt_notMem X.continuous_targetCollar hK hKt
  refine ⟨e, min (min εs εt) (r / 2), lt_min (lt_min hεs hεt) (by positivity),
    fun p hp => he₂ _ (hs p (lt_of_lt_of_le hp ((min_le_left _ _).trans (min_le_left _ _)))),
    fun p hp => he₂ _ (ht p (lt_of_lt_of_le hp ((min_le_left _ _).trans (min_le_right _ _)))),
    fun p => he₂ _ ?_, fun p hp => he₁ p (lt_of_lt_of_le hp (min_le_right _ _)).le,
    r, fun y hy => he₂ y fun ⟨q, hq, hqy⟩ => hy ⟨q, hq.1, hqy⟩⟩
  rintro ⟨q, -, hq⟩
  exact X.inCollar_ne_outCollar p q hq.symm

end TwoBordism

end BordismB

end

end Unoriented

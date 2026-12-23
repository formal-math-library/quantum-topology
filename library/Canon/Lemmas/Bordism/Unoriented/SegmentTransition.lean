/-
Two identifications of two stacked segments with one differ by a diffeomorphism of the segment.
-/
import Canon.Bordism.Unoriented.TwoGluing
import Canon.Lemmas.Bordism.Unoriented.Cylinder
import Canon.Lemmas.Bordism.Unoriented.GluingUnique
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Topology.Order.IntermediateValue

/-!
# Comparing two identifications of two stacked segments with one

A pair of maps `k₁`, `k₂` of the segment `[0, 1]` to itself identifies two stacked segments with
one when the maps `(u, x) ↦ (k₁ u, x)` and `(u, x) ↦ (k₂ u, x)` present the cylinder over a
closed manifold `M` as a gluing of two copies of itself.  If `M` has a point, two such pairs
`k₁`, `k₂` and `k₁'`, `k₂'` differ by a map `ℓ` of the segment, `ℓ ∘ k₁' = k₁` and
`ℓ ∘ k₂' = k₂`, and `ℓ` is the restriction of a smooth function on the line with positive
derivative which is the identity outside a closed interval inside `(0, 1)`.

## Main results

* `Unoriented.BordismB.exists_segment_transition`: the map `ℓ` and the function on the line.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

namespace Unoriented

noncomputable section

namespace BordismB

variable {m : ℕ} {M : ClosedManifold m} {k k' k₁ k₂ k₁' k₂' : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}

/-- The segment over the point `x` of `M` in the cylinder over `M`. -/
def cylinderSegment (M : ClosedManifold m) (x : M.carrier) (u : Icc (0 : ℝ) 1) :
    (cylinder M).carrier :=
  (cylinderDiffeomorph M).symm (u, x)

/-- The segment coordinate of the point `u` of the segment over `x` is `u`. -/
theorem cylinderDiffeomorph_cylinderSegment (x : M.carrier) (u : Icc (0 : ℝ) 1) :
    cylinderDiffeomorph M (cylinderSegment M x u) = (u, x) :=
  (cylinderDiffeomorph M).apply_symm_apply _

/-- The map `(u, x) ↦ (k u, x)` of the cylinder maps the segment over `x` to itself, by `k`. -/
theorem cylinderMap_cylinderSegment (k : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (x : M.carrier)
    (u : Icc (0 : ℝ) 1) : cylinderMap M k (cylinderSegment M x u) = cylinderSegment M x (k u) := by
  unfold cylinderMap
  rw [cylinderDiffeomorph_cylinderSegment]
  rfl

/-- The segment over `x` is a smooth curve in the cylinder. -/
theorem contMDiff_cylinderSegment (x : M.carrier) :
    ContMDiff (𝓡∂ 1) (𝓡∂ (m + 1)) ∞ (cylinderSegment M x) :=
  (cylinderDiffeomorph M).symm.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

/-- The in-collar of the cylinder runs along the segments: the point `(t, x)` goes to the point
`t / (1 + 2 t)` of the segment over `x`. -/
theorem cylinder_inCollar_eq_cylinderSegment (p : EuclideanHalfSpace 1 × M.carrier) :
    (cylinder M).inCollar p =
      cylinderSegment M p.2 (_root_.BordismB.cylinderInCollar M.carrier p).1 :=
  ((cylinderDiffeomorph M).symm_apply_apply _).symm

/-- The out-collar of the cylinder runs along the segments: the point `(t, x)` goes to the point
`1 - t / (1 + 2 t)` of the segment over `x`. -/
theorem cylinder_outCollar_eq_cylinderSegment (p : EuclideanHalfSpace 1 × M.carrier) :
    (cylinder M).outCollar p =
      cylinderSegment M p.2 (_root_.BordismB.cylinderOutCollar M.carrier p).1 :=
  ((cylinderDiffeomorph M).symm_apply_apply _).symm

/-- Every point of the segment near the end `0` is a point of the in-collar of the cylinder with
small collar coordinate. -/
theorem exists_cylinderInCollar_fst_eq {ε : ℝ} (hε : 0 < ε) {u : Icc (0 : ℝ) 1}
    (hu : (u : ℝ) < min (1 / 4) (ε / 2)) (x : M.carrier) :
    ∃ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε ∧ p.2 = x ∧
      (_root_.BordismB.cylinderInCollar M.carrier p).1 = u := by
  have hu4 : (u : ℝ) < 1 / 4 := lt_of_lt_of_le hu (min_le_left _ _)
  have hu2 : (u : ℝ) < ε / 2 := lt_of_lt_of_le hu (min_le_right _ _)
  have hu0 : (0 : ℝ) ≤ u := u.2.1
  have hinv0 : 0 ≤ _root_.BordismB.collarProfileInv (u : ℝ) :=
    _root_.BordismB.collarProfileInv_nonneg hu0 (by linarith)
  have hinv : _root_.BordismB.collarProfileInv (u : ℝ) < ε := by
    unfold _root_.BordismB.collarProfileInv
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  refine ⟨(halfLineMk (_root_.BordismB.collarProfileInv (u : ℝ)), x), ?_, rfl, Subtype.ext ?_⟩
  · show halfLineCoord (halfLineMk _) < ε
    rwa [halfLineCoord_mk_of_nonneg hinv0]
  · rw [_root_.BordismB.cylinderInCollar_fst]
    simp only [halfLineCoord_mk_of_nonneg hinv0]
    exact _root_.BordismB.collarProfile_collarProfileInv (by linarith)

/-- Every point of the segment near the end `1` is a point of the out-collar of the cylinder with
small collar coordinate. -/
theorem exists_cylinderOutCollar_fst_eq {ε : ℝ} (hε : 0 < ε) {u : Icc (0 : ℝ) 1}
    (hu : 1 - min (1 / 4) (ε / 2) < (u : ℝ)) (x : M.carrier) :
    ∃ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε ∧ p.2 = x ∧
      (_root_.BordismB.cylinderOutCollar M.carrier p).1 = u := by
  have hu4 : 1 - (u : ℝ) < 1 / 4 := by
    have := min_le_left (1 / 4 : ℝ) (ε / 2)
    linarith
  have hu2 : 1 - (u : ℝ) < ε / 2 := by
    have := min_le_right (1 / 4 : ℝ) (ε / 2)
    linarith
  have hu0 : (0 : ℝ) ≤ 1 - u := by linarith [u.2.2]
  have hinv0 : 0 ≤ _root_.BordismB.collarProfileInv (1 - (u : ℝ)) :=
    _root_.BordismB.collarProfileInv_nonneg hu0 (by linarith)
  have hinv : _root_.BordismB.collarProfileInv (1 - (u : ℝ)) < ε := by
    unfold _root_.BordismB.collarProfileInv
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  refine ⟨(halfLineMk (_root_.BordismB.collarProfileInv (1 - (u : ℝ))), x), ?_, rfl,
    Subtype.ext ?_⟩
  · show halfLineCoord (halfLineMk _) < ε
    rwa [halfLineCoord_mk_of_nonneg hinv0]
  · rw [_root_.BordismB.cylinderOutCollar_fst]
    simp only [halfLineCoord_mk_of_nonneg hinv0]
    rw [_root_.BordismB.collarProfile_collarProfileInv (by linarith)]
    ring

/-! ### Extending a map of the segment to the line -/

/-- The extension of a map of the segment `[0, 1]` to the line by the identity. -/
def segmentExtend (ℓ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (u : ℝ) : ℝ :=
  if h : u ∈ Icc (0 : ℝ) 1 then (ℓ ⟨u, h⟩ : ℝ) else u

/-- On the segment, the extension is the map. -/
theorem segmentExtend_coe (ℓ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (u : Icc (0 : ℝ) 1) :
    segmentExtend ℓ u = ℓ u := by
  unfold segmentExtend
  rw [dif_pos u.2]

/-- Off the segment, the extension is the identity. -/
theorem segmentExtend_of_notMem (ℓ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) {u : ℝ}
    (hu : u ∉ Icc (0 : ℝ) 1) : segmentExtend ℓ u = u := by
  unfold segmentExtend
  rw [dif_neg hu]

/-- The extension of a map which is the identity near `0` is the identity on `(-∞, δ)`. -/
theorem segmentExtend_of_lt {ℓ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} {δ : ℝ}
    (h0 : ∀ u : Icc (0 : ℝ) 1, (u : ℝ) < δ → ℓ u = u) {u : ℝ} (hu : u < δ) :
    segmentExtend ℓ u = u := by
  by_cases h : u ∈ Icc (0 : ℝ) 1
  · have := segmentExtend_coe ℓ ⟨u, h⟩
    rw [h0 ⟨u, h⟩ hu] at this
    exact this
  · exact segmentExtend_of_notMem ℓ h

/-- The extension of a map which is the identity near `1` is the identity on `(1 - δ, ∞)`. -/
theorem segmentExtend_of_gt {ℓ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} {δ : ℝ}
    (h1 : ∀ u : Icc (0 : ℝ) 1, 1 - δ < (u : ℝ) → ℓ u = u) {u : ℝ} (hu : 1 - δ < u) :
    segmentExtend ℓ u = u := by
  by_cases h : u ∈ Icc (0 : ℝ) 1
  · have := segmentExtend_coe ℓ ⟨u, h⟩
    rw [h1 ⟨u, h⟩ hu] at this
    exact this
  · exact segmentExtend_of_notMem ℓ h

/-- The extension by the identity of a smooth map of the segment which is the identity near
both ends is a smooth function on the line. -/
theorem contDiff_segmentExtend {ℓ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (hℓ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ ℓ) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ u : Icc (0 : ℝ) 1, (u : ℝ) < δ → ℓ u = u)
    (h1 : ∀ u : Icc (0 : ℝ) 1, 1 - δ < (u : ℝ) → ℓ u = u) :
    ContDiff ℝ ∞ (segmentExtend ℓ) := by
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  rcases lt_or_ge u δ with h | h
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with w hw
    exact segmentExtend_of_lt h0 hw
  rcases lt_or_ge (1 - δ) u with h' | h'
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h'] with w hw
    exact segmentExtend_of_gt h1 hw
  have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hp : ContMDiffAt 𝓘(ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) u :=
    (contMDiffOn_projIcc u (Ioo_subset_Icc_self hu)).contMDiffAt (Icc_mem_nhds hu.1 hu.2)
  have h2 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞
      (fun w => (ℓ (projIcc (0 : ℝ) 1 zero_le_one w) : ℝ)) u :=
    contMDiff_subtypeVal_Icc.contMDiffAt.comp u (hℓ.contMDiffAt.comp u hp)
  refine h2.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hu.1 hu.2] with w hw
  unfold segmentExtend
  rw [dif_pos hw, projIcc_of_mem zero_le_one hw]

/-! ### The transition between two identifications -/

section Transition

variable [Nonempty M.carrier]

/-- If the maps `(u, x) ↦ (k₁ u, x)` and `(u, x) ↦ (k₂ u, x)` present the cylinder over a
manifold with a point as a gluing of two copies of itself, then the images of `k₁` and `k₂`
cover the segment. -/
theorem exists_eq_of_isGluing_cylinderMap
    (hk : IsGluing (cylinder M) (cylinder M) (cylinder M) (cylinderMap M k₁) (cylinderMap M k₂))
    (u : Icc (0 : ℝ) 1) : (∃ v, k₁ v = u) ∨ ∃ v, k₂ v = u := by
  obtain ⟨x₀⟩ := ‹Nonempty M.carrier›
  have key : ∀ (k : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (w : (cylinder M).carrier),
      cylinderMap M k w = cylinderSegment M x₀ u → ∃ v, k v = u := by
    intro k w hw
    have h := congrArg (cylinderDiffeomorph M) hw
    unfold cylinderMap at h
    rw [Diffeomorph.apply_symm_apply, cylinderDiffeomorph_cylinderSegment] at h
    exact ⟨_, congrArg Prod.fst h⟩
  rcases hk.exists_eq (cylinderSegment M x₀ u) with ⟨w, hw⟩ | ⟨w, hw⟩
  · exact Or.inl (key k₁ w hw)
  · exact Or.inr (key k₂ w hw)

/-- Two pairs of maps of the segment which present the cylinder over a manifold with a point as
a gluing of two copies of itself differ by a smooth map of the segment which is the identity
near both ends. -/
theorem exists_segment_comparison
    (hk : IsGluing (cylinder M) (cylinder M) (cylinder M) (cylinderMap M k₁) (cylinderMap M k₂))
    (hk' : IsGluing (cylinder M) (cylinder M) (cylinder M) (cylinderMap M k₁')
      (cylinderMap M k₂')) :
    ∃ ℓ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1, ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ ℓ ∧
      (∀ u, ℓ (k₁' u) = k₁ u) ∧ (∀ u, ℓ (k₂' u) = k₂ u) ∧
      ∃ δ : ℝ, 0 < δ ∧ (∀ u : Icc (0 : ℝ) 1, (u : ℝ) < δ → ℓ u = u) ∧
        ∀ u : Icc (0 : ℝ) 1, 1 - δ < (u : ℝ) → ℓ u = u := by
  obtain ⟨x₀⟩ := ‹Nonempty M.carrier›
  obtain ⟨χ, hχ₁, hχ₂⟩ := hk'.exists_comparison hk
  have hloc := hk'.isLocalDiffeomorph_comparison hk hχ₁ hχ₂
  obtain ⟨ε, hε, hin⟩ := hk.exists_inCollar
  obtain ⟨ε', hε', hin'⟩ := hk'.exists_inCollar
  obtain ⟨η, hη, hout⟩ := hk.exists_outCollar
  obtain ⟨η', hη', hout'⟩ := hk'.exists_outCollar
  refine ⟨fun u => (cylinderDiffeomorph M (χ (cylinderSegment M x₀ u))).1,
    contMDiff_fst.comp ((cylinderDiffeomorph M).contMDiff.comp
      (hloc.contMDiff.comp (contMDiff_cylinderSegment x₀))), fun u => ?_, fun u => ?_,
    min (min (1 / 4) (min ε ε' / 2)) (min (1 / 4) (min η η' / 2)),
    lt_min (lt_min (by norm_num) (half_pos (lt_min hε hε')))
      (lt_min (by norm_num) (half_pos (lt_min hη hη'))), fun u hu => ?_, fun u hu => ?_⟩
  · show (cylinderDiffeomorph M (χ (cylinderSegment M x₀ (k₁' u)))).1 = k₁ u
    rw [← cylinderMap_cylinderSegment, hχ₁, cylinderMap_cylinderSegment,
      cylinderDiffeomorph_cylinderSegment]
  · show (cylinderDiffeomorph M (χ (cylinderSegment M x₀ (k₂' u)))).1 = k₂ u
    rw [← cylinderMap_cylinderSegment, hχ₂, cylinderMap_cylinderSegment,
      cylinderDiffeomorph_cylinderSegment]
  · obtain ⟨p, hp, hpx, hpu⟩ := exists_cylinderInCollar_fst_eq (lt_min hε hε')
      (lt_of_lt_of_le hu (min_le_left _ _)) x₀
    have hseg : cylinderSegment M x₀ u = (cylinder M).inCollar p := by
      rw [cylinder_inCollar_eq_cylinderSegment, hpx, hpu]
    show (cylinderDiffeomorph M (χ (cylinderSegment M x₀ u))).1 = u
    rw [hseg, ← hin' p (lt_of_lt_of_le hp (min_le_right _ _)), hχ₁,
      hin p (lt_of_lt_of_le hp (min_le_left _ _)), cylinderDiffeomorph_inCollar, hpu]
  · obtain ⟨p, hp, hpx, hpu⟩ := exists_cylinderOutCollar_fst_eq (lt_min hη hη')
      (lt_of_le_of_lt (sub_le_sub_left (min_le_right _ _) 1) hu) x₀
    have hseg : cylinderSegment M x₀ u = (cylinder M).outCollar p := by
      rw [cylinder_outCollar_eq_cylinderSegment, hpx, hpu]
    show (cylinderDiffeomorph M (χ (cylinderSegment M x₀ u))).1 = u
    rw [hseg, ← hout' p (lt_of_lt_of_le hp (min_le_right _ _)), hχ₂,
      hout p (lt_of_lt_of_le hp (min_le_left _ _)), cylinderDiffeomorph_outCollar, hpu]

/-- **The transition between two identifications of two stacked segments with one.**  If both
pairs `k₁`, `k₂` and `k₁'`, `k₂'` present the cylinder over a manifold with a point as a gluing
of two copies of itself, there is a map `ℓ` of the segment with `ℓ ∘ k₁' = k₁` and
`ℓ ∘ k₂' = k₂` which is the restriction of a smooth function `L` on the line with positive
derivative, the identity on `(-∞, δ]` and on `[1 - δ, ∞)`. -/
theorem exists_segment_transition
    (hk : IsGluing (cylinder M) (cylinder M) (cylinder M) (cylinderMap M k₁) (cylinderMap M k₂))
    (hk' : IsGluing (cylinder M) (cylinder M) (cylinder M) (cylinderMap M k₁')
      (cylinderMap M k₂')) :
    ∃ (L : ℝ → ℝ) (ℓ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (δ : ℝ), ContDiff ℝ ∞ L ∧
      (∀ u, 0 < deriv L u) ∧ 0 < δ ∧ (∀ u, u ≤ δ → L u = u) ∧ (∀ u, 1 - δ ≤ u → L u = u) ∧
      (∀ u, (ℓ u : ℝ) = L u) ∧ (∀ u, ℓ (k₁' u) = k₁ u) ∧ ∀ u, ℓ (k₂' u) = k₂ u := by
  obtain ⟨ℓ, hℓs, hℓ₁, hℓ₂, δ₁, hδ₁, hℓ0, hℓ1⟩ := exists_segment_comparison hk hk'
  obtain ⟨ℓ', hℓ's, hℓ'₁, hℓ'₂, δ₂, hδ₂, hℓ'0, hℓ'1⟩ := exists_segment_comparison hk' hk
  have hinv : ∀ u, ℓ' (ℓ u) = u := by
    intro u
    rcases exists_eq_of_isGluing_cylinderMap hk' u with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [hℓ₁, hℓ'₁]
    · rw [hℓ₂, hℓ'₂]
  have hL : ContDiff ℝ ∞ (segmentExtend ℓ) := contDiff_segmentExtend hℓs hδ₁ hℓ0 hℓ1
  have hL' : ContDiff ℝ ∞ (segmentExtend ℓ') := contDiff_segmentExtend hℓ's hδ₂ hℓ'0 hℓ'1
  have hLL : ∀ u, segmentExtend ℓ' (segmentExtend ℓ u) = u := by
    intro u
    by_cases h : u ∈ Icc (0 : ℝ) 1
    · have h1 := segmentExtend_coe ℓ ⟨u, h⟩
      have h1' : segmentExtend ℓ u = ((ℓ ⟨u, h⟩ : Icc (0 : ℝ) 1) : ℝ) := h1
      rw [h1', segmentExtend_coe, hinv]
    · rw [segmentExtend_of_notMem ℓ h, segmentExtend_of_notMem ℓ' h]
  -- the derivative does not vanish
  have hne : ∀ u, deriv (segmentExtend ℓ) u ≠ 0 := by
    intro u h0
    have hcomp : deriv (segmentExtend ℓ' ∘ segmentExtend ℓ) u =
        deriv (segmentExtend ℓ') (segmentExtend ℓ u) * deriv (segmentExtend ℓ) u :=
      deriv_comp u ((hL'.differentiable (by simp)) _) ((hL.differentiable (by simp)) u)
    have hid : segmentExtend ℓ' ∘ segmentExtend ℓ = id := funext hLL
    rw [hid, deriv_id, h0, mul_zero] at hcomp
    exact one_ne_zero hcomp
  -- it is `1` at a point on the left of the segment, hence positive
  have hd1 : deriv (segmentExtend ℓ) (-1) = 1 := by
    have hev : segmentExtend ℓ =ᶠ[𝓝 (-1 : ℝ)] id := by
      filter_upwards [Iio_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with w hw
      exact segmentExtend_of_notMem ℓ fun h => absurd h.1 (not_le.2 hw)
    rw [hev.deriv_eq, deriv_id]
  have hpos : ∀ u, 0 < deriv (segmentExtend ℓ) u := by
    intro u
    by_contra hu
    obtain ⟨w, hw⟩ := mem_range_of_exists_le_of_exists_ge (hL.continuous_deriv (by simp))
      ⟨u, not_lt.1 hu⟩ ⟨-1, by rw [hd1]; exact zero_le_one⟩
    exact hne w hw
  refine ⟨segmentExtend ℓ, ℓ, δ₁ / 2, hL, hpos, half_pos hδ₁,
    fun u hu => segmentExtend_of_lt hℓ0 (by linarith),
    fun u hu => segmentExtend_of_gt hℓ1 (by linarith),
    fun u => (segmentExtend_coe ℓ u).symm, hℓ₁, hℓ₂⟩

end Transition

end BordismB

end

end Unoriented

/-
Tests of horospheres, horospherical tori, slopes, horoball systems, truncations and slope
geodesics.
-/
import Canon.Hyperbolic.CompactCore
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.CuspSlope
import Canon.Lemmas.Hyperbolic.Horotorus
import Canon.Lemmas.Hyperbolic.PicardCuspBasis
import Canon.Lemmas.Hyperbolic.CuspBasisHoroballs
import Canon.Lemmas.Hyperbolic.PinchedFilling.HoroballFilling
import Canon.Lemmas.Hyperbolic.PinchedFilling.TruncationFilling
import Canon.Lemmas.Hyperbolic.SlopeGeodesic

/-!
# Tests of horoball systems and the compact core

## Horospheres

* `mem_horosphere_iff`, `horosphere_one`, `horosphere_mul`: the horosphere with coordinate `g` is
  the set of the points of height one in the coordinate `g`.
* `horosphere_of_lower_left_eq_zero`, `horosphere_of_lower_left_ne_zero`,
  `horosphere_dilationMatrix`, `exists_horosphere_eq_sphere`: the horospheres are the horizontal
  planes and the Euclidean spheres that touch the boundary plane, and each of these occurs.
* `horosphere_eq_diff`, `closedHoroball_eq_union`, `disjoint_horoball_horosphere`,
  `frontier_horoball`, `frontier_closedHoroball`: the horosphere is the boundary of the horoball.
* `image_horosphere_of_shift`, `cosh_dist_smul_of_t_eq_one`: translations of the coordinate
  preserve the horosphere, whose points are at the hyperbolic distances that the Euclidean metric
  of the coordinate gives.

## Horoball neighbourhoods and the truncation

* `proj_mem_horoballNeighbourhood_iff`, `preimage_horoballNeighbourhood`,
  `isOpen_horoballNeighbourhood`, `horoballNeighbourhood_eq_of_mem`,
  `CuspBasis.IsHoroballSystem.disjoint_horoballNeighbourhood`,
  `horoballNeighbourhood_mul_dilationMatrix_subset`, `proj_smul_mem_horoballNeighbourhood_iff`:
  the neighbourhood of a cusp is open, its lifts are the translates of its horoball, different
  cusps have disjoint neighbourhoods, and above height one it is everything.
* `proj_mem_truncation_iff`, `isClosed_truncation`, `truncation_union_iUnion`,
  `disjoint_truncation_horoballNeighbourhood`, `truncation_eq_univ`: the truncation is the
  closed complement of the neighbourhoods of all the cusps, the whole space if there is none.
* `CuspBasis.IsHoroballSystem.isCompact_truncation`, `truncation_nonempty_and_ne_univ`,
  `frontier_truncation`, `horotorus_subset_truncation`,
  `truncation_inter_proj_image_closedHoroball`, `truncation_subset_truncation_mul_dilationMatrix`,
  `proj_smul_mem_truncation_iff`, `proj_mem_truncation_picardModel_iff`: it is compact, meets each
  closed horoball neighbourhood in its horospherical torus, and its values in the cusps.
* `CuspBasis.IsHoroballSystem.truncation_isTopologicalManifold`,
  `boundary_truncation_eq_iUnion_horotorus`, `exists_horotorus_eq_connectedComponentIn`: it is a
  topological 3-manifold with boundary, whose boundary components are the horospherical tori of
  all the cusps.
* `CuspBasis.IsHoroballSystem.truncation_union_biUnion_compl`,
  `boundary_truncation_union_biUnion_compl`, `isCompact_truncation_union_biUnion_iff`,
  `exists_isSlopeGeodesic_isDehnFilling`, `not_isDehnFilling_of_not_isCoprime`: some cusps can be
  left open, and solid tori can be attached to the others along slope geodesics of any coprime
  slopes, and of no others.

## Horospherical tori

* `horotorus_eq_range`, `proj_mem_horotorus_iff`, `horotorus_eq_of_mem`: the horospherical torus
  is the image of the plane of height one of the coordinate and depends only on the orbit of the
  horosphere.
* `CuspBasis.IsHoroballSystem.exists_homeomorph_quotient_horotorus`,
  `nonempty_homeomorph_horotorus`, `exists_isClosedEmbedding_horotorus`, `isCompact_horotorus`,
  `frontier_proj_image_horoball`, `horotorus_eq_diff`: it is the quotient of the horosphere by
  the group of the cusp, a closed embedded torus, the boundary of the horoball neighbourhood.
* `CuspBasis.IsHoroballSystem.horotorus_mul_dilationMatrix`, `proj_smul_mem_horotorus_iff`,
  `proj_mem_horotorus_picardModel_iff`: its values in the cusps.
* `CuspBasis.IsHoroballSystem.disjoint_horotorus`, `proj_smul_mk_eq_iff`: the horospherical
  tori of a horoball system are disjoint, each the quotient of the horosphere by the lattice of
  the cusp.

## Slopes

* `CuspBasis.slope_one_zero`, `slope_zero_one`, `slope_zero`, `slope_add`, `slope_mul_comm`,
  `slope_neg`, `slope_zsmul`: the slope `(p, q)` is the class `p m + q l` of the abelian group
  of the cusp.
* `CuspBasis.slope_apply_smul`: it is the translation by `p a + q b` where the meridian and the
  longitude are the translations by `a` and `b`.
* `CuspBasis.slope_injective`, `mem_closure_iff_exists_slope`, `closure_pair_slope_eq_iff`,
  `slope_apply_ne`: the slopes of a cusp are the elements of the group of the cusp, one for each
  pair of integers; two of them form a basis exactly when their determinant is `1` or `-1`, and
  all but the trivial one are parabolic.
* `slope_picardModel`: the slopes of the six cusps of a congruence subgroup of the Picard group
  are the translations by `x (2 + i) + y (-1 + 2 i)`.

## Horoball systems

* `CuspBasis.exists_isHoroballSystem`, `exists_isHoroballSystem_picardModel`: every basis of the
  cusps has a horoball system; the closed horoballs of height two of the six cusps of a
  congruence subgroup of the Picard group.
* `CuspBasis.isHoroballSystem_iff`: for a basis of the cusps the complement of horoball
  neighbourhoods is compact of itself.
* `not_isHoroballSystem_cuspCoord`: the closed horoballs of height one of these cusps touch, and
  are no horoball system.
* `CuspBasis.isHoroballSystem_mul_dilationMatrix_of_horoball`,
  `isHoroballSystem_picardModel_of_one_lt`: open horoballs that are disjoint and embedded, whose
  closures may touch as in a maximal horoball neighbourhood, contain horoball systems of every
  greater height; so do the horoballs of height one of the Picard cusps.
* `CuspBasis.IsHoroballSystem.isCuspHoroball`, `isCuspNeighbourhood`, `disjoint_proj_image`,
  `proj_eq_proj_iff`, `image_eq_or_disjoint`, `exists_isClosedEmbedding`,
  `closure_proj_image_horoball`: the images of the closed horoballs are pairwise disjoint cusp
  neighbourhoods, each the quotient of its horoball by the group of the cusp, a product of a
  torus and a half-line bounded by the horospherical torus.
* `CuspBasis.IsHoroballSystem.exists_closedHoroball_eq`, `eq_one_of_comp`, `mul_dilationMatrix`:
  two horoball systems of one basis have concentric horoballs, in the same order, and smaller
  concentric horoballs form a horoball system again.

## Slope geodesics

* `IsSlopeGeodesic.continuous`, `apply_mem_proj_image_horosphere`, `ne_one`, `exists_ne`, `comp_mul_left`,
  `exists_isSlopeGeodesic`, `not_isSlopeGeodesic_cuspModel`: slope geodesics are continuous
  closed curves on the horospherical torus, not constant, through every point of it; a curve at
  another height is none.
* `IsSlopeGeodesic.isCurveLength`, `CuspBasis.IsHoroballSystem.isCurveLength_slope`: the slope
  length of a slope geodesic is the length of the translation vector of its class, `‖p a + q b‖`
  for the slope `(p, q)`.
* `IsSlopeGeodesic.exists_mem_mul_eq_mul`, `comp_zpow`: the class of a slope geodesic is the
  conjugacy class of the covering transformation along any of its lifts, and the geodesic of the
  `n`-th power of a class runs `n` times around that of the class.
* `CuspBasis.IsHoroballSystem.exists_isSlopeGeodesic_slope`, `injective_iff_isCoprime`,
  `slopeClass_eq`, `eq_of_isSlopeGeodesic`, `isSlopeGeodesic_apply_mem_truncation`: on the
  horospherical torus of a cusp every slope other than `(0, 0)` has slope geodesics, simple
  exactly for the coprime pairs, determined by the class and a point, and lying in the
  truncation.
-/

namespace Hyperbolic

universe u

open Matrix Set Topology UpperHalfSpace

/-! ### Horospheres -/

/-- A point lies on the horosphere with coordinate `g` exactly when its height in the coordinate
`g` is one. -/
theorem mem_horosphere_iff (g : SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace) :
    p ∈ horosphere g ↔ (g⁻¹ • p).t = 1 :=
  ⟨by rintro ⟨q, hq, rfl⟩; rwa [inv_smul_smul], fun h => ⟨g⁻¹ • p, h, smul_inv_smul g p⟩⟩

/-- The horosphere of the identity coordinate is the horizontal plane of height one. -/
theorem horosphere_one : horosphere 1 = {p | p.t = 1} := by
  ext p
  rw [mem_horosphere_iff, inv_one, one_smul]
  rfl

/-- A Möbius transformation `g` maps the horosphere with coordinate `h` onto the horosphere with
coordinate `g * h`. -/
theorem horosphere_mul (g h : SpecialLinearGroup (Fin 2) ℂ) :
    horosphere (g * h) = (fun p => g • p) '' horosphere h := by
  unfold horosphere
  rw [image_image]
  exact image_congr fun p _ => mul_smul g h p

/-- The horosphere of an upper triangular coordinate with upper left entry `a` is the horizontal
plane of height `|a|²`: a horosphere about the point at infinity. -/
theorem horosphere_of_lower_left_eq_zero (g : SpecialLinearGroup (Fin 2) ℂ) (hc : g 1 0 = 0) :
    horosphere g = {p | p.t = Complex.normSq (g 0 0)} := by
  have h := diag_mul_eq_one_of_lower_left_eq_zero g hc
  have hn : Complex.normSq (g 0 0) * Complex.normSq (g 1 1) = 1 := by
    rw [← Complex.normSq_mul, h, Complex.normSq_one]
  ext p
  rw [mem_horosphere_iff, smul_t_of_lower_left_eq_zero _ (inv_lower_left_eq_zero g hc),
    inv_upper_left]
  change Complex.normSq (g 1 1) * p.t = 1 ↔ p.t = Complex.normSq (g 0 0)
  constructor
  · intro h1
    linear_combination (Complex.normSq (g 0 0)) * h1 - p.t * hn
  · intro h1
    rw [h1]
    linear_combination hn

/-- The horosphere of the dilation `(z, t) ↦ (c z, c t)` is the horizontal plane of height
`c`. -/
theorem horosphere_dilationMatrix (c : ℝ) (hc : 0 < c) :
    horosphere (dilationMatrix c hc) = {p | p.t = c} := by
  rw [horosphere_of_lower_left_eq_zero _ (dilationMatrix_lower_left c hc),
    normSq_dilationMatrix_upper_left]

/-- The horosphere of a coordinate `!![a, b; c, d]` with `c ≠ 0` is the Euclidean sphere of
radius `1 / (2 |c|²)` that touches the boundary plane at the point `a / c`, the image of the
point at infinity: a horosphere about `a / c`. -/
theorem horosphere_of_lower_left_ne_zero (g : SpecialLinearGroup (Fin 2) ℂ) (hc : g 1 0 ≠ 0) :
    horosphere g =
      {p | Complex.normSq (p.z - g 0 0 / g 1 0) + (p.t - 1 / (2 * Complex.normSq (g 1 0))) ^ 2 =
        (1 / (2 * Complex.normSq (g 1 0))) ^ 2} := by
  have hN : 0 < Complex.normSq (g 1 0) := Complex.normSq_pos.2 hc
  ext q
  have hq := q.t_pos
  rw [mem_horosphere_iff, Geodesic.smul_t, inv_lower_left, inv_lower_right, Complex.normSq_neg]
  have e : Complex.normSq (-g 1 0 * q.z + g 0 0) =
      Complex.normSq (g 1 0) * Complex.normSq (q.z - g 0 0 / g 1 0) := by
    have e' : -g 1 0 * q.z + g 0 0 = -(g 1 0 * (q.z - g 0 0 / g 1 0)) := by
      field_simp
      ring
    rw [e', Complex.normSq_neg, Complex.normSq_mul]
  have hD : 0 < Complex.normSq (-g 1 0 * q.z + g 0 0) + Complex.normSq (g 1 0) * q.t ^ 2 := by
    have := Complex.normSq_nonneg (-g 1 0 * q.z + g 0 0)
    positivity
  rw [div_eq_one_iff_eq hD.ne', e]
  change _ ↔ Complex.normSq (q.z - g 0 0 / g 1 0) + (q.t - 1 / (2 * Complex.normSq (g 1 0))) ^ 2 =
    (1 / (2 * Complex.normSq (g 1 0))) ^ 2
  have key : (q.t - 1 / (2 * Complex.normSq (g 1 0))) ^ 2 =
      q.t ^ 2 - q.t / Complex.normSq (g 1 0) + (1 / (2 * Complex.normSq (g 1 0))) ^ 2 := by
    field_simp
    ring
  rw [key]
  constructor
  · intro h1
    have h2 : q.t / Complex.normSq (g 1 0) =
        Complex.normSq (q.z - g 0 0 / g 1 0) + q.t ^ 2 := by
      rw [div_eq_iff hN.ne']
      linarith
    linarith
  · intro h1
    have h2 : q.t / Complex.normSq (g 1 0) =
        Complex.normSq (q.z - g 0 0 / g 1 0) + q.t ^ 2 := by
      linarith
    rw [div_eq_iff hN.ne'] at h2
    linarith

/-- Every Euclidean sphere that touches the boundary plane, at a point `x` and with radius `r`,
is a horosphere. -/
theorem exists_horosphere_eq_sphere (x : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ,
      horosphere g = {p | Complex.normSq (p.z - x) + (p.t - r) ^ 2 = r ^ 2} := by
  have hs : 0 < Real.sqrt (2 * r) := Real.sqrt_pos.2 (by positivity)
  have hs' : (Real.sqrt (2 * r) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  obtain ⟨g, h00, h10⟩ : ∃ g : SpecialLinearGroup (Fin 2) ℂ,
      g 0 0 = x / Real.sqrt (2 * r) ∧ g 1 0 = 1 / Real.sqrt (2 * r) :=
    ⟨⟨!![x / Real.sqrt (2 * r), -Real.sqrt (2 * r); 1 / Real.sqrt (2 * r), 0], by
      rw [det_fin_two_of]
      field_simp
      ring⟩, rfl, rfl⟩
  have hc : g 1 0 ≠ 0 := by
    rw [h10]
    exact one_div_ne_zero hs'
  refine ⟨g, ?_⟩
  rw [horosphere_of_lower_left_ne_zero g hc, h00, h10]
  have e1 : x / (Real.sqrt (2 * r) : ℂ) / (1 / (Real.sqrt (2 * r) : ℂ)) = x := by
    field_simp
  have e2 : 1 / (2 * Complex.normSq (1 / (Real.sqrt (2 * r) : ℂ))) = r := by
    have e3 : Complex.normSq (1 / (Real.sqrt (2 * r) : ℂ)) = 1 / (2 * r) := by
      rw [one_div, map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity), one_div]
    rw [e3]
    field_simp
  rw [e1, e2]

/-- The horosphere is the closed horoball without the open horoball. -/
theorem horosphere_eq_diff (g : SpecialLinearGroup (Fin 2) ℂ) :
    horosphere g = closedHoroball g \ horoball g := by
  unfold horosphere closedHoroball horoball
  rw [← image_sdiff (MulAction.injective g)]
  congr 1
  ext p
  simp only [mem_ofPred_eq, mem_sdiff, not_lt]
  exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩

/-- The closed horoball is the union of the open horoball and the horosphere. -/
theorem closedHoroball_eq_union (g : SpecialLinearGroup (Fin 2) ℂ) :
    closedHoroball g = horoball g ∪ horosphere g := by
  rw [horosphere_eq_diff, union_sdiff_cancel]
  exact image_mono fun p (hp : 1 < p.t) => hp.le

/-- The horosphere does not meet the open horoball. -/
theorem disjoint_horoball_horosphere (g : SpecialLinearGroup (Fin 2) ℂ) :
    Disjoint (horoball g) (horosphere g) := by
  rw [horosphere_eq_diff]
  exact disjoint_sdiff_right

/-- The horosphere is the topological boundary of the open horoball. -/
theorem frontier_horoball (g : SpecialLinearGroup (Fin 2) ℂ) :
    frontier (horoball g) = horosphere g := by
  rw [frontier, (isOpen_horoball g).interior_eq, horosphere_eq_diff]
  congr 1
  exact closure_image_smul_setOf_one_lt_t g

/-- The horosphere is the topological boundary of the closed horoball. -/
theorem frontier_closedHoroball (g : SpecialLinearGroup (Fin 2) ℂ) :
    frontier (closedHoroball g) = horosphere g := by
  have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_coords
  have ho : IsOpenMap fun p : UpperHalfSpace => p.t :=
    isOpenMap_snd.comp isOpenEmbedding_coords.isOpenMap
  have hint : interior {p : UpperHalfSpace | 1 ≤ p.t} = {p | 1 < p.t} := by
    have h := ho.preimage_interior_eq_interior_preimage ht (Ici 1)
    rw [interior_Ici] at h
    exact h.symm
  have hcl : IsClosed (closedHoroball g) := by
    unfold closedHoroball
    exact (Homeomorph.smul g).isClosedMap _ (isClosed_le continuous_const ht)
  have hi : interior (closedHoroball g) = horoball g := by
    unfold closedHoroball horoball
    rw [← hint]
    exact ((Homeomorph.smul g).image_interior {p : UpperHalfSpace | 1 ≤ p.t}).symm
  rw [frontier, hcl.closure_eq, hi, horosphere_eq_diff]

/-- An isometry that is a translation in the coordinate `g` maps the horosphere with coordinate
`g` onto itself. -/
theorem image_horosphere_of_shift {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {g : SpecialLinearGroup (Fin 2) ℂ} {w : ℂ}
    (h : ∀ p, γ (g • p) = g • UpperHalfSpace.shift w p) : γ '' horosphere g = horosphere g := by
  have h1 : γ '' horoball g = horoball g := image_horoball_of_shift h
  have h2 : γ '' closedHoroball g = closedHoroball g := by
    have := image_smul_setOf_t_mem_of_shift h (Ici 1)
    exact this
  rw [horosphere_eq_diff, image_sdiff γ.injective, h1, h2]

/-- The horosphere carries the Euclidean metric of the coordinate `z`: two points of the
horosphere with coordinate `g` whose coordinates `z`, `z'` are at Euclidean distance `r` are at
hyperbolic distance `d` with `cosh d = 1 + r² / 2`. -/
theorem cosh_dist_smul_of_t_eq_one (g : SpecialLinearGroup (Fin 2) ℂ) {p q : UpperHalfSpace}
    (hp : p.t = 1) (hq : q.t = 1) :
    Real.cosh (dist (g • p) (g • q)) = 1 + Complex.normSq (p.z - q.z) / 2 := by
  rw [dist_smul, cosh_dist, hp, hq]
  ring

/-- The point `(0, 2)` does not lie on the horosphere of height one. -/
theorem mk_zero_two_notMem_horosphere_one :
    UpperHalfSpace.mk 0 2 two_pos ∉ horosphere 1 := by
  rw [horosphere_one]
  change ¬ ((2 : ℝ) = 1)
  norm_num

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {B : S.CuspBasis k} {g : Fin k → SpecialLinearGroup (Fin 2) ℂ}

/-! ### Horoball neighbourhoods and the truncation -/

/-- A point of `H³` projects into the horoball neighbourhood of a cusp exactly when an element of
the group moves it into the open horoball. -/
theorem proj_mem_horoballNeighbourhood_iff (hg : B.IsHoroballSystem g) (i : Fin k)
    (p : UpperHalfSpace) :
    S.proj p ∈ S.horoballNeighbourhood hg i ↔ ∃ γ ∈ S.Γ, γ p ∈ horoball (g i) := by
  constructor
  · rintro ⟨q, hq, hqp⟩
    obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_mem.1 hqp.symm
    exact ⟨γ, hγ, hq⟩
  · rintro ⟨γ, hγ, h⟩
    exact ⟨γ p, h, S.proj_apply_of_mem hγ p⟩

/-- The lifts of the horoball neighbourhood of a cusp to `H³` are the translates of its horoball
by the elements of the group. -/
theorem preimage_horoballNeighbourhood (hg : B.IsHoroballSystem g) (i : Fin k) :
    S.proj ⁻¹' S.horoballNeighbourhood hg i = ⋃ γ ∈ S.Γ, γ '' horoball (g i) := by
  ext p
  rw [mem_preimage, proj_mem_horoballNeighbourhood_iff, mem_iUnion₂]
  constructor
  · rintro ⟨γ, hγ, h⟩
    exact ⟨γ⁻¹, inv_mem hγ, γ p, h, γ.symm_apply_apply p⟩
  · rintro ⟨γ, hγ, q, hq, rfl⟩
    exact ⟨γ⁻¹, inv_mem hγ, (γ.symm_apply_apply q).symm ▸ hq⟩

/-- Horoball neighbourhoods are open. -/
theorem isOpen_horoballNeighbourhood (hg : B.IsHoroballSystem g) (i : Fin k) :
    IsOpen (S.horoballNeighbourhood hg i) :=
  S.proj_isOpenMap _ (isOpen_horoball (g i))

/-- The horoball neighbourhood depends only on the orbit of the horoball under the group: the
horoball systems whose `i`-th coordinates are `g i` and `h * g i`, for a Möbius transformation
`h` in the group, give the same neighbourhood. -/
theorem horoballNeighbourhood_eq_of_mem {B' : S.CuspBasis k}
    {g' : Fin k → SpecialLinearGroup (Fin 2) ℂ} (hg : B.IsHoroballSystem g)
    (hg' : B'.IsHoroballSystem g') (i : Fin k) {h : SpecialLinearGroup (Fin 2) ℂ}
    (hh : moebius h ∈ S.Γ) (he : g' i = h * g i) :
    S.horoballNeighbourhood hg' i = S.horoballNeighbourhood hg i := by
  unfold horoballNeighbourhood horoball
  rw [image_image, image_image]
  refine image_congr fun p _ => ?_
  rw [he, mul_smul]
  exact S.proj_apply_of_mem hh _

/-- A point of `H³` projects into the truncation exactly when no element of the group moves it
into one of the open horoballs. -/
theorem proj_mem_truncation_iff (hg : B.IsHoroballSystem g) (p : UpperHalfSpace) :
    S.proj p ∈ S.truncation hg ↔ ∀ i, ∀ γ ∈ S.Γ, γ p ∉ horoball (g i) := by
  simp [truncation, proj_mem_horoballNeighbourhood_iff]

/-- The truncation is closed: the horoball neighbourhoods are open. -/
theorem isClosed_truncation (hg : B.IsHoroballSystem g) : IsClosed (S.truncation hg) :=
  isClosed_compl_iff.2 (isOpen_iUnion (S.isOpen_horoballNeighbourhood hg))

/-- The truncation and the horoball neighbourhoods make up the space. -/
theorem truncation_union_iUnion (hg : B.IsHoroballSystem g) :
    S.truncation hg ∪ ⋃ i, S.horoballNeighbourhood hg i = univ :=
  compl_union_self _

/-- The truncation meets no horoball neighbourhood. -/
theorem disjoint_truncation_horoballNeighbourhood (hg : B.IsHoroballSystem g) (i : Fin k) :
    Disjoint (S.truncation hg) (S.horoballNeighbourhood hg i) :=
  disjoint_left.2 fun _ hx hxi => hx (mem_iUnion.2 ⟨i, hxi⟩)

/-- A manifold without cusps is its own truncation. -/
theorem truncation_eq_univ [IsEmpty (Fin k)] (hg : B.IsHoroballSystem g) :
    S.truncation hg = univ :=
  eq_univ_of_forall fun x hx => (isEmptyElim (mem_iUnion.1 hx).choose : False)

/-! ### Horospherical tori -/

/-- The horospherical torus of a cusp is the image of the plane of height one of the coordinate
of its horoball. -/
theorem horotorus_eq_range (hg : B.IsHoroballSystem g) (i : Fin k) :
    S.horotorus hg i = range fun z : ℂ => S.proj (g i • UpperHalfSpace.mk z 1 one_pos) := by
  ext x
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨p.z, ?_⟩
    have e : UpperHalfSpace.mk p.z 1 one_pos = p := UpperHalfSpace.ext rfl hp.symm
    change S.proj (g i • UpperHalfSpace.mk p.z 1 one_pos) = _
    rw [e]
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨UpperHalfSpace.mk z 1 one_pos, rfl, rfl⟩, rfl⟩

/-- A point of `H³` projects into the horospherical torus of a cusp exactly when an element of
the group moves it onto the horosphere. -/
theorem proj_mem_horotorus_iff (hg : B.IsHoroballSystem g) (i : Fin k) (p : UpperHalfSpace) :
    S.proj p ∈ S.horotorus hg i ↔ ∃ γ ∈ S.Γ, γ p ∈ horosphere (g i) := by
  constructor
  · rintro ⟨q, hq, hqp⟩
    obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_mem.1 hqp.symm
    exact ⟨γ, hγ, hq⟩
  · rintro ⟨γ, hγ, h⟩
    exact ⟨γ p, h, S.proj_apply_of_mem hγ p⟩

/-- The horospherical torus depends only on the orbit of the horosphere under the group: the
horoball systems whose `i`-th coordinates are `g i` and `h * g i`, for a Möbius transformation
`h` in the group, give the same torus. -/
theorem horotorus_eq_of_mem {B' : S.CuspBasis k} {g' : Fin k → SpecialLinearGroup (Fin 2) ℂ}
    (hg : B.IsHoroballSystem g) (hg' : B'.IsHoroballSystem g') (i : Fin k)
    {h : SpecialLinearGroup (Fin 2) ℂ} (hh : moebius h ∈ S.Γ) (he : g' i = h * g i) :
    S.horotorus hg' i = S.horotorus hg i := by
  unfold horotorus
  rw [he, horosphere_mul, image_image]
  exact image_congr fun p _ => S.proj_apply_of_mem hh p

/-! ### Horoball systems -/

/-- Every basis of the cusps has a horoball system: the closed horoballs of height two in the
coordinates of the horoballs of the basis. -/
theorem CuspBasis.exists_isHoroballSystem (B : S.CuspBasis k) :
    ∃ g : Fin k → SpecialLinearGroup (Fin 2) ℂ, B.IsHoroballSystem g := by
  obtain ⟨g, a, b, hab, hm, hl, hsep, K, hK, hcov⟩ := B.isCuspBasis
  exact ⟨fun i => g i * dilationMatrix 2 two_pos,
    S.closed_cusps_mul_dilationMatrix hab hm hl hsep hK hcov (fun _ => 2) fun _ => one_lt_two⟩

/-- Open horoball neighbourhoods of the cusps, as the sources have them, give horoball systems:
let the open horoballs with coordinates `g i` be disjoint and embedded, in that an element of
the group moves a point of the `i`-th open horoball into the `j`-th only if `i = j` and it lies
in the group of the `i`-th cusp, while the closed horoballs may touch, as those of a maximal
horoball neighbourhood do. Then for all heights `c i > 1` the closed horoballs with coordinates
`g i * dilationMatrix (c i)`, which lie in the open ones, form a horoball system. -/
theorem CuspBasis.isHoroballSystem_mul_dilationMatrix_of_horoball (B : S.CuspBasis k)
    {g : Fin k → SpecialLinearGroup (Fin 2) ℂ} {a b : Fin k → ℂ}
    (hab : ∀ i, LinearIndependent ℝ ![a i, b i])
    (hm : ∀ i p, (B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift (a i) p)
    (hl : ∀ i p, (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift (b i) p)
    (hsep : ∀ i j, ∀ γ ∈ S.Γ, (γ '' horoball (g i) ∩ horoball (g j)).Nonempty →
      i = j ∧ γ ∈ Subgroup.closure
        {(B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
          (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)})
    {K : Set UpperHalfSpace} (hK : IsCompact K)
    (hcov : ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K ∪ ⋃ i, horoball (g i))
    (c : Fin k → ℝ) (hc : ∀ i, 1 < c i) :
    B.IsHoroballSystem fun i => g i * dilationMatrix (c i) (one_pos.trans (hc i)) :=
  S.closed_cusps_mul_dilationMatrix hab hm hl hsep hK hcov c hc

/-- The third clause of a horoball system holds of itself: for a basis of the cusps, closed
horoballs on which the meridians and the longitudes act as linearly independent translations,
and which are disjoint and embedded, have a complement with compact image. -/
theorem CuspBasis.isHoroballSystem_iff (B : S.CuspBasis k)
    (g : Fin k → SpecialLinearGroup (Fin 2) ℂ) :
    B.IsHoroballSystem g ↔
      (∀ i, ∃ a b : ℂ, LinearIndependent ℝ ![a, b] ∧
        (∀ p, (B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
          g i • UpperHalfSpace.shift a p) ∧
        ∀ p, (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
          g i • UpperHalfSpace.shift b p) ∧
      ∀ i j, ∀ γ ∈ S.Γ, (γ '' closedHoroball (g i) ∩ closedHoroball (g j)).Nonempty →
        i = j ∧ γ ∈ Subgroup.closure
          {(B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
            (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} :=
  ⟨fun h => ⟨h.1, h.2.1⟩,
    fun h => ⟨h.1, h.2, B.isCuspBasis.exists_isCompact_forall_exists_mem_horoball h.1⟩⟩

namespace CuspBasis.IsHoroballSystem

/-- The elements of the group of a cusp map the closed horoball, the open horoball and the
horosphere of the cusp onto themselves. -/
theorem image_eq_of_mem_closure (hg : B.IsHoroballSystem g) (i : Fin k)
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hγ : γ ∈ Subgroup.closure {(B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
      (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)}) :
    γ '' closedHoroball (g i) = closedHoroball (g i) ∧ γ '' horoball (g i) = horoball (g i) ∧
      γ '' horosphere (g i) = horosphere (g i) := by
  obtain ⟨a, b, -, hm, hl⟩ := hg.1 i
  have h1 : γ '' closedHoroball (g i) = closedHoroball (g i) :=
    image_smul_setOf_t_mem_of_mem_closure hm hl hγ (Ici 1)
  have h2 : γ '' horoball (g i) = horoball (g i) := image_horoball_of_mem_closure hm hl hγ
  refine ⟨h1, h2, ?_⟩
  rw [horosphere_eq_diff, image_sdiff γ.injective, h1, h2]

/-- Each horoball of a horoball system covers a rank two cusp: every element of the group maps
the closed horoball onto itself or off itself, and the elements that preserve it form the group
generated by the meridian and the longitude of the cusp. -/
theorem isCuspHoroball (hg : B.IsHoroballSystem g) (i : Fin k) : S.IsCuspHoroball (g i) := by
  obtain ⟨a, b, hab, hm, hl⟩ := hg.1 i
  have hne : (closedHoroball (g i)).Nonempty :=
    ⟨_, UpperHalfSpace.mk 0 1 one_pos, le_refl (1 : ℝ), rfl⟩
  have hle : Subgroup.closure {(B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
      (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} ≤ S.Γ := by
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact (B.meridian i).2
    · exact (B.longitude i).2
  refine ⟨fun γ hγ => ?_, B.meridian i, B.longitude i, a, b, hm, hl, hab, fun γ =>
    ⟨fun h => (hg.2.1 i i γ h.1 ?_).2, fun hγ => ⟨hle hγ, (hg.image_eq_of_mem_closure i hγ).1⟩⟩⟩
  · by_cases hmeet : (γ '' closedHoroball (g i) ∩ closedHoroball (g i)).Nonempty
    · exact Or.inl (hg.image_eq_of_mem_closure i (hg.2.1 i i γ hγ hmeet).2).1
    · exact Or.inr (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hmeet))
  · rw [h.2, inter_self]
    exact hne

/-- The image of each closed horoball of a horoball system is a cusp neighbourhood. -/
theorem isCuspNeighbourhood (hg : B.IsHoroballSystem g) (i : Fin k) :
    S.IsCuspNeighbourhood (S.proj '' closedHoroball (g i)) :=
  ⟨g i, hg.isCuspHoroball i, rfl⟩

/-- The closed horoballs of different cusps have disjoint images. -/
theorem disjoint_proj_image (hg : B.IsHoroballSystem g) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (S.proj '' closedHoroball (g i)) (S.proj '' closedHoroball (g j)) :=
  S.disjoint_proj_image fun γ hγ hne => hij (hg.2.1 i j γ hγ hne).1

/-- The image of a closed horoball of a horoball system is its quotient by the group of the
cusp: two of its points have the same image exactly when an element of the group generated by
the meridian and the longitude of the cusp maps one to the other. -/
theorem proj_eq_proj_iff (hg : B.IsHoroballSystem g) (i : Fin k) {p q : UpperHalfSpace}
    (hp : p ∈ closedHoroball (g i)) (hq : q ∈ closedHoroball (g i)) :
    S.proj p = S.proj q ↔
      ∃ γ ∈ Subgroup.closure {(B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
        (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)}, γ p = q := by
  constructor
  · intro h
    obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_mem.1 h
    exact ⟨γ, (hg.2.1 i i γ hγ ⟨γ p, ⟨p, hp, rfl⟩, hq⟩).2, rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    have hle : Subgroup.closure {(B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
        (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} ≤ S.Γ := by
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · exact (B.meridian i).2
      · exact (B.longitude i).2
    exact (S.proj_apply_of_mem (hle hγ) p).symm

/-- The lifts of the horoball neighbourhoods of a horoball system form a disjoint collection of
horoballs: two translates of closed horoballs of the system under elements of the group are
equal, and then belong to the same cusp, or disjoint. -/
theorem image_eq_or_disjoint (hg : B.IsHoroballSystem g) {γ γ' : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hγ : γ ∈ S.Γ) (hγ' : γ' ∈ S.Γ) (i j : Fin k) :
    (i = j ∧ γ '' closedHoroball (g i) = γ' '' closedHoroball (g j)) ∨
      Disjoint (γ '' closedHoroball (g i)) (γ' '' closedHoroball (g j)) := by
  by_cases hmeet : (γ '' closedHoroball (g i) ∩ γ' '' closedHoroball (g j)).Nonempty
  · left
    obtain ⟨_, ⟨p, hp, rfl⟩, ⟨q, hq, hqp⟩⟩ := hmeet
    have h3 : (γ'⁻¹ * γ) p = q := by
      change γ'⁻¹ (γ p) = q
      rw [← hqp]
      exact γ'.symm_apply_apply q
    obtain ⟨rfl, hcl⟩ := hg.2.1 i j _ (S.Γ.mul_mem (S.Γ.inv_mem hγ') hγ) ⟨q, ⟨p, hp, h3⟩, hq⟩
    refine ⟨rfl, ?_⟩
    have h4 := (hg.image_eq_of_mem_closure i hcl).1
    conv_rhs => rw [← h4]
    rw [image_image]
    exact image_congr fun x _ => (γ'.apply_symm_apply (γ x)).symm
  · exact Or.inr (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hmeet))

/-- The horoball neighbourhoods of different cusps are disjoint. -/
theorem disjoint_horoballNeighbourhood (hg : B.IsHoroballSystem g) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (S.horoballNeighbourhood hg i) (S.horoballNeighbourhood hg j) :=
  (hg.disjoint_proj_image hij).mono
    (image_mono (image_mono fun (p : UpperHalfSpace) (hp : 1 < p.t) => hp.le))
    (image_mono (image_mono fun (p : UpperHalfSpace) (hp : 1 < p.t) => hp.le))

/-- The truncation, the complement of the open horoball neighbourhoods of all the cusps, is
compact: it is a compact core. -/
theorem isCompact_truncation (hg : B.IsHoroballSystem g) : IsCompact (S.truncation hg) := by
  obtain ⟨-, -, K, hK, hcov⟩ := hg
  exact S.isCompact_compl_iUnion_proj_image (fun i => isOpen_horoball (g i)) hK hcov

/-- The horospherical tori lie in the truncation: the image of the horosphere of a cusp meets
no open horoball neighbourhood. -/
theorem horotorus_subset_truncation (hg : B.IsHoroballSystem g) (i : Fin k) :
    S.horotorus hg i ⊆ S.truncation hg := by
  rintro _ ⟨p, hp, rfl⟩
  rw [proj_mem_truncation_iff]
  intro j γ hγ hmem
  have hp' : p ∈ closedHoroball (g i) := by
    rw [closedHoroball_eq_union]
    exact Or.inr hp
  have hq' : γ p ∈ closedHoroball (g j) := by
    rw [closedHoroball_eq_union]
    exact Or.inl hmem
  obtain ⟨rfl, hcl⟩ := hg.2.1 i j γ hγ ⟨γ p, ⟨p, hp', rfl⟩, hq'⟩
  have h2 := (hg.image_eq_of_mem_closure i hcl).2.2
  have h3 : γ p ∈ horosphere (g i) := h2 ▸ mem_image_of_mem γ hp
  exact disjoint_left.1 (disjoint_horoball_horosphere (g i)) hmem h3

/-- A manifold with a cusp has a nonempty truncation, which is not the whole manifold. -/
theorem truncation_nonempty_and_ne_univ (hg : B.IsHoroballSystem g) (i : Fin k) :
    (S.truncation hg).Nonempty ∧ S.truncation hg ≠ univ :=
  ⟨⟨_, hg.horotorus_subset_truncation i ⟨_, ⟨UpperHalfSpace.mk 0 1 one_pos, rfl, rfl⟩, rfl⟩⟩,
    fun h => disjoint_left.1 (S.disjoint_truncation_horoballNeighbourhood hg i)
      (h ▸ mem_univ (S.proj (g i • UpperHalfSpace.mk 0 2 two_pos)))
      ⟨_, ⟨UpperHalfSpace.mk 0 2 two_pos, one_lt_two (α := ℝ), rfl⟩, rfl⟩⟩

/-- Leaving the cusps outside a set `J` open amounts to deleting the horoball neighbourhoods of
the cusps in `J` alone. -/
theorem truncation_union_biUnion_compl (hg : B.IsHoroballSystem g) (J : Set (Fin k)) :
    S.truncation hg ∪ ⋃ i ∈ Jᶜ, S.horoballNeighbourhood hg i =
      (⋃ i ∈ J, S.horoballNeighbourhood hg i)ᶜ := by
  ext x
  constructor
  · intro hx hxJ
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hxJ
    rcases hx with hx | hx
    · exact hx (mem_iUnion.2 ⟨j, hxj⟩)
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      exact disjoint_left.1 (hg.disjoint_horoballNeighbourhood hne) hxi hxj
  · intro hx
    by_cases hx' : x ∈ ⋃ i, S.horoballNeighbourhood hg i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
      exact Or.inr (mem_iUnion₂.2 ⟨i, fun hiJ => hx (mem_iUnion₂.2 ⟨i, hiJ, hi⟩), hi⟩)
    · exact Or.inl hx'

/-- Smaller horoballs in the same coordinates again form a horoball system. -/
theorem mul_dilationMatrix (hg : B.IsHoroballSystem g) (c : Fin k → ℝ) (hc : ∀ i, 1 ≤ c i) :
    B.IsHoroballSystem fun i => g i * dilationMatrix (c i) (one_pos.trans_le (hc i)) := by
  obtain ⟨h1, h2, K, hK, hcov⟩ := hg
  choose a b hab hm hl using h1
  refine ⟨fun i => ⟨a i / (c i : ℝ), b i / (c i : ℝ),
    linearIndependent_pair_div (hab i) (one_pos.trans_le (hc i)).ne',
    apply_mul_dilationMatrix_smul (hm i) _ _, apply_mul_dilationMatrix_smul (hl i) _ _⟩,
    fun i j γ hγ hne => h2 i j γ hγ (hne.mono (inter_subset_inter (image_mono ?_) ?_)),
    S.exists_isCompact_forall_exists_mem_mul_dilationMatrix hab hm hl hK hcov c _⟩
  · rw [closedHoroball_mul_dilationMatrix]
    exact image_mono fun p (hp : c i ≤ p.t) => (hc i).trans hp
  · rw [closedHoroball_mul_dilationMatrix]
    exact image_mono fun p (hp : c j ≤ p.t) => (hc j).trans hp

/-- Each horoball neighbourhood of a horoball system is the product of a torus and a half-line,
bounded by the horospherical torus: a closed embedding of `S¹ × S¹ × [1, ∞)` into `X` maps onto
the image of the closed horoball, the torus of height one onto the horospherical torus and the
part above height one onto the image of the open horoball. -/
theorem exists_isClosedEmbedding (hg : B.IsHoroballSystem g) (i : Fin k) :
    ∃ E : Circle × Circle × Ici (1 : ℝ) → X, IsClosedEmbedding E ∧
      range E = S.proj '' closedHoroball (g i) ∧
      E '' {q | (q.2.2 : ℝ) = 1} = S.horotorus hg i ∧
      E '' {q | 1 < (q.2.2 : ℝ)} = S.proj '' horoball (g i) := by
  have h1 := hg.1
  choose a b hab hm hl using h1
  obtain ⟨C, -, hlevel, -, -, -⟩ := hg.exists_cuspChart_family hab hm hl ∅ (fun _ => (1, 0))
    (fun i hi => absurd hi (notMem_empty i)) (fun i => absurd i.2 (notMem_empty _))
    (fun i => absurd i.2 (notMem_empty _))
  refine ⟨(C i).E, (C i).isClosedEmbedding, ?_, (S.proj_image_horosphere hlevel i).symm,
    (S.proj_image_horoball hlevel i).symm⟩
  have h := hlevel i univ
  simpa [closedHoroball] using h

/-- The image of each closed horoball of a horoball system is closed. -/
theorem isClosed_proj_image_closedHoroball (hg : B.IsHoroballSystem g) (i : Fin k) :
    IsClosed (S.proj '' closedHoroball (g i)) := by
  obtain ⟨E, hE, hr, -, -⟩ := hg.exists_isClosedEmbedding i
  rw [← hr]
  exact hE.isClosed_range

/-- The frontier of the truncation is the union of the horospherical tori of all the cusps. -/
theorem frontier_truncation (hg : B.IsHoroballSystem g) :
    frontier (S.truncation hg) = ⋃ i, S.horotorus hg i := by
  have hsub : ∀ i, horoball (g i) ⊆ closedHoroball (g i) := fun i =>
    image_mono fun p (hp : 1 < p.t) => hp.le
  have hcl : ∀ i, closure (S.horoballNeighbourhood hg i) = S.proj '' closedHoroball (g i) := by
    intro i
    refine subset_antisymm
      (closure_minimal (image_mono (hsub i)) (hg.isClosed_proj_image_closedHoroball i)) ?_
    have h := image_closure_subset_closure_image (s := horoball (g i)) S.proj_continuous
    have e : closure (horoball (g i)) = closedHoroball (g i) :=
      closure_image_smul_setOf_one_lt_t (g i)
    rwa [e] at h
  unfold truncation
  rw [frontier_compl, frontier,
    (isOpen_iUnion (S.isOpen_horoballNeighbourhood hg)).interior_eq, closure_iUnion_of_finite]
  simp_rw [hcl]
  ext x
  constructor
  · rintro ⟨hx1, hx2⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.1 hx1
    rw [closedHoroball_eq_union, image_union] at hxi
    rcases hxi with hxi | hxi
    · exact absurd (mem_iUnion.2 ⟨i, hxi⟩) hx2
    · exact mem_iUnion.2 ⟨i, hxi⟩
  · intro hx
    obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
    refine ⟨mem_iUnion.2 ⟨i, ?_⟩, hg.horotorus_subset_truncation i hxi⟩
    rw [closedHoroball_eq_union, image_union]
    exact Or.inr hxi

/-- The truncation meets the closed horoball neighbourhood of each cusp exactly in its
horospherical torus. -/
theorem truncation_inter_proj_image_closedHoroball (hg : B.IsHoroballSystem g) (i : Fin k) :
    S.truncation hg ∩ S.proj '' closedHoroball (g i) = S.horotorus hg i := by
  refine subset_antisymm ?_ (subset_inter (hg.horotorus_subset_truncation i) ?_)
  · rintro x ⟨hx, hxi⟩
    rw [closedHoroball_eq_union, image_union] at hxi
    exact hxi.resolve_left fun h => hx (mem_iUnion.2 ⟨i, h⟩)
  · rw [closedHoroball_eq_union, image_union]
    exact subset_union_right

/-- The truncation is a topological 3-manifold with boundary. -/
theorem truncation_isTopologicalManifold (hg : B.IsHoroballSystem g) :
    TopManifold.IsTopologicalManifold 3 (S.truncation hg) := by
  have key := hg.isTopologicalManifold_truncation univ
  have e : S.truncationAt hg univ = S.truncation hg := by simp [truncationAt]
  rwa [e] at key

/-- The boundary of the truncation, as a manifold with boundary, is the union of the
horospherical tori of all the cusps. -/
theorem boundary_truncation_eq_iUnion_horotorus (hg : B.IsHoroballSystem g) :
    TopManifold.boundary 3 (S.truncation hg) =
      ⋃ i, (Subtype.val ⁻¹' S.horotorus hg i : Set (S.truncation hg)) := by
  have key := hg.boundary_truncation univ
  have e : S.truncationAt hg univ = S.truncation hg := by simp [truncationAt]
  rw [e] at key
  simpa [horotorus, iUnion_subtype] using key

/-- Each horospherical torus is a connected component of the boundary of the truncation. -/
theorem exists_horotorus_eq_connectedComponentIn (hg : B.IsHoroballSystem g) (i : Fin k) :
    ∃ x ∈ TopManifold.boundary 3 (S.truncation hg),
      (Subtype.val ⁻¹' S.horotorus hg i : Set (S.truncation hg)) =
        connectedComponentIn (TopManifold.boundary 3 (S.truncation hg)) x := by
  have key := hg.exists_eq_connectedComponentIn_boundary (⟨i, mem_univ i⟩ : (univ : Set (Fin k)))
  have e : S.truncationAt hg univ = S.truncation hg := by simp [truncationAt]
  rw [e] at key
  exact key

/-- With the cusps outside `J` left open, the truncation becomes a manifold whose boundary is
the union of the horospherical tori of the cusps in `J`. -/
theorem boundary_truncation_union_biUnion_compl (hg : B.IsHoroballSystem g) (J : Set (Fin k)) :
    TopManifold.boundary 3 ↥(S.truncation hg ∪ ⋃ i ∈ Jᶜ, S.horoballNeighbourhood hg i) =
      ⋃ i : J, Subtype.val ⁻¹' S.horotorus hg i :=
  hg.boundary_truncation J

/-- With the cusps outside `J` left open, the truncation stays compact exactly when `J` consists
of all the cusps: a cusp that is left open is a closed subset that is not compact. -/
theorem isCompact_truncation_union_biUnion_iff (hg : B.IsHoroballSystem g) (J : Set (Fin k)) :
    IsCompact (S.truncation hg ∪ ⋃ i ∈ Jᶜ, S.horoballNeighbourhood hg i) ↔ J = univ := by
  refine ⟨fun hcpt => ?_, fun h => by simpa [h] using hg.isCompact_truncation⟩
  by_contra hJ
  obtain ⟨i, hi⟩ := (ne_univ_iff_exists_notMem J).1 hJ
  have hsub : S.proj '' closedHoroball (g i) ⊆
      S.truncation hg ∪ ⋃ i ∈ Jᶜ, S.horoballNeighbourhood hg i := by
    rw [closedHoroball_eq_union, image_union]
    exact union_subset (fun x hx => Or.inr (mem_iUnion₂.2 ⟨i, hi, hx⟩))
      fun x hx => Or.inl (hg.horotorus_subset_truncation i hx)
  have hc2 : IsCompact (S.proj '' closedHoroball (g i)) :=
    hcpt.of_isClosed_subset (hg.isClosed_proj_image_closedHoroball i) hsub
  obtain ⟨K', hK', hsubK⟩ := S.exists_isCompact_subset_proj_image hc2
  obtain ⟨a, b, hab, hm, -⟩ := hg.1 i
  have ha : a ≠ 0 := hab.ne_zero 0
  obtain ⟨T, hT, hnot⟩ := S.exists_forall_lt_t_apply_notMem ha hm hK'
  have hT0 : (0 : ℝ) < T + 1 := by linarith
  have hq : g i • UpperHalfSpace.mk 0 (T + 1) hT0 ∈ closedHoroball (g i) :=
    ⟨UpperHalfSpace.mk 0 (T + 1) hT0, (by change (1 : ℝ) ≤ T + 1; linarith), rfl⟩
  obtain ⟨p', hp', hpp⟩ := hsubK ⟨_, hq, rfl⟩
  obtain ⟨γ, hγ, hγq⟩ := S.proj_eq_iff_exists_mem.1 hpp.symm
  exact hnot (UpperHalfSpace.mk 0 (T + 1) hT0) (by change T < T + 1; linarith) γ hγ (hγq ▸ hp')

/-- The closure of the open horoball neighbourhood of a cusp of a horoball system is the image
of the closed horoball. -/
theorem closure_proj_image_horoball (hg : B.IsHoroballSystem g) (i : Fin k) :
    closure (S.proj '' horoball (g i)) = S.proj '' closedHoroball (g i) := by
  have hsub : horoball (g i) ⊆ closedHoroball (g i) := image_mono fun p (hp : 1 < p.t) => hp.le
  refine subset_antisymm
    (closure_minimal (image_mono hsub) (hg.isClosed_proj_image_closedHoroball i)) ?_
  have h := image_closure_subset_closure_image (s := horoball (g i)) S.proj_continuous
  have e : closure (horoball (g i)) = closedHoroball (g i) :=
    closure_image_smul_setOf_one_lt_t (g i)
  rwa [e] at h

/-- The horospherical tori of different cusps of a horoball system are disjoint. -/
theorem disjoint_horotorus (hg : B.IsHoroballSystem g) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (S.horotorus hg i) (S.horotorus hg j) := by
  have hsub : ∀ i, horosphere (g i) ⊆ closedHoroball (g i) := fun i => by
    rw [closedHoroball_eq_union]
    exact subset_union_right
  exact (hg.disjoint_proj_image hij).mono (image_mono (hsub i)) (image_mono (hsub j))

/-- The horospherical torus of a cusp of a horoball system is the quotient of the horosphere by
the lattice of the cusp: if the meridian and the longitude are the translations by `a` and `b`
in the coordinate of the horoball, the points `(z, 1)` and `(z', 1)` of the coordinate have the
same image exactly when `z' - z` is an integer combination of `a` and `b`. -/
theorem proj_smul_mk_eq_iff (hg : B.IsHoroballSystem g) (i : Fin k) {a b : ℂ}
    (hm : ∀ p, (B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift a p)
    (hl : ∀ p, (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift b p) (z z' : ℂ) :
    S.proj (g i • UpperHalfSpace.mk z 1 one_pos) = S.proj (g i • UpperHalfSpace.mk z' 1 one_pos) ↔
      ∃ d : ℤ × ℤ, z' = z + (d.1 * a + d.2 * b) := by
  have hmem : ∀ z : ℂ, g i • UpperHalfSpace.mk z 1 one_pos ∈ closedHoroball (g i) :=
    fun z => ⟨UpperHalfSpace.mk z 1 one_pos, le_refl (1 : ℝ), rfl⟩
  rw [hg.proj_eq_proj_iff i (hmem z) (hmem z')]
  constructor
  · rintro ⟨γ, hγ, h⟩
    obtain ⟨x, y, hxy⟩ := (mem_closure_pair_iff_of_translation hm hl).1 hγ
    rw [hxy] at h
    exact ⟨(x, y), (congrArg UpperHalfSpace.z (MulAction.injective (g i) h)).symm⟩
  · rintro ⟨d, rfl⟩
    have h := Hyperbolic.zpow_mul_zpow_apply_smul hm hl d.1 d.2
    exact ⟨_, (mem_closure_pair_iff_of_translation hm hl).2 ⟨d.1, d.2, h⟩,
      h (UpperHalfSpace.mk z 1 one_pos)⟩

/-- The horoballs of two horoball systems for the same basis of the cusps are concentric: the
`i`-th closed horoball of the second is the set of the points of height at least some `c > 0`
in the coordinate of the `i`-th horoball of the first. Both are centred at the fixed point of
the meridian of the cusp. -/
theorem exists_closedHoroball_eq (hg : B.IsHoroballSystem g)
    {g' : Fin k → SpecialLinearGroup (Fin 2) ℂ} (hg' : B.IsHoroballSystem g') (i : Fin k) :
    ∃ c : ℝ, 0 < c ∧
      closedHoroball (g' i) = (fun p : UpperHalfSpace => g i • p) '' {p | c ≤ p.t} := by
  obtain ⟨a, b, hab, hm, -⟩ := hg.1 i
  obtain ⟨a', b', hab', hm', -⟩ := hg'.1 i
  have ha' : a' ≠ 0 := hab'.ne_zero 0
  have hsm : ∀ p : UpperHalfSpace, g' i • p = g i • (((g i)⁻¹ * g' i) • p) := fun p => by
    rw [mul_smul, smul_inv_smul]
  have key : ∀ p : UpperHalfSpace, translation a (((g i)⁻¹ * g' i) • p) =
      ((g i)⁻¹ * g' i) • UpperHalfSpace.mk (p.z + a') p.t p.t_pos := by
    intro p
    have h1 := hm' p
    rw [hsm, hm, hsm (UpperHalfSpace.shift a' p)] at h1
    exact smul_left_cancel (g i) h1
  have hc := lower_left_eq_zero_of_translation_smul ha' key
  have hd := diag_mul_eq_one_of_lower_left_eq_zero _ hc
  refine ⟨Complex.normSq (((g i)⁻¹ * g' i) 0 0), Complex.normSq_pos.2 fun h0 => ?_, ?_⟩
  · rw [h0, zero_mul] at hd
    exact zero_ne_one hd
  · unfold closedHoroball
    rw [← image_smul_setOf_one_le_t _ hc, image_image]
    exact image_congr fun p _ => hsm p

/-- The horoballs of a horoball system are in the order of the cusps of the basis: no other
ordering of them is a horoball system for the same basis. -/
theorem eq_one_of_comp (hg : B.IsHoroballSystem g) (σ : Equiv.Perm (Fin k))
    (hσ : B.IsHoroballSystem (g ∘ σ)) : σ = 1 := by
  refine Equiv.ext fun i => ?_
  obtain ⟨c, hc, h⟩ := hg.exists_closedHoroball_eq hσ i
  have h1 : g i • UpperHalfSpace.mk 0 (max 1 c) (lt_max_of_lt_left one_pos) ∈
      closedHoroball (g i) := ⟨_, le_max_left (1 : ℝ) c, rfl⟩
  have h2 : g i • UpperHalfSpace.mk 0 (max 1 c) (lt_max_of_lt_left one_pos) ∈
      closedHoroball (g (σ i)) := by
    change _ ∈ closedHoroball ((g ∘ σ) i)
    rw [h]
    exact ⟨_, le_max_right (1 : ℝ) c, rfl⟩
  exact ((hg.2.1 i (σ i) 1 (Subgroup.one_mem _) ⟨_, ⟨_, h1, rfl⟩, h2⟩).1).symm

/-- Smaller horoballs give smaller neighbourhoods. -/
theorem horoballNeighbourhood_mul_dilationMatrix_subset (hg : B.IsHoroballSystem g)
    (c : Fin k → ℝ) (hc : ∀ i, 1 ≤ c i) (i : Fin k) :
    S.horoballNeighbourhood (hg.mul_dilationMatrix c hc) i ⊆ S.horoballNeighbourhood hg i := by
  refine image_mono ?_
  rw [horoball_mul_dilationMatrix]
  exact image_mono fun p (hp : c i < p.t) => lt_of_le_of_lt (hc i) hp

/-- Truncating along smaller horoballs gives a larger set. -/
theorem truncation_subset_truncation_mul_dilationMatrix (hg : B.IsHoroballSystem g)
    (c : Fin k → ℝ) (hc : ∀ i, 1 ≤ c i) :
    S.truncation hg ⊆ S.truncation (hg.mul_dilationMatrix c hc) :=
  compl_subset_compl.2 (iUnion_mono (hg.horoballNeighbourhood_mul_dilationMatrix_subset c hc))

/-- The horospherical torus of the concentric horoball of height `c i` is the image of the plane
of this height of the coordinate `g i`. -/
theorem horotorus_mul_dilationMatrix (hg : B.IsHoroballSystem g) (c : Fin k → ℝ)
    (hc : ∀ i, 1 ≤ c i) (i : Fin k) :
    S.horotorus (hg.mul_dilationMatrix c hc) i =
      S.proj '' ((fun p : UpperHalfSpace => g i • p) '' {p | p.t = c i}) := by
  unfold horotorus
  rw [horosphere_mul, horosphere_dilationMatrix]

/-- The horospherical torus of a cusp is a torus: it is homeomorphic to `S¹ × S¹`. -/
theorem nonempty_homeomorph_horotorus (hg : B.IsHoroballSystem g) (i : Fin k) :
    Nonempty (S.horotorus hg i ≃ₜ Circle × Circle) :=
  S.nonempty_homeomorph_torus_of_isCuspHoroball (hg.isCuspHoroball i)

/-- The horospherical torus of a cusp is closed and embedded: the image of a closed embedding of
`S¹ × S¹` into `X`. -/
theorem exists_isClosedEmbedding_horotorus (hg : B.IsHoroballSystem g) (i : Fin k) :
    ∃ e : Circle × Circle → X, IsClosedEmbedding e ∧ range e = S.horotorus hg i :=
  S.exists_isClosedEmbedding_torus_of_isCuspHoroball (hg.isCuspHoroball i)

/-- The horospherical torus of a cusp bounds the horoball neighbourhood: it is the topological
boundary of the image of the open horoball. -/
theorem frontier_proj_image_horoball (hg : B.IsHoroballSystem g) (i : Fin k) :
    frontier (S.proj '' horoball (g i)) = S.horotorus hg i :=
  S.frontier_proj_image_horoball_of_isCuspHoroball (hg.isCuspHoroball i)

/-- The horospherical torus of a cusp is the image of the closed horoball without the image of
the open horoball. -/
theorem horotorus_eq_diff (hg : B.IsHoroballSystem g) (i : Fin k) :
    S.horotorus hg i = S.proj '' closedHoroball (g i) \ S.proj '' horoball (g i) :=
  (S.proj_image_closedHoroball_diff_of_isCuspHoroball (hg.isCuspHoroball i)).symm

/-- The horospherical torus of a cusp is compact. -/
theorem isCompact_horotorus (hg : B.IsHoroballSystem g) (i : Fin k) :
    IsCompact (S.horotorus hg i) :=
  S.isCompact_proj_image_horosphere_of_isCuspHoroball (hg.isCuspHoroball i)

/-- The horospherical torus is the orbit space of the horosphere under the group of the cusp
generated by the meridian and the longitude: the projection induces a homeomorphism onto it from
the quotient of the horosphere by this group. -/
theorem exists_homeomorph_quotient_horotorus (hg : B.IsHoroballSystem g) (i : Fin k) :
    ∃ e : Quot (fun p q : horosphere (g i) =>
        ∃ γ ∈ Subgroup.closure {(B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
          (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)}, γ p = q) ≃ₜ S.horotorus hg i,
      ∀ p, (e (Quot.mk _ p) : X) = S.proj p := by
  have := S.metrizableSpace
  set G := Subgroup.closure {(B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
    (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)}
  set R : horosphere (g i) → horosphere (g i) → Prop := fun p q => ∃ γ ∈ G, γ p = q
  have hsub : horosphere (g i) ⊆ closedHoroball (g i) := by
    rw [closedHoroball_eq_union]
    exact subset_union_right
  have hiff : ∀ p q : horosphere (g i), S.proj p = S.proj q ↔ R p q := fun p q =>
    hg.proj_eq_proj_iff i (hsub p.2) (hsub q.2)
  let f : horosphere (g i) → S.horotorus hg i := fun p => ⟨S.proj p, p, p.2, rfl⟩
  let F : Quot R → S.horotorus hg i := Quot.lift f fun p q h => Subtype.ext ((hiff p q).2 h)
  have hFc : Continuous F := continuous_quot_lift _
    ((S.proj_continuous.comp continuous_subtype_val).subtype_mk _)
  have hbij : Function.Bijective F := by
    refine ⟨?_, ?_⟩
    · rintro ⟨p⟩ ⟨q⟩ h
      exact Quot.sound ((hiff p q).1 (congrArg Subtype.val h))
    · rintro ⟨_, p, hp, rfl⟩
      exact ⟨Quot.mk _ ⟨p, hp⟩, rfl⟩
  obtain ⟨a, b, hab, hm, hl⟩ := hg.1 i
  let φ : ℝ × ℝ → horosphere (g i) := fun v =>
    ⟨g i • UpperHalfSpace.mk (v.1 * a + v.2 * b) 1 one_pos, _, rfl, rfl⟩
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk ((continuous_const_smul (g i)).comp ?_) _
    exact Continuous.subtype_mk (by fun_prop) _
  have : CompactSpace (Quot R) := by
    refine ⟨?_⟩
    convert (isCompact_Icc.prod isCompact_Icc).image (continuous_quot_mk.comp hφ)
      (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    refine (eq_univ_of_forall fun x => ?_).symm
    induction x using Quot.ind with
    | mk p =>
      obtain ⟨p', hp', hpp⟩ := p.2
      have hspan := hab.span_eq_top_of_card_eq_finrank' (by simp [Complex.finrank_real_complex])
      have hz : p'.z ∈ Submodule.span ℝ (range ![a, b]) := hspan ▸ Submodule.mem_top
      obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1
        (by simpa [Matrix.range_cons, Matrix.range_empty, Set.pair_comm] using hz :
          p'.z ∈ Submodule.span ℝ {a, b})
      refine ⟨(Int.fract x, Int.fract y), ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩,
        Int.fract_nonneg y, (Int.fract_lt_one y).le⟩, Quot.sound ((hiff _ _).1 ?_)⟩
      have e : UpperHalfSpace.mk p'.z 1 one_pos = p' := UpperHalfSpace.ext rfl hp'.symm
      rw [← hpp, ← e]
      refine (hg.proj_smul_mk_eq_iff i hm hl _ _).2 ⟨(⌊x⌋, ⌊y⌋), ?_⟩
      rw [← hxy, Complex.real_smul, Complex.real_smul]
      simp only [Int.fract]
      push_cast
      ring
  exact ⟨hFc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hbij), fun p => rfl⟩

/-- Inside the closed horoball of a cusp, the horospherical torus is the level of height one. -/
theorem proj_smul_mem_horotorus_iff (hg : B.IsHoroballSystem g) (i : Fin k) {p : UpperHalfSpace}
    (hp : 1 ≤ p.t) : S.proj (g i • p) ∈ S.horotorus hg i ↔ p.t = 1 := by
  rw [hg.horotorus_eq_diff i]
  constructor
  · rintro ⟨-, h⟩
    by_contra hne
    exact h ⟨_, ⟨p, lt_of_le_of_ne hp (Ne.symm hne), rfl⟩, rfl⟩
  · intro h1
    rw [← hg.horotorus_eq_diff i]
    exact ⟨_, ⟨p, h1, rfl⟩, rfl⟩

/-- Inside the closed horoball of a cusp, the horoball neighbourhood consists of the points of
height greater than one. -/
theorem proj_smul_mem_horoballNeighbourhood_iff (hg : B.IsHoroballSystem g) (i : Fin k)
    {p : UpperHalfSpace} (hp : 1 ≤ p.t) :
    S.proj (g i • p) ∈ S.horoballNeighbourhood hg i ↔ 1 < p.t := by
  refine ⟨fun h => lt_of_le_of_ne hp fun hne => ?_, fun h => ⟨_, ⟨p, h, rfl⟩, rfl⟩⟩
  exact disjoint_left.1 (S.disjoint_truncation_horoballNeighbourhood hg i)
    (hg.horotorus_subset_truncation i ((hg.proj_smul_mem_horotorus_iff i hp).2 hne.symm)) h

/-- Inside the closed horoball of each cusp, the truncation consists of the points of height
one. -/
theorem proj_smul_mem_truncation_iff (hg : B.IsHoroballSystem g) (i : Fin k)
    {p : UpperHalfSpace} (hp : 1 ≤ p.t) :
    S.proj (g i • p) ∈ S.truncation hg ↔ p.t = 1 := by
  rw [← hg.proj_smul_mem_horotorus_iff i hp, ← hg.truncation_inter_proj_image_closedHoroball i]
  exact ⟨fun h => ⟨h, _, ⟨p, hp, rfl⟩, rfl⟩, fun h => h.1⟩

end CuspBasis.IsHoroballSystem

/-! ### The congruence subgroup of the Picard group -/

/-- For the horoballs of height two about the six cusps of the congruence subgroup of level
`2 + i` of the Picard group, a point `(z, t)` with `t ≥ 2` above the cusp at infinity lies on its
horospherical torus exactly when `t = 2`. -/
theorem proj_mem_horotorus_picardModel_iff (B : picardModel.CuspBasis 6)
    (hg : B.IsHoroballSystem fun i => Picard.cuspCoord i * dilationMatrix 2 two_pos)
    {p : UpperHalfSpace} (hp : 2 ≤ p.t) :
    picardModel.proj p ∈ picardModel.horotorus hg 0 ↔ p.t = 2 := by
  have hc : Picard.cuspCoord 0 = 1 := by simp [Picard.cuspCoord, Picard.cuspRep]
  have h := dilationMatrix_smul_t 2 two_pos ((dilationMatrix 2 two_pos)⁻¹ • p)
  rw [smul_inv_smul] at h
  have h1 : 1 ≤ ((dilationMatrix 2 two_pos)⁻¹ • p).t := by linarith
  have h2 := hg.proj_smul_mem_horotorus_iff 0 h1
  simp only [hc, one_mul, smul_inv_smul] at h2
  rw [h2, h]
  constructor <;> intro h3 <;> linarith

/-- For the horoballs of height two about the six cusps of the congruence subgroup of level
`2 + i` of the Picard group, a point `(z, t)` with `t ≥ 2` above the cusp at infinity lies in the
horoball neighbourhood of this cusp exactly when `t > 2`, and in the truncation exactly when
`t = 2`. -/
theorem proj_mem_truncation_picardModel_iff (B : picardModel.CuspBasis 6)
    (hg : B.IsHoroballSystem fun i => Picard.cuspCoord i * dilationMatrix 2 two_pos)
    {p : UpperHalfSpace} (hp : 2 ≤ p.t) :
    (picardModel.proj p ∈ picardModel.horoballNeighbourhood hg 0 ↔ 2 < p.t) ∧
      (picardModel.proj p ∈ picardModel.truncation hg ↔ p.t = 2) := by
  have hc : Picard.cuspCoord 0 = 1 := by simp [Picard.cuspCoord, Picard.cuspRep]
  have h := dilationMatrix_smul_t 2 two_pos ((dilationMatrix 2 two_pos)⁻¹ • p)
  rw [smul_inv_smul] at h
  have h1 : 1 ≤ ((dilationMatrix 2 two_pos)⁻¹ • p).t := by linarith
  have h2 := hg.proj_smul_mem_horoballNeighbourhood_iff 0 h1
  have h3 := hg.proj_smul_mem_truncation_iff 0 h1
  simp only [hc, one_mul, smul_inv_smul] at h2 h3
  rw [h2, h3, h]
  constructor <;> constructor <;> intro h4 <;> linarith

/-- The orbit space of the congruence subgroup of level `2 + i` of the Picard group has a basis
of its six cusps for which the closed horoballs of height two about the six cusp points form a
horoball system. -/
theorem exists_isHoroballSystem_picardModel :
    ∃ B : picardModel.CuspBasis 6,
      B.IsHoroballSystem fun i => Picard.cuspCoord i * dilationMatrix 2 two_pos :=
  ⟨⟨Picard.isomMeridian, Picard.isomLongitude, Picard.exists_cusp_data⟩,
    Picard.closed_cusp_data⟩

/-- The closed horoballs of height one about the six cusp points of the congruence subgroup of
level `2 + i` of the Picard group do not form a horoball system, though the open ones are
disjoint and embedded: the closed horoballs about the point at infinity and about `0` touch at
the point `(0, 1)`. -/
theorem not_isHoroballSystem_cuspCoord (B : picardModel.CuspBasis 6) :
    ¬ B.IsHoroballSystem Picard.cuspCoord := fun hg =>
  absurd (hg.2.1 0 1 1 (Subgroup.one_mem _) ⟨UpperHalfSpace.mk 0 1 one_pos,
    ⟨UpperHalfSpace.mk 0 1 one_pos, Picard.mk_zero_one_mem_closedHoroball_zero, rfl⟩,
    Picard.mk_zero_one_mem_closedHoroball_one⟩).1 (by decide)

/-- The horoballs of height one about the six cusp points of the congruence subgroup of level
`2 + i` of the Picard group, whose closures touch, are a maximal horoball neighbourhood of the
cusps, the limit of horoball systems: for every height `c > 1` the closed horoballs of height
`c` about the six cusp points form a horoball system. -/
theorem isHoroballSystem_picardModel_of_one_lt {c : ℝ} (hc : 1 < c) :
    (⟨Picard.isomMeridian, Picard.isomLongitude, Picard.exists_cusp_data⟩ :
      picardModel.CuspBasis 6).IsHoroballSystem
        fun i => Picard.cuspCoord i * dilationMatrix c (one_pos.trans hc) := by
  obtain ⟨K, hK, hcov⟩ := Picard.exists_isCompact_forall_exists_mem_isomGamma
  exact picardModel.closed_cusps_mul_dilationMatrix (g := Picard.cuspCoord)
    (a := fun _ => 2 + Complex.I) (b := fun _ => -1 + 2 * Complex.I)
    (m := Picard.isomMeridian) (l := Picard.isomLongitude)
    (fun _ => Picard.linearIndependent_cusp) Picard.isomMeridian_apply
    Picard.isomLongitude_apply
    (fun _ _ _ hγ h => Picard.eq_and_mem_closure_of_image_inter hγ h) hK hcov (fun _ => c)
    fun _ => hc

/-! ### Slopes -/

namespace CuspBasis

/-- The slope `(1, 0)` is the meridian. -/
theorem slope_one_zero (B : S.CuspBasis k) (i : Fin k) : B.slope i (1, 0) = B.meridian i := by
  simp [slope]

/-- The slope `(0, 1)` is the longitude. -/
theorem slope_zero_one (B : S.CuspBasis k) (i : Fin k) : B.slope i (0, 1) = B.longitude i := by
  simp [slope]

/-- The slope `(0, 0)` is the trivial class. -/
theorem slope_zero (B : S.CuspBasis k) (i : Fin k) : B.slope i 0 = 1 := by
  simp [slope]

/-- In a coordinate in which the meridian and the longitude of a cusp are the translations by
`a` and `b`, the slope `(p, q)` is the translation by `p a + q b`. -/
theorem slope_apply_smul (B : S.CuspBasis k) (i : Fin k) {g₀ : SpecialLinearGroup (Fin 2) ℂ}
    {a b : ℂ}
    (hm : ∀ p, (B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g₀ • p) =
      g₀ • UpperHalfSpace.shift a p)
    (hl : ∀ p, (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g₀ • p) =
      g₀ • UpperHalfSpace.shift b p) (d : ℤ × ℤ) (p : UpperHalfSpace) :
    (B.slope i d : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g₀ • p) =
      g₀ • UpperHalfSpace.shift (d.1 * a + d.2 * b) p :=
  B.zpow_mul_zpow_apply_smul i hm hl d p

/-- Slopes add, and the group of a cusp is abelian: the slope `(p + p', q + q')` is the product
of the slopes `(p, q)` and `(p', q')`, in either order. -/
theorem slope_add (B : S.CuspBasis k) (i : Fin k) (d d' : ℤ × ℤ) :
    B.slope i (d + d') = B.slope i d * B.slope i d' :=
  B.zpow_mul_zpow_add i d d'

/-- The slopes of a cusp commute. -/
theorem slope_mul_comm (B : S.CuspBasis k) (i : Fin k) (d d' : ℤ × ℤ) :
    B.slope i d * B.slope i d' = B.slope i d' * B.slope i d := by
  rw [← slope_add, ← slope_add, add_comm]

/-- The slope `(-p, -q)` is the inverse of the slope `(p, q)`. -/
theorem slope_neg (B : S.CuspBasis k) (i : Fin k) (d : ℤ × ℤ) :
    B.slope i (-d) = (B.slope i d)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← slope_add, neg_add_cancel, slope_zero]

/-- The slope `(n p, n q)` is the `n`-th power of the slope `(p, q)`. -/
theorem slope_zsmul (B : S.CuspBasis k) (i : Fin k) (n : ℤ) (d : ℤ × ℤ) :
    B.slope i (n • d) = B.slope i d ^ n :=
  B.zpow_mul_zpow_zsmul i d n

/-- Different pairs give different slopes: the meridian and the longitude are a basis of the
group of the cusp. -/
theorem slope_injective (B : S.CuspBasis k) (i : Fin k) : Function.Injective (B.slope i) :=
  B.zpow_mul_zpow_injective i

/-- The slopes of a cusp are the elements of the group of the cusp, the group generated by its
meridian and longitude. -/
theorem mem_closure_iff_exists_slope (B : S.CuspBasis k) (i : Fin k)
    (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    γ ∈ Subgroup.closure {(B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
      (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} ↔
      ∃ d : ℤ × ℤ, (B.slope i d : UpperHalfSpace ≃ᵢ UpperHalfSpace) = γ :=
  B.mem_closure_pair_iff i γ

/-- A slope other than `(0, 0)` fixes no point of hyperbolic 3-space: it is a parabolic
isometry. -/
theorem slope_apply_ne (B : S.CuspBasis k) (i : Fin k) {d : ℤ × ℤ} (hd : d ≠ 0)
    (p : UpperHalfSpace) : (B.slope i d : UpperHalfSpace ≃ᵢ UpperHalfSpace) p ≠ p :=
  B.zpow_mul_zpow_apply_ne i hd p

/-- Two slopes `(p, q)` and `(r, s)` generate the group of the cusp, and so form another basis
of it, exactly when `p s - q r` is `1` or `-1`. -/
theorem closure_pair_slope_eq_iff (B : S.CuspBasis k) (i : Fin k) (d d' : ℤ × ℤ) :
    Subgroup.closure {(B.slope i d : UpperHalfSpace ≃ᵢ UpperHalfSpace),
        (B.slope i d' : UpperHalfSpace ≃ᵢ UpperHalfSpace)} =
      Subgroup.closure {(B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
        (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} ↔
      d.1 * d'.2 - d.2 * d'.1 = 1 ∨ d.1 * d'.2 - d.2 * d'.1 = -1 :=
  B.closure_pair_zpow_mul_zpow_eq_iff i d d'

end CuspBasis

/-- In the congruence subgroup of level `2 + i` of the Picard group, with the basis of its six
cusps, the slope `(x, y)` of the `i`-th cusp is the translation by `x (2 + i) + y (-1 + 2 i)`
in the coordinate of the cusp. -/
theorem slope_picardModel (i : Fin 6) (d : ℤ × ℤ) (p : UpperHalfSpace) :
    ((⟨Picard.isomMeridian, Picard.isomLongitude, Picard.exists_cusp_data⟩ :
        picardModel.CuspBasis 6).slope i d : UpperHalfSpace ≃ᵢ UpperHalfSpace)
        (Picard.cuspCoord i • p) =
      Picard.cuspCoord i •
        UpperHalfSpace.shift (d.1 * (2 + Complex.I) + d.2 * (-1 + 2 * Complex.I)) p :=
  Picard.zpow_mul_zpow_apply_smul i d.1 d.2 p

/-! ### Slope geodesics -/

namespace IsSlopeGeodesic

variable {g₀ : SpecialLinearGroup (Fin 2) ℂ} {γ : S.Γ} {c : Circle → X}

/-- A slope geodesic is a continuous closed curve. -/
theorem continuous (h : S.IsSlopeGeodesic g₀ γ c) : Continuous c := by
  obtain ⟨z₀, w, -, -, hc⟩ := h
  exact SlopeGeodesic.continuous hc

/-- A slope geodesic lies in the image of the horosphere. -/
theorem apply_mem_proj_image_horosphere (h : S.IsSlopeGeodesic g₀ γ c) (u : Circle) :
    c u ∈ S.proj '' horosphere g₀ := by
  obtain ⟨z₀, w, -, -, hc⟩ := h
  exact SlopeGeodesic.apply_mem hc u

/-- The class of a slope geodesic is not trivial. -/
theorem ne_one (h : S.IsSlopeGeodesic g₀ γ c) : γ ≠ 1 := by
  obtain ⟨z₀, w, hw, hγ, -⟩ := h
  rintro rfl
  have h1 := hγ (UpperHalfSpace.mk 0 1 one_pos)
  have h2 := congrArg UpperHalfSpace.z (MulAction.injective g₀ h1)
  exact hw (by simpa [UpperHalfSpace.shift] using h2.symm)

/-- A slope geodesic is not a constant curve. -/
theorem exists_ne (h : S.IsSlopeGeodesic g₀ γ c) (x : X) : ∃ u, c u ≠ x := by
  obtain ⟨z₀, w, hw, -, hc⟩ := h
  exact SlopeGeodesic.ne_const hw hc x

/-- The length of a slope geodesic: if the class `γ` is the translation by `w` in the coordinate
of a horoball that covers a cusp, a slope geodesic in the class `γ` has slope length `‖w‖` on
the boundary of the cusp neighbourhood. -/
theorem isCurveLength (hg : S.IsCuspHoroball g₀) (h : S.IsSlopeGeodesic g₀ γ c) {w : ℂ}
    (hw : ∀ p, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g₀ • p) = g₀ • UpperHalfSpace.shift w p) :
    S.IsCurveLength (S.proj '' closedHoroball g₀) id c ‖w‖ := by
  obtain ⟨z₀, w', hw', hγ, hc⟩ := h
  obtain rfl : w' = w := shift_vector_unique hγ hw
  exact SlopeGeodesic.isCurveLength hg γ.2 hγ hw' hc

/-- The class of a slope geodesic is the class of the curve in the group of covering
transformations: if a curve of `H³` lifts a slope geodesic in the class `γ`, and an element
`γ'` of the group moves it forward by one turn of the circle, then `γ'` is conjugate to `γ` in
the group. -/
theorem exists_mem_mul_eq_mul (h : S.IsSlopeGeodesic g₀ γ c) {ρ : ℝ → UpperHalfSpace}
    (hρ : _root_.Continuous ρ) {γ' : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ' : γ' ∈ S.Γ)
    (hργ' : ∀ s, ρ (s + 1) = γ' (ρ s))
    (hlift : ∀ s : ℝ, S.proj (ρ s) = c (Circle.exp (2 * Real.pi * s))) :
    ∃ δ ∈ S.Γ, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) * δ = δ * γ' := by
  obtain ⟨z₀, w, -, hγ, hc⟩ := h
  exact S.exists_mem_mul_eq_mul_of_proj_eq (SlopeGeodesic.continuous_line g₀ z₀ w) hρ γ.2 hγ'
    (fun s => smul_horizontalLine_add_one hγ z₀ s) hργ' fun s => by rw [← hc, hlift]

/-- Turning the circle turns a slope geodesic into a slope geodesic of the same class, through
another base point. -/
theorem comp_mul_left (h : S.IsSlopeGeodesic g₀ γ c) (v : Circle) :
    S.IsSlopeGeodesic g₀ γ fun u => c (v * u) := by
  obtain ⟨z₀, w, hw, hγ, hc⟩ := h
  obtain ⟨r, rfl⟩ := SlopeGeodesic.exists_eq_exp v
  exact ⟨z₀ + r * w, w, hw, hγ, fun s => SlopeGeodesic.rotate hc r s⟩

/-- Running `n` times around a slope geodesic in the class `γ` gives a slope geodesic in the
class `γ ^ n`: the closed geodesic of a multiple of a slope covers that of the slope. -/
theorem comp_zpow (h : S.IsSlopeGeodesic g₀ γ c) {n : ℤ} (hn : n ≠ 0) :
    S.IsSlopeGeodesic g₀ (γ ^ n) fun u => c (u ^ n) := by
  obtain ⟨z₀, w, hw, hγ, hc⟩ := h
  refine ⟨z₀, n * w, mul_ne_zero (Int.cast_ne_zero.2 hn) hw, fun p => ?_, fun s => ?_⟩
  · have h := Hyperbolic.zpow_mul_zpow_apply_smul hγ hγ n 0 p
    rw [zpow_zero, mul_one] at h
    rw [Subgroup.coe_zpow, h]
    congr 2
    push_cast
    ring
  · have e : Circle.exp (2 * Real.pi * s) ^ n = Circle.exp (2 * Real.pi * ((n : ℝ) * s)) := by
      rw [← Circle.exp_intCast_mul]
      congr 1
      ring
    change c (Circle.exp (2 * Real.pi * s) ^ n) = _
    rw [e, hc]
    congr 3
    push_cast
    ring

end IsSlopeGeodesic

/-- Slope geodesics exist through every point of the horosphere: if an element `γ` of the group
is the translation by `w ≠ 0` in the coordinate `g₀`, then for each `z₀` there is a slope
geodesic in the class `γ` that starts at the image of the point `(z₀, 1)` of the coordinate. -/
theorem exists_isSlopeGeodesic (S : CompleteStructure X) {g₀ : SpecialLinearGroup (Fin 2) ℂ}
    (γ : S.Γ) {w : ℂ} (hw : w ≠ 0)
    (hγ : ∀ p, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g₀ • p) = g₀ • UpperHalfSpace.shift w p)
    (z₀ : ℂ) :
    ∃ c : Circle → X, S.IsSlopeGeodesic g₀ γ c ∧
      c 1 = S.proj (g₀ • UpperHalfSpace.mk z₀ 1 one_pos) := by
  obtain ⟨c, hc, -⟩ := SlopeGeodesic.existsUnique γ.2 hγ z₀
  refine ⟨c, ⟨z₀, w, hw, hγ, hc⟩, ?_⟩
  have h := hc 0
  simpa using h

/-- In the model of a rank two cusp, a closed curve through a point of height two is not a
slope geodesic of the horosphere of height one. -/
theorem not_isSlopeGeodesic_cuspModel (w₁ w₂ : ℂ) (h : LinearIndependent ℝ ![w₁, w₂])
    (γ : (cuspModel w₁ w₂ h).Γ)
    {c : Circle → MulAction.orbitRel.Quotient
      (Subgroup.closure {translation w₁, translation w₂}) UpperHalfSpace}
    (hc : c 1 = (cuspModel w₁ w₂ h).proj (UpperHalfSpace.mk 0 2 two_pos)) :
    ¬ (cuspModel w₁ w₂ h).IsSlopeGeodesic 1 γ c := by
  intro hs
  have hΓ : ∀ γ ∈ (cuspModel w₁ w₂ h).Γ, ∀ q : UpperHalfSpace, (γ q).t = q.t := by
    intro γ hγ q
    obtain ⟨m, n, hmn⟩ := mem_closure_pair_translation_iff.1 hγ
    rw [hmn]
    rfl
  have h1 : c 1 ∈ (cuspModel w₁ w₂ h).proj '' horosphere 1 := hs.apply_mem_proj_image_horosphere 1
  rw [hc, horosphere_one] at h1
  have h2 := ((cuspModel w₁ w₂ h).proj_mem_image_setOf_t_mem_iff hΓ {1} _).1 h1
  have h3 : (2 : ℝ) = 1 := h2
  norm_num at h3

namespace CuspBasis.IsHoroballSystem

variable {c : Circle → X}

/-- The slope geodesics of a horoball system lie in the truncation. -/
theorem isSlopeGeodesic_apply_mem_truncation (hg : B.IsHoroballSystem g)
    {i : Fin k} {γ : S.Γ} (h : S.IsSlopeGeodesic (g i) γ c) (u : Circle) :
    c u ∈ S.truncation hg :=
  hg.horotorus_subset_truncation i (h.apply_mem_proj_image_horosphere u)

/-- A slope geodesic of a cusp of a horoball system lies on the horospherical torus of the
cusp. -/
theorem isSlopeGeodesic_apply_mem_horotorus (hg : B.IsHoroballSystem g) {i : Fin k} {γ : S.Γ}
    (h : S.IsSlopeGeodesic (g i) γ c) (u : Circle) : c u ∈ S.horotorus hg i :=
  h.apply_mem_proj_image_horosphere u

/-- Each slope other than `(0, 0)` of a cusp of a horoball system has slope geodesics, through
every point of the horosphere. -/
theorem exists_isSlopeGeodesic_slope (hg : B.IsHoroballSystem g) (i : Fin k) {d : ℤ × ℤ}
    (hd : d ≠ 0) (z₀ : ℂ) :
    ∃ c : Circle → X, S.IsSlopeGeodesic (g i) (B.slope i d) c ∧
      c 1 = S.proj (g i • UpperHalfSpace.mk z₀ 1 one_pos) := by
  obtain ⟨a, b, hab, hm, hl⟩ := hg.1 i
  have hd' : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hd (Prod.ext hcon.1 hcon.2)
  exact S.exists_isSlopeGeodesic _ (int_combination_ne_zero hab hd')
    (B.slope_apply_smul i hm hl d) z₀

/-- The slope geodesic of the slope `(p, q)` of a cusp of a horoball system is a simple closed
curve exactly when `p` and `q` are coprime, that is, when the class is primitive. -/
theorem injective_iff_isCoprime (hg : B.IsHoroballSystem g) (i : Fin k) (d : ℤ × ℤ)
    (h : S.IsSlopeGeodesic (g i) (B.slope i d) c) :
    Function.Injective c ↔ IsCoprime d.1 d.2 := by
  obtain ⟨z₀, w, hw, hγ, hc⟩ := h
  obtain ⟨a, b, hli, hm, hl⟩ := hg.1 i
  exact SlopeGeodesic.injective_iff_isCoprime_of_zpow_mul_zpow hli hm hl (B.meridian i).2
    (B.longitude i).2 (fun γ hγΓ hne => (hg.2.1 i i γ hγΓ hne).2) hγ hc

/-- The length of a slope: if the meridian and the longitude of a cusp of a horoball system are
the translations by `a` and `b` in the coordinate of its horoball, a slope geodesic of the slope
`(p, q)` has slope length `‖p a + q b‖` on the boundary of the horoball neighbourhood. -/
theorem isCurveLength_slope (hg : B.IsHoroballSystem g) (i : Fin k) {a b : ℂ}
    (hm : ∀ p, (B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift a p)
    (hl : ∀ p, (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift b p) (d : ℤ × ℤ)
    (h : S.IsSlopeGeodesic (g i) (B.slope i d) c) :
    S.IsCurveLength (S.proj '' closedHoroball (g i)) id c ‖(d.1 : ℂ) * a + d.2 * b‖ :=
  h.isCurveLength (hg.isCuspHoroball i) (B.slope_apply_smul i hm hl d)

/-- A slope geodesic of a cusp of a horoball system determines its class. -/
theorem slopeClass_eq (hg : B.IsHoroballSystem g) (i : Fin k) {γ γ' : S.Γ}
    (h : S.IsSlopeGeodesic (g i) γ c) (h' : S.IsSlopeGeodesic (g i) γ' c) : γ = γ' := by
  obtain ⟨z₀, w, hw, hγ, hc⟩ := h
  obtain ⟨z₀', w', hw', hγ', hc'⟩ := h'
  obtain ⟨a, b, hli, hm, hl⟩ := hg.1 i
  exact Subtype.ext (SlopeGeodesic.class_eq hm hl (fun γ hγΓ hne => (hg.2.1 i i γ hγΓ hne).2)
    hγ hγ' hc hc')

/-- Two slope geodesics of the same class that start at the same point are equal: the class and
the base point determine the curve. -/
theorem eq_of_isSlopeGeodesic (hg : B.IsHoroballSystem g) (i : Fin k) {γ : S.Γ}
    {c' : Circle → X} (h : S.IsSlopeGeodesic (g i) γ c) (h' : S.IsSlopeGeodesic (g i) γ c')
    (h1 : c 1 = c' 1) : c = c' := by
  obtain ⟨z₀, w, hw, hγ, hc⟩ := h
  obtain ⟨z₀', w', hw', hγ', hc'⟩ := h'
  obtain rfl : w = w' := shift_vector_unique hγ hγ'
  obtain ⟨a, b, hli, hm, hl⟩ := hg.1 i
  exact SlopeGeodesic.eq_of_apply_one_eq hm hl (B.meridian i).2 (B.longitude i).2
    (fun γ hγΓ hne => (hg.2.1 i i γ hγΓ hne).2) hc hc' h1

/-- Dehn fillings of the truncation along slope geodesics exist: for coprime pairs `d i` there
are closed geodesics `c i` of the horospherical tori of the cusps in `J`, of the slopes `d i`,
and a space obtained from the truncation, with the cusps outside `J` left open, by attaching a
solid torus along each of these tori with meridian the curve `c i`. -/
theorem exists_isSlopeGeodesic_isDehnFilling {X : Type u} [TopologicalSpace X]
    {S : CompleteStructure X} {k : ℕ} {B : S.CuspBasis k}
    {g : Fin k → SpecialLinearGroup (Fin 2) ℂ} (hg : B.IsHoroballSystem g) (J : Set (Fin k))
    (d : Fin k → ℤ × ℤ) (hd : ∀ i ∈ J, IsCoprime (d i).1 (d i).2) :
    ∃ (c : J → Circle → ↥(S.truncation hg ∪ ⋃ i ∈ Jᶜ, S.horoballNeighbourhood hg i)) (M : Type u) (_ : TopologicalSpace M),
      (∀ i : J, S.IsSlopeGeodesic (g i) (B.slope i (d i)) fun u => (c i u : X)) ∧
        Manifold3.IsDehnFilling ↥(S.truncation hg ∪ ⋃ i ∈ Jᶜ, S.horoballNeighbourhood hg i)
          (fun i : J => Subtype.val ⁻¹' S.horotorus hg i) c M :=
  hg.exists_isSlopeGeodesic_and_isDehnFilling J d hd

/-- No solid torus can be attached along a slope geodesic of a slope that is not coprime: the
meridian of a solid torus is glued onto a simple closed curve, and the geodesic of such a slope
is not simple. -/
theorem not_isDehnFilling_of_not_isCoprime (hg : B.IsHoroballSystem g) {J : Set (Fin k)}
    {d : Fin k → ℤ × ℤ} {c : J → Circle → ↥(S.truncation hg ∪ ⋃ i ∈ Jᶜ, S.horoballNeighbourhood hg i)}
    (hc : ∀ i : J, S.IsSlopeGeodesic (g i) (B.slope i (d i)) fun u => (c i u : X)) {i : J}
    (hi : ¬ IsCoprime (d i).1 (d i).2) (M : Type*) [TopologicalSpace M] :
    ¬ Manifold3.IsDehnFilling ↥(S.truncation hg ∪ ⋃ i ∈ Jᶜ, S.horoballNeighbourhood hg i)
      (fun i : J => Subtype.val ⁻¹' S.horotorus hg i) c M := by
  rintro ⟨-, -, j, G, hj, hG, -, -, -, -, hmer⟩
  refine hi ((hg.injective_iff_isCoprime i (d i) (hc i)).1 fun u v huv => ?_)
  have h1 : G i (Manifold3.solidTorusMeridian u) = G i (Manifold3.solidTorusMeridian v) := by
    rw [hmer i u, hmer i v, Subtype.ext huv]
  have h2 := congrArg (fun x : Metric.closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ))
    ((hG i).injective h1)
  exact Subtype.ext h2

end CuspBasis.IsHoroballSystem

end CompleteStructure

end Hyperbolic

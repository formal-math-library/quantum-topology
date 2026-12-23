/-
A smooth model of a marked surface from a smooth family of charts along a compact set.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.MarkedSkein.SmoothModel.Ambient
import Canon.Lemmas.Manifold.Orientation.LinearModelChange
import Canon.Lemmas.Manifold.Orientation.SurfaceInjection
import Canon.MarkedSurface.Lamination
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable
import Canon.Other.Proofs.Manifold.Surface.Marked
import Mathlib.Topology.Metrizable.Urysohn

/-!
# A smooth model from charts along a compact set

Let `S` be a compact oriented surface and `X` the surface with an open collar attached.  A smooth
family of plane charts of `X` over a compact set which contains the boundary of `S`, in which
`S` is near its boundary the upper half plane, is the restriction of a smooth structure on a
copy of `S`: the family is extended over all of `S`, the surface is cut back in half-plane
charts, and its orientation comes from `S` along the homeomorphism.

## Main results

* `Canon.exists_halfPlaneAtlas`: the smooth structure, for surfaces that need not be orientable.
* `Canon.exists_markedSurface_of_isSmoothFamily`: the marked surface, with each of the given
  charts smooth on it up to a shift of the imaginary part.
-/

noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff

namespace Canon

variable {S : Type*} [TopologicalSpace S] {K : Type*} [TopologicalSpace K]

/-- The point of the model half-space with the coordinates of `p` in the chart `e`, the
imaginary part shifted by `t`. -/
def shiftedCoord (e : OpenPartialHomeomorph (OpenCollarExtension 2 S) ℂ) (t : ℝ)
    (p : OpenCollarExtension 2 S) : EuclideanHalfSpace 2 :=
  (𝓡∂ 2).symm (imFirstCoord (e p + t * Complex.I))

/-- At a point of the extension whose shifted imaginary part is not negative the shifted
coordinates are those of the chart. -/
theorem shiftedCoord_val {e : OpenPartialHomeomorph (OpenCollarExtension 2 S) ℂ} {t : ℝ}
    {p : OpenCollarExtension 2 S} (hp : 0 ≤ (e p).im + t) :
    (shiftedCoord e t p).1 = imFirstCoord (e p + t * Complex.I) :=
  (𝓡∂ 2).right_inv (by
    rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ imFirstCoord (e p + t * Complex.I) 0
    simpa using hp)

/-- The point of the extension with given shifted coordinates. -/
def shiftedPoint (e : OpenPartialHomeomorph (OpenCollarExtension 2 S) ℂ) (t : ℝ)
    (v : EuclideanHalfSpace 2) : OpenCollarExtension 2 S :=
  e.symm (imFirstCoord.symm v.1 - t * Complex.I)

/-- A chart of the extension in which the surface is the part of non-negative shifted imaginary
part, as a half-plane chart of a space homeomorphic to the surface. -/
def shiftedHalfChart (g : K ≃ₜ S) (e : OpenPartialHomeomorph (OpenCollarExtension 2 S) ℂ) (t : ℝ)
    (he : ∀ p ∈ e.source, p ∈ range (OpenCollarExtension.incl 2 S) ↔ 0 ≤ (e p).im + t) :
    OpenPartialHomeomorph K (EuclideanHalfSpace 2) where
  toFun y := shiftedCoord e t (OpenCollarExtension.incl 2 S (g y))
  invFun v := g.symm (shiftedPoint e t v).1.1
  source := (fun y => OpenCollarExtension.incl 2 S (g y)) ⁻¹' e.source
  target := {v | imFirstCoord.symm v.1 - t * Complex.I ∈ e.target}
  map_source' y hy := by
    show imFirstCoord.symm (shiftedCoord e t _).1 - _ ∈ e.target
    rw [shiftedCoord_val ((he _ hy).1 (mem_range_self _)), ContinuousLinearEquiv.symm_apply_apply,
      add_sub_cancel_right]
    exact e.map_source hy
  map_target' v hv := by
    have hp := e.map_target hv
    have hr : shiftedPoint e t v ∈ range (OpenCollarExtension.incl 2 S) :=
      (he _ hp).2 (by
        rw [e.right_inv hv]
        simpa using v.2)
    obtain ⟨x, hx⟩ := hr
    show OpenCollarExtension.incl 2 S (g (g.symm _)) ∈ e.source
    rw [g.apply_symm_apply, ← hx]
    exact hx.symm ▸ hp
  left_inv' y hy := by
    show g.symm (shiftedPoint e t (shiftedCoord e t _)).1.1 = y
    rw [shiftedPoint, shiftedCoord_val ((he _ hy).1 (mem_range_self _)),
      ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel_right, e.left_inv hy]
    exact g.symm_apply_apply y
  right_inv' v hv := by
    have hp := e.map_target hv
    have him : 0 ≤ (e (shiftedPoint e t v)).im + t := by
      rw [shiftedPoint, e.right_inv hv]
      simpa using v.2
    obtain ⟨x, hx⟩ : shiftedPoint e t v ∈ range (OpenCollarExtension.incl 2 S) := (he _ hp).2 him
    apply Subtype.ext
    show (shiftedCoord e t (OpenCollarExtension.incl 2 S (g (g.symm _)))).1 = v.1
    rw [g.apply_symm_apply, ← hx]
    show (shiftedCoord e t (OpenCollarExtension.incl 2 S x)).1 = v.1
    rw [hx, shiftedCoord_val him, shiftedPoint, e.right_inv hv, sub_add_cancel,
      ContinuousLinearEquiv.apply_symm_apply]
  open_source := e.open_source.preimage
    ((OpenCollarExtension.incl 2 S).continuous.comp g.continuous)
  open_target := e.open_target.preimage
    ((imFirstCoord.symm.continuous.comp continuous_subtype_val).sub continuous_const)
  continuousOn_toFun := (𝓡∂ 2).continuous_symm.comp_continuousOn
    (imFirstCoord.continuous.comp_continuousOn ((e.continuousOn.comp
      ((OpenCollarExtension.incl 2 S).continuous.comp g.continuous).continuousOn
      fun _ hy => hy).add continuousOn_const))
  continuousOn_invFun := (g.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)
    ).comp_continuousOn (e.continuousOn_symm.comp
      ((imFirstCoord.symm.continuous.comp continuous_subtype_val).sub
        continuous_const).continuousOn fun _ hv => hv)

/-- The coordinates of a shifted half-plane chart. -/
theorem shiftedHalfChart_apply {g : K ≃ₜ S}
    {e : OpenPartialHomeomorph (OpenCollarExtension 2 S) ℂ} {t : ℝ}
    (he : ∀ p ∈ e.source, p ∈ range (OpenCollarExtension.incl 2 S) ↔ 0 ≤ (e p).im + t)
    {y : K} (hy : y ∈ (shiftedHalfChart g e t he).source) :
    (𝓡∂ 2) (shiftedHalfChart g e t he y) =
      imFirstCoord (e (OpenCollarExtension.incl 2 S (g y)) + t * Complex.I) :=
  shiftedCoord_val ((he _ hy).1 (mem_range_self _))

/-- The inverse of a shifted half-plane chart, in the extension. -/
theorem incl_shiftedHalfChart_symm {g : K ≃ₜ S}
    {e : OpenPartialHomeomorph (OpenCollarExtension 2 S) ℂ} {t : ℝ}
    (he : ∀ p ∈ e.source, p ∈ range (OpenCollarExtension.incl 2 S) ↔ 0 ≤ (e p).im + t)
    {v : EuclideanHalfSpace 2} (hv : v ∈ (shiftedHalfChart g e t he).target) :
    OpenCollarExtension.incl 2 S (g ((shiftedHalfChart g e t he).symm v)) =
      shiftedPoint e t v := by
  obtain ⟨x, hx⟩ : shiftedPoint e t v ∈ range (OpenCollarExtension.incl 2 S) :=
    (he _ (e.map_target hv)).2 (by
      rw [e.right_inv hv]
      simpa using v.2)
  show OpenCollarExtension.incl 2 S (g (g.symm (shiftedPoint e t v).1.1)) = _
  rw [g.apply_symm_apply, ← hx]
  rfl

/-- Two shifted half-plane charts made from a smooth family change smoothly. -/
theorem contDiffOn_shiftedHalfChart_change {𝒜 : Set (OpenPartialHomeomorph
    (OpenCollarExtension 2 S) ℂ)} (h𝒜 : IsSmoothFamily 𝒜) {g : K ≃ₜ S}
    {e e' χ χ' : OpenPartialHomeomorph (OpenCollarExtension 2 S) ℂ} {t t' : ℝ}
    (he : ∀ p ∈ e.source, p ∈ range (OpenCollarExtension.incl 2 S) ↔ 0 ≤ (e p).im + t)
    (he' : ∀ p ∈ e'.source, p ∈ range (OpenCollarExtension.incl 2 S) ↔ 0 ≤ (e' p).im + t')
    (hχ : χ ∈ 𝒜) (hes : e.source ⊆ χ.source) (heχ : EqOn e χ e.source)
    (hχ' : χ' ∈ 𝒜) (hes' : e'.source ⊆ χ'.source) (heχ' : EqOn e' χ' e'.source) :
    ContDiffOn ℝ ∞
      ((𝓡∂ 2) ∘ (shiftedHalfChart g e t he).symm.trans (shiftedHalfChart g e' t' he') ∘
        (𝓡∂ 2).symm)
      ((𝓡∂ 2).symm ⁻¹' ((shiftedHalfChart g e t he).symm.trans
        (shiftedHalfChart g e' t' he')).source ∩ range (𝓡∂ 2)) := by
  rintro z ⟨⟨hz, hz'⟩, hzr⟩
  have hval : ∀ {z : EuclideanSpace ℝ (Fin 2)}, z ∈ range (𝓡∂ 2) →
      ((𝓡∂ 2).symm z).1 = z := fun hz => (𝓡∂ 2).right_inv hz
  set w : EuclideanSpace ℝ (Fin 2) → ℂ := fun z => imFirstCoord.symm z - t * Complex.I
  have hwz : w z ∈ e.target := by
    have := hz
    simp only [w]
    rwa [← hval hzr]
  set q := e.symm (w z)
  have hqe : q ∈ e.source := e.map_target hwz
  have hq' : q ∈ e'.source := by
    have h := incl_shiftedHalfChart_symm he hz
    have hh : OpenCollarExtension.incl 2 S (g ((shiftedHalfChart g e t he).symm
        ((𝓡∂ 2).symm z))) ∈ e'.source := hz'
    rw [h] at hh
    simpa only [shiftedPoint, hval hzr, q, w] using hh
  have hreg := h𝒜 χ' hχ' q (hes' hq') χ hχ (hes hqe)
  have hχq : χ q = w z := by rw [← heχ hqe]; exact e.right_inv hwz
  rw [hχq] at hreg
  have hw : ContDiffAt ℝ ∞ w z :=
    (imFirstCoord.symm.contDiff.contDiffAt).sub contDiffAt_const
  have hsmooth : ContDiffAt ℝ ∞ (fun z => imFirstCoord (χ' (χ.symm (w z)) + t' * Complex.I)) z :=
    imFirstCoord.contDiff.contDiffAt.comp z ((hreg.contDiffAt.comp z hw).add contDiffAt_const)
  refine hsmooth.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ ⟨⟨hz, hz'⟩, hzr⟩
  have hwc : Continuous w := imFirstCoord.symm.continuous.sub continuous_const
  have h1 : ∀ᶠ x in 𝓝 z, w x ∈ e.target ∧ e.symm (w x) ∈ e'.source :=
    hwc.continuousAt.eventually ((e.open_target.eventually_mem hwz).and
      ((e.continuousAt_symm hwz).eventually_mem (e'.open_source.mem_nhds hq')))
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with x ⟨hx, hx'⟩ ⟨⟨hxt, hxs⟩, hxr⟩
  show (𝓡∂ 2) (shiftedHalfChart g e' t' he' ((shiftedHalfChart g e t he).symm
    ((𝓡∂ 2).symm x))) = _
  rw [shiftedHalfChart_apply he' (y := (shiftedHalfChart g e t he).symm ((𝓡∂ 2).symm x)) hxs,
    incl_shiftedHalfChart_symm he (v := (𝓡∂ 2).symm x) hxt]
  have hsym : χ.symm (w x) = e.symm (w x) := by
    have h := e.map_target hx
    rw [← χ.left_inv (hes h), ← heχ h, e.right_inv hx]
  rw [hsym, shiftedPoint, hval hxr]
  rw [heχ' hx']

/-- **A half-plane atlas from charts along a compact set.**  A smooth family of plane charts of the
surface with a collar, over a compact set containing the boundary, in which the surface is near
the boundary the upper half plane, is up to a shift of the imaginary parts a part of a smooth
structure on each space `K` homeomorphic to the surface; at the boundary the preferred charts are
those of the family. -/
theorem exists_halfPlaneAtlas [CompactSpace S] (hB : IsTopologicalManifoldWithBoundary 2 S)
    (g : K ≃ₜ S) {𝒜₀ : Set (OpenPartialHomeomorph (OpenCollarExtension 2 S) ℂ)}
    (h𝒜₀ : IsSmoothFamily 𝒜₀) {K₀ : Set (OpenCollarExtension 2 S)} (hK₀ : IsCompact K₀)
    (hK₀A : ∀ p ∈ K₀, ∃ χ ∈ 𝒜₀, p ∈ χ.source)
    (hrim : OpenCollarExtension.incl 2 S '' manifoldBoundary 2 S ⊆ K₀)
    (hhalf : ∀ x ∈ manifoldBoundary 2 S, ∀ χ ∈ 𝒜₀, OpenCollarExtension.incl 2 S x ∈ χ.source →
      ∀ᶠ p in 𝓝 (OpenCollarExtension.incl 2 S x),
        p ∈ range (OpenCollarExtension.incl 2 S) ↔ 0 ≤ (χ p).im) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 2) K,
      letI := cs
      IsManifold (𝓡∂ 2) ∞ K ∧
        (∀ x : K, g x ∈ manifoldBoundary 2 S →
          ∃ χ ∈ 𝒜₀, ∀ y ∈ (chartAt (EuclideanHalfSpace 2) x).source,
            OpenCollarExtension.incl 2 S (g y) ∈ χ.source ∧
              (𝓡∂ 2) (chartAt (EuclideanHalfSpace 2) x y) =
                imFirstCoord (χ (OpenCollarExtension.incl 2 S (g y)))) ∧
        ∀ x : S, OpenCollarExtension.incl 2 S x ∈ K₀ → ∀ χ ∈ 𝒜₀,
          OpenCollarExtension.incl 2 S x ∈ χ.source →
            ∃ c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ K, ∃ t : ℝ,
              g.symm x ∈ c.source ∧ (x ∈ manifoldBoundary 2 S → t = 0) ∧
                ∀ y ∈ c.source, OpenCollarExtension.incl 2 S (g y) ∈ χ.source ∧
                  (𝓡∂ 2) (c y) =
                    imFirstCoord (χ (OpenCollarExtension.incl 2 S (g y)) + t * Complex.I) := by
  classical
  have := hB.t2Space
  have := hB.locallyCompactSpace_collarExtension
  obtain ⟨𝒜, h𝒜, hcov, hkeep⟩ := exists_isSmoothFamily_extend
    hB.hasPlaneCharts_collarExtension h𝒜₀ hK₀ hK₀A
    (isCompact_range (OpenCollarExtension.incl 2 S).continuous)
  let Good : OpenPartialHomeomorph (OpenCollarExtension 2 S) ℂ → ℝ → Prop := fun e t =>
    (∃ χ ∈ 𝒜, e.source ⊆ χ.source ∧ EqOn e χ e.source) ∧
      ∀ p ∈ e.source, p ∈ range (OpenCollarExtension.incl 2 S) ↔ 0 ≤ (e p).im + t
  -- charts at a point, from a chart of the family
  have hgood : ∀ (x : S), ∀ χ ∈ 𝒜, OpenCollarExtension.incl 2 S x ∈ χ.source →
      (x ∈ manifoldBoundary 2 S → ∀ᶠ p in 𝓝 (OpenCollarExtension.incl 2 S x),
        p ∈ range (OpenCollarExtension.incl 2 S) ↔ 0 ≤ (χ p).im) →
      ∃ e t, Good e t ∧ OpenCollarExtension.incl 2 S x ∈ e.source ∧ e.source ⊆ χ.source ∧
        EqOn e χ e.source ∧ (x ∈ manifoldBoundary 2 S → t = 0) := by
    intro x χ hχ hx hb
    by_cases hxb : x ∈ manifoldBoundary 2 S
    · obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1 (hb hxb)
      refine ⟨χ.restrOpen U hUo, 0, ⟨⟨χ, hχ, fun p hp => hp.1, fun p _ => rfl⟩, ?_⟩,
        ⟨hx, hxU⟩, fun p hp => hp.1, fun p _ => rfl, fun _ => rfl⟩
      intro p hp
      rw [add_zero]
      exact hU p hp.2
    · have hxi : x ∈ manifoldInterior 2 S := not_not.1 hxb
      set t : ℝ := 1 - (χ (OpenCollarExtension.incl 2 S x)).im with ht
      set U := (OpenCollarExtension.incl 2 S '' manifoldInterior 2 S) ∩
        (χ.source ∩ χ ⁻¹' {z : ℂ | 0 < z.im + t})
      have hUo : IsOpen U := (isOpen_image_collarIncl_interior).inter
        (χ.isOpen_inter_preimage (isOpen_lt continuous_const (Complex.continuous_im.add
          continuous_const)))
      refine ⟨χ.restrOpen U hUo, t, ⟨⟨χ, hχ, fun p hp => hp.1, fun p _ => rfl⟩, ?_⟩,
        ⟨hx, mem_image_of_mem _ hxi, hx, ?_⟩, fun p hp => hp.1, fun p _ => rfl,
        fun h => absurd h hxb⟩
      · intro p hp
        exact iff_of_true (image_subset_range _ _ hp.2.1) (le_of_lt hp.2.2.2)
      · show 0 < (χ _).im + t
        rw [ht]
        linarith
  -- the charts of the family at the given set
  have hfam : ∀ (x : S), OpenCollarExtension.incl 2 S x ∈ K₀ → ∀ χ ∈ 𝒜₀,
      OpenCollarExtension.incl 2 S x ∈ χ.source →
        ∃ e t, Good e t ∧ OpenCollarExtension.incl 2 S x ∈ e.source ∧ e.source ⊆ χ.source ∧
          EqOn e χ e.source ∧ (x ∈ manifoldBoundary 2 S → t = 0) := by
    intro x hxK χ hχ hx
    obtain ⟨χ', hχ', hx', hsub, heq⟩ := hkeep _ hxK χ hχ hx
    obtain ⟨e, t, he, hxe, hes, hee, ht⟩ := hgood x χ' hχ' hx' fun hb => by
      filter_upwards [hhalf x hb χ hχ hx, χ'.open_source.mem_nhds hx'] with p hp hp'
      rw [heq hp']
      exact hp
    exact ⟨e, t, he, hxe, hes.trans hsub, fun p hp => (hee hp).trans (heq (hes hp)), ht⟩
  have hat : ∀ y : K, ∃ e t, Good e t ∧ OpenCollarExtension.incl 2 S (g y) ∈ e.source ∧
      (g y ∈ manifoldBoundary 2 S → t = 0 ∧ ∃ χ ∈ 𝒜₀, e.source ⊆ χ.source ∧ EqOn e χ e.source) := by
    intro y
    by_cases hb : g y ∈ manifoldBoundary 2 S
    · have hy := hrim (mem_image_of_mem _ hb)
      obtain ⟨χ, hχ, hx⟩ := hK₀A _ hy
      obtain ⟨e, t, he, hxe, hs, hq, ht⟩ := hfam (g y) hy χ hχ hx
      exact ⟨e, t, he, hxe, fun h => ⟨ht h, χ, hχ, hs, hq⟩⟩
    · obtain ⟨χ, hχ, hx⟩ := hcov _ (Or.inr (mem_range_self (g y)))
      obtain ⟨e, t, he, hxe, -⟩ := hgood (g y) χ hχ hx fun h => absurd h hb
      exact ⟨e, t, he, hxe, fun h => absurd h hb⟩
  choose e t he hye hbd using hat
  let cs : ChartedSpace (EuclideanHalfSpace 2) K :=
    { atlas := {c | ∃ e t, ∃ h : Good e t, c = shiftedHalfChart g e t h.2}
      chartAt := fun y => shiftedHalfChart g (e y) (t y) (he y).2
      mem_chart_source := fun y => hye y
      chart_mem_atlas := fun y => ⟨e y, t y, he y, rfl⟩ }
  have hcs : IsManifold (𝓡∂ 2) ∞ K := by
    refine isManifold_of_contDiffOn _ _ _ ?_
    rintro _ _ ⟨e, t, ⟨⟨χ, hχ, hs, hq⟩, hh⟩, rfl⟩ ⟨e', t', ⟨⟨χ', hχ', hs', hq'⟩, hh'⟩, rfl⟩
    exact contDiffOn_shiftedHalfChart_change h𝒜 hh hh' hχ hs hq hχ' hs' hq'
  refine ⟨cs, hcs, fun x hx => ?_, fun x hxK χ hχ hx => ?_⟩
  · obtain ⟨ht, χ, hχ, hs, hq⟩ := hbd x hx
    refine ⟨χ, hχ, fun y hy => ⟨hs hy, ?_⟩⟩
    rw [← hq hy]
    refine (shiftedHalfChart_apply (he x).2 hy).trans ?_
    rw [ht, Complex.ofReal_zero, zero_mul, add_zero]
  · obtain ⟨e', t', he', hxe, hes, hee, ht⟩ := hfam x hxK χ hχ hx
    refine ⟨shiftedHalfChart g e' t' he'.2,
      IsManifold.subset_maximalAtlas ⟨e', t', he', rfl⟩, t', ?_, ht, fun y hy => ⟨hes hy, ?_⟩⟩
    · show OpenCollarExtension.incl 2 S (g (g.symm x)) ∈ e'.source
      rwa [g.apply_symm_apply]
    · rw [shiftedHalfChart_apply he'.2 hy]
      exact congrArg (fun z => imFirstCoord (z + t' * Complex.I)) (hee hy)

/-- **A smooth model from charts along a compact set.**  A smooth family of plane charts of the
surface with a collar, over a compact set containing the boundary, in which the surface is near
the boundary the upper half plane, is up to a shift of the imaginary parts a part of the smooth
structure of a marked surface homeomorphic to the given one. -/
theorem exists_markedSurface_of_isSmoothFamily [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H S] [IsManifold I ∞ S]
    (o : Manifold.Orientation I S) (hE : Module.finrank ℝ E = 2) {M : Set S} (hM : M.Finite)
    {𝒜₀ : Set (OpenPartialHomeomorph (OpenCollarExtension 2 S) ℂ)} (h𝒜₀ : IsSmoothFamily 𝒜₀)
    {K₀ : Set (OpenCollarExtension 2 S)} (hK₀ : IsCompact K₀)
    (hK₀A : ∀ p ∈ K₀, ∃ χ ∈ 𝒜₀, p ∈ χ.source)
    (hrim : OpenCollarExtension.incl 2 S '' manifoldBoundary 2 S ⊆ K₀)
    (hhalf : ∀ x ∈ manifoldBoundary 2 S, ∀ χ ∈ 𝒜₀, OpenCollarExtension.incl 2 S x ∈ χ.source →
      ∀ᶠ p in 𝓝 (OpenCollarExtension.incl 2 S x),
        p ∈ range (OpenCollarExtension.incl 2 S) ↔ 0 ≤ (χ p).im) :
    ∃ (T : MarkedSurface) (h : T.carrier ≃ₜ S), h '' (T.marked : Set T.carrier) = M ∧
      ∀ x : S, OpenCollarExtension.incl 2 S x ∈ K₀ → ∀ χ ∈ 𝒜₀,
        OpenCollarExtension.incl 2 S x ∈ χ.source →
          ∃ c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ T.carrier, ∃ t : ℝ,
            h.symm x ∈ c.source ∧ (x ∈ manifoldBoundary 2 S → t = 0) ∧
              ∀ y ∈ c.source, OpenCollarExtension.incl 2 S (h y) ∈ χ.source ∧
                (𝓡∂ 2) (c y) =
                  imFirstCoord (χ (OpenCollarExtension.incl 2 S (h y)) + t * Complex.I) := by
  have hB := isTopologicalManifoldWithBoundary_two_of_modelWithCorners I hE S
  -- a copy of the surface in `Type`
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_embedding_l_infty S
  let g : range f ≃ₜ S := hf.toHomeomorph.symm
  obtain ⟨cs, hcs, -, hfam⟩ := exists_halfPlaneAtlas hB g h𝒜₀ hK₀ hK₀A hrim hhalf
  have : CompactSpace (range f) := g.symm.compactSpace
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  -- the orientation
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hE, finrank_euclideanSpace_fin])
  have hor : Manifold.IsOrientableB (I.transContinuousLinearEquiv L) S :=
    Manifold.IsOrientableB.transContinuousLinearEquiv ⟨o⟩ L
  obtain ⟨oT⟩ := Manifold.IsOrientableB.of_continuous_injective (I := 𝓡∂ 2) g.continuous
    g.injective hor
  let T : MarkedSurface :=
    { carrier := range f
      orientation := oT.toOther
      marked := (hM.preimage g.injective.injOn).toFinset }
  refine ⟨T, g, ?_, hfam⟩
  rw [Finite.coe_toFinset]
  exact image_preimage_eq M g.surjective

end Canon

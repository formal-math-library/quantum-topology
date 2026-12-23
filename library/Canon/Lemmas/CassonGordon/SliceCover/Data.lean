/-
The cyclic covering of the double branched cover of a slice disc, with its end.
-/
import Canon.Lemmas.CassonGordon.BranchedCover.RootCoverSmooth
import Canon.Lemmas.CassonGordon.SliceCover.CoverEnd
import Canon.Lemmas.CassonGordon.SliceCover.LensQuotient
import Canon.Lemmas.Duality.OrientationPullback

/-!
# The data of the covering of a slice disc's double branched cover

For a knot `K` whose double root cover is a quotient of the sphere of `ℂ²` with the fibres of
`L(N, 2)`: a flat plane `Z` of `ℝ⁴` that is the cone on `K` outside the unit ball, the completion
`U` of the double covering of its complement with the end `M × Ioi 1`, a connected cyclic covering
`B → U` of prime power degree and a lift of the sphere to its end on which the rotation of the
lens space is a deck transformation of prime order.

## Main definitions

* `CassonGordon.SliceCoverData`.
* `CassonGordon.SliceCoverData.endLift`: the lift as a map to the part over the middle section.
-/

open scoped Manifold ContDiff
open Metric Set Topology TopManifold AlgebraicTopology

noncomputable section

attribute [local instance] Manifold3.ComplexSphere.fact_finrank_real

namespace CassonGordon

/-- The covering of the double branched cover of a slice disc, with its end; see the module
docstring. -/
structure SliceCoverData {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (C : Knot.CutOut K) (N : ℕ) where
  plane : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)
  isClosedEmbedding_plane : IsClosedEmbedding plane
  hasFlatChartAt_plane : ∀ v, HasFlatChartAt 4 2 (range plane) (plane v)
  mem_range_plane_iff : ∀ x : EuclideanSpace ℝ (Fin 4), 1 ≤ ‖x‖ →
    (x ∈ range plane ↔ ∃ y ∈ K.carrier, (y : EuclideanSpace ℝ (Fin 4)) = ‖x‖⁻¹ • x)
  Sheets : Type
  [topSheets : TopologicalSpace Sheets]
  [pathConnectedSheets : PathConnectedSpace Sheets]
  double : Sheets → ↥(range plane)ᶜ
  isCoveringMap_double : IsCoveringMap double
  surjective_double : Function.Surjective double
  natCard_preimage_double : ∀ x, Nat.card (double ⁻¹' {x}) = 2
  swap : Sheets ≃ₜ Sheets
  swap_swap : ∀ a, swap (swap a) = a
  swap_ne : ∀ a, swap a ≠ a
  double_swap : ∀ a, double (swap a) = double a
  eq_or_eq_swap : ∀ a b, double a = double b → b = a ∨ b = swap a
  lens : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, ↥(C.rootCover 2))
  isLocalDiffeomorph_lens : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ lens
  surjective_lens : Function.Surjective lens
  lens_eq_iff : ∀ x y, lens x = lens y ↔
    Manifold3.LensSpace.mk N 2 x = Manifold3.LensSpace.mk N 2 y
  endMap : C(↥(C.rootCover 2) × ↥(Ioi (1 : ℝ)), Completion double)
  isOpenEmbedding_endMap : IsOpenEmbedding endMap
  proj_endMap : ∀ a, Completion.proj (endMap a) = (a.2 : ℝ) •
    ((C.proj 2 a.1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))
  range_endMap : range endMap = Completion.proj ⁻¹' {x : EuclideanSpace ℝ (Fin 4) | 1 < ‖x‖}
  subsingleton_cohomology : Subsingleton (singularCohomologyB ℚ (Completion double) ℚ 2)
  p : ℕ
  exponent : ℕ
  prime_p : p.Prime
  dvd_order : p ∣ N
  Cover : Type
  [topCover : TopologicalSpace Cover]
  [t2Cover : T2Space Cover]
  [pathConnectedCover : PathConnectedSpace Cover]
  [actionCover : MulAction (Multiplicative (ZMod (p ^ (exponent + 1)))) Cover]
  [continuousCover : ContinuousConstSMul (Multiplicative (ZMod (p ^ (exponent + 1)))) Cover]
  cover : C(Cover, Completion double)
  isQuotientCoveringMap_cover :
    IsQuotientCoveringMap cover (Multiplicative (ZMod (p ^ (exponent + 1))))
  exists_chart_cover : ∀ b : Cover,
    ∃ e : OpenPartialHomeomorph Cover (EuclideanSpace ℝ (Fin 4)), b ∈ e.source
  orientation : singularChain Cover 4 → Cover → Prop
  isOrientation_orientation : IsOrientation orientation
  mapsOrientation_smul : ∀ g : Multiplicative (ZMod (p ^ (exponent + 1))),
    MapsOrientation ((Homeomorph.smul g : Cover ≃ₜ Cover) : C(Cover, Cover)) orientation
      orientation
  generator : Multiplicative (ZMod (p ^ (exponent + 1)))
  orderOf_generator : orderOf generator = p
  lift : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, Cover)
  cover_lift : ∀ y, cover (lift y) = endSection endMap (lens y)
  lift_lensRotation : ∀ y, lift (lensRotation N y) = generator • lift y
  fibreMap : C(↥(coverFibre isQuotientCoveringMap_cover (endSection endMap)), ↥(C.rootCover 2))
  coverEnd : C(↥(coverFibre isQuotientCoveringMap_cover (endSection endMap)) × ℝ, Cover)
  isCoveringMap_fibreMap : IsCoveringMap fibreMap
  compactSpace_fibre : CompactSpace ↥(coverFibre isQuotientCoveringMap_cover (endSection endMap))
  isOpenEmbedding_coverEnd : IsOpenEmbedding coverEnd
  coverEnd_zero : ∀ x : ↥(coverFibre isQuotientCoveringMap_cover (endSection endMap)),
    coverEnd (x, 0) = (x : Cover)
  cover_coe : ∀ x : ↥(coverFibre isQuotientCoveringMap_cover (endSection endMap)),
    cover (x : Cover) = endSection endMap (fibreMap x)
  cover_coverEnd : ∀ x t, cover (coverEnd (x, t)) = endMap (fibreMap x, lineHeight t)
  coverEnd_smul : ∀ (g : Multiplicative (ZMod (p ^ (exponent + 1)))) x t,
    coverEnd (g • x, t) = g • coverEnd (x, t)
  range_coverEnd : range coverEnd = cover ⁻¹' ((fun u => ‖Completion.proj u‖) ⁻¹' Ioi 1)
  isClosed_tail : ∀ t, IsClosed (coverEnd '' (univ ×ˢ Ici t))
  isCompact_core : ∀ t, IsCompact (coverEnd '' (univ ×ˢ Ioi t))ᶜ

namespace SliceCoverData

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {C : Knot.CutOut K}
  {N : ℕ} (D : SliceCoverData C N)

instance : TopologicalSpace D.Sheets := D.topSheets

instance : PathConnectedSpace D.Sheets := D.pathConnectedSheets

instance : TopologicalSpace D.Cover := D.topCover

instance : T2Space D.Cover := D.t2Cover

instance : PathConnectedSpace D.Cover := D.pathConnectedCover

instance : MulAction (Multiplicative (ZMod (D.p ^ (D.exponent + 1)))) D.Cover := D.actionCover

instance : ContinuousConstSMul (Multiplicative (ZMod (D.p ^ (D.exponent + 1)))) D.Cover :=
  D.continuousCover

/-- The lift of the sphere, as a map to the part of the covering over the middle section. -/
def endLift : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
    ↥(coverFibre D.isQuotientCoveringMap_cover (endSection D.endMap))) :=
  ⟨fun y => ⟨D.lift y, D.lens y, (D.cover_lift y).symm⟩, D.lift.continuous.subtype_mk _⟩

theorem endLift_lensRotation (y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    D.endLift (lensRotation N y) = D.generator • D.endLift y :=
  Subtype.ext (D.lift_lensRotation y)

/-- The part of the covering over the middle section covers the root cover with the orbits of
the group as fibres. -/
theorem fibreMap_eq_iff (x y : ↥(coverFibre D.isQuotientCoveringMap_cover (endSection D.endMap))) :
    D.fibreMap x = D.fibreMap y ↔
      ∃ g : Multiplicative (ZMod (D.p ^ (D.exponent + 1))), g • y = x := by
  have hi : Function.Injective (endSection D.endMap) := D.isOpenEmbedding_endMap.injective.comp
    fun a b h => (Prod.ext_iff.1 h).1
  rw [← hi.eq_iff, ← D.cover_coe, ← D.cover_coe,
    D.isQuotientCoveringMap_cover.apply_eq_iff_mem_orbit]
  exact ⟨fun ⟨g, hg⟩ => ⟨g, Subtype.ext hg⟩, fun ⟨g, hg⟩ => ⟨g, congrArg Subtype.val hg⟩⟩

theorem fibreMap_endLift (y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    D.fibreMap (D.endLift y) = D.lens y := by
  have hi : Function.Injective (endSection D.endMap) := D.isOpenEmbedding_endMap.injective.comp
    fun a b h => (Prod.ext_iff.1 h).1
  exact hi ((D.cover_coe _).symm.trans (D.cover_lift y))

end SliceCoverData

end CassonGordon

end

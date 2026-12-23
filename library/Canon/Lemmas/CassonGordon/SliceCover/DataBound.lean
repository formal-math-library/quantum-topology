/-
The primitive signature carried by the cover of the double branched cover of a slice disc.
-/
import Canon.Lemmas.CassonGordon.SliceCover.CoverPrimitive
import Canon.Lemmas.CassonGordon.SliceCover.Data
import Canon.Lemmas.CassonGordon.SliceCover.KnotEndHomology
import Canon.Lemmas.CassonGordon.SliceCover.LensHomotopy

/-!
# The primitive bound for a slice cover

A slice cover of order `P` embedded equivariantly in a closed oriented manifold with a free
action carries a primitive signature of absolute value at most `φ(P)`: the general bound for
covers of the completed double cover applies, the end being covered by the lift of the sphere.

## Main results

* `CassonGordon.SliceCoverData.natAbs_signatureOn_primitive_le`.
-/

open scoped Manifold
open Metric Set Function Topology TopManifold AlgebraicTopology Manifold3

noncomputable section

attribute [local instance] Manifold3.ComplexSphere.fact_finrank_real

namespace CassonGordon.SliceCoverData

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {C : Knot.CutOut K}
  {N : ℕ} (D : SliceCoverData C N)

/-- **The primitive bound for a slice cover.** -/
theorem natAbs_signatureOn_primitive_le (hN : 1 < N) {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MulAction (Multiplicative (ZMod (D.p ^ (D.exponent + 1)))) X]
    [ContinuousConstSMul (Multiplicative (ZMod (D.p ^ (D.exponent + 1)))) X]
    {O : singularChain X 4 → X → Prop} (hO : IsOrientation O)
    (hgO : ∀ g : Multiplicative (ZMod (D.p ^ (D.exponent + 1))),
      MapsOrientation ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) O O)
    {ι : C(D.Cover, X)} (hι : IsOpenEmbedding ι)
    (hιg : ∀ (g : Multiplicative (ZMod (D.p ^ (D.exponent + 1)))) (x : D.Cover),
      ι (g • x) = g • ι x)
    (g : Multiplicative (ZMod (D.p ^ (D.exponent + 1))))
    (hg : orderOf g = D.p ^ (D.exponent + 1)) :
    ((Oriented.selfPairing hO (k := 2) rfl).signatureOn (classesIn (range ι) 2 ⊓
      primitivePart (D.p ^ (D.exponent + 1)) (cohomologyRep _ X 2 g))).natAbs ≤
        (D.p ^ (D.exponent + 1)).totient := by
  have : NeZero (D.p ^ (D.exponent + 1)) := ⟨pow_ne_zero _ D.prime_p.ne_zero⟩
  have : T2Space D.Sheets := D.isCoveringMap_double.t2Space
  have := Completion.t2Space (p := D.double)
  let L := ↥(coverFibre D.isQuotientCoveringMap_cover (endSection D.endMap))
  have : T2Space L := inferInstanceAs (T2Space ↥(D.cover ⁻¹' range (endSection D.endMap)))
  have : ContinuousConstSMul (Multiplicative (ZMod (D.p ^ (D.exponent + 1)))) L :=
    ⟨fun h => ((continuous_const_smul h).comp continuous_subtype_val).subtype_mk _⟩
  have := ComplexSphere.connectedSpace
  let ρ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    ComplexSphere.rot (Circle.exp (2 * Real.pi / N)) (Circle.exp (2 * Real.pi / N) ^ (2 : ℤ))
  have hpow : ∀ (j : ℕ) y, (ρ ^ j) y = (lensRotation N)^[j] y := fun j y => by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', Homeomorph.mul_apply, ih, iterate_succ_apply']
      rfl
  refine natAbs_signatureOn_primitive_le_of_cover (f := D.plane) (p := D.double) (T := D.swap)
    D.isClosedEmbedding_plane D.hasFlatChartAt_plane
    (smul_mem_range_iff_mem K D.mem_range_plane_iff) D.isCoveringMap_double
    D.natCard_preimage_double D.swap_swap D.swap_ne D.double_swap D.eq_or_eq_swap D.prime_p
    (by rw [Fintype.card_multiplicative, ZMod.card]) D.isQuotientCoveringMap_cover (L := L)
    (s := D.endLift) ?_ (ρ := ρ) (lensRotation_homotopic_id N) (k₀ := D.generator)
    (fun h => D.prime_p.one_lt.ne ?_) (fun y => D.endLift_lensRotation y) (fun x y e => ?_)
    (fun x => ?_) (e := D.coverEnd) D.isOpenEmbedding_coverEnd D.coverEnd_smul D.isClosed_tail
    D.isCompact_core hO hgO hι hιg g hg
  · refine IsLocalHomeomorph.of_comp (g := D.fibreMap) ?_
      D.isCoveringMap_fibreMap.isLocalHomeomorph D.endLift.continuous
    rw [show D.fibreMap ∘ D.endLift = D.lens from funext D.fibreMap_endLift]
    exact D.isLocalDiffeomorph_lens.isLocalHomeomorph
  · rw [← D.orderOf_generator, h, orderOf_one]
  · obtain ⟨j, hj⟩ := exists_iterate_lensRotation_eq (π := D.lens) hN D.lens_eq_iff x y
      (by rw [← D.fibreMap_endLift, ← D.fibreMap_endLift, e])
    exact ⟨j, by rw [zpow_natCast, hpow, hj]⟩
  · obtain ⟨y, hy⟩ := D.surjective_lens (D.fibreMap x)
    obtain ⟨h, hh⟩ := (D.fibreMap_eq_iff x (D.endLift y)).1 (by rw [D.fibreMap_endLift, hy])
    exact ⟨h, y, hh⟩

end CassonGordon.SliceCoverData

end

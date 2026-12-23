/-
The pair of pants as a cobordism from two circles to one.
-/
import Canon.Lemmas.ComplementaryLemmas.HQFT.CircleDomain
import Canon.Lemmas.ComplementaryLemmas.HQFT.FoldedAnnulus
import Canon.Lemmas.Surface.PantsSurface

/-!
# The pair of pants

The closed disc of radius `2` without the open discs of radius `1/2` about `-1` and `1` is a
cobordism from the two small circles to the large one. With a constant map to a pointed space it is
a connected cobordism of homotopy quantum field theory in dimension `1 + 1`.

## Main definitions

* `ComplementaryLemmas.pantsX`: the pair of pants with a constant map.
* `ComplementaryLemmas.pantsIn`: its incoming manifold is the disjoint union of two circles.
* `ComplementaryLemmas.pantsOut`: its outgoing manifold is a circle.
-/

open Set Metric HQFT HQFT.Model Canon.Models.Annulus Bordism.HQFTBridge
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas

open Surface.PantsModel CircleDomain

universe v

/-- The two small circles of the pair of pants. -/
def smallCircles : Circ ⊕ Circ → Pants := Sum.elim (boundaryCircle pants 1) (boundaryCircle pants 2)

/-- The small circles are smooth. -/
theorem contMDiff_smallCircles : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ smallCircles :=
  (contMDiff_boundaryCircle pants 1).sumElim (contMDiff_boundaryCircle pants 2)

/-- The small circles are two of the three boundary circles. -/
theorem range_smallCircles : range smallCircles =
    range (boundaryCircle pants 1) ∪ range (boundaryCircle pants 2) := Sum.elim_range _ _

/-- The small circles are incoming. -/
theorem boundaryOrientationDet_smallCircles (m : Circ ⊕ Circ) :
    boundaryOrientationDet (mfderiv (𝓡 1) (𝓡∂ 2) smallCircles m) < 0 := by
  have hd : MDifferentiableAt (𝓡 1) (𝓡∂ 2) smallCircles m :=
    (contMDiff_smallCircles m).mdifferentiableAt (by simp)
  have hs : Real.pi * (-1) < 0 := mul_neg_of_pos_of_neg Real.pi_pos (by norm_num)
  rcases m with θ | θ
  · exact ((congrArg boundaryOrientationDet (mfderiv_sumElim_inl hd)).trans
      (boundaryOrientationDet_boundaryCircle pants 1 θ)).trans_lt hs
  · exact ((congrArg boundaryOrientationDet (mfderiv_sumElim_inr hd)).trans
      (boundaryOrientationDet_boundaryCircle pants 2 θ)).trans_lt hs

/-- The pair of pants as a cobordism from two circles to one. -/
def pantsCobordism : Cobordism.{0} 1 where
  W := Pants
  compactSpace := pants.compactSpace rfl
  chartedSpace := pants.chartedSpace
  isManifold := pants.isManifold
  orientation := orientation pants
  base₀ := twoCircles
  base₁ := oddRowCircle
  incl₀ := smallCircles
  incl₁ := boundaryCircle pants 0
  isClosedEmbedding₀ := contMDiff_smallCircles.continuous.isClosedEmbedding <|
    (isClosedEmbedding_boundaryCircle pants 1).injective.sumElim
      (isClosedEmbedding_boundaryCircle pants 2).injective fun θ θ' h =>
        Set.disjoint_left.1 (disjoint_range_boundaryCircle pants (by decide : (1 : Fin 3) ≠ 2))
          ⟨θ, rfl⟩ ⟨θ', h.symm⟩
  isClosedEmbedding₁ := isClosedEmbedding_boundaryCircle pants 0
  contMDiff₀ := contMDiff_smallCircles
  contMDiff₁ := contMDiff_boundaryCircle pants 0
  disjoint_range := range_smallCircles ▸ Set.disjoint_union_left.2
    ⟨disjoint_range_boundaryCircle pants (by decide),
      disjoint_range_boundaryCircle pants (by decide)⟩
  range_union := by
    refine (congrArg (· ∪ range (boundaryCircle pants 0)) range_smallCircles).trans ?_
    ext z
    refine Iff.trans ?_ pants.mem_boundary.symm
    rw [range_boundaryCircle, range_boundaryCircle, range_boundaryCircle]
    constructor
    · rintro ((h | h) | h)
      exacts [⟨1, h⟩, ⟨2, h⟩, ⟨0, h⟩]
    · rintro ⟨k, hk⟩
      fin_cases k
      exacts [Or.inr hk, Or.inl (Or.inl hk), Or.inl (Or.inr hk)]
  orientation₀ m := by
    have h : 0 < (((1 * 1 : ℤˣ) : ℤ) : ℝ) := by simp
    rcases m with θ | θ
    · exact mul_neg_of_pos_of_neg h (boundaryOrientationDet_smallCircles (.inl θ))
    · exact mul_neg_of_pos_of_neg h (boundaryOrientationDet_smallCircles (.inr θ))
  orientation₁ θ := mul_pos (show 0 < (((1 * 1 : ℤˣ) : ℤ) : ℝ) by simp)
    ((mul_pos Real.pi_pos one_pos).trans_eq (boundaryOrientationDet_boundaryCircle pants 0 θ).symm)

variable {X : Type v} [TopologicalSpace X] (x : X)

/-- The pair of pants with a constant map. -/
def pantsX : XCobordism.{0} X x 1 :=
  { pantsCobordism with
    charMap := .const _ x
    charMap_basepoint₀ := fun _ _ => rfl
    charMap_basepoint₁ := fun _ _ => rfl }

/-- The pair of pants is connected. -/
instance : ConnectedSpace (pantsX x).W := by
  have h : IsPreconnected pants.carrier := isPreconnected_inner.subset_closure
    pants.inner_subset_carrier (carrier_subset_closure_inner pants)
  have := isPreconnected_iff_preconnectedSpace.1 h
  exact { toPreconnectedSpace := this, toNonempty := ⟨boundaryCircle pants 0 0⟩ }

/-- The incoming manifold of the pair of pants is the disjoint union of two circles. -/
def pantsIn : (constCircle x).DisjointUnion (constCircle x) (pantsX x).xBase₀ where
  i := Sum.inl
  j := Sum.inr
  isLocalDiffeomorph_i := isLocalDiffeomorph_inl
  isLocalDiffeomorph_j := isLocalDiffeomorph_inr
  injective_i := Sum.inl_injective
  injective_j := Sum.inr_injective
  isPreserving_i := oddRowCircOrientation.isPreserving_inl _
  isPreserving_j := oddRowCircOrientation.isPreserving_inr _
  isCompl_range := isCompl_range_inl_range_inr
  basepoints := (Set.insert_eq (Sum.inl (0 : Circ)) {Sum.inr (0 : Circ)}).trans
    (congrArg₂ (· ∪ ·) image_singleton image_singleton).symm
  charMap_i _ := rfl
  charMap_j _ := rfl

/-- The outgoing manifold of the pair of pants is a circle. -/
def pantsOut : (constCircle x).XHomeomorph (pantsX x).xBase₁ where
  toDiffeomorph := Diffeomorph.refl (𝓡 1) Circ ∞
  isPreserving := oddRowCircOrientation.isPreserving_id
  image_basepoints := image_id _
  charMap_comp _ := rfl

end ComplementaryLemmas

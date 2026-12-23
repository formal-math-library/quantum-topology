/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.SumMaps
import Canon.Lemmas.HQFT.StateSum.Cylinder.Construct

/-!
# Elbows and disjoint unions of X-cobordisms

An X-cobordism bent so that both of its ends are outgoing, or both incoming, is again an
X-cobordism, and two X-cobordisms have a disjoint union.

## Main definitions

* `FieldTheoryResults.HQFTUnique.cup`, `FieldTheoryResults.HQFTUnique.cap`: the bent X-cobordisms.
* `FieldTheoryResults.HQFTUnique.reverseManifold`: the X-manifold with the opposite orientation.
* `FieldTheoryResults.HQFTUnique.sumCobordism`: disjoint unions, with their data `sumCobordismUnion`.
-/

open Set Topology HQFT
open scoped Manifold ContDiff

universe v

noncomputable section

namespace FieldTheoryResults.HQFTUnique

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

/-- An X-manifold with the opposite orientation. -/
def reverseManifold (M : XManifold.{0} X x n) : XManifold.{0} X x n :=
  { reversePointed M.toPointedClosedManifold with
    charMap := M.charMap
    charMap_basepoint := M.charMap_basepoint }

/-- The differential of an inclusion followed by an inclusion into a disjoint union. -/
theorem mfderiv_inl_comp {M : PointedClosedManifold.{0} n} {A B : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) A] [TopologicalSpace B]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) B] {k : M.M → A}
    (hk : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ k) (m : M.M) :
    mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Sum.inl ∘ k : M.M → A ⊕ B) m =
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) k m := by
  rw [mfderiv_comp m hasMFDerivAt_inl.mdifferentiableAt ((hk m).mdifferentiableAt (by simp)),
    hasMFDerivAt_inl.mfderiv]
  exact ContinuousLinearMap.id_comp _

/-- The differential of an inclusion followed by the right inclusion into a disjoint union. -/
theorem mfderiv_inr_comp {M : PointedClosedManifold.{0} n} {A B : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) A] [TopologicalSpace B]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) B] {k : M.M → B}
    (hk : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ k) (m : M.M) :
    mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Sum.inr ∘ k : M.M → A ⊕ B) m =
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) k m := by
  rw [mfderiv_comp m hasMFDerivAt_inr.mdifferentiableAt ((hk m).mdifferentiableAt (by simp)),
    hasMFDerivAt_inr.mfderiv]
  exact ContinuousLinearMap.id_comp _

/-- The disjoint union of two cobordisms. -/
def sumBare (W V : Cobordism.{0} n) : Cobordism.{0} n where
  W := W.W ⊕ V.W
  chartedSpace := (ChartedSpace.sum : ChartedSpace (EuclideanHalfSpace (n + 1)) (W.W ⊕ V.W))
  isManifold := (IsManifold.disjointUnion : IsManifold (𝓡∂ (n + 1)) ∞ (W.W ⊕ V.W))
  orientation := W.orientation.sum V.orientation
  base₀ := sumPointed W.base₀ V.base₀
  base₁ := sumPointed W.base₁ V.base₁
  incl₀ := Sum.map W.incl₀ V.incl₀
  incl₁ := Sum.map W.incl₁ V.incl₁
  isClosedEmbedding₀ := (W.contMDiff₀.sumMap V.contMDiff₀).continuous.isClosedEmbedding
    (Sum.map_injective.2 ⟨W.isClosedEmbedding₀.injective, V.isClosedEmbedding₀.injective⟩)
  isClosedEmbedding₁ := (W.contMDiff₁.sumMap V.contMDiff₁).continuous.isClosedEmbedding
    (Sum.map_injective.2 ⟨W.isClosedEmbedding₁.injective, V.isClosedEmbedding₁.injective⟩)
  contMDiff₀ := W.contMDiff₀.sumMap V.contMDiff₀
  contMDiff₁ := W.contMDiff₁.sumMap V.contMDiff₁
  disjoint_range := by
    rw [disjoint_left]
    rintro _ ⟨a | a, rfl⟩ ⟨b | b, hb⟩
    · exact disjoint_left.1 W.disjoint_range ⟨a, rfl⟩ ⟨b, Sum.inl_injective hb⟩
    · exact Sum.inr_ne_inl hb
    · exact Sum.inl_ne_inr hb
    · exact disjoint_left.1 V.disjoint_range ⟨a, rfl⟩ ⟨b, Sum.inr_injective hb⟩
  range_union := by
    rw [ModelWithCorners.boundary_disjointUnion, ← W.range_union, ← V.range_union]
    ext y
    constructor
    · rintro (⟨a | a, rfl⟩ | ⟨a | a, rfl⟩)
      · exact Or.inl ⟨_, Or.inl ⟨a, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, Or.inl ⟨a, rfl⟩, rfl⟩
      · exact Or.inl ⟨_, Or.inr ⟨a, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, Or.inr ⟨a, rfl⟩, rfl⟩
    · rintro (⟨_, ⟨a, rfl⟩ | ⟨a, rfl⟩, rfl⟩ | ⟨_, ⟨a, rfl⟩ | ⟨a, rfl⟩, rfl⟩)
      · exact Or.inl ⟨Sum.inl a, rfl⟩
      · exact Or.inr ⟨Sum.inl a, rfl⟩
      · exact Or.inl ⟨Sum.inr a, rfl⟩
      · exact Or.inr ⟨Sum.inr a, rfl⟩
  orientation₀ := by
    have hd := fun y => ((W.contMDiff₀.sumMap V.contMDiff₀) y).mdifferentiableAt (by simp)
    rintro (m | m)
    · rw [show mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Sum.map W.incl₀ V.incl₀) (Sum.inl m) = _ from
        mfderiv_sumElim_inl (hd _), mfderiv_inl_comp W.contMDiff₀]
      exact W.orientation₀ m
    · rw [show mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Sum.map W.incl₀ V.incl₀) (Sum.inr m) = _ from
        mfderiv_sumElim_inr (hd _), mfderiv_inr_comp V.contMDiff₀]
      exact V.orientation₀ m
  orientation₁ := by
    have hd := fun y => ((W.contMDiff₁.sumMap V.contMDiff₁) y).mdifferentiableAt (by simp)
    rintro (m | m)
    · rw [show mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Sum.map W.incl₁ V.incl₁) (Sum.inl m) = _ from
        mfderiv_sumElim_inl (hd _), mfderiv_inl_comp W.contMDiff₁]
      exact W.orientation₁ m
    · rw [show mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Sum.map W.incl₁ V.incl₁) (Sum.inr m) = _ from
        mfderiv_sumElim_inr (hd _), mfderiv_inr_comp V.contMDiff₁]
      exact V.orientation₁ m

/-- The disjoint union of two X-cobordisms. -/
def sumCobordism (W V : XCobordism.{0} X x n) : XCobordism.{0} X x n :=
  { sumBare W.toCobordism V.toCobordism with
    charMap := ⟨Sum.elim W.charMap V.charMap, W.charMap.continuous.sumElim V.charMap.continuous⟩
    charMap_basepoint₀ := by
      rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact W.charMap_basepoint₀ p hp
      · exact V.charMap_basepoint₀ p hp
    charMap_basepoint₁ := by
      rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact W.charMap_basepoint₁ p hp
      · exact V.charMap_basepoint₁ p hp }

/-- The data of a disjoint union of X-cobordisms. -/
def sumCobordismUnion (W V : XCobordism.{0} X x n) : W.DisjointUnion V (sumCobordism W V) where
  i := Sum.inl
  j := Sum.inr
  isLocalDiffeomorph_i := isLocalDiffeomorph_inl
  isLocalDiffeomorph_j := isLocalDiffeomorph_inr
  injective_i := Sum.inl_injective
  injective_j := Sum.inr_injective
  isPreserving_i := W.orientation.isPreserving_inl V.orientation
  isPreserving_j := W.orientation.isPreserving_inr V.orientation
  isCompl_range := isCompl_range_inl_range_inr
  charMap_i _ := rfl
  charMap_j _ := rfl
  base₀ :=
    { i := Sum.inl
      j := Sum.inr
      isLocalDiffeomorph_i := isLocalDiffeomorph_inl
      isLocalDiffeomorph_j := isLocalDiffeomorph_inr
      injective_i := Sum.inl_injective
      injective_j := Sum.inr_injective
      isPreserving_i := W.base₀.orientation.isPreserving_inl V.base₀.orientation
      isPreserving_j := W.base₀.orientation.isPreserving_inr V.base₀.orientation
      isCompl_range := isCompl_range_inl_range_inr
      basepoints := rfl
      charMap_i := fun _ => rfl
      charMap_j := fun _ => rfl }
  base₁ :=
    { i := Sum.inl
      j := Sum.inr
      isLocalDiffeomorph_i := isLocalDiffeomorph_inl
      isLocalDiffeomorph_j := isLocalDiffeomorph_inr
      injective_i := Sum.inl_injective
      injective_j := Sum.inr_injective
      isPreserving_i := W.base₁.orientation.isPreserving_inl V.base₁.orientation
      isPreserving_j := W.base₁.orientation.isPreserving_inr V.base₁.orientation
      isCompl_range := isCompl_range_inl_range_inr
      basepoints := rfl
      charMap_i := fun _ => rfl
      charMap_j := fun _ => rfl }
  incl₀_i _ := rfl
  incl₀_j _ := rfl
  incl₁_i _ := rfl
  incl₁_j _ := rfl

/-- An X-cobordism with both ends outgoing: the first one with the opposite orientation. -/
def cup (W : XCobordism.{0} X x n) : XCobordism.{0} X x n where
  W := W.W
  orientation := W.orientation
  base₀ := (HQFT.Model.emptyX X x n).toPointedClosedManifold
  base₁ := sumPointed (reversePointed W.base₀) W.base₁
  incl₀ m := isEmptyElim (α := (HQFT.Model.emptyX X x n).M) m
  incl₁ := Sum.elim W.incl₀ W.incl₁
  isClosedEmbedding₀ :=
    haveI : IsEmpty (HQFT.Model.emptyX X x n).M := inferInstance
    (continuous_of_const fun a => isEmptyElim a).isClosedEmbedding
      (Function.injective_of_subsingleton _)
  isClosedEmbedding₁ := W.toCobordism.isClosedEmbedding_sumElim_incl
  contMDiff₀ m := isEmptyElim (α := (HQFT.Model.emptyX X x n).M) m
  contMDiff₁ := W.toCobordism.contMDiff_sumElim_incl
  disjoint_range := by
    rw [disjoint_left]
    rintro _ ⟨m, rfl⟩
    exact isEmptyElim (α := (HQFT.Model.emptyX X x n).M) m
  range_union := by
    rw [range_eq_empty_iff.2 (inferInstance : IsEmpty (HQFT.Model.emptyX X x n).M), empty_union]
    exact W.toCobordism.range_sumElim_incl
  orientation₀ m := isEmptyElim (α := (HQFT.Model.emptyX X x n).M) m
  orientation₁ := by
    rintro (m | m)
    · rw [show mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Sum.elim W.incl₀ W.incl₁) (Sum.inl m) = _ from
        W.toCobordism.mfderiv_sumElim_incl_inl m]
      show 0 < (((W.orientation.sign (W.incl₀ m) * -W.base₀.orientation.sign m : ℤˣ) : ℤ) : ℝ) * _
      rw [mul_neg, Units.val_neg, Int.cast_neg, neg_mul]
      exact neg_pos.2 (W.orientation₀ m)
    · rw [show mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Sum.elim W.incl₀ W.incl₁) (Sum.inr m) = _ from
        W.toCobordism.mfderiv_sumElim_incl_inr m]
      exact W.orientation₁ m
  charMap := W.charMap
  charMap_basepoint₀ p := isEmptyElim (α := (HQFT.Model.emptyX X x n).M) p
  charMap_basepoint₁ := by
    rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact W.charMap_basepoint₀ p hp
    · exact W.charMap_basepoint₁ p hp

/-- An X-cobordism with both ends incoming: the second one with the opposite orientation. -/
def cap (W : XCobordism.{0} X x n) : XCobordism.{0} X x n where
  W := W.W
  orientation := W.orientation
  base₀ := sumPointed W.base₀ (reversePointed W.base₁)
  base₁ := (HQFT.Model.emptyX X x n).toPointedClosedManifold
  incl₀ := Sum.elim W.incl₀ W.incl₁
  incl₁ m := isEmptyElim (α := (HQFT.Model.emptyX X x n).M) m
  isClosedEmbedding₀ := W.toCobordism.isClosedEmbedding_sumElim_incl
  isClosedEmbedding₁ :=
    haveI : IsEmpty (HQFT.Model.emptyX X x n).M := inferInstance
    (continuous_of_const fun a => isEmptyElim a).isClosedEmbedding
      (Function.injective_of_subsingleton _)
  contMDiff₀ := W.toCobordism.contMDiff_sumElim_incl
  contMDiff₁ m := isEmptyElim (α := (HQFT.Model.emptyX X x n).M) m
  disjoint_range := by
    rw [disjoint_right]
    rintro _ ⟨m, rfl⟩
    exact isEmptyElim (α := (HQFT.Model.emptyX X x n).M) m
  range_union := by
    rw [range_eq_empty_iff.2 (inferInstance : IsEmpty (HQFT.Model.emptyX X x n).M), union_empty]
    exact W.toCobordism.range_sumElim_incl
  orientation₀ := by
    rintro (m | m)
    · rw [show mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Sum.elim W.incl₀ W.incl₁) (Sum.inl m) = _ from
        W.toCobordism.mfderiv_sumElim_incl_inl m]
      exact W.orientation₀ m
    · rw [show mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Sum.elim W.incl₀ W.incl₁) (Sum.inr m) = _ from
        W.toCobordism.mfderiv_sumElim_incl_inr m]
      show (((W.orientation.sign (W.incl₁ m) * -W.base₁.orientation.sign m : ℤˣ) : ℤ) : ℝ) * _ < 0
      rw [mul_neg, Units.val_neg, Int.cast_neg, neg_mul]
      exact neg_neg_of_pos (W.orientation₁ m)
  orientation₁ m := isEmptyElim (α := (HQFT.Model.emptyX X x n).M) m
  charMap := W.charMap
  charMap_basepoint₀ := by
    rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact W.charMap_basepoint₀ p hp
    · exact W.charMap_basepoint₁ p hp
  charMap_basepoint₁ p := isEmptyElim (α := (HQFT.Model.emptyX X x n).M) p

end FieldTheoryResults.HQFTUnique

end

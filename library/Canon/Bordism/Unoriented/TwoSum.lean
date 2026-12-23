/-
Disjoint unions of collared bordisms between bordisms, without orientations.
-/
import Canon.Bordism.Unoriented.TwoBordism
import Canon.Bordism.Unoriented.Monoidal
import Canon.Lemmas.Bordism.CollarRelabel
import Canon.Lemmas.Manifold.Sum
import Canon.Lemmas.Manifold.SumCollar
import Canon.Lemmas.Manifold.SumCollarFour

/-!
# Disjoint unions of bordisms between bordisms

The disjoint union of a bordism `W` from `S` to `T` and a bordism `W'` from `S'` to `T'` is a
bordism from the disjoint union of `S` and `S'` to the disjoint union of `T` and `T'`.  Its sides
are the cylinders over the disjoint unions of the ends, which are the disjoint unions of the
cylinders over the ends.

## Main definitions

* `Unoriented.BordismB.cylinderSumDiffeomorph M M'`: the diffeomorphism from the cylinder over
  `M ⊔ M'` onto the disjoint union of the cylinders over `M` and `M'`.
* `Unoriented.BordismB.TwoBordism.sum W W'`: the disjoint union of `W` and `W'`.
-/

namespace Unoriented

open scoped Manifold ContDiff
open _root_.BordismB

noncomputable section

namespace BordismB

variable {m : ℕ} {M N M' N' : ClosedManifold m}

/-- The diffeomorphism from the cylinder `[0, 1] × (M ⊔ M')` onto the disjoint union of the
cylinders `[0, 1] × M` and `[0, 1] × M'`: the point `(u, x)` with `x` in `M` goes to `(u, x)` in
the first summand, and the point `(u, x')` with `x'` in `M'` goes to `(u, x')` in the second. -/
def cylinderSumDiffeomorph (M M' : ClosedManifold m) :
    (cylinder (M.sum M')).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯
      ((cylinder M).sum (cylinder M')).carrier :=
  ((cylinderDiffeomorph (M.sum M')).trans
      (Diffeomorph.prodSumDistrib (𝓡 m) (𝓡∂ 1) M.carrier M'.carrier (Set.Icc (0 : ℝ) 1) ∞)).trans
    (Diffeomorph.sumCongrModel (cylinderDiffeomorph M).symm (cylinderDiffeomorph M').symm)

namespace TwoBordism

variable {S T : BordismB M N} {S' T' : BordismB M' N'}

/-- The disjoint union of two collared bordisms between bordisms, `W` from `S` to `T` and `W'`
from `S'` to `T'`: a bordism from `S ⊔ S'` to `T ⊔ T'`.  Its manifold is the disjoint union of
the two manifolds, and each of its four collars is the disjoint union of the corresponding
collars of `W` and `W'`; for the two sides, the cylinder over a disjoint union is read as the
disjoint union of the two cylinders.

See more: schommer-pries-thesis-2d-extended-tqft p.210
Convention: of the symmetric monoidal structure by disjoint union this is the product of two 2-bordisms; its empty unit and its associativity, unit and symmetry isomorphisms are part of `Unoriented.BordismBicat`. -/
def sum (W : TwoBordism S T) (W' : TwoBordism S' T') : TwoBordism (S.sum S') (T.sum T') where
  carrier := W.carrier ⊕ W'.carrier
  sourceCollar := Manifold.sumCollar W.sourceCollar W'.sourceCollar
  targetCollar := Manifold.sumCollar W.targetCollar W'.targetCollar
  inCollar := Manifold.sumCollar W.inCollar W'.inCollar ∘
    Prod.map id (cylinderSumDiffeomorph M M')
  outCollar := Manifold.sumCollar W.outCollar W'.outCollar ∘
    Prod.map id (cylinderSumDiffeomorph N N')
  isLocalDiffeomorph_sourceCollar :=
    Manifold.isLocalDiffeomorph_sumCollar W.isLocalDiffeomorph_sourceCollar
      W'.isLocalDiffeomorph_sourceCollar
  injective_sourceCollar :=
    Manifold.injective_sumCollar W.injective_sourceCollar W'.injective_sourceCollar
  isLocalDiffeomorph_targetCollar :=
    Manifold.isLocalDiffeomorph_sumCollar W.isLocalDiffeomorph_targetCollar
      W'.isLocalDiffeomorph_targetCollar
  injective_targetCollar :=
    Manifold.injective_sumCollar W.injective_targetCollar W'.injective_targetCollar
  isLocalDiffeomorph_inCollar :=
    isLocalDiffeomorph_collar_comp (cylinderSumDiffeomorph M M')
      (Manifold.isLocalDiffeomorph_sumCollar W.isLocalDiffeomorph_inCollar
        W'.isLocalDiffeomorph_inCollar)
  injective_inCollar :=
    injective_collar_comp (cylinderSumDiffeomorph M M').toEquiv
      (Manifold.injective_sumCollar W.injective_inCollar W'.injective_inCollar)
  isLocalDiffeomorph_outCollar :=
    isLocalDiffeomorph_collar_comp (cylinderSumDiffeomorph N N')
      (Manifold.isLocalDiffeomorph_sumCollar W.isLocalDiffeomorph_outCollar
        W'.isLocalDiffeomorph_outCollar)
  injective_outCollar :=
    injective_collar_comp (cylinderSumDiffeomorph N N').toEquiv
      (Manifold.injective_sumCollar W.injective_outCollar W'.injective_outCollar)
  disjoint_range_sourceCollar_targetCollar :=
    Manifold.disjoint_range_sumCollar _ _ W.disjoint_range_sourceCollar_targetCollar
      W'.disjoint_range_sourceCollar_targetCollar
  disjoint_range_inCollar_outCollar :=
    (Manifold.disjoint_range_sumCollar _ _ W.disjoint_range_inCollar_outCollar
      W'.disjoint_range_inCollar_outCollar).mono (Set.range_comp_subset_range _ _)
      (Set.range_comp_subset_range _ _)
  exists_sourceCollar_inCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_inCollar
    obtain ⟨ε', hε', h'⟩ := W'.exists_sourceCollar_inCollar
    refine ⟨min ε ε', lt_min hε hε', fun s t x hs ht => ?_⟩
    rcases x with x | x
    · exact congrArg Sum.inl (h s t x (lt_of_lt_of_le hs (min_le_left _ _))
        (lt_of_lt_of_le ht (min_le_left _ _)))
    · exact congrArg Sum.inr (h' s t x (lt_of_lt_of_le hs (min_le_right _ _))
        (lt_of_lt_of_le ht (min_le_right _ _)))
  exists_sourceCollar_outCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_outCollar
    obtain ⟨ε', hε', h'⟩ := W'.exists_sourceCollar_outCollar
    refine ⟨min ε ε', lt_min hε hε', fun s t y hs ht => ?_⟩
    rcases y with y | y
    · exact congrArg Sum.inl (h s t y (lt_of_lt_of_le hs (min_le_left _ _))
        (lt_of_lt_of_le ht (min_le_left _ _)))
    · exact congrArg Sum.inr (h' s t y (lt_of_lt_of_le hs (min_le_right _ _))
        (lt_of_lt_of_le ht (min_le_right _ _)))
  exists_targetCollar_inCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_inCollar
    obtain ⟨ε', hε', h'⟩ := W'.exists_targetCollar_inCollar
    refine ⟨min ε ε', lt_min hε hε', fun s t x hs ht => ?_⟩
    rcases x with x | x
    · exact congrArg Sum.inl (h s t x (lt_of_lt_of_le hs (min_le_left _ _))
        (lt_of_lt_of_le ht (min_le_left _ _)))
    · exact congrArg Sum.inr (h' s t x (lt_of_lt_of_le hs (min_le_right _ _))
        (lt_of_lt_of_le ht (min_le_right _ _)))
  exists_targetCollar_outCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_outCollar
    obtain ⟨ε', hε', h'⟩ := W'.exists_targetCollar_outCollar
    refine ⟨min ε ε', lt_min hε hε', fun s t y hs ht => ?_⟩
    rcases y with y | y
    · exact congrArg Sum.inl (h s t y (lt_of_lt_of_le hs (min_le_left _ _))
        (lt_of_lt_of_le ht (min_le_left _ _)))
    · exact congrArg Sum.inr (h' s t y (lt_of_lt_of_le hs (min_le_right _ _))
        (lt_of_lt_of_le ht (min_le_right _ _)))
  boundary_eq :=
    (Manifold.boundary_sum_eq_union_four (s := {t : EuclideanHalfSpace 1 | t.1 0 = 0})
      W.boundary_eq W'.boundary_eq).trans
      (congrArg₂ (· ∪ ·) rfl
        (congrArg₂ (· ∪ ·)
          (image_collar_comp (cylinderSumDiffeomorph M M').toEquiv).symm
          (image_collar_comp (cylinderSumDiffeomorph N N').toEquiv).symm))

end TwoBordism

end BordismB

end

end Unoriented

/-
Disjoint unions of collared bordisms between bordisms.
-/
import Canon.Bordism.TwoBordism
import Canon.Bordism.DisjointUnion
import Canon.Lemmas.Bordism.CollarRelabel
import Canon.Lemmas.Manifold.Sum

/-!
# Disjoint union of bordisms between bordisms

The tensor product of 2-morphisms of the bordism bicategory is the disjoint union.

## Main definitions

* `BordismB.cylinderSumDiffeomorph M M'`: the cylinder over a disjoint union `M ⊔ M'` is the
  disjoint union of the cylinders over `M` and over `M'`.
* `BordismB.TwoBordism.sum W W'`: the disjoint union of `W : S ⇒ T` and `W' : S' ⇒ T'`, a
  bordism from `S ⊔ S'` to `T ⊔ T'`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m}

/-- The cylinder `[0, 1] × (M ⊔ M')` over a disjoint union, as the disjoint union of the
cylinders `[0, 1] × M` and `[0, 1] × M'`: the point `(u, x)` with `x` in `M` goes to the point
`(u, x)` of the first cylinder, and likewise for `M'`. -/
def cylinderSumDiffeomorph (M M' : ClosedOrientedManifold m) :
    (cylinder (M.sum M')).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯
      ((cylinder M).carrier ⊕ (cylinder M').carrier) :=
  (cylinderDiffeomorph (M.sum M')).trans
    ((Diffeomorph.prodSumDistrib (𝓡 m) (𝓡∂ 1) M.carrier M'.carrier (Set.Icc (0 : ℝ) 1) ∞).trans
      (Diffeomorph.sumCongrModel (cylinderDiffeomorph M).symm (cylinderDiffeomorph M').symm))

namespace TwoBordism

variable {S T : BordismB M N} {S' T' : BordismB M' N'}

/-- The disjoint union of two bordisms between bordisms, `W` from `S` to `T` and `W'` from `S'`
to `T'`: a bordism from `S ⊔ S'` to `T ⊔ T'`.  It is the disjoint union of the underlying
oriented manifolds, with the disjoint unions of the collars of the sources, of the targets and
of the sides; the side `[0, 1] × (M ⊔ M')` is the disjoint union of the sides `[0, 1] × M` and
`[0, 1] × M'`.

See more: schommer-pries-thesis-2d-extended-tqft p.210
See more: carqueville-runkel-introductory-lectures-tqft p.33
Convention: the disjoint union of the oriented bordisms between bordisms of the second source, a bordism between the disjoint unions `BordismB.sum` of the sources and of the targets. -/
def sum (W : TwoBordism S T) (W' : TwoBordism S' T') : TwoBordism (S.sum S') (T.sum T') where
  carrier := W.carrier ⊕ W'.carrier
  orientation := W.orientation.sum W'.orientation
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
  preserves_sourceCollar :=
    Manifold.Orientation.preserves_sumCollar W.preserves_sourceCollar W'.preserves_sourceCollar
  isLocalDiffeomorph_targetCollar :=
    Manifold.isLocalDiffeomorph_sumCollar W.isLocalDiffeomorph_targetCollar
      W'.isLocalDiffeomorph_targetCollar
  injective_targetCollar :=
    Manifold.injective_sumCollar W.injective_targetCollar W'.injective_targetCollar
  reverses_targetCollar :=
    Manifold.Orientation.reverses_sumCollar W.reverses_targetCollar W'.reverses_targetCollar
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
    (range_collar_comp (c := Manifold.sumCollar W.inCollar W'.inCollar)
      (cylinderSumDiffeomorph M M').toEquiv).symm ▸
    (range_collar_comp (c := Manifold.sumCollar W.outCollar W'.outCollar)
      (cylinderSumDiffeomorph N N').toEquiv).symm ▸
    Manifold.disjoint_range_sumCollar _ _ W.disjoint_range_inCollar_outCollar
      W'.disjoint_range_inCollar_outCollar
  exists_sourceCollar_inCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_inCollar
    obtain ⟨δ, hδ, h'⟩ := W'.exists_sourceCollar_inCollar
    refine ⟨min ε δ, lt_min hε hδ, fun s t x hs ht => ?_⟩
    rcases x with x | x
    · exact congrArg Sum.inl (h s t x (lt_of_lt_of_le hs (min_le_left _ _))
        (lt_of_lt_of_le ht (min_le_left _ _)))
    · exact congrArg Sum.inr (h' s t x (lt_of_lt_of_le hs (min_le_right _ _))
        (lt_of_lt_of_le ht (min_le_right _ _)))
  exists_sourceCollar_outCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_outCollar
    obtain ⟨δ, hδ, h'⟩ := W'.exists_sourceCollar_outCollar
    refine ⟨min ε δ, lt_min hε hδ, fun s t y hs ht => ?_⟩
    rcases y with y | y
    · exact congrArg Sum.inl (h s t y (lt_of_lt_of_le hs (min_le_left _ _))
        (lt_of_lt_of_le ht (min_le_left _ _)))
    · exact congrArg Sum.inr (h' s t y (lt_of_lt_of_le hs (min_le_right _ _))
        (lt_of_lt_of_le ht (min_le_right _ _)))
  exists_targetCollar_inCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_inCollar
    obtain ⟨δ, hδ, h'⟩ := W'.exists_targetCollar_inCollar
    refine ⟨min ε δ, lt_min hε hδ, fun s t x hs ht => ?_⟩
    rcases x with x | x
    · exact congrArg Sum.inl (h s t x (lt_of_lt_of_le hs (min_le_left _ _))
        (lt_of_lt_of_le ht (min_le_left _ _)))
    · exact congrArg Sum.inr (h' s t x (lt_of_lt_of_le hs (min_le_right _ _))
        (lt_of_lt_of_le ht (min_le_right _ _)))
  exists_targetCollar_outCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_outCollar
    obtain ⟨δ, hδ, h'⟩ := W'.exists_targetCollar_outCollar
    refine ⟨min ε δ, lt_min hε hδ, fun s t y hs ht => ?_⟩
    rcases y with y | y
    · exact congrArg Sum.inl (h s t y (lt_of_lt_of_le hs (min_le_left _ _))
        (lt_of_lt_of_le ht (min_le_left _ _)))
    · exact congrArg Sum.inr (h' s t y (lt_of_lt_of_le hs (min_le_right _ _))
        (lt_of_lt_of_le ht (min_le_right _ _)))
  boundary_eq := by
    have hs := Manifold.image_sumCollar W.sourceCollar W'.sourceCollar
      {t : EuclideanHalfSpace 1 | t.1 0 = 0}
    have ht := Manifold.image_sumCollar W.targetCollar W'.targetCollar
      {t : EuclideanHalfSpace 1 | t.1 0 = 0}
    have hi := Manifold.image_sumCollar W.inCollar W'.inCollar
      {t : EuclideanHalfSpace 1 | t.1 0 = 0}
    have ho := Manifold.image_sumCollar W.outCollar W'.outCollar
      {t : EuclideanHalfSpace 1 | t.1 0 = 0}
    have hi' := image_collar_comp (c := Manifold.sumCollar W.inCollar W'.inCollar)
      (cylinderSumDiffeomorph M M').toEquiv
    have ho' := image_collar_comp (c := Manifold.sumCollar W.outCollar W'.outCollar)
      (cylinderSumDiffeomorph N N').toEquiv
    rw [ModelWithCorners.boundary_disjointUnion, W.boundary_eq, W'.boundary_eq]
    refine Eq.trans ?_ (congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) hs.symm ht.symm)
      (congrArg₂ (· ∪ ·) (hi'.trans hi).symm (ho'.trans ho).symm))
    simp only [Set.image_union]
    ac_rfl

end TwoBordism

end BordismB

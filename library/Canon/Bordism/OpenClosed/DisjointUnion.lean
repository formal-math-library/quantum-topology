/-
Disjoint unions of open-closed cobordisms.
-/
import Canon.Bordism.OpenClosed.Collared
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.SumCollar
import Canon.Lemmas.OpenClosedBordism.Corner
import Canon.Manifold.SumCollar
import Canon.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Sum

/-!
# Disjoint unions of open-closed cobordisms

## Main definitions

* `OpenClosedBordism.sum W W'`: the disjoint union of two cobordisms.
* `CompactOrientedCurve.sumCongr`, `CompactOrientedCurve.sumAssoc`,
  `CompactOrientedCurve.sumComm`, `CompactOrientedCurve.sumEmpty`,
  `CompactOrientedCurve.emptySum`: the canonical diffeomorphisms of disjoint unions.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace OpenClosedBordism

variable {X Y X' Y' : CompactOrientedCurve}

/-- The disjoint union of a cobordism from `X` to `Y` and a cobordism from `X'` to `Y'`, a
cobordism from the disjoint union of `X` and `X'` to that of `Y` and `Y'`: the embeddings of the
ends are those of the two summands, side by side.

See more: lauda-pfeiffer-open-closed-strings p.16
Convention: a single boundary label, so no colouring of the free boundary is carried. -/
def sum (W : OpenClosedBordism X Y) (W' : OpenClosedBordism X' Y') :
    OpenClosedBordism (X.sum X') (Y.sum Y') where
  carrier := W.carrier ⊕ W'.carrier
  orientation := W.orientation.sum W'.orientation
  inEnd := Sum.map W.inEnd W'.inEnd
  outEnd := Sum.map W.outEnd W'.outEnd
  exists_collars :=
    ⟨sumCollar W.inCollar W'.inCollar, sumCollar W.outCollar W'.outCollar,
      ⟨isLocalDiffeomorph_sumCollar W.isLocalDiffeomorph_inCollar W'.isLocalDiffeomorph_inCollar,
        injective_sumCollar W.injective_inCollar W'.injective_inCollar,
        Manifold.Orientation.preserves_sumCollar W.preserves_inCollar W'.preserves_inCollar,
        fun x => by
          rcases x with x | x
          · exact congrArg Sum.inl (W.inCollar_zero x)
          · exact congrArg Sum.inr (W'.inCollar_zero x)⟩,
      ⟨isLocalDiffeomorph_sumCollar W.isLocalDiffeomorph_outCollar W'.isLocalDiffeomorph_outCollar,
        injective_sumCollar W.injective_outCollar W'.injective_outCollar,
        Manifold.Orientation.reverses_sumCollar W.reverses_outCollar W'.reverses_outCollar,
        fun y => by
          rcases y with y | y
          · exact congrArg Sum.inl (W.outCollar_zero y)
          · exact congrArg Sum.inr (W'.outCollar_zero y)⟩,
      disjoint_range_sumCollar _ _ W.disjoint_range W'.disjoint_range⟩
  corner_mem := by
    rintro (w | w) hw
    · rcases W.corner_mem w ((isLocalDiffeomorphAt_inl (I := quarterPlane) (n := ∞)
          (M' := W'.carrier) w).isCornerPoint_iff.1 hw) with
        ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · exact Or.inl ⟨Sum.inl x, ModelWithCorners.boundaryPoint_inl x hx, rfl⟩
      · exact Or.inr ⟨Sum.inl y, ModelWithCorners.boundaryPoint_inl y hy, rfl⟩
    · rcases W'.corner_mem w ((isLocalDiffeomorphAt_inr (I := quarterPlane) (n := ∞)
          (M := W.carrier) w).isCornerPoint_iff.1 hw) with
        ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · exact Or.inl ⟨Sum.inr x, ModelWithCorners.boundaryPoint_inr x hx, rfl⟩
      · exact Or.inr ⟨Sum.inr y, ModelWithCorners.boundaryPoint_inr y hy, rfl⟩

end OpenClosedBordism

namespace CompactOrientedCurve

/-- The disjoint union of two diffeomorphisms of one-manifolds. -/
def sumCongr {X Y X' Y' : CompactOrientedCurve}
    (f : X.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y.carrier) (g : X'.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y'.carrier) :
    (X.sum X').carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ (Y.sum Y').carrier :=
  Diffeomorph.sumCongr f g

/-- The associativity diffeomorphism of disjoint unions of one-manifolds. -/
def sumAssoc (X Y Z : CompactOrientedCurve) :
    ((X.sum Y).sum Z).carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ (X.sum (Y.sum Z)).carrier :=
  Diffeomorph.sumAssoc (𝓡∂ 1) X.carrier ∞ Y.carrier Z.carrier

/-- The exchange of the summands of a disjoint union of two one-manifolds. -/
def sumComm (X Y : CompactOrientedCurve) :
    (X.sum Y).carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ (Y.sum X).carrier :=
  Diffeomorph.sumComm (𝓡∂ 1) X.carrier ∞ Y.carrier

/-- The right unit diffeomorphism of disjoint unions of one-manifolds. -/
def sumEmpty (X : CompactOrientedCurve) :
    (X.sum empty).carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ X.carrier :=
  Diffeomorph.sumEmpty (𝓡∂ 1) X.carrier ∞

/-- The left unit diffeomorphism of disjoint unions of one-manifolds. -/
def emptySum (X : CompactOrientedCurve) :
    (empty.sum X).carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ X.carrier :=
  Diffeomorph.emptySum (𝓡∂ 1) X.carrier empty.carrier ∞

variable (X Y Z : CompactOrientedCurve)

/-- The associativity diffeomorphism preserves orientation. -/
theorem preserves_sumAssoc :
    ((X.sum Y).sum Z).orientation.Preserves (X.sum (Y.sum Z)).orientation (sumAssoc X Y Z) :=
  Manifold.Orientation.preserves_sumAssoc _ _ _

/-- The inverse of the associativity diffeomorphism preserves orientation. -/
theorem preserves_sumAssoc_symm :
    (X.sum (Y.sum Z)).orientation.Preserves ((X.sum Y).sum Z).orientation
      (sumAssoc X Y Z).symm :=
  Manifold.Orientation.preserves_sumAssoc_symm _ _ _

/-- The exchange of the summands preserves orientation. -/
theorem preserves_sumComm : (X.sum Y).orientation.Preserves (Y.sum X).orientation (sumComm X Y) :=
  Manifold.Orientation.preserves_sumSwap _ _

/-- The right unit diffeomorphism preserves orientation. -/
theorem preserves_sumEmpty : (X.sum empty).orientation.Preserves X.orientation (sumEmpty X) :=
  Manifold.Orientation.preserves_sumEmpty _ _

/-- The left unit diffeomorphism preserves orientation. -/
theorem preserves_emptySum : (empty.sum X).orientation.Preserves X.orientation (emptySum X) :=
  Manifold.Orientation.preserves_emptySum _ _

end CompactOrientedCurve

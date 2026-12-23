/-
Gluing data for oriented sheet data on the regions of a cover.
-/
import Mathlib.Logic.Equiv.Sum
import Mathlib.Topology.Connected.Clopen
import Mathlib.Data.Finite.Defs

/-!
# Oriented gluing data

A surface over the plane is glued from local models over the open sets of a cover.  Each open set
carries sheet data, and each overlap of two open sets carries gluing data, which say how the
sheets over the two sets are identified.  For an oriented surface the sheets are labelled by the
positive or by the negative point, and the gluing data respect the labels.

## Main definitions

* `Bordism.OrientedGluingData`: oriented gluing data on the overlaps without singularities of
  the regions of a cover: a bijection of the pairs `(S₊, S₋)` on every component of every
  overlap, with the cocycle condition at the points of three regions.
* `Bordism.OrientedFoldSheetData`: the oriented sheet data `(S₊, S₋, {t₊}, {t₋})` on one side of
  an overlap which contains fold singularities.
* `Bordism.OrientedFoldSheetData.IsOrientedGluing`: oriented gluing data on an overlap which
  contains fold singularities: fold gluing data which are a pair of bijections `S₊ ≅ S̄₊`,
  `S₋ ≅ S̄₋` and do not permute the two fold sheets.
-/

universe u v w

namespace Bordism

/-- Oriented gluing data on the overlaps without singularities of the regions `U i` of a cover,
for oriented sheet data `(S₊ i, S₋ i)` on the regions.  To every connected component of the
overlap of two regions it assigns a bijection of pairs `(S₊ i, S₋ i) ≅ (S₊ j, S₋ j)`: one of the
positive and one of the negative sheets.  At every point of three regions the cocycle condition
holds: the bijection from `i` to `j` followed by the one from `j` to `k` is the one from `i` to
`k`, each taken on the component of its overlap which contains the point.

See more: schommer-pries-thesis-2d-extended-tqft p.248
See more: schommer-pries-thesis-2d-extended-tqft p.248
Convention: case (1) of the definition, overlaps without singularities; case (2) is `Bordism.OrientedFoldSheetData.IsOrientedGluing`.  As for sheet data, an overlap is glued component by component.  `Pos i`, `Neg i` are the sheet data of `U i`. -/
structure OrientedGluingData {X : Type u} [TopologicalSpace X] {ι : Type v} (U : ι → Set X)
    (Pos Neg : ι → Type w) where
  /-- The bijection `S₊ i ≅ S₊ j` on a component of the overlap of `U i` and `U j`. -/
  pos : ∀ i j, ConnectedComponents ↥(U i ∩ U j) → (Pos i ≃ Pos j)
  /-- The bijection `S₋ i ≅ S₋ j` on a component of the overlap of `U i` and `U j`. -/
  neg : ∀ i j, ConnectedComponents ↥(U i ∩ U j) → (Neg i ≃ Neg j)
  pos_cocycle : ∀ i j k (y : X) (hi : y ∈ U i) (hj : y ∈ U j) (hk : y ∈ U k),
    (pos i j (.mk ⟨y, hi, hj⟩)).trans (pos j k (.mk ⟨y, hj, hk⟩)) = pos i k (.mk ⟨y, hi, hk⟩)
  neg_cocycle : ∀ i j k (y : X) (hi : y ∈ U i) (hj : y ∈ U j) (hk : y ∈ U k),
    (neg i j (.mk ⟨y, hi, hj⟩)).trans (neg j k (.mk ⟨y, hj, hk⟩)) = neg i k (.mk ⟨y, hi, hk⟩)

/-- Oriented sheet data on one side of an overlap which contains fold singularities: a quadruple
`(S₊, S₋, {t₊}, {t₋})`.  The finite sets `S₊` and `S₋` hold the sheets labelled by the positive
and by the negative point, and `t₊`, `t₋` are the two further sheets which meet along the fold,
one of each sign.  Forgetting the signs leaves the pair `(S₊ ⊔ S₋, T)`, with `T = {t₊, t₋}` a set of two
elements.

See more: schommer-pries-thesis-2d-extended-tqft p.248
See more: schommer-pries-thesis-2d-extended-tqft p.248
Convention: this is the quadruple of case (2) of the definition.  The one-element sets `{t₊}` and `{t₋}` are given by two elements `tPos ≠ tNeg` of a type `Fold`, which they exhaust; so `Fold` is the two-element set `T = {t₊, t₋}` of the unoriented sheet data `(S₊ ⊔ S₋, T)`.  `S₊` and `S₋` are finite, as the sheets of sheet data are. -/
structure OrientedFoldSheetData where
  /-- The set `S₊` of sheets labelled by the positive point. -/
  Pos : Type u
  /-- The set `S₋` of sheets labelled by the negative point. -/
  Neg : Type u
  /-- There are finitely many positive sheets. -/
  [finite_pos : Finite Pos]
  /-- There are finitely many negative sheets. -/
  [finite_neg : Finite Neg]
  /-- The set `T = {t₊, t₋}` of the two sheets which meet along the fold. -/
  Fold : Type u
  /-- The fold sheet `t₊`. -/
  tPos : Fold
  /-- The fold sheet `t₋`. -/
  tNeg : Fold
  tPos_ne_tNeg : tPos ≠ tNeg
  eq_tPos_or_eq_tNeg : ∀ t : Fold, t = tPos ∨ t = tNeg

namespace OrientedFoldSheetData

instance (F : OrientedFoldSheetData.{u}) : Finite F.Pos := F.finite_pos

instance (F : OrientedFoldSheetData.{u}) : Finite F.Neg := F.finite_neg

/-- Fold gluing data `(φ, ψ)` between the sheet data without signs, a bijection
`φ : S₊ ⊔ S₋ ≅ S̄₊ ⊔ S̄₋` of the sheets and a bijection `ψ : T ≅ T̄` of the fold sheets, are
*oriented gluing data* from the quadruple `F = (S₊, S₋, {t₊}, {t₋})` to the quadruple
`G = (S̄₊, S̄₋, {t̄₊}, {t̄₋})` on an overlap which contains fold singularities when `φ` is a pair
of bijections `S₊ ≅ S̄₊` and `S₋ ≅ S̄₋`, and `ψ` does not permute the two-element set
`T = {t₊, t₋}`: it sends `t₊` to `t̄₊` and `t₋` to `t̄₋`.  So the oriented gluing data from `F`
to `G` are the pairs of bijections `S₊ ≅ S̄₊`, `S₋ ≅ S̄₋`, and nothing else.

See more: schommer-pries-thesis-2d-extended-tqft p.248
See more: schommer-pries-thesis-2d-extended-tqft p.248
Convention: this is case (2) of the definition, overlaps with fold singularities; case (1) is `Bordism.OrientedGluingData`.  The gluing data are given as those fold gluing data `(φ, ψ)` of the sheet data without signs, `(S₊ ⊔ S₋, T)` and `(S̄₊ ⊔ S̄₋, T̄)`, which are oriented; `ψ` is then determined. -/
structure IsOrientedGluing (F G : OrientedFoldSheetData.{u})
    (φ : F.Pos ⊕ F.Neg ≃ G.Pos ⊕ G.Neg) (ψ : F.Fold ≃ G.Fold) : Prop where
  exists_eq_sumCongr : ∃ (pos : F.Pos ≃ G.Pos) (neg : F.Neg ≃ G.Neg), φ = Equiv.sumCongr pos neg
  apply_tPos : ψ F.tPos = G.tPos
  apply_tNeg : ψ F.tNeg = G.tNeg

end OrientedFoldSheetData

end Bordism

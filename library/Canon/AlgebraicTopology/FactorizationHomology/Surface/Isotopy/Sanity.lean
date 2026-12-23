import Canon.AlgebraicTopology.FactorizationHomology.Surface.Isotopy
import Canon.Models.QuadrantScaling

open CategoryTheory Bicategory QuadrantScaling OrientedMfldCorners

noncomputable section

namespace IsotopyChecks

/-- The quadrant as an object of the isotopy `(2,1)`-category. -/
def quadrantObj : IsotopyMfldCorners := ⟨quadrant⟩

/-- The scaling by `2`, read as a continuous map, moves the point `(1, 0)` to `(2, 0)`: its first
coordinate is `2`. -/
theorem toContinuousMap_scaleHom_pt :
    (toContinuousMap (scaleHom 2 two_pos) pt).1 0 = 2 := by
  change (2 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) 0 = 2
  simp

/-- The scaling by `2` is not the identity embedding. -/
theorem scaleHom_two_ne_id : scaleHom 2 two_pos ≠ 𝟙 quadrant := by
  intro h
  have h2 := toContinuousMap_scaleHom_pt
  rw [h] at h2
  change (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) 0 = 2 at h2
  norm_num at h2

/-- Characterisation (§2.1, 2-morphisms are isotopies): a 2-morphism `f ⟶ g` exists exactly when
the embeddings `f` and `g` are joined by a path in the embedding space. -/
theorem nonempty_twoCell_iff {M N : IsotopyMfldCorners} (f g : M ⟶ N) :
    Nonempty (f ⟶ g) ↔ Joined f.as g.as :=
  ⟨fun ⟨η⟩ => by rcases η with ⟨p⟩; exact ⟨p⟩, fun ⟨p⟩ => ⟨Path.Homotopic.Quotient.mk p⟩⟩

/-- The `(2,1)`-category is not locally discrete: the isotopy `t ↦ (1 + t) • ·` is a 2-morphism
between two distinct 1-morphisms, the identity of the quadrant and the scaling by `2`. (Reading
the 2-morphisms as equalities of embeddings fails here.) -/
theorem exists_twoCell_ne :
    ∃ f g : quadrantObj ⟶ quadrantObj, f ≠ g ∧ Nonempty (f ⟶ g) :=
  ⟨⟨𝟙 quadrant⟩, ⟨scaleHom 2 two_pos⟩,
    fun h => scaleHom_two_ne_id (congrArg FundamentalGroupoid.as h).symm,
    ⟨Path.Homotopic.Quotient.mk scalePath⟩⟩

/-- The quadrant disk as an object of the isotopy `(2,1)`-category of `Disk_{2,∂}^{or}`. -/
def quadrantDiscObj : IsotopyCornerDisc true := quadrantDisc

/-- The disk sub-bicategory `Disk_{2,∂}^{or}` keeps the isotopies: on the quadrant disk, the
identity and the scaling by `2` are distinct 1-morphisms joined by a 2-morphism. -/
theorem isotopyCornerDisc_exists_twoCell_ne :
    ∃ f g : quadrantDiscObj ⟶ quadrantDiscObj, f ≠ g ∧ Nonempty (f ⟶ g) := by
  obtain ⟨f, g, hne, ⟨η⟩⟩ := exists_twoCell_ne
  refine ⟨Bicategory.InducedBicategory.mkHom f, Bicategory.InducedBicategory.mkHom g, fun h => ?_,
    ⟨Bicategory.InducedBicategory.mkHom₂ η⟩⟩
  exact hne (congrArg (Bicategory.InducedBicategory.Hom.hom
    (F := fun X : CornerDisc true => (⟨X.obj⟩ : IsotopyMfldCorners))) h)

/-- Every 2-morphism is invertible (a `(2,1)`-category). -/
theorem isIso_twoCell {M N : IsotopyMfldCorners} {f g : M ⟶ N} (η : f ⟶ g) : IsIso η :=
  inferInstance

/-- Composition of embeddings, as a continuous map on the product, computed at a concrete pair:
scaling by `2`, then by `3`, is scaling by `6`. -/
theorem compMap_scale :
    compMap quadrant quadrant quadrant (scaleHom 2 two_pos, scaleHom 3 three_pos) =
      scaleHom 6 (by norm_num) :=
  scaleHom_comp

/-- Precomposition with the scaling by `2` sends the scaling by `3` to the scaling by `6`. -/
theorem precompMap_scale :
    precompMap (scaleHom 2 two_pos) quadrant (scaleHom 3 three_pos) = scaleHom 6 (by norm_num) :=
  scaleHom_comp

/-- Postcomposition with the scaling by `3` sends the scaling by `2` to the scaling by `6`. -/
theorem postcompMap_scale :
    postcompMap quadrant (scaleHom 3 three_pos) (scaleHom 2 two_pos) = scaleHom 6 (by norm_num) :=
  scaleHom_comp

/-- The scaling by `r > 0` as a 1-morphism of the isotopy `(2,1)`-category. -/
def scaleCell (r : ℝ) (hr : 0 < r) : quadrantObj ⟶ quadrantObj := ⟨scaleHom r hr⟩

/-- The isotopy class of `t ↦ (1 + t) • ·`, a 2-morphism from the identity 1-morphism of the
quadrant to the scaling by `2`. -/
def isotopyCell : 𝟙 quadrantObj ⟶ scaleCell 2 two_pos :=
  Path.Homotopic.Quotient.mk scalePath

/-- A 2-morphism scale 3 ⟶ scale 6 exists; the statement names no whiskering. -/
theorem nonempty_whiskerLeft_scale :
    Nonempty (scaleCell 3 three_pos ⟶ scaleCell 6 (by norm_num)) := by
  have h : scaleCell 3 three_pos ≫ scaleCell 2 two_pos = scaleCell 6 (by norm_num) :=
    congrArg FundamentalGroupoid.mk (Subtype.ext (funext fun x => Subtype.ext (by
      change (2 : ℝ) • (3 : ℝ) • x.1 = (6 : ℝ) • x.1
      rw [smul_smul]
      norm_num)))
  exact ⟨scaleCell 3 three_pos ◁ isotopyCell ≫ eqToHom h⟩

/-- A 2-morphism scale 3 ⟶ scale 6 exists; the statement names no whiskering. -/
theorem nonempty_whiskerRight_scale :
    Nonempty (scaleCell 3 three_pos ⟶ scaleCell 6 (by norm_num)) := by
  have h : scaleCell 2 two_pos ≫ scaleCell 3 three_pos = scaleCell 6 (by norm_num) :=
    congrArg FundamentalGroupoid.mk scaleHom_comp
  exact ⟨isotopyCell ▷ scaleCell 3 three_pos ≫ eqToHom h⟩

/-- Left whiskering computed: `scale₃ ◁ [t ↦ (1 + t) • ·]` is the class of the isotopy
`t ↦ (3 (1 + t)) • ·` from the scaling by `3` to the scaling by `6`: precomposing each stage of
the isotopy with the scaling by `3`. -/
theorem whiskerLeftCell_scale :
    IsotopyMfldCorners.whiskerLeftCell (scaleCell 3 three_pos) isotopyCell =
      (Path.Homotopic.Quotient.mk ((scaleLine 3 three_pos).cast rfl scaleHom_comp_three_two) :
        scaleCell 3 three_pos ≫ 𝟙 quadrantObj ⟶ scaleCell 3 three_pos ≫ scaleCell 2 two_pos) :=
  congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Subtype.ext (funext fun x =>
    Subtype.ext (by
      change ((1 : ℝ) + t) • (3 : ℝ) • x.1 = ((3 : ℝ) * (1 + t)) • x.1
      rw [smul_smul, mul_comm]))))

/-- Right whiskering computed: `[t ↦ (1 + t) • ·] ▷ scale₃` is the class of the isotopy
`t ↦ (3 (1 + t)) • ·` from the scaling by `3` to the scaling by `6`: postcomposing each stage of
the isotopy with the scaling by `3`. -/
theorem whiskerRightCell_scale :
    IsotopyMfldCorners.whiskerRightCell isotopyCell (scaleCell 3 three_pos) =
      (Path.Homotopic.Quotient.mk ((scaleLine 3 three_pos).cast rfl scaleHom_comp_two_three) :
        𝟙 quadrantObj ≫ scaleCell 3 three_pos ⟶ scaleCell 2 two_pos ≫ scaleCell 3 three_pos) :=
  congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Subtype.ext (funext fun x =>
    Subtype.ext (by
      change (3 : ℝ) • ((1 : ℝ) + t) • x.1 = ((3 : ℝ) * (1 + t)) • x.1
      rw [smul_smul]))))

end IsotopyChecks

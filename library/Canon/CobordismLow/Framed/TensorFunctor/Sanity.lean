import Canon.CobordismLow.Framed.Examples
import Canon.CobordismLow.Framed.CellUnion.Sanity
import Canon.CobordismLow.Framed.TensorFunctor
import Canon.Lemmas.CobordismLow.Companions.Tensor

/-!
# Tests of disjoint union as a pseudofunctor

The pseudofunctor puts the first argument first, takes identities to identities and composites to
composites: strictly where lengths agree and only up to isomorphism in general.
-/

namespace CobordismLow.TensorFunctorSanity

open CategoryTheory Bicategory FramedPoints

variable {X X' Y Y' Z Z' : FramedPoints}

/-- The first argument is the first summand. -/
theorem obj_positive_negative :
    (tensorFunctor.obj (positive, negative)).frame (pointTag 0 0) = ![(1, 0), (0, 1)] ∧
      (tensorFunctor.obj (positive, negative)).frame (pointTag 1 0) = ![(1, 0), (0, -1)] := by
  constructor
  · show Function.extend (pointTag 0) positive.frame 0 (pointTag 0 0) +
      Function.extend (pointTag 1) negative.frame 0 (pointTag 0 0) = _
    rw [(injective_pointTag 0).extend_apply,
      Function.extend_apply' _ _ _ fun ⟨v, hv⟩ ↦ pointTag_ne one_ne_zero v 0 hv]
    simp [positive, FramedPoints.singleton]
  · show Function.extend (pointTag 0) positive.frame 0 (pointTag 1 0) +
      Function.extend (pointTag 1) negative.frame 0 (pointTag 1 0) = _
    rw [(injective_pointTag 1).extend_apply,
      Function.extend_apply' _ _ _ fun ⟨v, hv⟩ ↦ pointTag_ne zero_ne_one v 0 hv]
    simp [negative, FramedPoints.singleton]

/-- On 1-morphisms the two bordisms stand side by side, the first under the tag `0`. -/
theorem map_surface (f : X ⟶ Y) (f' : X' ⟶ Y') (p : SurfaceSpace) :
    (surfaceTag 0 p ∈ (tensorFunctor.map
        ((f, f') : (X, X') ⟶ (Y, Y'))).toSurface.carrier ↔
      p ∈ (f : FramedBordism X Y).toSurface.carrier) ∧
    (surfaceTag 1 p ∈ (tensorFunctor.map
        ((f, f') : (X, X') ⟶ (Y, Y'))).toSurface.carrier ↔
      p ∈ (f' : FramedBordism X' Y').toSurface.carrier) :=
  ⟨FramedSurface.surfaceTag_mem_disjUnion_left _ _,
    FramedSurface.surfaceTag_mem_disjUnion_right _ _⟩

/-- On 1-morphisms each summand keeps its framing, carried along with its tag. -/
theorem map_surface_frame (f : X ⟶ Y) (f' : X' ⟶ Y') (p : SurfaceSpace) (i : Fin 2) :
    (tensorFunctor.map ((f, f') : (X, X') ⟶ (Y, Y'))).toSurface.frame (surfaceTag 0 p) i =
        surfaceShift ((f : FramedBordism X Y).toSurface.frame p i) ∧
      (tensorFunctor.map ((f, f') : (X, X') ⟶ (Y, Y'))).toSurface.frame (surfaceTag 1 p) i =
        surfaceShift ((f' : FramedBordism X' Y').toSurface.frame p i) :=
  ⟨congrFun (FramedSurface.frame_disjUnion_left _ _ p) i,
    congrFun (FramedSurface.frame_disjUnion_right _ _ p) i⟩

/-- The image of an identity is an identity. -/
theorem map_id : tensorFunctor.map (𝟙 (X, Y)) = 𝟙 (X.disjUnion Y) :=
  FramedBordism.id_disjUnion_id X Y

/-- Where the first two lengths agree, composites go to composites on the nose and the comparison
is the identity. -/
theorem mapComp_of_length_eq (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y ⟶ Z) (g' : Y' ⟶ Z')
    (h : FramedBordism.length f = FramedBordism.length f') :
    (tensorFunctor.mapComp ((f, f') : (X, X') ⟶ (Y, Y'))
      ((g, g') : (Y, Y') ⟶ (Z, Z'))).hom =
        eqToHom (disjUnion_comp_eq f f' g g' h).symm :=
  compDisjUnionIso_hom_of_length_eq h

/-- The comparison does not depend on how the bordisms are lengthened: any isomorphisms with
bordisms of which the first two have equal lengths give it. -/
theorem mapComp_eq_lengthenedIso {f u : X ⟶ Y} {f' u' : X' ⟶ Y'} {g v : Y ⟶ Z} {g' v' : Y' ⟶ Z'}
    (p : f ≅ u) (p' : f' ≅ u') (q : g ≅ v) (q' : g' ≅ v')
    (h : FramedBordism.length u = FramedBordism.length u') :
    (tensorFunctor.mapComp ((f, f') : (X, X') ⟶ (Y, Y'))
      ((g, g') : (Y, Y') ⟶ (Z, Z'))).hom = (lengthenedIso p p' q q' h).hom := by
  have h₁ := lengthenedIso_naturality_left p p' (padFstIso f f') (padSndIso f f') q q' h
    (length_pad f f') (𝟙 f) (𝟙 f')
  have h₂ := lengthenedIso_naturality_right (padFstIso f f') (padSndIso f f') q q'
    (padFstIso g g') (padSndIso g g') (length_pad f f') (𝟙 g) (𝟙 g')
  simp only [id_whiskerRight, whiskerLeft_id, sumHom₂_id, Category.id_comp, Category.comp_id]
    at h₁ h₂
  exact h₂.trans h₁

/-- With unequal lengths the comparison is not an equality: the composite of the unions of the
identity and a sheet of length one, in the two orders, has length two. -/
theorem map_comp_ne (X : FramedPoints) :
    let u : (X, X) ⟶ (X, X) := (FramedBordism.id X, FramedBordism.cylinder X 1 zero_le_one)
    let v : (X, X) ⟶ (X, X) := (FramedBordism.cylinder X 1 zero_le_one, FramedBordism.id X)
    tensorFunctor.map (u ≫ v) ≠ tensorFunctor.map u ≫ tensorFunctor.map v := fun h ↦ by
  have e : max (0 + (1 : ℝ)) (1 + 0) = max 0 1 + max 1 0 := congrArg FramedBordism.length h
  norm_num at e

/-- On 2-cells it is the union of classes. -/
theorem map₂_mk {f g : X ⟶ Y} {f' g' : X' ⟶ Y'} (S : FramedTwoBordism f g)
    (T : FramedTwoBordism f' g') :
    tensorFunctor.map₂
      (Prod.mkHom (FramedTwoCell.mk S) (FramedTwoCell.mk T) :
        ((f, f') : (X, X') ⟶ (Y, Y')) ⟶ (g, g')) =
      FramedTwoCell.mk (S.disjUnion T) :=
  rfl

/-- On 2-cells nothing is lost: beside the empty manifold, in either place, the circle cell with
one turn stays different from the identity. -/
theorem map₂_fullTwist_ne_id :
    tensorFunctor.map₂ (Prod.mkHom (FramedTwoCell.mk (TwistedCylinder.fullTwist 1))
      (𝟙 (FramedBordism.id empty)) :
        ((TwistedCylinder.circle, FramedBordism.id empty) :
          (FramedPoints.empty, FramedPoints.empty) ⟶ (FramedPoints.empty, FramedPoints.empty)) ⟶
          (TwistedCylinder.circle, FramedBordism.id empty)) ≠ 𝟙 _ :=
  CellUnionSanity.disjUnion_fullTwist_ne_id

/-- The same with the circle in the second place. -/
theorem map₂_fullTwist_ne_id_right :
    tensorFunctor.map₂ (Prod.mkHom (𝟙 (FramedBordism.id empty))
      (FramedTwoCell.mk (TwistedCylinder.fullTwist 1)) :
        ((FramedBordism.id empty, TwistedCylinder.circle) :
          (FramedPoints.empty, FramedPoints.empty) ⟶ (FramedPoints.empty, FramedPoints.empty)) ⟶
          (FramedBordism.id empty, TwistedCylinder.circle)) ≠ 𝟙 _ :=
  CellUnionSanity.disjUnion_fullTwist_ne_id_right

/-- Two relabelled sheets compose horizontally to the cell of the relabelled sheets in a row. -/
theorem horizIso_sheetCell {φ : X.Bijection Y} {ψ : Y.Bijection Z} {A A₁ : X ⟶ Y} {C C₁ : Y ⟶ Z}
    {L L₁ K K₁ : ℝ} {hL : 0 ≤ L} {hL₁ : 0 ≤ L₁} {hK : 0 ≤ K} {hK₁ : 0 ≤ K₁}
    (a : FramedBordism.Relabelling (.refl X) φ (FramedBordism.cylinder X L hL) A)
    (a₁ : FramedBordism.Relabelling (.refl X) φ (FramedBordism.cylinder X L₁ hL₁) A₁)
    (c : FramedBordism.Relabelling (.refl Y) ψ (FramedBordism.cylinder Y K hK) C)
    (c₁ : FramedBordism.Relabelling (.refl Y) ψ (FramedBordism.cylinder Y K₁ hK₁) C₁) :
    horizIso (FramedTwoCell.sheetCell a a₁) (FramedTwoCell.sheetCell c c₁) =
      FramedTwoCell.sheetCell (a.compSheet c) (a₁.compSheet c₁) := by
  unfold horizIso
  rw [FramedTwoCell.sheetCell_whiskerRight a a₁ c, FramedTwoCell.whiskerLeft_sheetCell a₁ c c₁]
  exact FramedTwoCell.sheetCell_trans _ _ _ _ _ _

/-- At bordisms of arcs the compositor is the canonical cell between two bordisms of arcs over one
bijection, whatever the lengths of the four summands. -/
theorem mapComp_arcs {φ : X.Bijection Y} {φ' : X'.Bijection Y'} {ψ : Y.Bijection Z}
    {ψ' : Y'.Bijection Z'} {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    (hf : FramedBordism.IsArcsOver φ f) (hf' : FramedBordism.IsArcsOver φ' f')
    (hg : FramedBordism.IsArcsOver ψ g) (hg' : FramedBordism.IsArcsOver ψ' g') :
    ∃ (h : FramedBordism.IsArcsOver ((φ.disjUnion φ').trans (ψ.disjUnion ψ'))
        (sumHom (f ≫ g) (f' ≫ g')))
      (h' : FramedBordism.IsArcsOver ((φ.disjUnion φ').trans (ψ.disjUnion ψ'))
        (sumHom f f' ≫ sumHom g g')),
      tensorFunctor.mapComp ((f, f') : (X, X') ⟶ (Y, Y'))
          ((g, g') : (Y, Y') ⟶ (Z, Z')) = FramedTwoCell.arcsComparison h h' := by
  have e := Bijection.disjUnion_trans φ ψ φ' ψ'
  obtain ⟨L, hL, ⟨a⟩⟩ := hf
  obtain ⟨L', hL', ⟨a'⟩⟩ := hf'
  obtain ⟨K, hK, ⟨c⟩⟩ := hg
  obtain ⟨K', hK', ⟨c'⟩⟩ := hg'
  set s := ((a.compSheet c).sumSheet (a'.compSheet c')).cast rfl e.symm with hs
  set t := (a.sumSheet a').compSheet (c.sumSheet c') with ht
  refine ⟨.of_relabelling s, .of_relabelling t, ?_⟩
  rw [FramedTwoCell.arcsComparison_eq_sheetCell _ _ s t]
  refine Iso.ext ((mapComp_eq_lengthenedIso
    (FramedTwoCell.sheetCell a (FramedBordism.Relabelling.arcs φ))
    (FramedTwoCell.sheetCell a' (FramedBordism.Relabelling.arcs φ'))
    (FramedTwoCell.sheetCell c (FramedBordism.Relabelling.arcs ψ))
    (FramedTwoCell.sheetCell c' (FramedBordism.Relabelling.arcs ψ'))
    ((FramedBordism.length_arcs φ).trans (FramedBordism.length_arcs φ').symm)).trans ?_)
  unfold lengthenedIso
  rw [horizIso_sheetCell, horizIso_sheetCell]
  simp only [FramedTwoCell.sumIso_sheetCell]
  rw [horizIso_sheetCell, FramedTwoCell.sheetCell_symm]
  simp only [Iso.trans_hom, eqToIso.hom]
  rw [FramedTwoCell.eqToHom_eq_sheetCell _
    ((((FramedBordism.Relabelling.arcs φ).compSheet (FramedBordism.Relabelling.arcs ψ)).sumSheet
      ((FramedBordism.Relabelling.arcs φ').compSheet
        (FramedBordism.Relabelling.arcs ψ'))).cast rfl e.symm)
    (((FramedBordism.Relabelling.arcs φ).sumSheet (FramedBordism.Relabelling.arcs φ')).compSheet
      ((FramedBordism.Relabelling.arcs ψ).sumSheet (FramedBordism.Relabelling.arcs ψ')))]
  simp only [← Iso.trans_hom]
  rw [FramedTwoCell.sheetCell_trans (a' :=
      ((FramedBordism.Relabelling.arcs φ).compSheet (FramedBordism.Relabelling.arcs ψ)).sumSheet
        ((FramedBordism.Relabelling.arcs φ').compSheet (FramedBordism.Relabelling.arcs ψ')) |>.cast
          rfl e.symm) (c' := t),
    FramedTwoCell.sheetCell_trans (a' := s) (c' := t)]

/-- The union of two bordisms has the larger of their lengths. -/
theorem map_length (f : X ⟶ Y) (f' : X' ⟶ Y') :
    FramedBordism.length (tensorFunctor.map ((f, f') : (X, X') ⟶ (Y, Y'))) =
      max (FramedBordism.length f) (FramedBordism.length f') :=
  rfl

/-- The compositor at an identity cylinder and a sheet of length one is not an identification
of equal bordisms, and is the canonical cell of their sheets. -/
theorem mapComp_unequal (X : FramedPoints) :
    let u : X ⟶ X := FramedBordism.id X
    let v : X ⟶ X := FramedBordism.cylinder X 1 zero_le_one
    sumHom (u ≫ v) (v ≫ u) ≠ sumHom u v ≫ sumHom v u ∧
      ∃ h h', tensorFunctor.mapComp ((u, v) : (X, X) ⟶ (X, X)) ((v, u) : (X, X) ⟶ (X, X)) =
        FramedTwoCell.arcsComparison (φ := ((Bijection.refl X).disjUnion (.refl X)).trans
          ((Bijection.refl X).disjUnion (.refl X))) h h' :=
  ⟨fun h ↦ map_comp_ne X h,
    mapComp_arcs (.of_relabelling (hL := le_rfl)
        (FramedBordism.Relabelling.refl (FramedBordism.cylinder X 0 le_rfl)))
      (.of_relabelling (hL := zero_le_one)
        (FramedBordism.Relabelling.refl (FramedBordism.cylinder X 1 zero_le_one)))
      (.of_relabelling (hL := zero_le_one)
        (FramedBordism.Relabelling.refl (FramedBordism.cylinder X 1 zero_le_one)))
      (.of_relabelling (hL := le_rfl)
        (FramedBordism.Relabelling.refl (FramedBordism.cylinder X 0 le_rfl)))⟩

end CobordismLow.TensorFunctorSanity

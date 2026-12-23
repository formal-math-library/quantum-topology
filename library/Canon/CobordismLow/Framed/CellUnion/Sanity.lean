import Canon.CobordismLow.Framed.Bicategory
import Canon.CobordismLow.Framed.CellUnion
import Canon.CobordismLow.Framed.Examples
import Canon.Lemmas.CobordismLow.CirclePair
import Canon.Lemmas.CobordismLow.Sum
import Canon.Lemmas.CobordismLow.CircleTwistComposite
import Canon.Lemmas.CobordismLow.Companions.StructureRelabellings

/-!
# Tests of disjoint unions of 2-cells

Beside the empty manifold, a cell is determined by its union: the union of the turning cell of the
circle with the empty cylinder is not an identity, and unions with different numbers of turns
differ, and likewise with the summands exchanged, and of two circles a turn of the first is not
a turn of the second. Union respects vertical composition, and
bordisms of one surface and two lengths are isomorphic though not equal. Union respects the two
whiskerings, so horizontal gluing, and is natural: it commutes with transfers along relabellings,
with the exchange and with the rebracketing of summands. A union with the empty manifold on either
side, carried back along the unit, is the cell itself.
-/

namespace CobordismLow.CellUnionSanity

open CategoryTheory Set FramedSurface TwistedCylinder
open FramedBordism (Relabelling)

variable {X X' Y Y' Z Z' W W' : FramedPoints}

/-- Beside surfaces without points, equivalent unions have equivalent first summands. -/
theorem isEquivalent_of_disjUnion {S S' E E' : FramedSurface} (hE : E.carrier = ∅)
    (hE' : E'.carrier = ∅) (h : (S.disjUnion E).IsEquivalent (S'.disjUnion E')) :
    S.IsEquivalent S' := by
  obtain ⟨K, hK, f, g, hfg⟩ := h
  let P : PlaneMap (S.disjUnion E) S := .rightUnit hE
  let P' : PlaneMap (S'.disjUnion E') S' := .rightUnit hE'
  exact ⟨K, hK, _, _, hfg.conjugate P.isFramedMap P.isFramedMap_inv ⟨P.left_inv, P.right_inv⟩
    P'.isFramedMap P'.isFramedMap_inv ⟨P'.left_inv, P'.right_inv⟩
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ _ ↦ rfl⟩

/-- Beside surfaces without points, equivalent unions have equivalent second summands. -/
theorem isEquivalent_of_disjUnion_right {S S' E E' : FramedSurface} (hE : E.carrier = ∅)
    (hE' : E'.carrier = ∅) (h : (E.disjUnion S).IsEquivalent (E'.disjUnion S')) :
    S.IsEquivalent S' := by
  obtain ⟨K, hK, f, g, hfg⟩ := h
  let P : PlaneMap (E.disjUnion S) S := .leftUnit hE
  let P' : PlaneMap (E'.disjUnion S') S' := .leftUnit hE'
  exact ⟨K, hK, _, _, hfg.conjugate P.isFramedMap P.isFramedMap_inv ⟨P.left_inv, P.right_inv⟩
    P'.isFramedMap P'.isFramedMap_inv ⟨P'.left_inv, P'.right_inv⟩
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ _ ↦ rfl⟩

/-- Unions of cells of the circle with the cylinder of the empty bordism differ with the
numbers of turns. -/
theorem disjUnion_fullTwist_injective (m n : ℤ)
    (h : (FramedTwoCell.disjUnion (FramedTwoCell.mk (fullTwist m))
      (FramedTwoCell.mk (FramedTwoBordism.id (FramedBordism.id FramedPoints.empty))) :
        circle.disjUnion (FramedBordism.id .empty) ⟶ _) =
      FramedTwoCell.disjUnion (FramedTwoCell.mk (fullTwist n))
        (FramedTwoCell.mk (FramedTwoBordism.id (FramedBordism.id FramedPoints.empty)))) :
    (fullTwist m).IsEquivalent (fullTwist n) := by
  have he : (FramedTwoBordism.id (FramedBordism.id FramedPoints.empty)).toSurface.carrier = ∅ := by
    ext q
    simp [FramedTwoBordism.id, FramedBordism.id, FramedPoints.sheet, FramedPoints.empty]
  exact isEquivalent_of_disjUnion he he (FramedTwoCell.mk_eq_mk_iff.1 h)

/-- A turning cell stays different from the identity beside the empty manifold. -/
theorem disjUnion_fullTwist_ne_id :
    (FramedTwoCell.disjUnion (FramedTwoCell.mk (fullTwist 1))
      (𝟙 (FramedBordism.id FramedPoints.empty)) :
        circle.disjUnion (FramedBordism.id .empty) ⟶ _) ≠ 𝟙 _ := fun h ↦ by
  have h' := h.trans (FramedTwoCell.id_disjUnion_id circle (FramedBordism.id .empty)).symm
  rw [show (𝟙 circle : circle ⟶ circle) = FramedTwoCell.mk (fullTwist 0) from
    congrArg FramedTwoCell.mk fullTwist_zero.symm] at h'
  have := disjUnion_fullTwist_injective 1 0 h'
  rw [fullTwist_zero] at this
  exact not_isEquivalent_fullTwist one_ne_zero this

/-- The second summand counts as the first does: beside the empty manifold, unions differ with
the numbers of turns. -/
theorem disjUnion_fullTwist_injective_right (m n : ℤ)
    (h : (FramedTwoCell.disjUnion
      (FramedTwoCell.mk (FramedTwoBordism.id (FramedBordism.id .empty)))
      (FramedTwoCell.mk (fullTwist m)) : (FramedBordism.id .empty).disjUnion circle ⟶ _) =
      FramedTwoCell.disjUnion (FramedTwoCell.mk (FramedTwoBordism.id (FramedBordism.id .empty)))
        (FramedTwoCell.mk (fullTwist n))) :
    (fullTwist m).IsEquivalent (fullTwist n) := by
  have he : (FramedTwoBordism.id (FramedBordism.id FramedPoints.empty)).toSurface.carrier = ∅ := by
    ext q
    simp [FramedTwoBordism.id, FramedBordism.id, FramedPoints.sheet, FramedPoints.empty]
  exact isEquivalent_of_disjUnion_right he he (FramedTwoCell.mk_eq_mk_iff.1 h)

/-- Union respects vertical composition. -/
theorem disjUnion_vcomp {M N P : FramedBordism X Y} {M' N' P' : FramedBordism X' Y'}
    (x : M ⟶ N) (y : N ⟶ P) (x' : M' ⟶ N') (y' : N' ⟶ P') :
    FramedTwoCell.disjUnion (x ≫ y) (x' ≫ y') =
      FramedTwoCell.disjUnion x x' ≫ FramedTwoCell.disjUnion y y' := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep x
  obtain ⟨T, rfl⟩ := FramedTwoCell.exists_rep y
  obtain ⟨S', rfl⟩ := FramedTwoCell.exists_rep x'
  obtain ⟨T', rfl⟩ := FramedTwoCell.exists_rep y'
  obtain ⟨U, U', hU, hU', hUU⟩ := FramedTwoBordism.exists_isVertComp_disjUnion S T S' T'
  show ((FramedTwoCell.mk S).vcomp (FramedTwoCell.mk T)).disjUnion
      ((FramedTwoCell.mk S').vcomp (FramedTwoCell.mk T')) =
    (FramedTwoCell.mk (S.disjUnion S')).vcomp (FramedTwoCell.mk (T.disjUnion T'))
  simp only [FramedTwoCell.vcomp_mk hU, FramedTwoCell.vcomp_mk hU', FramedTwoCell.vcomp_mk hUU,
    FramedTwoCell.disjUnion_mk]

/-- Union respects identities. -/
theorem disjUnion_id (M : FramedBordism X Y) (M' : FramedBordism X' Y') :
    FramedTwoCell.disjUnion (𝟙 M) (𝟙 M') = 𝟙 (M.disjUnion M') :=
  FramedTwoCell.id_disjUnion_id M M'

/-- Union with isomorphisms on both sides is an isomorphism. -/
theorem isIso_disjUnion {M N : FramedBordism X Y} {M' N' : FramedBordism X' Y'} (e : M ≅ N)
    (e' : M' ≅ N') : IsIso (FramedTwoCell.disjUnion e.hom e'.hom) :=
  ⟨FramedTwoCell.disjUnion e.inv e'.inv,
    by rw [← disjUnion_vcomp, e.hom_inv_id, e'.hom_inv_id, disjUnion_id],
    by rw [← disjUnion_vcomp, e.inv_hom_id, e'.inv_hom_id, disjUnion_id]⟩

/-- The sheet of length one is isomorphic to the identity and is not equal to it. -/
theorem cylinder_iso_id : Nonempty (FramedBordism.cylinder X 1 zero_le_one ≅ FramedBordism.id X) ∧
    FramedBordism.cylinder X 1 zero_le_one ≠ FramedBordism.id X :=
  ⟨⟨FramedTwoCell.shapeIso _ _ rfl⟩,
    fun h ↦ absurd (congrArg FramedBordism.length h)
      (by simp [FramedBordism.cylinder, FramedBordism.id])⟩

/-- A turning cell in the second place stays different from the identity too. -/
theorem disjUnion_fullTwist_ne_id_right :
    (FramedTwoCell.disjUnion (𝟙 (FramedBordism.id FramedPoints.empty))
      (FramedTwoCell.mk (fullTwist 1)) :
        (FramedBordism.id .empty).disjUnion circle ⟶ _) ≠ 𝟙 _ := fun h ↦ by
  have h' := h.trans (FramedTwoCell.id_disjUnion_id (FramedBordism.id .empty) circle).symm
  rw [show (𝟙 circle : circle ⟶ circle) = FramedTwoCell.mk (fullTwist 0) from
    congrArg FramedTwoCell.mk fullTwist_zero.symm] at h'
  have := disjUnion_fullTwist_injective_right 1 0 h'
  rw [fullTwist_zero] at this
  exact not_isEquivalent_fullTwist one_ne_zero this

/-- The union of the cylinders between bordisms of one surface is the cylinder between their
unions. -/
theorem disjUnion_shapeIso {M M₁ : FramedBordism X Y} {N N₁ : FramedBordism X' Y'}
    (h : M.toSurface = M₁.toSurface) (h' : N.toSurface = N₁.toSurface) :
    FramedTwoCell.disjUnion (FramedTwoCell.shapeIso M M₁ h).hom
        (FramedTwoCell.shapeIso N N₁ h').hom =
      (FramedTwoCell.shapeIso (M.disjUnion N) (M₁.disjUnion N₁)
        (congrArg₂ FramedSurface.disjUnion h h')).hom :=
  congrArg FramedTwoCell.mk (FramedTwoBordism.ext rfl)

/-- The order of the summands counts: of two circles, a turn of the first beside the cylinder is
not the class of the cylinder beside a turn. -/
theorem disjUnion_fullTwist_ne_swap :
    (FramedTwoCell.disjUnion (FramedTwoCell.mk (fullTwist 1)) (𝟙 circle) :
        circle.disjUnion circle ⟶ circle.disjUnion circle) ≠
      FramedTwoCell.mk ((FramedTwoBordism.id circle).disjUnion (fullTwist 1)) := fun h ↦
  not_isEquivalent_fullTwist one_ne_zero
    (isEquivalent_of_disjUnion_circles rfl rfl (FramedTwoCell.mk_eq_mk_iff.1 h))

/-- Union respects gluing on the right: where the lengths of the summands agree, the whiskering of
a union by a union is the union of the whiskerings. -/
theorem disjUnion_whiskerRight {M M₁ : FramedBordism X Y} {M' M₁' : FramedBordism X' Y'}
    (x : M ⟶ M₁) (x' : M' ⟶ M₁') (N : FramedBordism Y Z) (N' : FramedBordism Y' Z')
    (h : M.length = M'.length) (h₁ : M₁.length = M₁'.length) :
    (FramedTwoCell.whiskerRight (FramedTwoCell.disjUnion x x') (N.disjUnion N') :
        (M.disjUnion M').comp (N.disjUnion N') ⟶ (M₁.disjUnion M₁').comp (N.disjUnion N')) =
      eqToHom (M.disjUnion_comp M' N N' h) ≫
        FramedTwoCell.disjUnion (FramedTwoCell.whiskerRight x N)
          (FramedTwoCell.whiskerRight x' N') ≫
        eqToHom (M₁.disjUnion_comp M₁' N N' h₁).symm := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep x
  obtain ⟨S', rfl⟩ := FramedTwoCell.exists_rep x'
  obtain ⟨U, U', V, hU, hU', hV, e⟩ :=
    FramedTwoBordism.exists_isWhiskerRight_disjUnion S S' N N' h h₁
  rw [FramedTwoCell.disjUnion_mk, FramedTwoCell.whiskerRight_mk hV,
    FramedTwoCell.whiskerRight_mk hU, FramedTwoCell.whiskerRight_mk hU']
  exact FramedTwoCell.mk_eq_eqToHom_comp _ _ (e ▸ FramedSurface.IsEquivalent.refl _)

/-- Union respects gluing on the left: by bordisms of equal lengths, the whiskering of a union by
a union is the union of the whiskerings. -/
theorem disjUnion_whiskerLeft (M : FramedBordism X Y) (M' : FramedBordism X' Y')
    {N N₁ : FramedBordism Y Z} {N' N₁' : FramedBordism Y' Z'} (y : N ⟶ N₁) (y' : N' ⟶ N₁')
    (h : M.length = M'.length) :
    (FramedTwoCell.whiskerLeft (M.disjUnion M') (FramedTwoCell.disjUnion y y') :
        (M.disjUnion M').comp (N.disjUnion N') ⟶ (M.disjUnion M').comp (N₁.disjUnion N₁')) =
      eqToHom (M.disjUnion_comp M' N N' h) ≫
        FramedTwoCell.disjUnion (FramedTwoCell.whiskerLeft M y)
          (FramedTwoCell.whiskerLeft M' y') ≫
        eqToHom (M.disjUnion_comp M' N₁ N₁' h).symm := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep y
  obtain ⟨S', rfl⟩ := FramedTwoCell.exists_rep y'
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isWhiskerLeft M S
  obtain ⟨U', hU'⟩ := FramedTwoBordism.exists_isWhiskerLeft M' S'
  have hV := hU.disjUnion hU' h
    (W := (U.disjUnion U').copy (M.disjUnion_comp M' N N' h).symm
      (M.disjUnion_comp M' N₁ N₁' h).symm) (FramedTwoBordism.copy_toSurface _ _ _)
  rw [FramedTwoCell.disjUnion_mk, FramedTwoCell.whiskerLeft_mk hV,
    FramedTwoCell.whiskerLeft_mk hU, FramedTwoCell.whiskerLeft_mk hU']
  exact FramedTwoCell.mk_eq_eqToHom_comp _ _
    (by rw [FramedTwoBordism.copy_toSurface]; exact .refl _)

/-- Union respects horizontal gluing: two 2-cells of each summand glued side by side have as
union their unions glued side by side. -/
theorem disjUnion_horizontal {M M₁ : FramedBordism X Y} {M' M₁' : FramedBordism X' Y'}
    {N N₁ : FramedBordism Y Z} {N' N₁' : FramedBordism Y' Z'} (x : M ⟶ M₁) (x' : M' ⟶ M₁')
    (y : N ⟶ N₁) (y' : N' ⟶ N₁') (h : M.length = M'.length) (h₁ : M₁.length = M₁'.length) :
    (FramedTwoCell.whiskerRight (FramedTwoCell.disjUnion x x') (N.disjUnion N') :
        (M.disjUnion M').comp (N.disjUnion N') ⟶ _) ≫
        (FramedTwoCell.whiskerLeft (M₁.disjUnion M₁') (FramedTwoCell.disjUnion y y') :
          (M₁.disjUnion M₁').comp (N.disjUnion N') ⟶ (M₁.disjUnion M₁').comp (N₁.disjUnion N₁')) =
      eqToHom (M.disjUnion_comp M' N N' h) ≫
        FramedTwoCell.disjUnion
          ((FramedTwoCell.whiskerRight x N : M.comp N ⟶ M₁.comp N) ≫
            FramedTwoCell.whiskerLeft M₁ y)
          ((FramedTwoCell.whiskerRight x' N' : M'.comp N' ⟶ M₁'.comp N') ≫
            FramedTwoCell.whiskerLeft M₁' y') ≫
        eqToHom (M₁.disjUnion_comp M₁' N₁ N₁' h₁).symm := by
  rw [disjUnion_whiskerRight x x' N N' h h₁, disjUnion_whiskerLeft M₁ M₁' y y' h₁, disjUnion_vcomp]
  simp

/-- Union is natural in relabellings: transfers of the summands give the transfer of the union. -/
theorem transfer_disjUnion {e : X.Bijection X'} {e' : Y.Bijection Y'} {c : Z.Bijection Z'}
    {d : W.Bijection W'} {M N : FramedBordism X Y} {M' N' : FramedBordism X' Y'}
    {A B : FramedBordism Z W} {A' B' : FramedBordism Z' W'} (r : Relabelling e e' M M')
    (r' : Relabelling e e' N N') (s : Relabelling c d A A') (s' : Relabelling c d B B')
    (x : M ⟶ N) (y : A ⟶ B) :
    FramedTwoCell.transfer (r.disjUnion s) (r'.disjUnion s') (FramedTwoCell.disjUnion x y) =
      FramedTwoCell.disjUnion (FramedTwoCell.transfer r r' x) (FramedTwoCell.transfer s s' y) :=
  FramedTwoCell.transfer_disjUnion r r' s s' x y

/-- Union is natural for the exchange of summands. -/
theorem transfer_braid {M M₁ : FramedBordism X X'} {N N₁ : FramedBordism Y Y'} (x : M ⟶ M₁)
    (y : N ⟶ N₁) :
    FramedTwoCell.transfer (Relabelling.braid M N) (Relabelling.braid M₁ N₁)
        (FramedTwoCell.disjUnion x y) =
      FramedTwoCell.disjUnion y x :=
  FramedTwoCell.transfer_braid x y

/-- Union is natural for the rebracketing of summands. -/
theorem transfer_assoc {M M₁ : FramedBordism X X'} {N N₁ : FramedBordism Y Y'}
    {P P₁ : FramedBordism Z Z'} (x : M ⟶ M₁) (y : N ⟶ N₁) (z : P ⟶ P₁) :
    FramedTwoCell.transfer (Relabelling.assoc M N P) (Relabelling.assoc M₁ N₁ P₁)
        (FramedTwoCell.disjUnion (FramedTwoCell.disjUnion x y) z) =
      FramedTwoCell.disjUnion x (FramedTwoCell.disjUnion y z) :=
  FramedTwoCell.transfer_assoc x y z

/-- The empty manifold on the right is a unit: the union with it, carried back, is the cell. -/
theorem transfer_rightUnit {M N : FramedBordism X Y} (x : M ⟶ N) :
    FramedTwoCell.transfer (Relabelling.rightUnit M) (Relabelling.rightUnit N)
        (FramedTwoCell.disjUnion x (𝟙 (FramedBordism.id FramedPoints.empty))) = x :=
  FramedTwoCell.transfer_rightUnit x

/-- The empty manifold on the left is a unit as well. -/
theorem transfer_leftUnit {M N : FramedBordism X Y} (x : M ⟶ N) :
    FramedTwoCell.transfer (Relabelling.leftUnit M) (Relabelling.leftUnit N)
        (FramedTwoCell.disjUnion (𝟙 (FramedBordism.id FramedPoints.empty)) x) = x :=
  FramedTwoCell.transfer_leftUnit x

/-- A union is the union with an identity followed by the union with an identity on the other
side, in either order. -/
theorem disjUnion_interchange {M N : FramedBordism X Y} {M' N' : FramedBordism X' Y'}
    (x : M ⟶ N) (y : M' ⟶ N') :
    FramedTwoCell.disjUnion x (𝟙 M') ≫ FramedTwoCell.disjUnion (𝟙 N) y =
        FramedTwoCell.disjUnion x y ∧
      FramedTwoCell.disjUnion (𝟙 M) y ≫ FramedTwoCell.disjUnion x (𝟙 N') =
        FramedTwoCell.disjUnion x y := by
  constructor <;> rw [← disjUnion_vcomp, Category.comp_id, Category.id_comp]

end CobordismLow.CellUnionSanity

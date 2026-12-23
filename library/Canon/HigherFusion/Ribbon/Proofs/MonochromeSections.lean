import Canon.HigherFusion.Ribbon.Proofs.ReadingSections
import Canon.Lemmas.HigherFusion.Ribbon.AlongPush
import Canon.TensorCat.Ribbon
import Canon.HigherFusion.Ribbon.FreeRibbon

/-!
# Twisted sections from the values of a ribbon category

A braided functor out of the truncation of a ribbon category that carries its twist to a twist
`θ` reads every value of the ribbon category on a cell as a section on the pictures into the cell
that turns by `θ`.

## Main definitions

* `HigherFusion.RotatedPictureExtension.twistedReading thC F hF a`: the twisted section of a value.

## Main results

* `HigherFusion.RotatedPictureExtension.value_readingSection_obj`: its objects at the unit squares.
* `HigherFusion.RotatedPictureExtension.exists_twistedSection_squares`: if the truncation is free on an
  object that the squares of a value show, every object is shown by a twisted section.
* `HigherFusion.RotatedPictureExtension.exists_twistedSection_point`: the same at the cell of one point.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

section

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] {θ : 𝟭 E ≅ 𝟭 E}
  {X : PictureCell}

/-- A section whose two steps are, up to their ends, morphisms that differ by `θ` turns by it. -/
theorem turnsBy_of_heq (φ : PseudoSection (pictureSet X) (cellGroupoids E))
    (x : (pictureSet X).obj (op (squareBox 1))) (y : (pictureSet X).obj (op (squareBox 0)))
    (h : ∀ v, (pictureSet X).map (turnEnd v) x = y) {y₀ y₁ : E} {f₀ f₁ : y₀ ⟶ y₁}
    (e₀ : (squareValue E).obj (((cellGroupoids E).map (turnEnd 0)).toFunctor.obj (φ.obj x)) = y₀)
    (e : (squareValue E).obj (φ.obj y) = y₁)
    (h₀ : HEq ((squareValue E).map (φ.step (turnEnd 0) (h 0))) f₀)
    (h₁ : HEq ((squareValue E).map (φ.step (turnEnd 1) (h 1))) f₁)
    (hf : f₀ ≫ θ.hom.app y₁ = f₁) : TurnsBy θ φ x y h := by
  subst e₀ e h₀
  exact hf.trans (eq_of_heq h₁).symm

end

namespace RotatedPictureExtension

variable {C : RotatedPictureExtension} [MonoidalCategory (BraidedTruncation C.Y)]
  [BraidedCategory (BraidedTruncation C.Y)]
  {η : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)} (thC : C.FullTurnTwistComparisons η)
  {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] {θ : 𝟭 E ≅ 𝟭 E}
  (F : BraidedTruncation C.Y ⥤ E) [F.Braided] (hF : TensorCat.PreservesTwist F η θ)
  {X : PictureCell} (a : (C.G.obj (op X)) _⦋0⦌)

include hF in
/-- **The readings along a functor that keeps the twist turn by it.** -/
theorem isTwisted_readingSection :
    IsTwisted θ (readingSection (thC.braided.push F) a) := by
  intro g
  let A := thC.braided.push F
  let b := (C.G.map g.op).app (op ⦋0⦌) a
  have hs : F.map (C.endHom b 0) ≫ θ.hom.app (F.obj (C.objectClass b)) =
      F.map (C.endHom b 1) := by
    rw [← hF, ← F.map_comp]
    exact congrArg F.map (thC.twist_eq b)
  exact turnsBy_of_heq (readingSection A a) _ _ _ (squareValue_readingSection_source A a g 0)
    (squareValue_readingSection_obj A a g) (squareValue_readingSection_step A a g 0)
    (squareValue_readingSection_step A a g 1) hs

/-- The twisted section of a value. -/
abbrev twistedReading : TwistedSection θ X :=
  ⟨readingSection (thC.braided.push F) a, isTwisted_readingSection thC F hF a⟩

omit [MonoidalCategory (BraidedTruncation C.Y)] [BraidedCategory (BraidedTruncation C.Y)]
  [F.Braided] in
/-- At a unit square the section has the value of the object that the comparison selects. -/
theorem value_readingSection_obj (A : AlongComparisons F) {J : BoxCell}
    (g : (pictureSet X).obj (op J)) (t : Fin ((BoxCell.toIndex.obj J 2).len + 1))
    (r : Fin (BoxCell.toIndex.obj J 0).len) (s : Fin (BoxCell.toIndex.obj J 1).len) :
    (Grid.value (E := E) (Fin.castSucc_le_succ r) (Fin.castSucc_le_succ s)).obj
        (((readingSection A a).obj g).of.obj t) =
      F.obj (squareAt C.Y (BoxCell.toIndex.obj J) t
        (C.comparisonFamily.pointAt (op J) ((C.G.map g.down).app (op ⦋0⦌) a)) r s) :=
  congrArg (Grid.value (E := E) (Fin.castSucc_le_succ r) (Fin.castSucc_le_succ s)).obj
    ((congrArg (fun z : (cellGroupoids E).obj (op J) => z.of.obj t)
      (readingSection_obj A a g)).trans
        (readingMap_obj A C.isPresentation.1 C.isPresentation.2.1 (BoxCell.toIndex.obj J) _ t))

end RotatedPictureExtension

/-- **Monochrome sections.**  If the truncation of a ribbon category with its twist is free on an
object, and all squares of some value at a cell over a point show that object, then for every
object `z` of a ribbon category a twisted section shows `z` in all squares at the identity. -/
theorem RotatedPictureExtension.exists_twistedSection_squares {C : RotatedPictureExtension}
    [MonoidalCategory (BraidedTruncation C.Y)] [BraidedCategory (BraidedTruncation C.Y)]
    [RigidCategory (BraidedTruncation C.Y)]
    {η : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)} (thC : C.FullTurnTwistComparisons η)
    {P : BraidedTruncation C.Y} (hP : IsFreeRibbonOn.{0, 0} η P) {J : BoxCell}
    (a : (C.G.obj (op (BoxCell.toPicture.obj J))) _⦋0⦌)
    (t : Fin ((BoxCell.toIndex.obj J 2).len + 1))
    (ha : ∀ r s, Nonempty
      (squareAt C.Y (BoxCell.toIndex.obj J) t (C.comparisonFamily.pointAt (op J) a) r s ≅ P))
    {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] [RigidCategory E]
    {θ : 𝟭 E ≅ 𝟭 E} (hθ : TensorCat.IsRibbon θ) (z : E) :
    ∃ φ : TwistedSection θ (BoxCell.toPicture.obj J), ∀ r s, Nonempty
      ((Grid.value (E := E) (Fin.castSucc_le_succ r) (Fin.castSucc_le_succ s)).obj
        (((TwistedSection.value θ (𝟙 (BoxCell.toPicture.obj J))).obj φ).of.obj t) ≅ z) := by
  obtain ⟨F, _, hF, ⟨e⟩⟩ := (hP.2 E θ hθ).1 z
  refine ⟨RotatedPictureExtension.twistedReading thC F hF.2.2 a, fun r s => ?_⟩
  obtain ⟨i⟩ := ha r s
  have h := RotatedPictureExtension.value_readingSection_obj F a (thC.braided.push F)
    (ULift.up (𝟙 (BoxCell.toPicture.obj J)).op) t r s
  rw [show (C.G.map (ULift.up (𝟙 (BoxCell.toPicture.obj J)).op :
      (pictureSet (BoxCell.toPicture.obj J)).obj (op J)).down).app (op ⦋0⦌) a = a from
    congrArg (fun u => u.app (op ⦋0⦌) a) (C.G.map_id _)] at h
  exact ⟨eqToIso h ≪≫ F.mapIso i ≪≫ e⟩

/-- If the truncation of a ribbon category with its twist is free on the object of a value on
the cell of one point, every object of a ribbon category is the value at the identity of a twisted
section there. -/
theorem RotatedPictureExtension.exists_twistedSection_point {C : RotatedPictureExtension}
    [MonoidalCategory (BraidedTruncation C.Y)] [BraidedCategory (BraidedTruncation C.Y)]
    [RigidCategory (BraidedTruncation C.Y)]
    {η : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)} (thC : C.FullTurnTwistComparisons η)
    {a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌}
    (hP : IsFreeRibbonOn.{0, 0} η (C.objectClass a))
    {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] [RigidCategory E]
    {θ : 𝟭 E ≅ 𝟭 E} (hθ : TensorCat.IsRibbon θ) (z : E) :
    ∃ φ : TwistedSection θ (PictureCell.mk (squareCell 0)), Nonempty ((squareValue E).obj
      ((TwistedSection.value θ (J := squareBox 0) (𝟙 (PictureCell.mk (squareCell 0)))).obj φ) ≅
        z) := by
  obtain ⟨F, _, hF, ⟨e⟩⟩ := (hP.2 E θ hθ).1 z
  refine ⟨RotatedPictureExtension.twistedReading thC F hF.2.2 a, ⟨eqToIso ?_ ≪≫ e⟩⟩
  refine (RotatedPictureExtension.squareValue_readingSection_obj (thC.braided.push F) a (𝟙 _)).trans ?_
  exact congrArg (fun u => F.obj (C.objectClass u))
    (congrArg (fun u => u.app (op ⦋0⦌) a) (C.G.map_id _))

end HigherFusion

end

import Canon.CobordismLow.Framed.Bicategory
import Canon.CobordismLow.Framed.Examples.Sanity
import Canon.CobordismLow.Framed.SymmetricMonoidal.Sanity
import Canon.Lemmas.CobordismLow.CircleTwistComposite
import Canon.Lemmas.CobordismLow.Curves
import Canon.Lemmas.CobordismLow.Zigzag.Cusps
import Canon.Models.CobordismLow.FramedTorus

/-!
# Tests of the framed bordism bicategory

The generating 1-morphisms of Figure 17 of Pstrągowski are tested: the elbows `e` and `c`, the
strands `q±` with one turn of the frame and their inverses, which are equivalences isomorphic to
no identity, and the zigzags of the elbows, which are isomorphic to identities.
-/

noncomputable section

namespace CobordismLow.FramedBicategorySanity

open CategoryTheory Bicategory FramedSurface FramedTwoBordism

variable {X Y Z : FramedPoints}

/-- A framed 1-bordism as a 1-morphism. -/
def hom (f : FramedBordism X Y) : X ⟶ Y := f

/-- A 1-morphism as a framed 1-bordism. -/
def bord (f : X ⟶ Y) : FramedBordism X Y := f

/-- A class of framed 2-bordisms as a 2-morphism. -/
def cell {f g : FramedBordism X Y} (x : FramedTwoCell f g) : hom f ⟶ hom g := x

/-- Composition of 1-morphisms adds the lengths. -/
theorem length_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (bord (f ≫ g)).length = (bord f).length + (bord g).length :=
  rfl

/-- The identity 1-morphism is the sheet, of length zero. -/
theorem id_eq_sheet (X : FramedPoints) :
    (bord (𝟙 X)).toSurface = X.sheet ∧ (bord (𝟙 X)).length = 0 :=
  ⟨rfl, rfl⟩

/-- A composite shows its first factor up to the length of that. -/
theorem mem_comp_of_le (f : FramedBordism X Y) (g : FramedBordism Y Z) {q : SurfaceSpace}
    (hq : q.2.1 ≤ f.length) :
    q ∈ (bord (hom f ≫ hom g)).toSurface.carrier ↔ q ∈ f.toSurface.carrier :=
  (f.agreeOn_comp_of_le g q hq).1

/-- A composite shows its second factor later by the length of the first. -/
theorem mem_comp_add (f : FramedBordism X Y) (g : FramedBordism Y Z) {s t : ℝ} {u : Ambient}
    (ht : 0 < t) :
    (s, (t + f.length, u)) ∈ (bord (hom f ≫ hom g)).toSurface.carrier ↔
      (s, (t, u)) ∈ g.toSurface.carrier := by
  refine (f.agreeOn_comp_of_gt g (s, (t + f.length, u))
    (show f.length < t + f.length by linarith)).1.trans ?_
  rw [mem_translate]
  simp

/-- The associators are identities. -/
theorem associator_eq {W : FramedPoints} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (α_ f g h).hom = eqToHom (Strict.assoc f g h) :=
  rfl

/-- The unitors are identities. -/
theorem unitor_eq (f : X ⟶ Y) :
    (λ_ f).hom = eqToHom (Strict.id_comp f) ∧ (ρ_ f).hom = eqToHom (Strict.comp_id f) :=
  ⟨rfl, rfl⟩

/-- Two classes of 2-bordisms are one 2-morphism exactly when these are isomorphic-isotopic. -/
theorem twoCell_eq_iff {f g : FramedBordism X Y} (S T : FramedTwoBordism f g) :
    cell (FramedTwoCell.mk S) = cell (FramedTwoCell.mk T) ↔ S.IsEquivalent T :=
  FramedTwoCell.mk_eq_mk_iff

/-- The identity 2-morphism is the class of the product. -/
theorem id_eq_mk (f : FramedBordism X Y) :
    𝟙 (hom f) = cell (FramedTwoCell.mk (FramedTwoBordism.id f)) :=
  rfl

/-- Vertical composition is gluing in height. -/
theorem comp_eq_glue {f g h : FramedBordism X Y} {S : FramedTwoBordism f g}
    {T : FramedTwoBordism g h} {U : FramedTwoBordism f h} (hU : IsVertComp S T U) :
    cell (FramedTwoCell.mk S) ≫ cell (FramedTwoCell.mk T) = cell (FramedTwoCell.mk U) :=
  FramedTwoCell.vcomp_mk hU

/-- Whiskering on the left is gluing after a 1-bordism. -/
theorem whiskerLeft_eq_glue {f : FramedBordism X Y} {g h : FramedBordism Y Z}
    {S : FramedTwoBordism g h} {U : FramedTwoBordism (f.comp g) (f.comp h)}
    (hU : IsWhiskerLeft f S U) :
    hom f ◁ cell (FramedTwoCell.mk S) = cell (FramedTwoCell.mk U) :=
  FramedTwoCell.whiskerLeft_mk hU

/-- Whiskering on the right is gluing before a 1-bordism. -/
theorem whiskerRight_eq_glue {f g : FramedBordism X Y} {h : FramedBordism Y Z}
    {S : FramedTwoBordism f g} {U : FramedTwoBordism (f.comp h) (g.comp h)}
    (hU : IsWhiskerRight S h U) :
    cell (FramedTwoCell.mk S) ▷ hom h = cell (FramedTwoCell.mk U) :=
  FramedTwoCell.whiskerRight_mk hU

/-- The category of 1-morphisms between two objects is not thin: the circle has a 2-endomorphism
that turns its frame once, which is no identity. -/
theorem fullTwist_ne_id :
    cell (FramedTwoCell.mk (TwistedCylinder.fullTwist 1)) ≠ 𝟙 (hom TwistedCylinder.circle) :=
  fun h ↦
    TwistedCylinder.not_isEquivalent_fullTwist one_ne_zero (FramedTwoCell.mk_eq_mk_iff.1 h)

/-- The turns of the circle add under composition of 2-morphisms. -/
theorem fullTwist_comp (m n : ℤ) :
    cell (FramedTwoCell.mk (TwistedCylinder.fullTwist m)) ≫
        cell (FramedTwoCell.mk (TwistedCylinder.fullTwist n)) =
      cell (FramedTwoCell.mk (TwistedCylinder.fullTwist (m + n))) := by
  obtain ⟨U, hU, hU'⟩ := TwistedCylinder.exists_isVertComp_fullTwist m n
  exact (FramedTwoCell.vcomp_mk hU).trans (FramedTwoCell.mk_eq_mk_iff.2 hU')

/-- Whiskering by an identity on the left keeps the turn of the circle. -/
theorem id_whiskerLeft_fullTwist_ne :
    𝟙 FramedPoints.empty ◁ cell (FramedTwoCell.mk (TwistedCylinder.fullTwist 1)) ≠
      𝟙 FramedPoints.empty ◁ 𝟙 (hom TwistedCylinder.circle) := fun h ↦
  fullTwist_ne_id ((whiskerLeft_iff _ _).1 h)

/-- Whiskering by an identity on the right keeps the turn of the circle. -/
theorem fullTwist_whiskerRight_id_ne :
    cell (FramedTwoCell.mk (TwistedCylinder.fullTwist 1)) ▷ 𝟙 FramedPoints.empty ≠
      𝟙 (hom TwistedCylinder.circle) ▷ 𝟙 FramedPoints.empty := fun h ↦
  fullTwist_ne_id ((whiskerRight_iff _ _).1 h)

/-- Gluing two cells horizontally does not depend on which of them is glued first. -/
theorem horizontal_glue_eq {f g : FramedBordism X Y} {h i : FramedBordism Y Z}
    {S : FramedTwoBordism f g} {T : FramedTwoBordism h i}
    {A : FramedTwoBordism (f.comp h) (f.comp i)} {B : FramedTwoBordism (f.comp i) (g.comp i)}
    {U : FramedTwoBordism (f.comp h) (g.comp i)} (hA : IsWhiskerLeft f T A)
    (hB : IsWhiskerRight S i B) (hU : IsVertComp A B U) :
    cell (FramedTwoCell.mk S) ▷ hom h ≫ hom g ◁ cell (FramedTwoCell.mk T) =
      cell (FramedTwoCell.mk U) := by
  rw [← whisker_exchange, whiskerLeft_eq_glue hA, whiskerRight_eq_glue hB]
  exact FramedTwoCell.vcomp_mk hU

/-- Some two 2-morphisms between the same 1-morphisms differ. -/
theorem twoCell_not_thin : ¬ ∀ (X Y : FramedPoints) (f g : X ⟶ Y) (a b : f ⟶ g), a = b :=
  fun h ↦ fullTwist_ne_id (h _ _ _ _ _ _)

/-- The 2-morphisms are bordisms and not only the invertible ones: the torus, an endomorphism of
the identity of the empty manifold, has no inverse. -/
theorem exists_not_isIso : ∃ (f : FramedPoints.empty ⟶ FramedPoints.empty) (a : f ⟶ f),
    ¬ IsIso a :=
  ⟨𝟙 FramedPoints.empty, cell (FramedTwoCell.mk FramedTorus.cell), fun h ↦
    let ⟨b, hb, _⟩ := h.out
    FramedTorus.vcomp_ne_id b hb⟩

/-- A strand with a turn of its frame is another 1-morphism than the identity. -/
theorem twist_ne_id : hom (Models.twist 1) ≠ 𝟙 FramedPoints.positive :=
  fun h ↦ one_ne_zero (congrArg (fun f ↦ (bord f).length) h : (1 : ℝ) = 0)

/-- Composition of 1-morphisms is strictly associative. -/
theorem strict_assoc {W : FramedPoints} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (f ≫ g) ≫ h = f ≫ g ≫ h :=
  Strict.assoc f g h

/-- Halfway along a strand of `n` turns the first framing vector has height part `cos (n π)`. -/
theorem twist_halfway (n : ℤ) :
    ((Models.twist n).toSurface.frame ((0 : ℝ), (1 / 2 : ℝ), (0 : Ambient)) 0).1 =
      Real.cos (n * Real.pi) := by
  have hs : Real.smoothTransition (3 * (1 / 2 : ℝ) - 1) = 1 / 2 := by
    rw [show 3 * (1 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
    simp only [Real.smoothTransition]
    have := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    norm_num
    field_simp
    norm_num
  have hθ : Models.twistAngle n (1 / 2) = n * Real.pi := by
    rw [Models.twistAngle, hs]
    ring
  show ((Models.twistSurface n).frame _ 0).1 = _
  rw [Models.twistSurface_frame rfl]
  simp only [hθ, Models.rotatedBasis, Matrix.cons_val_zero]

/-- A composite of 1-morphisms shows its first factor first: halfway through a strand with one
turn followed by one with none, the height vector points backwards. -/
theorem comp_turn_first :
    ((@CategoryStruct.comp FramedPoints _ FramedPoints.positive FramedPoints.positive
      FramedPoints.positive (Models.twist 1) (Models.twist 0) :
        FramedBordism FramedPoints.positive FramedPoints.positive).toSurface.frame
          ((0 : ℝ), (1 / 2 : ℝ), (0 : Ambient)) 0).1 = -1 := by
  show (((Models.twist 1).comp (Models.twist 0)).toSurface.frame _ 0).1 = _
  rw [(FramedBordism.agreeOn_comp_of_le (Models.twist 1) (Models.twist 0) _
    (show ((0 : ℝ), (1 / 2 : ℝ), (0 : Ambient)).2.1 ≤ (1 : ℝ) by norm_num)).2, twist_halfway]
  simp

/-- The elbows: an evaluation `e : pt₊ ⊔ pt₋ ⟶ ∅` and a coevaluation `c : ∅ ⟶ pt₋ ⊔ pt₊` are
1-morphisms, and no 1-morphism runs from the positive point to the negative one. -/
theorem elbows :
    Nonempty (FramedPoints.positive.disjUnion FramedPoints.negative ⟶ FramedPoints.empty) ∧
      Nonempty (FramedPoints.empty ⟶ FramedPoints.negative.disjUnion FramedPoints.positive) ∧
      IsEmpty (FramedPoints.positive ⟶ FramedPoints.negative) :=
  ⟨ExamplesSanity.exists_evaluation, ExamplesSanity.exists_coevaluation,
    FramedBordism.isEmpty_positive_negative⟩

/-- The strands `q` with turns of the frame: turns one way followed by as many the other way are
isomorphic to the identity, and turns alone are not. -/
theorem turns (n : ℤ) :
    Nonempty (hom (Models.twist n) ≫ hom (Models.twist (-n)) ≅ 𝟙 FramedPoints.positive) ∧
      Bicategory.IsEquivalence (hom (Models.twist n)) ∧
      (n ≠ 0 → IsEmpty (hom (Models.twist n) ≅ 𝟙 FramedPoints.positive)) :=
  ⟨(FramedBordSanity.twist_comp_twist_neg n).map Iso.symm, FramedBordSanity.isEquivalence_twist n,
    fun hn => FramedBordSanity.isEmpty_twist_iso_id hn⟩

open FramedPoints FramedTwoCell in
/-- The zigzag of the elbows on the positive point is isomorphic to its identity. -/
theorem zigzag :
    ∃ (e : positive.disjUnion negative ⟶ FramedPoints.empty)
      (c : FramedPoints.empty ⟶ negative.disjUnion positive),
      Nonempty (arcsHom (Bijection.rightUnit positive).symm ≫
        hom ((FramedBordism.id positive).disjUnion (bord c)) ≫
        arcsHom (Bijection.assoc positive negative positive).symm ≫
        hom ((bord e).disjUnion (FramedBordism.id positive)) ≫
        arcsHom (Bijection.leftUnit positive) ≅ 𝟙 positive) :=
  let ⟨e, c, h, _⟩ := exists_cusp_isos
  ⟨e, c, h⟩

end CobordismLow.FramedBicategorySanity

end

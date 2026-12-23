import Canon.CobordismLow.Framed.TwoCell
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetLiftRel
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetWhiskerRight
import Canon.Other.Proofs.TQFT.Extended.Bicategory

/-!
# The oriented classes of framed 2-bordisms

The orientation descends to isomorphism-isotopy classes and gives, on each pair of objects, a
functor from framed 1-bordisms to oriented ones. Every representative of the oriented class of a
framed class is the oriented 2-bordism of one of its representatives.

## Main definitions

* `CobordismLow.FramedTwoCell.oriented`: the oriented class of a framed class.
* `CobordismLow.orientedFunctor`: the functor on the bordisms between two objects.
-/

open CategoryTheory

noncomputable section

namespace CobordismLow

variable {X Y Z : FramedPoints} {M N P : FramedBordism X Y}

namespace FramedTwoCell

/-- The class of oriented 2-bordisms underlying a class of framed ones. -/
def oriented (x : FramedTwoCell M N) : M.oriented ⟶ N.oriented :=
  Quotient.lift (fun S : FramedTwoBordism M N ↦ Canon.TwoCell.mk S.oriented)
    (fun _ _ h ↦ Canon.TwoCell.mk_eq_mk_iff.2 (FramedTwoBordism.IsEquivalent.oriented h)) x

/-- The oriented class of a class is that of any representative. -/
theorem oriented_mk (S : FramedTwoBordism M N) :
    (mk S).oriented = Canon.TwoCell.mk S.oriented := rfl

/-- The oriented class of a cylinder is an identity. -/
theorem oriented_id (M : FramedBordism X Y) : (mk (FramedTwoBordism.id M)).oriented =
    𝟙 M.oriented :=
  congrArg Canon.TwoCell.mk (FramedTwoBordism.oriented_id M)

/-- The orientation respects vertical composition. -/
theorem oriented_vcomp (x : FramedTwoCell M N) (y : FramedTwoCell N P) :
    (x.vcomp y).oriented = x.oriented ≫ y.oriented := by
  obtain ⟨S, rfl⟩ := x.exists_rep
  obtain ⟨T, rfl⟩ := y.exists_rep
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isVertComp S T
  rw [vcomp_mk hU]
  exact (Canon.TwoCell.vcomp_mk hU.oriented).symm

/-- Every representative of the oriented class is the oriented 2-bordism of a representative of
the framed class. -/
theorem exists_rep_oriented (x : FramedTwoCell M N) {T : Canon.TwoBordism M.oriented N.oriented}
    (h : Canon.TwoCell.mk T = x.oriented) :
    ∃ S : FramedTwoBordism M N, mk S = x ∧ S.oriented = T := by
  obtain ⟨S, rfl⟩ := x.exists_rep
  obtain ⟨S', hS, hT⟩ := S.exists_oriented_eq_rel (Canon.TwoCell.mk_eq_mk_iff.1 h.symm)
  exact ⟨S', (mk_eq_mk_iff.2 hS).symm, hT⟩

/-- Reading a framed class between equal bordisms composes its oriented class with equalities. -/
theorem oriented_eqToHom (h : M = N) :
    FramedTwoCell.oriented (eqToHom h : M ⟶ N) = eqToHom (congrArg FramedBordism.oriented h) := by
  subst h
  exact oriented_id M

/-- The oriented class of a whiskering on the left is the horizontal composite with an identity. -/
theorem oriented_isWhiskerLeft {L : FramedBordism X Y} {A B : FramedBordism Y Z}
    {S : FramedTwoBordism A B} {U : FramedTwoBordism (L.comp A) (L.comp B)}
    (h : FramedTwoBordism.IsWhiskerLeft L S U) :
    (mk U).oriented = eqToHom (L.oriented_comp A) ≫
      Canon.TwoCell.hcomp (𝟙 L.oriented) (mk S).oriented ≫ eqToHom (L.oriented_comp B).symm := by
  have e : Canon.TwoCell.hcomp (𝟙 L.oriented) (mk S).oriented = _ :=
    (Canon.TwoCell.hcomp_mk h.oriented).trans (Canon.TwoCell.mk_copy_comp _ _ _)
  rw [e]
  simp [oriented_mk]

/-- The oriented class of a whiskering on the right is the horizontal composite with an
identity. -/
theorem oriented_isWhiskerRight {A B : FramedBordism X Y} {S : FramedTwoBordism A B}
    {L : FramedBordism Y Z} {U : FramedTwoBordism (A.comp L) (B.comp L)}
    (h : FramedTwoBordism.IsWhiskerRight S L U) :
    (mk U).oriented = eqToHom (A.oriented_comp L) ≫
      Canon.TwoCell.hcomp (mk S).oriented (𝟙 L.oriented) ≫ eqToHom (B.oriented_comp L).symm := by
  have e : Canon.TwoCell.hcomp (mk S).oriented (𝟙 L.oriented) = _ :=
    (Canon.TwoCell.hcomp_mk h.oriented).trans (Canon.TwoCell.mk_copy_comp _ _ _)
  rw [e]
  simp [oriented_mk]

end FramedTwoCell

/-- The oriented bordisms and classes underlying the framed ones between two objects. -/
def orientedFunctor (X Y : FramedPoints) :
    FramedBordism X Y ⥤ Canon.MooreBordism X.orientedPoints Y.orientedPoints where
  obj M := M.oriented
  map x := FramedTwoCell.oriented x
  map_id M := FramedTwoCell.oriented_id M
  map_comp x y := FramedTwoCell.oriented_vcomp x y

/-- The functor to oriented classes takes oriented classes. -/
theorem orientedFunctor_map (x : M ⟶ N) :
    (orientedFunctor X Y).map x = FramedTwoCell.oriented x := rfl

end CobordismLow

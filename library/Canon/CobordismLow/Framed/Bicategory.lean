import Canon.CobordismLow.Framed.TwoCell
import Canon.CobordismLow.Framed.Whiskering
import Canon.Lemmas.CobordismLow.ExchangeLaw
import Canon.Lemmas.CobordismLow.WhiskerAssoc
import Canon.Lemmas.CobordismLow.WhiskerLeft
import Canon.Lemmas.CobordismLow.WhiskerRightLaws
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# The bicategory of framed bordisms

Framed 0-manifolds, framed 1-bordisms composed by gluing and isomorphism-isotopy classes of framed
2-bordisms composed by gluing form a bicategory. Gluing of 1-bordisms is strictly associative and
unital, so the associators and the unitors are identities.

## Main definitions

* `CobordismLow.FramedTwoCell.whiskerLeft`, `CobordismLow.FramedTwoCell.whiskerRight`: whiskering
  of classes of framed 2-bordisms by framed 1-bordisms.
* `CobordismLow.FramedPoints.bicategory`: the framed bordism bicategory in dimension two.
-/

open CategoryTheory

noncomputable section

namespace CobordismLow

open FramedTwoBordism

variable {W X Y Z : FramedPoints}

namespace FramedTwoCell

/-- The class of the whiskering on the left of any representative by a framed 1-bordism. -/
def whiskerLeft (M : FramedBordism X Y) {N N' : FramedBordism Y Z} (x : FramedTwoCell N N') :
    FramedTwoCell (M.comp N) (M.comp N') :=
  mk (exists_isWhiskerLeft M x.exists_rep.choose).choose

/-- The class of the whiskering on the right of any representative by a framed 1-bordism. -/
def whiskerRight {M M' : FramedBordism X Y} (x : FramedTwoCell M M') (N : FramedBordism Y Z) :
    FramedTwoCell (M.comp N) (M'.comp N) :=
  mk (exists_isWhiskerRight x.exists_rep.choose N).choose

/-- Whiskering on the left is computed by any whiskering of any representative. -/
theorem whiskerLeft_mk {M : FramedBordism X Y} {N N' : FramedBordism Y Z}
    {S : FramedTwoBordism N N'} {U : FramedTwoBordism (M.comp N) (M.comp N')}
    (h : IsWhiskerLeft M S U) : whiskerLeft M (mk S) = mk U :=
  mk_eq_mk_iff.2 ((exists_isWhiskerLeft _ _).choose_spec.isEquivalent h
    (mk_eq_mk_iff.1 (mk S).exists_rep.choose_spec))

/-- Whiskering on the right is computed by any whiskering of any representative. -/
theorem whiskerRight_mk {M M' : FramedBordism X Y} {S : FramedTwoBordism M M'}
    {N : FramedBordism Y Z} {U : FramedTwoBordism (M.comp N) (M'.comp N)}
    (h : IsWhiskerRight S N U) : whiskerRight (mk S) N = mk U :=
  mk_eq_mk_iff.2 ((exists_isWhiskerRight _ _).choose_spec.isEquivalent h
    (mk_eq_mk_iff.1 (mk S).exists_rep.choose_spec))

/-- The class of a 2-bordism between 1-bordisms equal to the ends of another, with an equivalent
surface, is the class of that one composed with the identifications of the ends. -/
theorem mk_eq_eqToHom_comp {M M' N N' : FramedBordism X Y} {U : FramedTwoBordism M N}
    {V : FramedTwoBordism M' N'} (hM : M = M') (hN : N' = N)
    (h : FramedSurface.IsEquivalent U.toSurface V.toSurface) :
    (mk U : M ⟶ N) = eqToHom hM ≫ (mk V : M' ⟶ N') ≫ eqToHom hN := by
  subst hM hN
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact mk_eq_mk_iff.2 h

/-- Whiskering an identity on the left gives an identity. -/
theorem whiskerLeft_id (M : FramedBordism X Y) (N : FramedBordism Y Z) :
    whiskerLeft M (𝟙 N) = 𝟙 (M.comp N) :=
  whiskerLeft_mk (isWhiskerLeft_id rfl rfl)

/-- Whiskering an identity on the right gives an identity. -/
theorem id_whiskerRight (M : FramedBordism X Y) (N : FramedBordism Y Z) :
    whiskerRight (𝟙 M) N = 𝟙 (M.comp N) :=
  whiskerRight_mk (isWhiskerRight_id rfl rfl)

/-- Whiskering on the left respects vertical composition. -/
theorem whiskerLeft_vcomp (M : FramedBordism X Y) {N N' N'' : FramedBordism Y Z}
    (x : FramedTwoCell N N') (y : FramedTwoCell N' N'') :
    whiskerLeft M (x.vcomp y) = (whiskerLeft M x).vcomp (whiskerLeft M y) := by
  obtain ⟨S, rfl⟩ := x.exists_rep
  obtain ⟨T, rfl⟩ := y.exists_rep
  obtain ⟨U, hU⟩ := exists_isWhiskerLeft M S
  obtain ⟨U', hU'⟩ := exists_isWhiskerLeft M T
  obtain ⟨V, hV⟩ := exists_isVertComp S T
  obtain ⟨G, hG⟩ := exists_isVertComp U U'
  obtain ⟨W, hW⟩ := exists_isWhiskerLeft M V
  rw [vcomp_mk hV, whiskerLeft_mk hU, whiskerLeft_mk hU', whiskerLeft_mk hW, vcomp_mk hG]
  exact (mk_eq_mk_iff.2 (hU.vcomp hU' hV hG hW)).symm

/-- Whiskering on the right respects vertical composition. -/
theorem vcomp_whiskerRight {M M' M'' : FramedBordism X Y} (x : FramedTwoCell M M')
    (y : FramedTwoCell M' M'') (N : FramedBordism Y Z) :
    whiskerRight (x.vcomp y) N = (whiskerRight x N).vcomp (whiskerRight y N) := by
  obtain ⟨S, rfl⟩ := x.exists_rep
  obtain ⟨T, rfl⟩ := y.exists_rep
  obtain ⟨U, hU⟩ := exists_isWhiskerRight S N
  obtain ⟨U', hU'⟩ := exists_isWhiskerRight T N
  obtain ⟨V, hV⟩ := exists_isVertComp S T
  obtain ⟨G, hG⟩ := exists_isVertComp U U'
  obtain ⟨W, hW⟩ := exists_isWhiskerRight V N
  rw [vcomp_mk hV, whiskerRight_mk hU, whiskerRight_mk hU', whiskerRight_mk hW, vcomp_mk hG]
  exact (mk_eq_mk_iff.2 (hU.vcomp hU' hV hG hW)).symm

/-- Whiskering on the left by an identity changes nothing. -/
theorem id_whiskerLeft {N N' : FramedBordism X Y} (x : N ⟶ N') :
    (whiskerLeft (FramedBordism.id X) x : (FramedBordism.id X).comp N ⟶ _) =
      eqToHom N.id_comp ≫ x ≫ eqToHom N'.id_comp.symm := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep x
  obtain ⟨U, hU⟩ := exists_isWhiskerLeft (FramedBordism.id X) S
  rw [whiskerLeft_mk hU]
  exact mk_eq_eqToHom_comp _ _ hU.id_left

/-- Whiskering on the right by an identity changes nothing. -/
theorem whiskerRight_id {M M' : FramedBordism X Y} (x : M ⟶ M') :
    (whiskerRight x (FramedBordism.id Y) : M.comp (FramedBordism.id Y) ⟶ _) =
      eqToHom M.comp_id ≫ x ≫ eqToHom M'.comp_id.symm := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep x
  obtain ⟨U, hU⟩ := exists_isWhiskerRight S (FramedBordism.id Y)
  rw [whiskerRight_mk hU]
  exact mk_eq_eqToHom_comp _ _ hU.id_right

/-- Whiskering on the left by a composite is whiskering twice. -/
theorem comp_whiskerLeft (M : FramedBordism W X) (N : FramedBordism X Y)
    {P P' : FramedBordism Y Z} (x : P ⟶ P') :
    (whiskerLeft (M.comp N) x : (M.comp N).comp P ⟶ _) =
      eqToHom (M.comp_assoc N P) ≫
        (whiskerLeft M (whiskerLeft N x) : M.comp (N.comp P) ⟶ _) ≫
          eqToHom (M.comp_assoc N P').symm := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep x
  obtain ⟨U, hU⟩ := exists_isWhiskerLeft (M.comp N) S
  obtain ⟨V, hV⟩ := exists_isWhiskerLeft N S
  obtain ⟨R, hR⟩ := exists_isWhiskerLeft M V
  rw [whiskerLeft_mk hU, whiskerLeft_mk hV, whiskerLeft_mk hR]
  exact mk_eq_eqToHom_comp _ _ (hU.comp_left hV hR)

/-- Whiskering on the right by a composite is whiskering twice. -/
theorem whiskerRight_comp {M M' : FramedBordism W X} (x : M ⟶ M') (N : FramedBordism X Y)
    (P : FramedBordism Y Z) :
    (whiskerRight x (N.comp P) : M.comp (N.comp P) ⟶ _) =
      eqToHom (M.comp_assoc N P).symm ≫
        (whiskerRight (whiskerRight x N) P : (M.comp N).comp P ⟶ _) ≫
          eqToHom (M'.comp_assoc N P) := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep x
  obtain ⟨U, hU⟩ := exists_isWhiskerRight S (N.comp P)
  obtain ⟨V, hV⟩ := exists_isWhiskerRight S N
  obtain ⟨R, hR⟩ := exists_isWhiskerRight V P
  rw [whiskerRight_mk hU, whiskerRight_mk hV, whiskerRight_mk hR]
  exact mk_eq_eqToHom_comp _ _ (hU.comp_right hV hR)

/-- The two whiskerings commute with each other. -/
theorem whiskerRight_whiskerLeft (M : FramedBordism W X) {N N' : FramedBordism X Y} (x : N ⟶ N')
    (P : FramedBordism Y Z) :
    (whiskerRight (whiskerLeft M x) P : (M.comp N).comp P ⟶ _) =
      eqToHom (M.comp_assoc N P) ≫
        (whiskerLeft M (whiskerRight x P) : M.comp (N.comp P) ⟶ _) ≫
          eqToHom (M.comp_assoc N' P).symm := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep x
  obtain ⟨U, hU⟩ := exists_isWhiskerLeft M S
  obtain ⟨V, hV⟩ := exists_isWhiskerRight U P
  obtain ⟨U', hU'⟩ := exists_isWhiskerRight S P
  obtain ⟨V', hV'⟩ := exists_isWhiskerLeft M U'
  rw [whiskerLeft_mk hU, whiskerRight_mk hV, whiskerRight_mk hU', whiskerLeft_mk hV']
  exact mk_eq_eqToHom_comp _ _ (hU.assoc hV hU' hV')

/-- The exchange law of the two whiskerings. -/
theorem whisker_exchange {f g : FramedBordism X Y} {h i : FramedBordism Y Z}
    (x : FramedTwoCell f g) (y : FramedTwoCell h i) :
    (whiskerLeft f y).vcomp (whiskerRight x i) = (whiskerRight x h).vcomp (whiskerLeft g y) := by
  obtain ⟨S, rfl⟩ := x.exists_rep
  obtain ⟨T, rfl⟩ := y.exists_rep
  obtain ⟨A, hA⟩ := exists_isWhiskerLeft f T
  obtain ⟨B, hB⟩ := exists_isWhiskerRight S i
  obtain ⟨C, hC⟩ := exists_isWhiskerRight S h
  obtain ⟨D, hD⟩ := exists_isWhiskerLeft g T
  obtain ⟨U, hU⟩ := exists_isVertComp A B
  obtain ⟨U', hU'⟩ := exists_isVertComp C D
  rw [whiskerLeft_mk hA, whiskerRight_mk hB, whiskerRight_mk hC, whiskerLeft_mk hD, vcomp_mk hU,
    vcomp_mk hU']
  exact mk_eq_mk_iff.2 (isEquivalent_exchange hA hB hU hC hD hU')

/-- Whiskering an identification of 1-bordisms on the left gives an identification. -/
theorem whiskerLeft_eqToHom (M : FramedBordism X Y) {N N' : FramedBordism Y Z} (h : N = N') :
    (whiskerLeft M (eqToHom h) : M.comp N ⟶ M.comp N') = eqToHom (congrArg M.comp h) := by
  subst h
  exact whiskerLeft_id _ _

/-- Whiskering an identification of 1-bordisms on the right gives an identification. -/
theorem eqToHom_whiskerRight {M M' : FramedBordism X Y} (h : M = M') (N : FramedBordism Y Z) :
    (whiskerRight (eqToHom h) N : M.comp N ⟶ M'.comp N) =
      eqToHom (congrArg (fun K ↦ FramedBordism.comp K N) h) := by
  subst h
  exact id_whiskerRight _ _

end FramedTwoCell

/-- The framed bordism bicategory in dimension two: objects are framed 0-manifolds, 1-morphisms
are framed 1-bordisms and 2-morphisms are isomorphism-isotopy classes of framed 2-bordisms.
1-morphisms are composed by gluing, 2-morphisms vertically and, through the two whiskerings,
horizontally by gluing, independently of representatives. The associators and unitors are
identities. This is the bicategory of Proposition 3.13 of Schommer-Pries, which has no monoidal
structure, with the framings of Theorem 5.11 of Pstrągowski; the symmetric monoidal bicategory of
that theorem is `CobordismLow.framedBord`, whose underlying bicategory is this one.

See more: schommer-pries-thesis-2d-extended-tqft p.210 ; pstragowski-dualizable-objects-bicategories p.60
Convention: the bicategory alone, as in Prop. 3.13, with the framings of Thm 5.11, whose disjoint union is framedBord.monoidal over this bicategory. 1-bordisms carry lengths and are glued by translation, so composition is strict and no collars are chosen; horizontal composition of 2-cells is by whiskering. -/
instance FramedPoints.bicategory : Bicategory FramedPoints where
  Hom X Y := FramedBordism X Y
  id X := FramedBordism.id X
  comp M N := M.comp N
  homCategory X Y := FramedBordism.category X Y
  whiskerLeft M _ _ η := FramedTwoCell.whiskerLeft M η
  whiskerRight η N := FramedTwoCell.whiskerRight η N
  associator M N P := eqToIso (M.comp_assoc N P)
  leftUnitor M := eqToIso M.id_comp
  rightUnitor M := eqToIso M.comp_id
  whiskerLeft_id M N := FramedTwoCell.whiskerLeft_id M N
  whiskerLeft_comp M _ _ _ η θ := FramedTwoCell.whiskerLeft_vcomp M η θ
  id_whiskerLeft η := FramedTwoCell.id_whiskerLeft η
  comp_whiskerLeft M N _ _ η := FramedTwoCell.comp_whiskerLeft M N η
  id_whiskerRight M N := FramedTwoCell.id_whiskerRight M N
  comp_whiskerRight η θ N := FramedTwoCell.vcomp_whiskerRight η θ N
  whiskerRight_id η := FramedTwoCell.whiskerRight_id η
  whiskerRight_comp η N P := FramedTwoCell.whiskerRight_comp η N P
  whisker_assoc M _ _ η P := FramedTwoCell.whiskerRight_whiskerLeft M η P
  whisker_exchange η θ := FramedTwoCell.whisker_exchange η θ
  pentagon M N P Q := by
    simp [FramedTwoCell.whiskerLeft_eqToHom, FramedTwoCell.eqToHom_whiskerRight]
  triangle M N := by
    simp [FramedTwoCell.whiskerLeft_eqToHom, FramedTwoCell.eqToHom_whiskerRight]

/-- Gluing of framed 1-bordisms is strictly associative and unital. -/
instance : Bicategory.Strict FramedPoints where
  id_comp := FramedBordism.id_comp
  comp_id := FramedBordism.comp_id
  assoc := FramedBordism.comp_assoc
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

end CobordismLow

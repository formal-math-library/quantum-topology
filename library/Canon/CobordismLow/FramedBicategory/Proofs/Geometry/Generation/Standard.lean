import Canon.CobordismLow.Framed.Bicategory
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.BordismSplit
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.Factors
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.VertSplit

/-!
# Splitting framed classes, and standard lists of framed circles

A class over a vertical composite is the vertical composite of classes over the two factors, and
a class over a horizontal composite at an empty seam is a composite of two whiskered classes. A
framed bordism over a power of an oriented circle is isomorphic, over an identity, to a list of
chosen framed circles when each single one is.

## Main results

* `CobordismLow.FramedTwoCell.exists_eq_vcomp`: cutting at a level.
* `CobordismLow.FramedTwoCell.exists_eq_whiskerRight_vcomp_whiskerLeft`: cutting at a seam.
* `CobordismLow.FramedBordism.exists_iso_composeList`: standard lists.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace CobordismLow

namespace FramedTwoCell

variable {X Y Z : FramedPoints}

/-- A class between bordisms of objects without points over a vertical composite through `Q` is
the vertical composite of classes over the factors, through a framed bordism over `Q`. -/
theorem exists_eq_vcomp {P P' : FramedBordism X Y} (hX : X.carrier = ∅) (hY : Y.carrier = ∅)
    (x : P ⟶ P') {Q : Canon.MooreBordism X.orientedPoints Y.orientedPoints}
    (f : P.oriented ⟶ Q) (g : Q ⟶ P'.oriented) (h : FramedTwoCell.oriented x = f ≫ g) :
    ∃ (R : FramedBordism X Y) (a : P ⟶ R) (b : R ⟶ P') (hR : R.oriented = Q),
      x = a ≫ b ∧ FramedTwoCell.oriented a = f ≫ eqToHom hR.symm ∧
        FramedTwoCell.oriented b = eqToHom hR ≫ g := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep x
  obtain ⟨A₀, rfl⟩ := Canon.TwoCell.exists_rep f
  obtain ⟨B₀, rfl⟩ := Canon.TwoCell.exists_rep g
  obtain ⟨U, hU⟩ := Canon.TwoBordism.exists_isVertComp A₀ B₀
  obtain ⟨R, A', B', S', hR, hSS', hS', hA, hB⟩ :=
    FramedTwoBordism.exists_vertComp_lift hX hY S hU
      (Canon.TwoCell.mk_eq_mk_iff.1 (h.trans (Canon.TwoCell.vcomp_mk hU)))
  subst hR
  refine ⟨R, mk A', mk B', rfl, (mk_eq_mk_iff.2 hSS').trans (vcomp_mk hS').symm, ?_, ?_⟩
  · rw [eqToHom_refl, Category.comp_id, oriented_mk, Canon.TwoBordism.ext hA]
  · rw [eqToHom_refl, Category.id_comp, oriented_mk, Canon.TwoBordism.ext hB]

/-- A class over a horizontal composite through an object without points is a right whiskering
followed by a left whiskering. -/
theorem exists_eq_whiskerRight_vcomp_whiskerLeft {M M' : FramedBordism X Y}
    {N N' : FramedBordism Y Z} (hY : Y.carrier = ∅) (x : M.comp N ⟶ M'.comp N')
    (f : M.oriented ⟶ M'.oriented) (g : N.oriented ⟶ N'.oriented)
    (h : FramedTwoCell.oriented x = eqToHom (M.oriented_comp N) ≫
      Canon.TwoCell.hcomp f g ≫ eqToHom (M'.oriented_comp N').symm) :
    ∃ (a : FramedTwoCell M M') (b : FramedTwoCell N N'),
      a.oriented = f ∧ b.oriented = g ∧ x = (whiskerRight a N).vcomp (whiskerLeft M' b) := by
  obtain ⟨S, T, A, B, hS, hT, hA, hB, rfl⟩ := exists_factor hY x f g h
  exact ⟨mk S, mk T, hS, hT, by rw [whiskerRight_mk hA, whiskerLeft_mk hB]⟩

/-- The oriented class of a right whiskering of a class over an equality is an equality. -/
theorem oriented_whiskerRight_eq_eqToHom {M M' : FramedBordism X Y} (x : FramedTwoCell M M')
    (N : FramedBordism Y Z) {h : M.oriented = M'.oriented} (hx : x.oriented = eqToHom h) :
    (whiskerRight x N).oriented =
      eqToHom (by rw [M.oriented_comp, M'.oriented_comp, h]) := by
  obtain ⟨S, rfl⟩ := x.exists_rep
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isWhiskerRight S N
  rw [whiskerRight_mk hU, oriented_isWhiskerRight hU, hx, Canon.TwoCell.eqToHom_hcomp]
  simp

/-- The oriented class of a left whiskering of a class over an equality is an equality. -/
theorem oriented_whiskerLeft_eq_eqToHom (M : FramedBordism X Y) {N N' : FramedBordism Y Z}
    (x : FramedTwoCell N N') {h : N.oriented = N'.oriented} (hx : x.oriented = eqToHom h) :
    (whiskerLeft M x).oriented =
      eqToHom (by rw [M.oriented_comp, M.oriented_comp, h]) := by
  obtain ⟨S, rfl⟩ := x.exists_rep
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isWhiskerLeft M S
  rw [whiskerLeft_mk hU, oriented_isWhiskerLeft hU, hx, Canon.TwoCell.hcomp_eqToHom]
  simp

end FramedTwoCell

namespace FramedBordism

open FramedTwoCell

variable {X Y Z : FramedPoints}

/-- Isomorphisms over equalities compose horizontally to one over an equality. -/
theorem exists_iso_comp {M M' : FramedBordism X Y} {N N' : FramedBordism Y Z} (e : M ≅ M')
    (e' : N ≅ N') {h : M.oriented = M'.oriented} {h' : N.oriented = N'.oriented}
    (he : FramedTwoCell.oriented e.hom = eqToHom h)
    (he' : FramedTwoCell.oriented e'.hom = eqToHom h') :
    ∃ (i : M.comp N ≅ M'.comp N') (hi : (M.comp N).oriented = (M'.comp N').oriented),
      FramedTwoCell.oriented i.hom = eqToHom hi :=
  ⟨Bicategory.whiskerRightIso (B := FramedPoints) e N ≪≫
      Bicategory.whiskerLeftIso (B := FramedPoints) M' e',
    by rw [M.oriented_comp, M'.oriented_comp, h, h'], by
      change FramedTwoCell.oriented ((whiskerRight e.hom N).vcomp (whiskerLeft M' e'.hom)) = _
      rw [oriented_vcomp, oriented_whiskerRight_eq_eqToHom _ _ he,
        oriented_whiskerLeft_eq_eqToHom _ _ he', eqToHom_trans]⟩

/-- A framed bordism over a power of an oriented circle is isomorphic over an identity to a list
of chosen circles, when each framed bordism over the circle is so to one of them. -/
theorem exists_iso_composeList (hX : X.carrier = ∅) {A : X.orientedPoints ⟶ X.orientedPoints}
    {ι : Type*} (c : ι → FramedBordism X X)
    (hcurve : ∀ N : FramedBordism X X, N.oriented = A →
      ∃ (x : ι) (e : N ≅ c x) (h : N.oriented = (c x).oriented),
        FramedTwoCell.oriented e.hom = eqToHom h)
    {m : ℕ} (R : FramedBordism X X) (hR : R.oriented = Canon.tensorPow A m) :
    ∃ (l : List ι) (e : R ≅ composeList c l) (h : R.oriented = (composeList c l).oriented),
      l.length = m ∧ FramedTwoCell.oriented e.hom = eqToHom h := by
  obtain ⟨Ms, rfl, hA, rfl⟩ := exists_composeList_eq hX A R hR
  clear hR
  induction Ms with
  | nil => exact ⟨[], Iso.refl _, rfl, rfl, FramedTwoCell.oriented_id _⟩
  | cons N Ms ih =>
    obtain ⟨x, e, h, he⟩ := hcurve N (hA N List.mem_cons_self)
    obtain ⟨l, e', h', hl, he'⟩ := ih fun P hP ↦ hA P (List.mem_cons_of_mem N hP)
    obtain ⟨i, hi, hi'⟩ := exists_iso_comp e e' he he'
    exact ⟨x :: l, i, hi, by simp [hl], hi'⟩

end FramedBordism

end CobordismLow

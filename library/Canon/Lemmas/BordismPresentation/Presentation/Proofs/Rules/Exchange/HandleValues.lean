/-
Handles of index one on standard surfaces with their two values.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Squares
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Pieces
import Canon.Lemmas.BordismPresentation.Presentation.Rules.Opposite

/-!
# Handle values

A handle of index one between standard surfaces has a cell forwards and one backwards.  The two
standard handles have the standard cells, and diffeomorphisms of the ends move a handle, its belt
and both cells.  These cells are the values of the pieces and of their classes, so an equation of
cells gives one of classes and one of values.

## Main definitions

* `BordismPresentation.StandardPiece.IsHandleValue H x γ z z'`: the handles with their cells.

## Main results

* `IsHandleValue.isBelt`, `IsHandleValue.isModelValue`, `IsHandleValue.isModelValue_reverse`.
* `IsHandleValue.el_eq`: the values of the piece and of its reverse.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

open Generation Surgery Model
open StandardAction (IsComponentAction componentMod)
open StandardHandle (closed)

variable {J : Model.BuildInput} (hI : J.IsCircleInput) {hA : J.data.IsAnomalyFree}
  {ι : J.mul.carrier → ℂ}
  (hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι)
  {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {ρ : ∀ h, componentMod (builtModel hA) h →* Aut (φ.sentence (closedComponentSentence h))}
  (H : IsComponentAction (builtModel hA) φ ρ)

/-- A handle of index one between standard surfaces with its belt, its cell and the cell of the
reversed handle: a standard one, or one moved by diffeomorphisms of the ends. -/
inductive IsHandleValue : ∀ {hs hs' : List ℕ},
    (standardSurface (builtModel hA) hs ⟶ standardSurface (builtModel hA) hs') →
    C(Circle, (standardSurface (builtModel hA) hs').carrier) →
    (closed (dataOfModel φ) hs ⟶ closed (dataOfModel φ) hs') →
    (closed (dataOfModel φ) hs' ⟶ closed (dataOfModel φ) hs) → Prop
  /-- A handle inserted. -/
  | genus (a : ℕ) (l : List ℕ) :
      IsHandleValue (hs := a :: l) (hs' := (a + 1) :: l)
        (Cell.cls (builtModel hA) (.genus a l))
        (genusBelt hI hA hι a l)
        (StandardHandle.genus (dataOfModel φ) a ▷ closed (dataOfModel φ) l)
        (StandardHandle.lower (dataOfModel φ) a ▷ closed (dataOfModel φ) l)
  /-- Two components joined. -/
  | join (a b : ℕ) (l : List ℕ) :
      IsHandleValue (hs := a :: b :: l) (hs' := (b + a) :: l)
        (Cell.cls (builtModel hA) (.join a b l))
        (joinBelt hI hA a b l) (StandardHandle.joinFirst (dataOfModel φ) a b l)
        (StandardHandle.splitFirst (dataOfModel φ) a b l)
  /-- A handle moved. -/
  | move {hs₀ hs hs' hs₁ : List ℕ}
      {x : standardSurface (builtModel hA) hs ⟶ standardSurface (builtModel hA) hs'}
      {γ : C(Circle, (standardSurface (builtModel hA) hs').carrier)}
      {z : closed (dataOfModel φ) hs ⟶ closed (dataOfModel φ) hs'}
      {z' : closed (dataOfModel φ) hs' ⟶ closed (dataOfModel φ) hs}
      {f : (standardSurface (builtModel hA) hs₀).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (standardSurface (builtModel hA) hs).carrier}
      {hf : (standardSurface (builtModel hA) hs₀).orientation.Preserves
        (standardSurface (builtModel hA) hs).orientation f}
      {g : (standardSurface (builtModel hA) hs').carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (standardSurface (builtModel hA) hs₁).carrier}
      {hg : (standardSurface (builtModel hA) hs').orientation.Preserves
        (standardSurface (builtModel hA) hs₁).orientation g}
      {m : closed (dataOfModel φ) hs₀ ⟶ closed (dataOfModel φ) hs}
      {m' : closed (dataOfModel φ) hs ⟶ closed (dataOfModel φ) hs₀}
      {n : closed (dataOfModel φ) hs' ⟶ closed (dataOfModel φ) hs₁}
      {n' : closed (dataOfModel φ) hs₁ ⟶ closed (dataOfModel φ) hs'} :
      IsHandleValue x γ z z' →
      mapValue H f hf = ofClosed φ m → mapValue H f.symm (preserves_symm f hf) = ofClosed φ m' →
      mapValue H g hg = ofClosed φ n → mapValue H g.symm (preserves_symm g hg) = ofClosed φ n' →
      IsHandleValue (hs := hs₀) (hs' := hs₁) (Hom.ofDiffeo f hf ≫ x ≫ Hom.ofDiffeo g hg)
        ((g.toHomeomorph : C((standardSurface (builtModel hA) hs').carrier,
          (standardSurface (builtModel hA) hs₁).carrier)).comp γ)
        (m ≫ z ≫ n) (n' ≫ z' ≫ m')

variable {hI hι H} {hs hs' : List ℕ}
  {x : standardSurface (builtModel hA) hs ⟶ standardSurface (builtModel hA) hs'}
  {γ : C(Circle, (standardSurface (builtModel hA) hs').carrier)}
  {z : closed (dataOfModel φ) hs ⟶ closed (dataOfModel φ) hs'}
  {z' : closed (dataOfModel φ) hs' ⟶ closed (dataOfModel φ) hs}

/-- It is a handle of index one. -/
theorem IsHandleValue.isBelt (h : IsHandleValue hI hι H x γ z z') : IsBelt x γ := by
  induction h with
  | genus a l =>
    obtain ⟨_, _, e, -, hγ, -⟩ := genusBelt_spec hI hA hι a l
    exact isBelt_of_isBeltAt e hγ
  | join a b l =>
    obtain ⟨_, _, e, -, hγ, -⟩ := joinBelt_spec hI hA a b l
    exact isBelt_of_isBeltAt e hγ
  | move _ _ _ _ _ ih => exact (ih.exists_isTranslate_conj _ _ _ _ rfl).1

/-- The forward cell is a value of the class. -/
theorem IsHandleValue.isModelValue (h : IsHandleValue hI hι H x γ z z') :
    IsModelValue (builtModel hA) φ x (ofClosed φ z) := by
  induction h with
  | genus a l =>
    exact (eq_ofClosed_of_heq ((MappingClass.paragraph_heq_dataValue φ _).trans
      (dataValue_genusPara_heq _ a l).1)) ▸ isModelValue_cls (.genus a l)
  | join a b l =>
    exact (eq_ofClosed_of_heq ((MappingClass.paragraph_heq_dataValue φ _).trans
      (dataValue_joinPara_heq _ a b l).1)) ▸ isModelValue_cls (.join a b l)
  | move _ hm _ hn _ ih =>
    rw [ofClosed_comp, ofClosed_comp, ← hm, ← hn]
    exact (isModelValue_ofDiffeo H _ _).comp (ih.comp (isModelValue_ofDiffeo H _ _))

/-- The backward cell is a value of the reversed class. -/
theorem IsHandleValue.isModelValue_reverse (h : IsHandleValue hI hι H x γ z z') :
    IsModelValue (builtModel hA) φ
      (Hom.reverse x : standardSurface (builtModel hA) hs' ⟶
        standardSurface (builtModel hA) hs) (ofClosed φ z') := by
  induction h with
  | genus a l =>
    obtain ⟨_, _, e, e', -⟩ := genusBelt_spec hI hA hι a l
    rw [show (Hom.reverse (Cell.cls (builtModel hA) (.genus a l)) :
        standardSurface (builtModel hA) ((a + 1) :: l) ⟶
          standardSurface (builtModel hA) (a :: l)) =
        Cell.cls (builtModel hA) (.lower a l) from
      (congrArg Hom.reverse (e.trans e'.symm)).trans (Hom.reverse_reverse _)]
    exact (eq_ofClosed_of_heq ((MappingClass.paragraph_heq_dataValue φ _).trans
      (dataValue_genusPara_heq _ a l).2)) ▸ isModelValue_cls (.lower a l)
  | join a b l =>
    obtain ⟨_, _, e, e', -⟩ := joinBelt_spec hI hA a b l
    rw [show (Hom.reverse (Cell.cls (builtModel hA) (.join a b l)) :
        standardSurface (builtModel hA) ((b + a) :: l) ⟶
          standardSurface (builtModel hA) (a :: b :: l)) =
        Cell.cls (builtModel hA) (.split a b l) from
      (congrArg Hom.reverse (e.trans e'.symm)).trans (Hom.reverse_reverse _)]
    exact (eq_ofClosed_of_heq ((MappingClass.paragraph_heq_dataValue φ _).trans
      (dataValue_joinPara_heq _ a b l).2)) ▸ isModelValue_cls (.split a b l)
  | @move hs₀ hs hs' hs₁ x γ z z' f hf g hg m m' n n' hx hm hm' hn hn' ih =>
    rw [show @Eq (standardSurface (builtModel hA) hs₁ ⟶ standardSurface (builtModel hA) hs₀)
        (Hom.reverse (Hom.ofDiffeo f hf ≫ x ≫ Hom.ofDiffeo g hg))
        (Hom.ofDiffeo g.symm (preserves_symm g hg) ≫ Hom.reverse x ≫
          Hom.ofDiffeo f.symm (preserves_symm f hf)) by
      simp only [Hom.reverse_comp_eq, Hom.reverse_ofDiffeo, Category.assoc]]
    rw [ofClosed_comp, ofClosed_comp, ← hm', ← hn']
    exact (isModelValue_ofDiffeo H _ _).comp (ih.comp (isModelValue_ofDiffeo H _ _))

variable {cover exists_translate natural}

variable (hI hι H cover exists_translate natural) in
/-- The standard pieces of the model of an input with the values of `φ`. -/
abbrev builtPieces :=
  standardPieces (builtModel hA) φ (fun x hx => StandardAction.map H x hx)
    (StandardAction.map_id H) (fun hx hy => StandardAction.map_comp H hx hy) (pieceOf hI hA hι)
    cover exists_translate natural

/-- A value read between standard values, moved. -/
theorem conj_standardIso {D : Type*} [Category D] {A A₀ B B₀ A' A₁ B' B₁ : D} (i : A ≅ A₀)
    (j : B ≅ B₀) (i' : A' ≅ A₁) (j' : B' ≅ B₁) {e : A ⟶ B} {e' : A' ⟶ B'} {u : A₀ ⟶ A₁}
    {v : B₀ ⟶ B₁} {z : A₀ ⟶ B₀} {u' : A₁ ⟶ A₀} (hu : u' ≫ u = 𝟙 _) {m : A ⟶ A'}
    {n : B ⟶ B'} (hm : i.inv ≫ m ≫ i'.hom = u) (hn : j.inv ≫ n ≫ j'.hom = v)
    (hz : i.inv ≫ e ≫ j.hom = z) (h : e ≫ n = m ≫ e') :
    i'.inv ≫ e' ≫ j'.hom = u' ≫ z ≫ v := by
  subst hm hn hz
  calc i'.inv ≫ e' ≫ j'.hom = (u' ≫ i.inv ≫ m ≫ i'.hom) ≫ i'.inv ≫ e' ≫ j'.hom := by
        rw [hu, Category.id_comp]
    _ = _ := by simp [reassoc_of% h]

/-- **The values of the piece** are the two cells. -/
theorem IsHandleValue.el_eq (h : IsHandleValue hI hι H x γ z z') :
    let S := builtPieces hI hι H cover exists_translate natural
    (S.standardIso hs).inv ≫ S.el (.one γ h.isBelt) ≫ (S.standardIso hs').hom = ofClosed φ z ∧
      (S.standardIso hs').inv ≫ S.el (Piece.one γ h.isBelt).reverse ≫ (S.standardIso hs).hom =
        ofClosed φ z' := by
  intro S
  induction h with
  | genus a l =>
    refine ⟨(S.el_standard (Cell.genus a l)).trans (eq_ofClosed_of_heq
      ((MappingClass.paragraph_heq_dataValue φ _).trans (dataValue_genusPara_heq _ a l).1)), ?_⟩
    obtain ⟨_, _, e, e', -⟩ := genusBelt_spec hI hA hι a l
    refine Eq.trans ?_ ((S.el_standard (Cell.lower a l)).trans (eq_ofClosed_of_heq
      ((MappingClass.paragraph_heq_dataValue φ _).trans (dataValue_genusPara_heq _ a l).2)))
    refine congrArg (fun y => CategoryStruct.comp _ (CategoryStruct.comp y _)) ?_
    refine (S.el_eq_valueVia
      (p := (Piece.one (genusBelt hI hA hι a l) (IsHandleValue.isBelt (hι := hι) (H := H)
        (.genus a l))).reverse)
      (c := Cell.lower a l) ⟨?_, rfl, .some (SameCircle.refl _), .none⟩).trans
      (S.el_eq_valueVia (Piece.IsTranslate.refl _)).symm
    rw [show (Hom.reverse (Cell.cls (builtModel hA) (.genus a l)) :
        standardSurface (builtModel hA) ((a + 1) :: l) ⟶
          standardSurface (builtModel hA) (a :: l)) =
        Cell.cls (builtModel hA) (.lower a l) from
      (congrArg Hom.reverse (e.trans e'.symm)).trans (Hom.reverse_reverse _)]
    exact (Piece.IsTranslate.refl (pieceOf hI hA hι (.lower a l))).comm
  | join a b l =>
    refine ⟨(S.el_standard (Cell.join a b l)).trans (eq_ofClosed_of_heq
      ((MappingClass.paragraph_heq_dataValue φ _).trans (dataValue_joinPara_heq _ a b l).1)), ?_⟩
    obtain ⟨_, _, e, e', -⟩ := joinBelt_spec hI hA a b l
    refine Eq.trans ?_ ((S.el_standard (Cell.split a b l)).trans (eq_ofClosed_of_heq
      ((MappingClass.paragraph_heq_dataValue φ _).trans (dataValue_joinPara_heq _ a b l).2)))
    refine congrArg (fun y => CategoryStruct.comp _ (CategoryStruct.comp y _)) ?_
    refine (S.el_eq_valueVia
      (p := (Piece.one (joinBelt hI hA a b l) (IsHandleValue.isBelt (hι := hι) (H := H)
        (.join a b l))).reverse)
      (c := Cell.split a b l) ⟨?_, rfl, .some (SameCircle.refl _), .none⟩).trans
        (S.el_eq_valueVia (Piece.IsTranslate.refl _)).symm
    rw [show (Hom.reverse (Cell.cls (builtModel hA) (.join a b l)) :
        standardSurface (builtModel hA) ((b + a) :: l) ⟶
          standardSurface (builtModel hA) (a :: b :: l)) =
        Cell.cls (builtModel hA) (.split a b l) from
      (congrArg Hom.reverse (e.trans e'.symm)).trans (Hom.reverse_reverse _)]
    exact (Piece.IsTranslate.refl (pieceOf hI hA hι (.split a b l))).comm
  | @move hs₀ hs hs' hs₁ x γ z z' f hf g hg m m' n n' hx hm hm' hn hn' ih =>
    obtain ⟨_, ht⟩ := hx.isBelt.exists_isTranslate_conj f hf g hg
      (y := Hom.ofDiffeo f hf ≫ x ≫ Hom.ofDiffeo g hg) rfl
    have inv : ∀ {A B : List ℕ} (u : (standardSurface (builtModel hA) A).carrier
        ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface (builtModel hA) B).carrier)
        (hu : (standardSurface (builtModel hA) A).orientation.Preserves
          (standardSurface (builtModel hA) B).orientation u),
        mapValue H u.symm (preserves_symm u hu) ≫ mapValue H u hu = 𝟙 _ ∧
          mapValue H u hu ≫ mapValue H u.symm (preserves_symm u hu) = 𝟙 _ := fun u hu =>
      ⟨(S.mapD_trans u.symm (preserves_symm u hu) u hu).trans (S.mapD_refl _ _ fun y => by simp),
        (S.mapD_trans u hu u.symm (preserves_symm u hu)).trans (S.mapD_refl _ _ fun y => by simp)⟩
    rw [ofClosed_comp, ofClosed_comp, ofClosed_comp, ofClosed_comp, ← hm, ← hn, ← hm', ← hn']
    exact ⟨conj_standardIso (S.standardIso hs) (S.standardIso hs') (S.standardIso hs₀)
        (S.standardIso hs₁) (inv f hf).2
        (S.mapOf_standard _ (diffeoClasses.ofDiffeo f.symm (preserves_symm f hf)))
        (S.mapOf_standard _ (diffeoClasses.ofDiffeo g hg)) ih.1 (S.natural_el _ _ _ _ ht),
      conj_standardIso (S.standardIso hs') (S.standardIso hs) (S.standardIso hs₁)
        (S.standardIso hs₀) (inv g hg).1
        (S.mapOf_standard _ (diffeoClasses.ofDiffeo g hg))
        (S.mapOf_standard _ (diffeoClasses.ofDiffeo f.symm (preserves_symm f hf))) ih.2
        (S.natural_el _ _ _ _ ht.reverse)⟩

end BordismPresentation.StandardPiece

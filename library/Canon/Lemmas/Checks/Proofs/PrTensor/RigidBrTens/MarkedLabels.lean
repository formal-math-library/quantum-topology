/-
Markings of the 1-morphisms of a presented `RigidBrTens` by pointings of their images.
-/
import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.PointedLabels

/-!
# Marked labels

Let a space presented as `RigidBrTens` map to one presented as `BrTens`, carrying labels and their
composites to labels and composites. A marking of a labelled 1-morphism is a valid pointing of its
image that is the image of a pointing of labels. Markings satisfy the marking laws.

* `BraidedDualizability.RigidSpace.IsMarked`: the markings.
* `BraidedDualizability.RigidSpace.markingLaws`: the laws.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*.
-/

noncomputable section

universe u

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.RigidSpace

open Reading LevelOne RigidField

variable {k : Type u} [Field k] {S : SubBrTens k} (hS : S.IsRigidBrTens)
  {A' A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {P' : BrTensPresentation S A'}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {F : A' ⟶ A}
  {h : P'.toBrTensLabels.IsCarried P.toBrTensLabels F}
  (hc : CarriesComposites h)

include hS in
/-- The point of an object, as a 1-morphism of `RigidBrTens`. -/
def subPoint (a : LabelBicat P') : vectObj P' (markedComparison P'.complete) ⟶ a :=
  (⟨algBack (Objects.point a.val.1), (hS.2.1 (X := ⟨_, S.obj_vect⟩) (Y := a.val) _).2
    ((hS.1 _).1 a.val.2)⟩ : S.One ⟨BrTensCat.vect k, S.obj_vect⟩ a.val)

variable {a b c : LabelBicat P'}

variable (h) in
/-- A 2-morphism between images is the image of a pointing of labels. -/
def IsImage (f : a ⟶ b)
    (π : labelPoint (topIndex P b) ⟶ labelPoint (topIndex P a) ≫ (labelFunctor h).map f) : Prop :=
  ∃ π' : subPoint hS b ⟶ subPoint hS a ≫ f,
    (labelFunctor h).map₂ π' ≫ ((labelFunctor h).mapComp (subPoint hS a) f).hom = π

/-- Labelled 2-morphisms of `RigidBrTens` are images of labelled 2-morphisms. -/
theorem exists_labelFunctor_map₂_eq {f g : a ⟶ b} {θ : topHom P f ⟶ topHom P g}
    (hθ : IsTwoIn P (markedComparison P.complete) S θ) :
    ∃ η : f ⟶ g, (labelFunctor h).map₂ η = labelCell P (markedComparison P.complete) θ := by
  obtain ⟨M, e, hM⟩ := hθ
  exact ⟨_, (labelFunctor_map₂_twoMor (f := f) (g := g) h ⟨M.1, hM⟩).trans
    (congrArg (labelCell P _ (i := topIndex P a) (j := topIndex P b)) e)⟩

/-- Images of labelled 2-morphisms are given by 2-morphisms of `RigidBrTens`. -/
theorem exists_isTwoIn_labelCell_eq {f g : a ⟶ b} (η : f ⟶ g) :
    ∃ θ : topHom P f ⟶ topHom P g, IsTwoIn P (markedComparison P.complete) S θ ∧
      labelCell P (markedComparison P.complete) θ = (labelFunctor h).map₂ η := by
  obtain ⟨M, rfl⟩ := exists_twoMor_eq P' η
  exact ⟨_, ⟨_, rfl, M.2⟩, (labelFunctor_map₂_twoMor h M).symm⟩

variable (P) in
/-- The composite of the point of an object with a 1-morphism, with its label in `BrTens`. -/
abbrev pushPoint (f : a ⟶ b) : vectObj P (markedComparison P.complete) ⟶ topIndex P b :=
  topHom P (X := vectObj P' (markedComparison P'.complete)) (subPoint hS a ≫ f)

/-- It is a presented composite. -/
abbrev pointComposite (f : a ⟶ b) : CentralAlg.Composite
    ((oneLabels P).label (markedComparison P.complete)
      (pointLabel P (markedComparison P.complete) (topIndex P a))).1
    ((oneLabels P).label (markedComparison P.complete) (topHom P f)).1
    ((oneLabels P).label (markedComparison P.complete) (pushPoint hS P f)).1 :=
  (oneComposite S ((oneLabels P').label (markedComparison P'.complete) (subPoint hS a))
    ((oneLabels P').label (markedComparison P'.complete) f)).2

/-- Images of pointings of labels, in terms of the natural comparisons of composites. -/
theorem isImage_iff
    {ψ : CompositeIso P (vectObj P (markedComparison P.complete)) (topIndex P a) (topIndex P b)}
    {f : a ⟶ b} (hψ : ∃ α : subPoint hS a ≫ f ≅ subPoint hS a ≫ f, (labelFunctor h).map₂ α.hom ≫
      ((labelFunctor h).mapComp (subPoint hS a) f).hom =
        (ψ.iso ⟨(pointLabel P _ (topIndex P a), topHom P f, pushPoint hS P f),
          pointComposite hS f⟩).hom)
    {π : labelPoint (topIndex P b) ⟶ labelPoint (topIndex P a) ≫ (labelFunctor h).map f} :
    IsImage hS h f π ↔
      ∃ π' : pointLabel P (markedComparison P.complete) (topIndex P b) ⟶
          pushPoint hS P f, IsTwoIn P (markedComparison P.complete) S π' ∧
        labelCell P _ π' ≫ (ψ.iso ⟨(pointLabel P _ (topIndex P a), topHom P f,
          pushPoint hS P f), pointComposite hS f⟩).hom = π := by
  obtain ⟨α, hα⟩ := hψ
  rw [← hα]
  constructor
  · rintro ⟨π', rfl⟩
    obtain ⟨θ, hθ, e⟩ := exists_isTwoIn_labelCell_eq (h := h) (π' ≫ α.inv)
    exact ⟨θ, hθ, (congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (((labelFunctor h).map₂_comp _ _).symm.trans
        (congrArg (labelFunctor h).map₂ (by simp)))))⟩
  · rintro ⟨θ, hθ, rfl⟩
    obtain ⟨η, e⟩ := exists_labelFunctor_map₂_eq (h := h) (f := subPoint hS b)
      (g := subPoint hS a ≫ f) hθ
    exact ⟨η ≫ α.hom, (congrArg (· ≫ _) ((labelFunctor h).map₂_comp _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (· ≫ _) e))⟩

include hS in
/-- The closure laws over `RigidBrTens`. -/
theorem closed : RigidField.Closed P (markedComparison P.complete) S :=
  closed_of_isRigidBrTens (essSurj_markedHom P.complete) hS

variable (h) in
/-- The markings: valid pointings that are images of pointings of labels. -/
def IsMarked (f : a ⟶ b)
    (π : labelPoint (topIndex P b) ⟶ labelPoint (topIndex P a) ≫ (labelFunctor h).map f) : Prop :=
  IsImage hS h f π ∧ IsValid P (markedComparison P.complete) S π

/-- The identity pointing of an identity is a marking. -/
theorem isMarked_id (a : LabelBicat P') : IsMarked hS h (𝟙 a)
    ((ρ_ (labelPoint (topIndex P a))).inv ≫
      labelPoint (topIndex P a) ◁ ((labelFunctor h).mapId a).inv) :=
  ⟨⟨(ρ_ _).inv, (labelFunctor h).map₂_rightUnitor_inv_comp_mapComp_hom _⟩,
    ((closed hS).isValid_rightUnitor ⟨labelFrame P _ S (topIndex P a) a.val.2⟩).comp_iso
      (whiskerLeftIso _ ((labelFunctor h).mapId a).symm)⟩

/-- The composite pointing of a composite is a marking. -/
theorem isMarked_comp {f : a ⟶ b} {g : b ⟶ c}
    {π : labelPoint (topIndex P b) ⟶ labelPoint (topIndex P a) ≫ (labelFunctor h).map f}
    {σ : labelPoint (topIndex P c) ⟶ labelPoint (topIndex P b) ≫ (labelFunctor h).map g}
    (hπ : IsMarked hS h f π) (hσ : IsMarked hS h g σ) : IsMarked hS h (f ≫ g)
      (σ ≫ π ▷ (labelFunctor h).map g ≫ (α_ _ _ _).hom ≫
        labelPoint (topIndex P a) ◁ ((labelFunctor h).mapComp f g).inv) := by
  obtain ⟨⟨π', rfl⟩, hπ⟩ := hπ
  obtain ⟨⟨σ', rfl⟩, hσ⟩ := hσ
  refine ⟨⟨σ' ≫ π' ▷ g ≫ (α_ _ f g).hom,
    (labelFunctor h).map₂_comp_whiskerRight_comp_mapComp_hom π' σ'⟩, ?_⟩
  exact (congrArg (IsValid P (markedComparison P.complete) S) (Category.assoc _ _ _)).mp
    (((closed hS).isValid_comp hσ hπ).comp_iso (α_ _ _ _ ≪≫
      whiskerLeftIso _ ((labelFunctor h).mapComp f g).symm))

/-- A 1-morphism of `BrTens` in `RigidBrTens`. -/
def subHom (C : topIndex P a ⟶ topIndex P b) (hC : IsOneIn P (markedComparison P.complete) S C) :
    a ⟶ b :=
  (⟨C.1, hC⟩ : S.One a.val b.val)

include hc in
/-- Every valid pointing is a marking after an isomorphism. -/
theorem exists_isMarked {g : (labelFunctor h).obj a ⟶ (labelFunctor h).obj b}
    {σ : labelPoint (topIndex P b) ⟶ labelPoint (topIndex P a) ≫ g}
    (hσ : IsValid P (markedComparison P.complete) S σ) :
    ∃ (g' : a ⟶ b) (i : (labelFunctor h).map g' ≅ g),
      IsMarked hS h g' (σ ≫ labelPoint (topIndex P a) ◁ i.inv) := by
  obtain ⟨ψ, hψ⟩ := exists_compositeIso hc (vectObj P' _) a b
  obtain ⟨C, i, hC, hσ'⟩ := exists_presented_of_isValid hS (closed hS) a.val.2 b.val.2 ψ hσ
  obtain ⟨σ₁, h₁, e₁⟩ := hσ' (pushPoint hS P (subHom C hC)) (pointComposite hS (subHom C hC))
  refine ⟨subHom C hC, i, ?_, hσ.comp_iso (whiskerLeftIso _ i.symm)⟩
  exact (isImage_iff hS (f := subHom C hC) (hψ (subPoint hS a) (subHom C hC))).2 ⟨σ₁, h₁, e₁⟩

include hc in
/-- Good 2-morphisms between markings are images. -/
theorem exists_map₂_eq_of_isMarked {f g : a ⟶ b}
    {π : labelPoint (topIndex P b) ⟶ labelPoint (topIndex P a) ≫ (labelFunctor h).map f}
    {σ : labelPoint (topIndex P b) ⟶ labelPoint (topIndex P a) ≫ (labelFunctor h).map g}
    {θ : (labelFunctor h).map f ⟶ (labelFunctor h).map g}
    (hπ : IsMarked hS h f π) (hσ : IsMarked hS h g σ)
    (hθ : IsGood P (markedComparison P.complete) S π σ (labelPoint (topIndex P a) ◁ θ)) :
    ∃ η : f ⟶ g, (labelFunctor h).map₂ η = θ := by
  obtain ⟨ψ, hψ⟩ := exists_compositeIso hc (vectObj P' _) a b
  obtain ⟨π', hπ', e⟩ := (isImage_iff hS (hψ _ _)).1 hπ.1
  obtain ⟨σ', hσ', e'⟩ := (isImage_iff hS (hψ _ _)).1 hσ.1
  obtain ⟨θ', e₁, h₁⟩ := exists_isTwoIn_of_isGood hS (closed hS) a.val.2 b.val.2 ψ f.2 g.2
    (subPoint hS a ≫ f).2 (subPoint hS a ≫ g).2 hπ' hσ' e e' hθ
  obtain ⟨η, e₂⟩ := exists_labelFunctor_map₂_eq (h := h) h₁
  exact ⟨η, e₂.trans e₁⟩

include hc in
/-- **The marking laws.** -/
theorem markingLaws : MarkingLaws P (markedComparison P.complete) S (labelFunctor h)
    (fun a ↦ labelPoint (topIndex P a)) (IsMarked hS h) where
  isPoint a := ⟨labelFrame P _ S (topIndex P a) a.val.2⟩
  valid hπ := hπ.2
  marked_id := isMarked_id hS
  marked_comp := isMarked_comp hS
  lift _ _ hσ := exists_isMarked hS hc hσ
  full := exists_map₂_eq_of_isMarked hS hc

end BraidedDualizability.RigidSpace

end

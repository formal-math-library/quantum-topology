/-
Adjoints and inverses of the 1-morphisms of a presented `RigidBrTens` over `BrTens`.
-/
import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.MarkedLabels
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.AllAdjoints

/-!
# Adjoints of the 1-morphisms of `RigidBrTens`

Let a space presented as `RigidBrTens` map to one presented as `BrTens`, carrying labels and their
composites to labels and composites. The pseudofunctor on labels is faithful on 2-morphisms and
reflects invertible ones. Adjoints of marked 1-morphisms lift along it, so every 1-morphism has
both adjoints, and one that is invertible in `BrTens` is invertible.

* `BraidedDualizability.RigidSpace.exists_adjunctions`: both adjoints.
* `BraidedDualizability.RigidSpace.exists_inverse`: inverses.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*.
-/

noncomputable section

universe u

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.RigidSpace

open Reading LevelOne RigidField FramedPart

variable {k : Type u} [Field k] {S : SubBrTens k} (hS : S.IsRigidBrTens)
  {A' A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {P' : BrTensPresentation S A'}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {F : A' ⟶ A}
  {h : P'.toBrTensLabels.IsCarried P.toBrTensLabels F}
  (hc : CarriesComposites h) {a b : LabelBicat P'}

/-- The comparison of labelled 2-morphisms is injective. -/
theorem labelCell_injective {X Y : LabelBicat P} {f g : X ⟶ Y} {θ θ' : f ⟶ g}
    (e : labelCell P (markedComparison P.complete) θ = labelCell P _ θ') : θ = θ' :=
  (((oneLabels P).transportData (markedComparison P.complete)).map X Y).map_injective e

/-- The comparison of labelled 2-morphisms reflects invertible ones. -/
theorem isIso_of_isIso_labelCell {X Y : LabelBicat P} {f g : X ⟶ Y} {θ : f ⟶ g}
    (e : IsIso (labelCell P (markedComparison P.complete) θ)) : IsIso θ :=
  have : IsIso ((((oneLabels P).transportData (markedComparison P.complete)).map X Y).map θ) := e
  isIso_of_reflects_iso θ (((oneLabels P).transportData (markedComparison P.complete)).map X Y)

/-- The comparison of labelled 2-morphisms carries inverses to inverses. -/
theorem labelCell_comp_inv {X Y : LabelBicat P} {f g : X ⟶ Y} (θ : f ⟶ g) [IsIso θ] :
    labelCell P (markedComparison P.complete) θ ≫ labelCell P _ (inv θ) = 𝟙 _ ∧
      labelCell P (markedComparison P.complete) (inv θ) ≫ labelCell P _ θ = 𝟙 _ := by
  let H := ((oneLabels P).transportData (markedComparison P.complete)).map X Y
  exact ⟨(H.map_comp _ _).symm.trans ((congrArg H.map (IsIso.hom_inv_id θ)).trans (H.map_id f)),
    (H.map_comp _ _).symm.trans ((congrArg H.map (IsIso.inv_hom_id θ)).trans (H.map_id g))⟩

variable (h) in
include hS in
/-- The functor on labels is faithful on 2-morphisms. -/
theorem faithful_labelFunctor (a b : LabelBicat P') :
    ((labelFunctor h).mapFunctor a b).Faithful where
  map_injective {f g η θ} e := by
    obtain ⟨M, rfl⟩ := exists_twoMor_eq P' η
    obtain ⟨N, rfl⟩ := exists_twoMor_eq P' θ
    have e' := labelCell_injective
      ((labelFunctor_map₂_twoMor h M).symm.trans (e.trans (labelFunctor_map₂_twoMor h N)))
    obtain ⟨i⟩ := exists_equivalence_of_twoClass_eq P
      (congrArg ((oneLabels P).cellHom (markedComparison P.complete)) e')
    exact congrArg ((oneLabels P').cell _)
      (Objects.twoClass_eq_of_isEquivalentTwo P' ⟨i, hS.2.2.2 _, hS.2.2.2 _⟩)

include hS in
/-- The functor on labels reflects invertible 2-morphisms. -/
theorem isIso_of_isIso_map₂ {f g : a ⟶ b} (η : f ⟶ g) (hη : IsIso ((labelFunctor h).map₂ η)) :
    IsIso η := by
  have := faithful_labelFunctor hS h a b
  obtain ⟨θ, hθ, e⟩ := exists_isTwoIn_labelCell_eq (h := h) η
  have := isIso_of_isIso_labelCell (e ▸ hη)
  obtain ⟨η', h'⟩ := exists_labelFunctor_map₂_eq (h := h) (hθ.inv hS)
  let G := (labelFunctor h).mapFunctor a b
  have hG : G.map η ≫ G.map η' = 𝟙 _ ∧ G.map η' ≫ G.map η = 𝟙 _ := by
    have := labelCell_comp_inv θ
    rwa [e, ← h'] at this
  exact ⟨η', G.map_injective ((G.map_comp _ _).trans (hG.1.trans (G.map_id f).symm)),
    G.map_injective ((G.map_comp _ _).trans (hG.2.trans (G.map_id g).symm))⟩

include hc in
/-- Every labelled 1-morphism has a marking. -/
theorem exists_isMarked_self (f : a ⟶ b) : ∃ π, IsMarked hS h f π := by
  obtain ⟨ψ, hψ⟩ := exists_compositeIso hc (vectObj P' _) a b
  obtain ⟨φ, hφ⟩ := exists_hasRightGenerator_pointLabel P (pushPoint hS P f)
  have hE : IsOneIn P (markedComparison P.complete) S (pushPoint hS P f) := (subPoint hS a ≫ f).2
  let i := ψ.iso
    ⟨(pointLabel P _ (topIndex P a), topHom P f, pushPoint hS P f), pointComposite hS f⟩
  refine ⟨labelCell P _ φ ≫ i.hom, (isImage_iff hS (hψ (subPoint hS a) f)).2
    ⟨φ, isTwoIn_of_hasRightGenerator hS (point_isOneIn hS (topIndex P b) b.val.2) hE hφ, rfl⟩,
    labelFrame P _ S (topIndex P b) b.val.2, ⟨⟨pushPoint hS P f, hE, φ, hφ, ρ_ _ ≪≫ i, ?_⟩⟩⟩
  exact rightUnitor_inv_comp_whiskerRight_comp _ _

include hS hc

/-- **The labelled 1-morphisms of `RigidBrTens` have both adjoints.** -/
theorem exists_adjunctions (f : a ⟶ b) : (∃ g, Nonempty (f ⊣ g)) ∧ ∃ g, Nonempty (g ⊣ f) := by
  have := faithful_labelFunctor hS h a b
  have := faithful_labelFunctor hS h b a
  obtain ⟨π, hπ⟩ := exists_isMarked_self hS hc f
  obtain ⟨hr, hl⟩ := exists_adjunctions_levelHomotopyBicat P ((labelFunctor h).map f)
  obtain ⟨g, hg⟩ := (markingLaws hS hc).exists_liftsAdjunction_right (essSurj_markedHom P.complete)
    (CarrierClosed.of_rigid hS) (closed hS) hπ hr
  obtain ⟨g', hg'⟩ := (markingLaws hS hc).exists_liftsAdjunction_left (essSurj_markedHom P.complete)
    (CarrierClosed.of_rigid hS) (closed hS) hπ hl
  exact ⟨⟨g, hg.nonempty_adjunction _⟩, g', hg'.nonempty_adjunction _⟩

/-- A labelled 1-morphism that is invertible in `BrTens` is invertible. -/
theorem exists_inverse (f : a ⟶ b) (hf : ∃ g : topIndex P b ⟶ topIndex P a,
      Nonempty (topHom P f ≫ g ≅ 𝟙 _) ∧ Nonempty (g ≫ topHom P f ≅ 𝟙 _)) :
    ∃ g : b ⟶ a, Nonempty (f ≫ g ≅ 𝟙 a) ∧ Nonempty (g ≫ f ≅ 𝟙 b) := by
  obtain ⟨g₀, ⟨u⟩, ⟨v⟩⟩ := hf
  obtain ⟨⟨g, ⟨adj⟩⟩, -⟩ := exists_adjunctions hS hc f
  let G := labelFunctor h
  let Q := ((oneLabels P).transportData (markedComparison P.complete)).pseudofunctor
  have hG := (G.mapAdjunction adj).isIso_unit_counit
    ((Q.mapId _).symm ≪≫ Q.map₂Iso u.symm ≪≫ Q.mapComp (topHom P f) g₀)
    ((Q.mapComp g₀ (topHom P f)).symm ≪≫ Q.map₂Iso v ≪≫ Q.mapId _)
  obtain ⟨h₁, h₂⟩ := G.isIso_map₂_of_mapAdjunction adj hG.1 hG.2
  have := isIso_of_isIso_map₂ hS adj.unit h₁
  have := isIso_of_isIso_map₂ hS adj.counit h₂
  exact ⟨g, ⟨(asIso adj.unit).symm⟩, ⟨asIso adj.counit⟩⟩

end BraidedDualizability.RigidSpace

end

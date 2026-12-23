/-
Adjunctions whose units are cut to exact inclusions of identities.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.ImageSplit
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.RetractReadings
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.SectionInPart
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.UnitCorner

/-!
# Cut units

An adjunction has a cut unit when some 2-morphism of its left adjoint that reads the class of a
retract of an identity cuts the unit to a 2-morphism with a left inverse, the composite the other
way reading such a class too.
This is the property behind unit corners, for arbitrary 1-morphisms in place of readings. It
passes to images under maps, holds along a pair span when it holds at both legs, and is kept by
composition with an equivalence.

* `HigherFusion.CutsUnit`: the property.
* `HigherFusion.CutsUnit.image`, `HigherFusion.CutsUnit.of_legs`: maps and pair spans.
* `HigherFusion.CutsUnit.comp_right`: composition with an equivalence.
* `HigherFusion.CutsUnit.exists_hasUnitCorner`: unit corners of arrows.
-/

universe v w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading
open FusionFieldTheory.Extension FusionFieldTheory.Dualizable CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace HigherFusion

section Named

variable {L : Type u₁} [Bicategory.{w₁, v₁} L] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (F : Pseudofunctor L D) {a b : L} {a₀ b₀ : D} (ha : F.obj a = a₀) (hb : F.obj b = b₀)
  {f : a ⟶ b} {g : b ⟶ a}

/-- The unit of the image of an adjunction, cut by the image of a 2-morphism. -/
theorem homImageAdjunction_unit_whiskerRight (adj : Bicategory.Adjunction f g) (E : f ⟶ f) :
    (homImageAdjunction F ha hb adj).unit ≫ (homImage F ha hb).map E ▷ (homImage F hb ha).obj g =
      (homImageId F ha).inv ≫ (homImage F ha ha).map (adj.unit ≫ E ▷ g) ≫
        (homImageComp F ha hb ha f g).hom := by
  subst ha hb
  change (F.mapAdjunction adj).unit ≫ F.map₂ E ▷ F.map g =
    (F.mapId a).inv ≫ F.map₂ (adj.unit ≫ E ▷ g) ≫ (F.mapComp f g).hom
  simp [Pseudofunctor.mapAdjunction_unit, F.map₂_whisker_right]

end Named

variable {n : ℕ}

section Cells

variable {X : NUpleSimplicialSpace.{v} (n + 3)} (hX : IsCompleteNFoldSegal X) {x y : X.Obj}

/-- A reading of a retract of the identity of the left adjoint cuts the unit to an exact inclusion
of the identity. -/
def CutsUnit {F : markedObj (n := n + 1) hX x ⟶ markedObj (n := n + 1) hX y}
    {G : markedObj (n := n + 1) hX y ⟶ markedObj (n := n + 1) hX x}
    (adj : Bicategory.Adjunction F G) : Prop :=
  ∃ E : F ⟶ F, ReadsIdRetract hX E ∧ ∃ ρ : F ≫ G ⟶ 𝟙 _,
    (adj.unit ≫ E ▷ G) ≫ ρ = 𝟙 _ ∧ ReadsIdRetract hX (ρ ≫ adj.unit ≫ E ▷ G)

variable {hX} {F F' : markedObj (n := n + 1) hX x ⟶ markedObj (n := n + 1) hX y} {P : F ⟶ F}

/-- An identity reads the class of the identity. -/
theorem readsIdRetract_id : ReadsIdRetract hX (𝟙 F) := by
  obtain ⟨p, ⟨i⟩⟩ := exists_arrowHom_iso hX F
  exact ⟨p, i, 𝟙 _, isIdRetractClass_id p, by simp⟩

/-- An invertible unit is cut by the identity. -/
theorem cutsUnit_of_isIso {G : markedObj (n := n + 1) hX y ⟶ markedObj (n := n + 1) hX x}
    (adj : Bicategory.Adjunction F G) [IsIso adj.unit] : CutsUnit hX adj :=
  ⟨𝟙 F, readsIdRetract_id, inv adj.unit, by simp, by simpa using readsIdRetract_id⟩

/-- A class read by a reading of a retract of an identity is the class of such a retract. -/
theorem ReadsIdRetract.isIdRetractClass_of_eq (h : ReadsIdRetract hX P) {q : (X.homSpace x y).Obj}
    {ψ : hoCat.mk q ⟶ hoCat.mk q} (j : F ≅ (arrowHom hX x y).obj (hoCat.mk q))
    (e : P = j.hom ≫ (arrowHom hX x y).map ψ ≫ j.inv) : IsIdRetractClass ψ := by
  obtain ⟨p, i, φ, hφ, rfl⟩ := h
  have hψ : ψ = ((arrowHom hX x y).preimageIso (i.symm ≪≫ j)).inv ≫ φ ≫
      ((arrowHom hX x y).preimageIso (i.symm ≪≫ j)).hom := by
    refine (arrowHom hX x y).map_injective ((cancel_epi j.hom).1 ((cancel_mono j.inv).1 ?_))
    simpa using e.symm
  exact hψ ▸ hφ.conj (isCompleteNFoldSegal_homSpace hX x y) _

/-- At any arrow such a reading reads the class of a retract of the identity. -/
theorem ReadsIdRetract.isIdRetractClass (h : ReadsIdRetract hX P) {q : (X.homSpace x y).Obj}
    (j : F ≅ (arrowHom hX x y).obj (hoCat.mk q)) :
    IsIdRetractClass ((arrowHom hX x y).preimage (j.inv ≫ P ≫ j.hom)) :=
  h.isIdRetractClass_of_eq j (by simp)

/-- **Composition with an equivalence keeps cut units.** -/
theorem CutsUnit.comp_right {G : markedObj (n := n + 1) hX y ⟶ markedObj (n := n + 1) hX x}
    {adj : Bicategory.Adjunction F G} (h : CutsUnit hX adj) {z : X.Obj}
    {H : markedObj (n := n + 1) hX y ⟶ markedObj (n := n + 1) hX z}
    {H' : markedObj (n := n + 1) hX z ⟶ markedObj (n := n + 1) hX y}
    (adj' : Bicategory.Adjunction H H') [IsIso adj'.unit] : CutsUnit hX (adj.comp adj') := by
  obtain ⟨E, hE, ρ, h₁, h₂⟩ := h
  let J : F ≫ G ≅ (F ≫ H) ≫ H' ≫ G :=
    Bicategory.whiskerLeftIso F ((λ_ G).symm ≪≫ Bicategory.whiskerRightIso (asIso adj'.unit) G ≪≫
      α_ H H' G) ≪≫ (α_ F H (H' ≫ G)).symm
  have hJ : E ▷ G ≫ J.hom = J.hom ≫ (E ▷ H) ▷ (H' ≫ G) := by
    simp only [J, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Iso.symm_hom]
    rw [← Category.assoc, ← Bicategory.whisker_exchange, Category.assoc,
      Bicategory.associator_inv_naturality_left, ← Category.assoc]
  have hu : (adj.comp adj').unit = adj.unit ≫ J.hom := by
    simp [J, bicategoricalComp]
  have e : (adj.comp adj').unit ≫ (E ▷ H) ▷ (H' ≫ G) = (adj.unit ≫ E ▷ G) ≫ J.hom := by
    rw [hu, Category.assoc, Category.assoc, hJ]
  refine ⟨E ▷ H, hE.whiskerRight H, J.inv ≫ ρ, ?_, ?_⟩
  · rw [e, Category.assoc, Iso.hom_inv_id_assoc, h₁]
  · rw [e]
    simpa only [Category.assoc, Iso.symm_hom, Iso.symm_inv] using h₂.conj J.symm

/-- **Unit corners from cut units**, for arrows between which all 2-morphisms have partners. -/
theorem CutsUnit.exists_hasUnitCorner
    {G : markedObj (n := n + 1) hX y ⟶ markedObj (n := n + 1) hX x}
    {adj : Bicategory.Adjunction F G} (h : CutsUnit hX adj)
    (hpartner : ∀ {a b : X.Obj} {K K' : markedObj (n := n + 1) hX a ⟶ markedObj (n := n + 1) hX b}
      (θ : K ⟶ K'), HasPartner hX θ) :
    ∃ a : (X.homSpace x y).Obj, HasUnitCorner hX a := by
  obtain ⟨E, hE, ρ, h₁, h₂⟩ := h
  obtain ⟨a, ⟨i⟩⟩ := exists_arrowHom_iso hX F
  obtain ⟨a', ⟨i'⟩⟩ := exists_arrowHom_iso hX G
  obtain ⟨c, ⟨j⟩⟩ := exists_arrowHom_iso hX
    ((arrowHom hX x y).obj (hoCat.mk a) ≫ (arrowHom hX y x).obj (hoCat.mk a'))
  obtain ⟨k⟩ := nonempty_iso_id_markedHom_idHom (n := n + 1) hX x
  let K : F ≫ G ≅ (arrowHom hX x x).obj (hoCat.mk c) :=
    Bicategory.whiskerRightIso i G ≪≫ Bicategory.whiskerLeftIso _ i' ≪≫ j
  let θ := adj.unit ≫ E ▷ G
  have e : (arrowHom hX x x).preimage (K.inv ≫ ρ ≫ k.inv) ≫
        (arrowHom hX x x).preimage (k.hom ≫ θ ≫ K.hom) =
      (arrowHom hX x x).preimage (K.inv ≫ (ρ ≫ θ) ≫ K.hom) :=
    (arrowHom hX x x).map_injective (by simp)
  refine ⟨a, a', (adj.ofIsoLeft i).ofIsoRight i', hpartner _, hpartner _,
    (arrowHom hX x y).preimage (i.inv ≫ E ≫ i.hom), hE.isIdRetractClass i, c, j, k.symm,
    (arrowHom hX x x).preimage (k.hom ≫ θ ≫ K.hom),
    (arrowHom hX x x).preimage (K.inv ≫ ρ ≫ k.inv), ?_, ?_, ?_⟩
  · simp [θ, K, Bicategory.Adjunction.ofIsoLeft, Bicategory.Adjunction.ofIsoRight,
      Bicategory.whisker_exchange_assoc]
  · exact (arrowHom hX x x).map_injective (by simp [θ, reassoc_of% h₁])
  · rw [e]
    exact h₂.isIdRetractClass K

end Cells

/-- All 2-morphisms have partners when the arrows between arrows have adjoints. -/
theorem hasPartner_of_admitsAdjointCells {X : NUpleSimplicialSpace.{0} (n + 3)}
    (hX : IsCompleteNFoldSegal X) (h : ∀ a b, AdmitsAdjointCells ((X.homSpace a b).cells 1))
    {a b : X.Obj} {F G : markedObj (n := n + 1) hX a ⟶ markedObj (n := n + 1) hX b} (θ : F ⟶ G) :
    HasPartner hX θ := by
  obtain ⟨p, ⟨i⟩⟩ := exists_arrowHom_iso hX F
  obtain ⟨q, ⟨j⟩⟩ := exists_arrowHom_iso hX G
  obtain ⟨ψ, hψ⟩ := exists_isAdjointPair_of_admitsAdjointCells
    (isCompleteNFoldSegal_homSpace hX a b) (h a b)
    ((arrowHom hX a b).preimage (i.inv ≫ θ ≫ j.hom))
  exact ⟨p, q, i, j, _, ψ, by simp, hψ⟩

section Maps

variable {X Y : NUpleSimplicialSpace.{v} (n + 3)} {hX : IsCompleteNFoldSegal X}
  (hY : IsCompleteNFoldSegal Y) (γ : X ⟶ Y) {x y : X.Obj}
  {F : markedObj (n := n + 1) hX x ⟶ markedObj (n := n + 1) hX y}

/-- Images of readings of retracts of identities are such readings. -/
theorem ReadsIdRetract.image {P : F ⟶ F} (h : ReadsIdRetract hX P) :
    ReadsIdRetract hY ((arrowImage (n := n + 1) hX hY γ x y).map P) := by
  obtain ⟨p, i, φ, hφ, rfl⟩ := h
  obtain ⟨e⟩ := nonempty_image_arrowHom_iso (hX := hX) hY γ x y
  exact ⟨_, (arrowImage (n := n + 1) hX hY γ x y).mapIso i ≪≫ e.app (hoCat.mk p),
    (hoCat.map (homSpaceMap γ x y)).map φ, keepsIdRetracts_map _ _ φ hφ,
    map_conj_of_square e i i φ⟩

variable {G : markedObj (n := n + 1) hX y ⟶ markedObj (n := n + 1) hX x}

/-- The image of an adjunction, between the marks of the images. -/
abbrev imageAdjunction (adj : Bicategory.Adjunction F G) :
    Bicategory.Adjunction ((arrowImage (n := n + 1) hX hY γ x y).obj F)
      ((arrowImage (n := n + 1) hX hY γ y x).obj G) :=
  homImageAdjunction (cellsPseudofunctor hX.1.1 hY.1.1 γ) (obj_markedObj (n := n + 1) hX hY γ x)
    (obj_markedObj (n := n + 1) hX hY γ y) adj

/-- **Cut units go to cut units.** -/
theorem CutsUnit.image {adj : Bicategory.Adjunction F G} (h : CutsUnit hX adj) :
    CutsUnit hY (imageAdjunction hY γ adj) := by
  obtain ⟨E, hE, ρ, h₁, h₂⟩ := h
  let Φ := cellsPseudofunctor hX.1.1 hY.1.1 γ
  let hx := obj_markedObj (n := n + 1) hX hY γ x
  let hy := obj_markedObj (n := n + 1) hX hY γ y
  let I := homImage Φ hx hx
  have e := homImageAdjunction_unit_whiskerRight Φ hx hy adj E
  refine ⟨_, hE.image hY γ,
    (homImageComp Φ hx hy hx F G).inv ≫ I.map ρ ≫ (homImageId Φ hx).hom, ?_, ?_⟩
  · have hI : I.map (adj.unit ≫ E ▷ G) ≫ I.map ρ = 𝟙 _ := by rw [← I.map_comp, h₁, I.map_id]
    rw [e]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% hI, Iso.inv_hom_id]
  · rw [e]
    simpa [I] using (h₂.image hY γ).conj (homImageComp Φ hx hy hx F G).symm

end Maps

section Pairs

variable {P A B : NUpleSimplicialSpace.{v} (n + 3)} {α : P ⟶ A} {β : P ⟶ B}
  (h : IsPairSpan α β) (hP : IsCompleteNFoldSegal P) {t t' : P.Obj}

/-- Along a pair span 2-morphisms are the pairs of their images. -/
theorem bijective_arrowImage_pair
    (F G : markedObj (n := n + 1) hP t ⟶ markedObj (n := n + 1) hP t') :
    Function.Bijective fun θ : F ⟶ G =>
      ((arrowImage (n := n + 1) hP h.fst_complete α t t').map θ,
        (arrowImage (n := n + 1) hP h.snd_complete β t t').map θ) := by
  obtain ⟨p, ⟨i⟩⟩ := exists_arrowHom_iso hP F
  obtain ⟨q, ⟨j⟩⟩ := exists_arrowHom_iso hP G
  obtain ⟨e⟩ := nonempty_image_arrowHom_iso (hX := hP) h.fst_complete α t t'
  obtain ⟨e'⟩ := nonempty_image_arrowHom_iso (hX := hP) h.snd_complete β t t'
  have := (h.homSpace t t').isEquivalence
  let Eα := (((arrowImage (n := n + 1) hP h.fst_complete α t t').mapIso i ≪≫
      e.app (hoCat.mk p)).homCongr ((arrowImage (n := n + 1) hP h.fst_complete α t t').mapIso j ≪≫
      e.app (hoCat.mk q))).trans (Functor.FullyFaithful.ofFullyFaithful
        (arrowHom h.fst_complete (objMap α t) (objMap α t'))).homEquiv.symm
  let Eβ := (((arrowImage (n := n + 1) hP h.snd_complete β t t').mapIso i ≪≫
      e'.app (hoCat.mk p)).homCongr ((arrowImage (n := n + 1) hP h.snd_complete β t t').mapIso j ≪≫
      e'.app (hoCat.mk q))).trans (Functor.FullyFaithful.ofFullyFaithful
        (arrowHom h.snd_complete (objMap β t) (objMap β t'))).homEquiv.symm
  let Ψ := Functor.prod' (hoCat.map (homSpaceMap α t t')) (hoCat.map (homSpaceMap β t t'))
  let EP := ((i.homCongr j).trans
    (Functor.FullyFaithful.ofFullyFaithful (arrowHom hP t t')).homEquiv.symm).trans
      (Functor.FullyFaithful.ofFullyFaithful Ψ).homEquiv
  refine (Equiv.prodCongr Eα Eβ).bijective.of_comp_iff' _ |>.1 ?_
  refine (congrArg Function.Bijective (funext fun θ => ?_)).mpr EP.bijective
  obtain ⟨φ, rfl⟩ : ∃ φ, i.hom ≫ (arrowHom hP t t').map φ ≫ j.inv = θ :=
    ⟨(arrowHom hP t t').preimage (i.inv ≫ θ ≫ j.hom), by simp⟩
  refine Prod.ext ((arrowHom h.fst_complete _ _).map_injective ?_)
    ((arrowHom h.snd_complete _ _).map_injective ?_)
  · simp [Eα, EP, Ψ, map_conj_of_square e i j φ]
    rfl
  · simp [Eβ, EP, Ψ, map_conj_of_square e' i j φ]
    rfl

/-- Along a pair span a 2-morphism reads the class of a retract of an identity when both its
images do. -/
theorem ReadsIdRetract.of_legs {F : markedObj (n := n + 1) hP t ⟶ markedObj (n := n + 1) hP t'}
    {Q : F ⟶ F}
    (h₁ : ReadsIdRetract h.fst_complete ((arrowImage (n := n + 1) hP h.fst_complete α t t').map Q))
    (h₂ : ReadsIdRetract h.snd_complete
      ((arrowImage (n := n + 1) hP h.snd_complete β t t').map Q)) :
    ReadsIdRetract hP Q := by
  obtain ⟨p, ⟨i⟩⟩ := exists_arrowHom_iso hP F
  obtain ⟨e⟩ := nonempty_image_arrowHom_iso (hX := hP) h.fst_complete α t t'
  obtain ⟨e'⟩ := nonempty_image_arrowHom_iso (hX := hP) h.snd_complete β t t'
  let φ := (arrowHom hP t t').preimage (i.inv ≫ Q ≫ i.hom)
  have hQ : Q = i.hom ≫ (arrowHom hP t t').map φ ≫ i.inv := by simp [φ]
  refine ⟨p, i, φ, isIdRetractClass_of_legs (h.homSpace t t')
    (h₁.isIdRetractClass_of_eq
      ((arrowImage (n := n + 1) hP h.fst_complete α t t').mapIso i ≪≫ e.app (hoCat.mk p)) ?_)
    (h₂.isIdRetractClass_of_eq
      ((arrowImage (n := n + 1) hP h.snd_complete β t t').mapIso i ≪≫ e'.app (hoCat.mk p)) ?_), hQ⟩
  · rw [hQ]
    exact map_conj_of_square e i i φ
  · rw [hQ]
    exact map_conj_of_square e' i i φ

/-- **Along a pair span a unit is cut when it is at both legs.** -/
theorem CutsUnit.of_legs {F : markedObj (n := n + 1) hP t ⟶ markedObj (n := n + 1) hP t'}
    {G : markedObj (n := n + 1) hP t' ⟶ markedObj (n := n + 1) hP t}
    {adj : Bicategory.Adjunction F G}
    (h₁ : CutsUnit h.fst_complete (imageAdjunction h.fst_complete α adj))
    (h₂ : CutsUnit h.snd_complete (imageAdjunction h.snd_complete β adj)) : CutsUnit hP adj := by
  obtain ⟨Eα, hEα, ρα, hρα, hrα⟩ := h₁
  obtain ⟨Eβ, hEβ, ρβ, hρβ, hrβ⟩ := h₂
  obtain ⟨E, hE⟩ := (bijective_arrowImage_pair h hP F F).2 (Eα, Eβ)
  obtain ⟨hE₁, hE₂⟩ := Prod.ext_iff.1 hE
  let Φα := cellsPseudofunctor hP.1.1 h.fst_complete.1.1 α
  let Φβ := cellsPseudofunctor hP.1.1 h.snd_complete.1.1 β
  let hα := obj_markedObj (n := n + 1) hP h.fst_complete α t
  let hα' := obj_markedObj (n := n + 1) hP h.fst_complete α t'
  let hβ := obj_markedObj (n := n + 1) hP h.snd_complete β t
  let hβ' := obj_markedObj (n := n + 1) hP h.snd_complete β t'
  obtain ⟨ρ, hρ⟩ := (bijective_arrowImage_pair h hP (F ≫ G) (𝟙 _)).2
    ((homImageComp Φα hα hα' hα F G).hom ≫ ρα ≫ (homImageId Φα hα).inv,
      (homImageComp Φβ hβ hβ' hβ F G).hom ≫ ρβ ≫ (homImageId Φβ hβ).inv)
  obtain ⟨hρ₁, hρ₂⟩ := Prod.ext_iff.1 hρ
  simp only [arrowImage] at hE₁ hE₂ hρ₁ hρ₂
  have eα := homImageAdjunction_unit_whiskerRight Φα hα hα' adj E
  have eβ := homImageAdjunction_unit_whiskerRight Φβ hβ hβ' adj E
  rw [hE₁] at eα
  rw [hE₂] at eβ
  refine ⟨E, ReadsIdRetract.of_legs h hP (hE₁ ▸ hEα) (hE₂ ▸ hEβ), ρ, ?_,
    ReadsIdRetract.of_legs h hP ?_ ?_⟩
  · refine (bijective_arrowImage_pair h hP (𝟙 _) (𝟙 _)).1 (Prod.ext ?_ ?_)
    all_goals dsimp only [arrowImage]
    · simp only [Functor.map_comp, CategoryTheory.Functor.map_id, hρ₁]
      rw [eα] at hρα
      simpa using
        congrArg (fun z => (homImageId Φα hα).hom ≫ z ≫ (homImageId Φα hα).inv) hρα
    · simp only [Functor.map_comp, CategoryTheory.Functor.map_id, hρ₂]
      rw [eβ] at hρβ
      simpa using
        congrArg (fun z => (homImageId Φβ hβ).hom ≫ z ≫ (homImageId Φβ hβ).inv) hρβ
  · rw [eα] at hrα
    simpa [Functor.map_comp, hρ₁] using hrα.conj (homImageComp Φα hα hα' hα F G)
  · rw [eβ] at hrβ
    simpa [Functor.map_comp, hρ₂] using hrβ.conj (homImageComp Φβ hβ hβ' hβ F G)

end Pairs

end HigherFusion

end

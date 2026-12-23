import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.MixedMaps

/-!
# Mixed maps with a condition on a chosen part

A set of components of the mixed maps out of a subcomplex cuts good components out of the mixed
maps out of every larger one. Inclusions along which restriction of good maps is a trivial
fibration compose, cancel among nested subcomplexes and are stable under unions, so horns reduce
to spines and triangles.

## Main definitions

* `HigherFusion.PlainRestricts`, `HigherFusion.GoodRestricts`
-/

open Canon Canon.SimplicialSpace
open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open SSet.Subcomplex (homOfLE)

namespace HigherFusion

/-- The map of unions of components given by a map taking the chosen components to chosen ones. -/
def componentsRestrict {X Y : SSet.{0}} (r : X ⟶ Y) {T : Set (SSet.π₀ X)} {S : Set (SSet.π₀ Y)}
    (h : T ⊆ SSet.mapπ₀ r ⁻¹' S) :
    (componentsSubcomplex X T : SSet.{0}) ⟶ (componentsSubcomplex Y S : SSet.{0}) :=
  componentsLift S ((componentsSubcomplex X T).ι ≫ r) fun x ↦ by
    rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
    exact h (π₀_mk_mem_of_componentsSubcomplex T x)

@[reassoc (attr := simp)]
theorem componentsRestrict_ι {X Y : SSet.{0}} (r : X ⟶ Y) {T : Set (SSet.π₀ X)}
    {S : Set (SSet.π₀ Y)} (h : T ⊆ SSet.mapπ₀ r ⁻¹' S) :
    componentsRestrict r h ≫ (componentsSubcomplex Y S).ι = (componentsSubcomplex X T).ι ≫ r :=
  componentsLift_ι _ _ _

/-- The components over chosen ones are the base change of the chosen ones. -/
theorem isPullback_componentsRestrict {X Y : SSet.{0}} (r : X ⟶ Y) {T : Set (SSet.π₀ X)}
    {S : Set (SSet.π₀ Y)} (h : T = SSet.mapπ₀ r ⁻¹' S) :
    IsPullback (componentsRestrict r h.le) (componentsSubcomplex X T).ι
      (componentsSubcomplex Y S).ι r := by
  refine ⟨⟨componentsRestrict_ι r h.le⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦
    componentsLift T s.snd fun z ↦ ?_) (fun s ↦ ?_) (fun s ↦ componentsLift_ι _ _ _)
    (fun s m _ hm ↦ ?_)⟩⟩
  · rw [h, Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← s.condition]
    exact π₀_mk_mem_of_componentsSubcomplex S _
  · rw [← cancel_mono (componentsSubcomplex Y S).ι, Category.assoc, componentsRestrict_ι,
      componentsLift_ι_assoc, s.condition]
  · rw [← cancel_mono (componentsSubcomplex X T).ι, hm, componentsLift_ι]

variable {C₀ C₁ : SimplicialSpace.{0}} (F : C₀ ⟶ C₁) {K : SSet.{0}} (L : K.Subcomplex)

/-- Restriction of mixed maps along the inclusion is a trivial fibration. -/
def PlainRestricts (A B : K.Subcomplex) : Prop :=
  ∃ h : A ≤ B, (MorphismProperty.monomorphisms SSet.{0}).rlp (mixedRestrict F L h)

variable {A B C G : K.Subcomplex} {S : Set (SSet.π₀ (mixedMaps F L G))}

variable (S) in
/-- The classes of mixed maps with chosen restriction. -/
abbrev goodClasses (h : G ≤ A) : Set (SSet.π₀ (mixedMaps F L A)) :=
  SSet.mapπ₀ (mixedRestrict F L h) ⁻¹' S

variable (S) in
/-- The mixed maps with chosen restriction. -/
noncomputable abbrev goodMaps (h : G ≤ A) : SSet.{0} :=
  componentsSubcomplex (mixedMaps F L A) (goodClasses F L S h)

theorem goodClasses_eq (hG : G ≤ A) (h : A ≤ B) :
    goodClasses F L S (hG.trans h) =
      SSet.mapπ₀ (mixedRestrict F L h) ⁻¹' goodClasses F L S hG := by
  ext x
  rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, ← SSet.mapπ₀_comp_apply,
    mixedRestrict_comp]

variable (S) in
/-- Restriction of the mixed maps with chosen restriction. -/
noncomputable def goodRestrict (hG : G ≤ A) (h : A ≤ B) :
    goodMaps F L S (hG.trans h) ⟶ goodMaps F L S hG :=
  componentsRestrict (mixedRestrict F L h) (goodClasses_eq F L hG h).le

@[reassoc (attr := simp)]
theorem goodRestrict_ι (hG : G ≤ A) (h : A ≤ B) :
    goodRestrict F L S hG h ≫ (componentsSubcomplex _ (goodClasses F L S hG)).ι =
      (componentsSubcomplex _ (goodClasses F L S (hG.trans h))).ι ≫ mixedRestrict F L h :=
  componentsRestrict_ι _ _

theorem isPullback_goodRestrict (hG : G ≤ A) (h : A ≤ B) :
    IsPullback (goodRestrict F L S hG h) (componentsSubcomplex _ _).ι
      (componentsSubcomplex _ (goodClasses F L S hG)).ι (mixedRestrict F L h) :=
  isPullback_componentsRestrict _ (goodClasses_eq F L hG h)

theorem goodRestrict_comp (hG : G ≤ A) (h : A ≤ B) (h' : B ≤ C) :
    goodRestrict F L S (hG.trans h) h' ≫ goodRestrict F L S hG h =
      goodRestrict F L S hG (h.trans h') := by
  rw [← cancel_mono (componentsSubcomplex _ (goodClasses F L S hG)).ι]
  simp

variable (S) in
/-- Restriction of good mixed maps along the inclusion is a trivial fibration. -/
def GoodRestricts (A B : K.Subcomplex) : Prop :=
  ∃ (hG : G ≤ A) (h : A ≤ B),
    (MorphismProperty.monomorphisms SSet.{0}).rlp (goodRestrict F L S hG h)

variable {F L}

/-- Restriction of mixed maps is trivial when restriction of the lift and of the map from the
union with the left part are. -/
theorem PlainRestricts.of_parts (h : A ≤ B)
    (h₀ : C₀.restrictionEquivalences (homOfLE (inf_le_inf_left L h)))
    (h₁ : C₁.restrictionEquivalences (homOfLE (sup_le h (inf_le_right : L ⊓ B ≤ B)))) :
    PlainRestricts F L A B :=
  ⟨h, rlp_mixedRestrict F L h h₀ h₁⟩

/-- An equality of subcomplexes restricts trivially. -/
theorem restrictionEquivalences_of_eq (X : SimplicialSpace.{0}) (h : A ≤ B) (e : A = B) :
    X.restrictionEquivalences (homOfLE h) := by
  subst e
  exact restrictionEquivalences_of_isIso X (𝟙 _)

/-- Away from the left part only the map matters. -/
theorem PlainRestricts.of_right (h : A ≤ B) (hL : L ⊓ B ≤ A)
    (h₁ : C₁.restrictionEquivalences (homOfLE h)) : PlainRestricts F L A B := by
  refine .of_parts h (restrictionEquivalences_of_eq C₀ _
    (le_antisymm (inf_le_inf_left L h) (le_inf inf_le_left hL))) ?_
  have key : ∀ D (hD : D ≤ B), D = A → C₁.restrictionEquivalences (homOfLE hD) := by
    rintro _ _ rfl
    exact h₁
  exact key _ _ (sup_eq_left.2 hL)

/-- Inside the left part only the lift matters. -/
theorem PlainRestricts.of_left (h : A ≤ B) (hL : B ≤ L)
    (h₀ : C₀.restrictionEquivalences (homOfLE h)) : PlainRestricts F L A B := by
  have key : ∀ P Q (hPQ : P ≤ Q), P = A → Q = B → C₀.restrictionEquivalences (homOfLE hPQ) := by
    rintro _ _ _ rfl rfl
    exact h₀
  exact .of_parts h (key _ _ _ (inf_eq_right.2 (h.trans hL)) (inf_eq_right.2 hL))
    (restrictionEquivalences_of_eq C₁ _ (le_antisymm (sup_le h inf_le_right)
      (le_sup_of_le_right (le_inf hL le_rfl))))

/-- A trivial restriction stays trivial on good maps. -/
theorem PlainRestricts.good (h : PlainRestricts F L A B) (hG : G ≤ A) :
    GoodRestricts F L S A B := by
  obtain ⟨h, hh⟩ := h
  exact ⟨hG, h, MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet).rlp)
    (isPullback_goodRestrict F L hG h).flip hh⟩

/-- Such inclusions compose. -/
theorem GoodRestricts.trans (h : GoodRestricts F L S A B) (h' : GoodRestricts F L S B C) :
    GoodRestricts F L S A C := by
  obtain ⟨hG, hAB, hh⟩ := h
  obtain ⟨_, hBC, hh'⟩ := h'
  exact ⟨hG, hAB.trans hBC,
    goodRestrict_comp F L (S := S) hG hAB hBC ▸ MorphismProperty.comp_mem _ _ _ hh' hh⟩

/-- Trivial restrictions are stable under unions. -/
theorem PlainRestricts.sup (h : PlainRestricts F L (A ⊓ C) C) : PlainRestricts F L A (A ⊔ C) := by
  obtain ⟨_, hh⟩ := h
  exact ⟨le_sup_left, MorphismProperty.of_isPullback
    (P := (MorphismProperty.monomorphisms SSet).rlp) (isPullback_mixedRestrict F L A C).flip hh⟩

/-- Trivial restrictions of good maps are stable under unions. -/
theorem GoodRestricts.sup (h : GoodRestricts F L S (A ⊓ C) C) :
    GoodRestricts F L S A (A ⊔ C) := by
  obtain ⟨hG, hC, hh⟩ := h
  have hA : G ≤ A := hG.trans inf_le_left
  refine ⟨hA, le_sup_left, MorphismProperty.of_isPullback
    (P := (MorphismProperty.monomorphisms SSet).rlp) (IsPullback.of_right
      (h₁₁ := goodRestrict F L S (hG.trans hC) (le_sup_right : C ≤ A ⊔ C))
      (h₂₁ := goodRestrict F L S hG (inf_le_left : A ⊓ C ≤ A)) ?_ ?_
      (isPullback_goodRestrict F L hG hC).flip) hh⟩
  · rw [goodRestrict_ι, goodRestrict_ι]
    exact (isPullback_goodRestrict F L hA le_sup_left).flip.paste_horiz
      (isPullback_mixedRestrict F L A C).flip
  · exact (goodRestrict_comp F L (S := S) hG hC le_sup_right).trans
      (goodRestrict_comp F L (S := S) hG inf_le_left le_sup_left).symm

variable (hF₀ : C₀.IsDiscretelyFibrant) (hF₁ : C₁.IsDiscretelyFibrant)

include hF₀ hF₁

/-- The good mixed maps form Kan complexes. -/
theorem kanComplex_goodMaps (hG : G ≤ A) : SSet.KanComplex (goodMaps F L S hG) := by
  have := kanComplex_mixedMaps (F := F) (L := L) hF₀ hF₁ A
  have := fibration_componentsSubcomplex_ι (mixedMaps F L A) (goodClasses F L S hG)
  exact isFibrant_of_fibration (componentsSubcomplex _ (goodClasses F L S hG)).ι

/-- Restriction of good mixed maps is a Kan fibration. -/
theorem fibration_goodRestrict (hG : G ≤ A) (h : A ≤ B) :
    Fibration (goodRestrict F L S hG h) :=
  (SSet.modelCategoryQuillen.fibration_iff _).2 (MorphismProperty.of_isPullback
    (isPullback_goodRestrict F L hG h).flip
    ((SSet.modelCategoryQuillen.fibration_iff _).1 (fibration_mixedRestrict hF₀ hF₁ h)))

/-- Such inclusions cancel among nested subcomplexes. -/
theorem GoodRestricts.cancel (hBC : B ≤ C) (h : GoodRestricts F L S A B)
    (h' : GoodRestricts F L S A C) : GoodRestricts F L S B C := by
  obtain ⟨hG, hAB, hh⟩ := h
  obtain ⟨_, hAC, hh'⟩ := h'
  refine ⟨hG.trans hAB, hBC, ?_⟩
  have := fibration_goodRestrict (F := F) (L := L) (S := S) hF₀ hF₁ (hG.trans hAB) hBC
  have := kanComplex_goodMaps (F := F) (L := L) (S := S) hF₀ hF₁ (hG.trans hAB)
  refine IsWeakEquivalence.rlp_of_fibration ((IsWeakEquivalence.comp_iff_left (.of_rlp hh)).1 ?_)
  rw [goodRestrict_comp]
  exact .of_rlp hh'

end HigherFusion

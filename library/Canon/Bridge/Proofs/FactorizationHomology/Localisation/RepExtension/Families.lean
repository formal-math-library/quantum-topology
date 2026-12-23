import Canon.Bridge.Proofs.FactorizationHomology.Localisation.RepExtension.Basis
import Canon.Other.Proofs.Lemmas.FactorizationHomology.RepLocalSystem.NormalForm

/-!
# Maps of systems are determined on a basis

A compatible family of maps between two systems of discs given on a basis of unions of discs
extends uniquely to all unions.  At a box the map is computed at any smaller box of the basis; by
directedness this is locally constant on the box, and a box is connected.
-/

open CategoryTheory TopologicalSpace

noncomputable section

namespace FactorizationHomology.Bridge

universe v w u

open Canon Canon.AlgebraicRep Canon.DiscSystem

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {n : ℕ} {M : Type u}
  [TopologicalSpace M] {Q : DiscOpens n M → Prop} {I J : Type u} {E : Type w} [Category.{v} E]
  {T T' : DiscSystem G n M E}

/-- The transition between two boxes is invertible. -/
theorem isIso_boxMap (T : DiscSystem G n M E) {a b : DiscBox n M I} (h : a ≤ b) :
    IsIso (T.boxMap h) :=
  inferInstanceAs (IsIso ((T.boxFunctor I).map (homOfLE h)))

/-- The transitions between boxes compose. -/
theorem boxMap_comp (T : DiscSystem G n M E) {a b c : DiscBox n M I} (h : a ≤ b) (h' : b ≤ c) :
    T.boxMap h ≫ T.boxMap h' = T.boxMap (h.trans h') :=
  ((T.boxFunctor I).map_comp (homOfLE h) (homOfLE h')).symm

/-- The transition from a box to itself is the identity. -/
theorem boxMap_refl (T : DiscSystem G n M E) (a : DiscBox n M I) :
    T.boxMap (le_refl a) = 𝟙 (T.pulled a) :=
  (T.boxFunctor I).map_id a

/-- Maps of the functors of two systems of discs at the members of a family which commute with
the isomorphisms at inclusions. -/
def CompatibleOn (m : ∀ U : {U : DiscOpens n M // Q U}, T.app U.1 ⟶ T'.app U.1) : Prop :=
  ∀ ⦃U V : {U : DiscOpens n M // Q U}⦄ (h : U.1 ≤ V.1)
    (W : AlgebraicRep (groupFunctorPi k G U.1.components)),
    (m V).app ((discRestrict G n M h).obj W) ≫ (T'.iso h).hom.app W =
      (T.iso h).hom.app W ≫ (m U).app W

/-- Compatible families which agree on a basis agree. -/
theorem compatible_ext (hQ : IsFiniteSubsetBasis Q) {m m' : ∀ U, T.app U ⟶ T'.app U}
    (hm : DiscSystem.Compatible m) (hm' : DiscSystem.Compatible m')
    (h : ∀ U, Q U → m U = m' U) (U : DiscOpens n M) : m U = m' U := by
  let a : DiscBox n M U.components := ⟨U, id⟩
  obtain ⟨b, hba, -⟩ := BasisBox.exists_le hQ (DiscSystem.mem_box_point U)
  ext W
  have e := NatTrans.congr_app ((boxNatTrans hm U.components).naturality
    (homOfLE (hba : b.1 ≤ a))) W
  have e' := NatTrans.congr_app ((boxNatTrans hm' U.components).naturality
    (homOfLE (hba : b.1 ≤ a))) W
  have := isIso_boxMap T (hba : b.1 ≤ a)
  refine (cancel_epi ((T.boxMap (hba : b.1 ≤ a)).app W)).1 ?_
  refine e.trans (Eq.trans ?_ e'.symm)
  exact congrArg (fun z => NatTrans.app z ((restrict (groupFunctorPiMap G b.1.index)).obj W) ≫ _)
    (h b.1.disc b.2)

namespace CompatibleOn

variable (m : ∀ U : {U : DiscOpens n M // Q U}, T.app U.1 ⟶ T'.app U.1)

/-- The map at a box of the family given by a family of maps. -/
abbrev atBox (b : BasisBox Q I) : T.pulled b.1 ⟶ T'.pulled b.1 :=
  Functor.whiskerLeft (restrict (groupFunctorPiMap G b.1.index)) (m ⟨b.1.disc, b.2⟩)

/-- The map at a box computed at a smaller box of the family. -/
def candidate (b : BasisBox Q I) {a : DiscBox n M I} (h : b.1 ≤ a) : T.pulled a ⟶ T'.pulled a :=
  @inv _ _ _ _ (T.boxMap h) (isIso_boxMap T h) ≫ atBox m b ≫ T'.boxMap h

/-- The map computed at a smaller box commutes with the transition to it. -/
theorem map_candidate (b : BasisBox Q I) {a : DiscBox n M I} (h : b.1 ≤ a) :
    T.boxMap h ≫ candidate m b h = atBox m b ≫ T'.boxMap h :=
  have := isIso_boxMap T h
  IsIso.hom_inv_id_assoc (T.boxMap h) _

/-- The map at a box of the family computed at itself is the given one. -/
theorem candidate_refl (b : BasisBox Q I) : candidate m b (le_refl b.1) = atBox m b := by
  have := isIso_boxMap T (le_refl b.1)
  refine (cancel_epi (T.boxMap (le_refl b.1))).1 ?_
  rw [map_candidate, boxMap_refl, boxMap_refl, Category.comp_id, Category.id_comp]

variable {m} (hm : CompatibleOn m)
include hm

/-- A compatible family commutes with the transitions between boxes of the family. -/
theorem atBox_naturality {a b : BasisBox Q I} (h : a ≤ b) :
    T.boxMap (h : a.1 ≤ b.1) ≫ atBox m b = atBox m a ≫ T'.boxMap (h : a.1 ≤ b.1) := by
  ext W
  obtain ⟨⟨U, p⟩, hU⟩ := a
  obtain ⟨⟨V, q⟩, hV⟩ := b
  obtain ⟨hUV', e⟩ := h
  have hUV : U ≤ V := hUV'
  change DiscOpens.componentsMap hUV ∘ p = q at e
  subst e
  let hle : (⟨U, p⟩ : DiscBox n M I) ≤ ⟨V, DiscOpens.componentsMap hUV ∘ p⟩ := ⟨hUV, rfl⟩
  show (T.boxMap hle).app W ≫ (m ⟨V, hV⟩).app
        ((restrict (groupFunctorPiMap G (DiscOpens.componentsMap hUV ∘ p))).obj W) =
    (m ⟨U, hU⟩).app ((restrict (groupFunctorPiMap G p)).obj W) ≫ (T'.boxMap hle).app W
  rw [boxMap_app, boxMap_app]
  refine (cancel_epi ((T.iso hUV).hom.app ((restrict (groupFunctorPiMap G p)).obj W))).1 ?_
  refine Eq.trans ?_ ((congrArg (· ≫ _) (hm (U := ⟨U, hU⟩) (V := ⟨V, hV⟩) hUV _)).trans
    (Category.assoc _ _ _))
  refine (congrArg (_ ≫ ·) (congrArg (· ≫ _) (Category.comp_id _))).trans ?_
  refine ((T.iso hUV).hom_inv_id_app_assoc _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _))).symm
  exact ((congrArg ((m ⟨V, hV⟩).app _ ≫ ·) ((T'.iso hUV).hom_inv_id_app
      ((restrict (groupFunctorPiMap G p)).obj W))).trans (Category.comp_id _)).symm

/-- The map at a box does not change at a smaller box of the family. -/
theorem candidate_eq_of_le {b c : BasisBox Q I} (hcb : c ≤ b) {a : DiscBox n M I} (h : b.1 ≤ a) :
    candidate m c (le_trans hcb h) = candidate m b h := by
  have := isIso_boxMap T (le_trans hcb h : c.1 ≤ a)
  refine (cancel_epi (T.boxMap (le_trans hcb h : c.1 ≤ a))).1 ?_
  rw [map_candidate, ← boxMap_comp T (hcb : c.1 ≤ b.1) h, ← boxMap_comp T' (hcb : c.1 ≤ b.1) h,
    Category.assoc, map_candidate, reassoc_of% atBox_naturality hm hcb]

variable (hQ : IsFiniteSubsetBasis Q) [Finite I] [Finite J]
include hQ

/-- The map at a box does not depend on the smaller box of the family. -/
theorem candidate_eq {a : DiscBox n M I} (b c : BasisBox Q I) (hb : b.1 ≤ a) (hc : c.1 ≤ a) :
    candidate m b hb = candidate m c hc := by
  have key : ∀ (b c : BasisBox Q I) (hb : b.1 ≤ a) (hc : c.1 ≤ a) (y : I → M),
      y ∈ b.box → y ∈ c.box → candidate m b hb = candidate m c hc := fun b c hb hc y hyb hyc => by
    obtain ⟨d, hdb, hdc, -⟩ := (BasisBox.isDownDirectedCover hQ).directed hyb hyc
    rw [← candidate_eq_of_le hm hdb hb, ← candidate_eq_of_le hm hdc hc]
  choose f hfle hfmem using fun y : a.box => BasisBox.exists_le hQ y.2
  have hconst : IsLocallyConstant fun y : a.box => candidate m (f y) (hfle y) :=
    (IsLocallyConstant.iff_exists_open _).2 fun y =>
      ⟨Subtype.val ⁻¹' (f y).box, (f y).box.isOpen.preimage continuous_subtype_val, hfmem y,
        fun z hz => key _ _ _ _ z.1 (hfmem z) hz⟩
  have hyb := DiscBox.mem_box_reindex b.1.index (DiscSystem.mem_box_point b.1.disc)
  have hyc := DiscBox.mem_box_reindex c.1.index (DiscSystem.mem_box_point c.1.disc)
  obtain ⟨p, hp⟩ := DiscBox.exists_path_mem_box (DiscBox.box_mono hb hyb)
    (DiscBox.box_mono hc hyc)
  have e := (hconst.comp_continuous (f := fun t : unitInterval => (⟨p t, hp t⟩ : a.box))
    (p.continuous.subtype_mk _)).apply_eq_of_preconnectedSpace 0 1
  rw [key b (f ⟨p 0, hp 0⟩) hb (hfle _) (p 0) (by rw [p.source]; exact hyb) (hfmem _),
    key c (f ⟨p 1, hp 1⟩) hc (hfle _) (p 1) (by rw [p.target]; exact hyc) (hfmem _)]
  exact e

omit hm in
/-- A box contains a box of the basis. -/
theorem exists_basisBox_le (a : DiscBox n M I) : ∃ b : BasisBox Q I, b.1 ≤ a := by
  obtain ⟨b, hb, -⟩ := BasisBox.exists_le hQ
    (DiscBox.mem_box_reindex a.index (DiscSystem.mem_box_point a.disc))
  exact ⟨b, hb⟩

omit hm in
variable (m) in
/-- The map at an arbitrary box given by a family of maps on a basis. -/
def onBox (a : DiscBox n M I) : T.pulled a ⟶ T'.pulled a :=
  candidate m _ (exists_basisBox_le hQ a).choose_spec

/-- The map at a box is computed at any smaller box of the basis. -/
theorem onBox_eq (b : BasisBox Q I) {a : DiscBox n M I} (h : b.1 ≤ a) :
    onBox m hQ a = candidate m b h :=
  candidate_eq hm hQ _ _ _ _

/-- The maps at boxes commute with the transitions. -/
theorem onBox_naturality {a a' : DiscBox n M I} (h : a ≤ a') :
    T.boxMap h ≫ onBox m hQ a' = onBox m hQ a ≫ T'.boxMap h := by
  obtain ⟨b, hb⟩ := exists_basisBox_le hQ a
  rw [onBox_eq hm hQ b hb, onBox_eq hm hQ b (hb.trans h)]
  have := isIso_boxMap T hb
  refine (cancel_epi (T.boxMap hb)).1 ?_
  rw [reassoc_of% map_candidate m b hb, ← Category.assoc, boxMap_comp, map_candidate, boxMap_comp]

/-- The map at a reindexed box is the pulled back map. -/
theorem onBox_reindex (f : I → J) (a : DiscBox n M J) (W : AlgebraicRep (groupFunctorPi k G I)) :
    (onBox m hQ (DiscBox.reindex f a)).app W =
      (onBox m hQ a).app ((restrict (groupFunctorPiMap G f)).obj W) := by
  obtain ⟨b, hb⟩ := exists_basisBox_le hQ a
  have hfb : (BasisBox.reindex f b).1 ≤ DiscBox.reindex f a := (DiscBox.reindex f).monotone hb
  rw [onBox_eq hm hQ (BasisBox.reindex f b) hfb, onBox_eq hm hQ b hb]
  have hT : ∀ T₁ : DiscSystem G n M E, (T₁.boxMap hfb).app W =
      (T₁.boxMap hb).app ((restrict (groupFunctorPiMap G f)).obj W) := fun T₁ => by
    rw [boxMap_app, boxMap_app]
    rfl
  have := isIso_boxMap T hfb
  refine (cancel_epi ((T.boxMap hfb).app W)).1 ?_
  refine (NatTrans.congr_app (map_candidate m (BasisBox.reindex f b) hfb) W).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) (hT T)).symm
  refine Eq.trans ?_ (NatTrans.congr_app (map_candidate m b hb)
    ((restrict (groupFunctorPiMap G f)).obj W)).symm
  exact congrArg (_ ≫ ·) (hT T')

/-- The maps at boxes are invertible when the given maps are. -/
theorem isIso_onBox (hi : ∀ U, IsIso (m U)) (a : DiscBox n M I) : IsIso (onBox m hQ a) := by
  obtain ⟨b, hb⟩ := exists_basisBox_le hQ a
  rw [onBox_eq hm hQ b hb]
  have := hi ⟨b.1.disc, b.2⟩
  have : IsIso (atBox m b) := (Functor.isoWhiskerLeft
    (restrict (groupFunctorPiMap G b.1.index)) (asIso (m ⟨b.1.disc, b.2⟩))).isIso_hom
  exact IsIso.comp_isIso' (@IsIso.inv_isIso _ _ _ _ (T.boxMap hb) (isIso_boxMap T hb))
    (IsIso.comp_isIso' this (isIso_boxMap T' hb))

omit hm in
variable (m) in
/-- The extension of a family of maps on a basis to all unions of discs. -/
def extend (U : DiscOpens n M) : T.app U ⟶ T'.app U :=
  onBox m hQ (⟨U, id⟩ : DiscBox n M U.components)

/-- The extension of a compatible family is compatible. -/
theorem compatible_extend : DiscSystem.Compatible (extend m hQ) := by
  intro U V h W
  let cm := DiscOpens.componentsMap h
  have hle : (⟨U, id⟩ : DiscBox n M U.components) ≤ DiscBox.reindex cm ⟨V, id⟩ := ⟨h, rfl⟩
  have e : (T.iso h).inv.app W ≫ (extend m hQ V).app ((discRestrict G n M h).obj W) =
      (extend m hQ U).app W ≫ (T'.iso h).inv.app W := by
    refine Eq.trans ?_ ((NatTrans.congr_app (onBox_naturality hm hQ hle) W).trans ?_)
    · refine Eq.trans ?_ (congrArg (· ≫ _) ((T.boxMap_app hle W).trans (Category.comp_id _))).symm
      exact congrArg (_ ≫ ·) (onBox_reindex hm hQ cm ⟨V, id⟩ W).symm
    · exact congrArg (_ ≫ ·) ((T'.boxMap_app hle W).trans (Category.comp_id _))
  refine (cancel_epi ((T.iso h).inv.app W)).1 ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((T'.iso h).inv_hom_id_app W)).trans ?_)
  exact (Category.comp_id _).trans ((T.iso h).inv_hom_id_app_assoc W _).symm

/-- The extension has the given maps on the basis. -/
theorem extend_eq (U : {U : DiscOpens n M // Q U}) : extend m hQ U.1 = m U := by
  refine (onBox_eq hm hQ ⟨⟨U.1, id⟩, U.2⟩ (le_refl _)).trans ((candidate_refl m _).trans ?_)
  ext W
  rfl

/-- The extension of a family of isomorphisms consists of isomorphisms. -/
theorem isIso_extend (hi : ∀ U, IsIso (m U)) (U : DiscOpens n M) : IsIso (extend m hQ U) :=
  isIso_onBox hm hQ hi _

end CompatibleOn

end FactorizationHomology.Bridge

end

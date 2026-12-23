import Canon.Bridge.Proofs.FactorizationHomology.Localisation.RepExtension.Basis
import Canon.Other.Proofs.Lemmas.FactorizationHomology.RepLocalSystem.NormalForm
import Canon.Other.Proofs.Lemmas.AlgebraicGroup.RepColimits

/-!
# Extension of a system from a basis to all unions of discs

A system of functors on a basis of unions of discs extends to all unions of discs: a union has
the value of the local system at a chosen point of each of its discs, and an inclusion acts by
pulling back along the map of components and moving the points inside the larger discs.  On the
basis the extension is the given system.
-/

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace FactorizationHomology.Bridge

universe v w u

open Canon Canon.AlgebraicRep

variable {k : Type u} [CommRing k] {n : ℕ} {M : Type u} [TopologicalSpace M] {I J : Type u}

section BoxPath

variable [Finite I] {a b : DiscBox n M I} {x y z : I → M}

/-- The class of the paths between two points inside a box. -/
def boxPath (hx : x ∈ b.box) (hy : y ∈ b.box) :
    FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y :=
  Path.Homotopic.Quotient.mk (DiscBox.exists_path_mem_box hx hy).choose

/-- All paths inside a box with given ends have the same class. -/
theorem mk_eq_boxPath (p : Path x y) (hp : ∀ t, p t ∈ b.box) (hx : x ∈ b.box) (hy : y ∈ b.box) :
    (Path.Homotopic.Quotient.mk p : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) =
      boxPath hx hy := by
  have key : ∀ (q : Path x y), (∀ t, q t ∈ b.box) → Path.Homotopic.Quotient.mk q =
      Path.Homotopic.pi fun i =>
        DiscOpens.pathIn (DiscBox.mem_box.1 hx i) (DiscBox.mem_box.1 hy i) := fun q hq => by
    rw [← Path.Homotopic.pi_proj (Path.Homotopic.Quotient.mk q)]
    exact congrArg Path.Homotopic.pi (funext fun i =>
      DiscOpens.mk_eq_pathIn (q.map (continuous_apply i)) (fun t => DiscBox.mem_box.1 (hq t) i) _ _)
  exact (key p hp).trans (key _ (DiscBox.exists_path_mem_box hx hy).choose_spec).symm

/-- From a point to itself the class inside a box is that of the constant path. -/
theorem boxPath_self (hx : x ∈ b.box) : boxPath hx hx = 𝟙 (FundamentalGroupoid.mk x) :=
  (mk_eq_boxPath (Path.refl x) (fun _ => hx) hx hx).symm

/-- The classes inside a box compose. -/
theorem boxPath_comp (hx : x ∈ b.box) (hy : y ∈ b.box) (hz : z ∈ b.box) :
    boxPath hx hy ≫ boxPath hy hz = boxPath hx hz := by
  obtain ⟨p, hp⟩ := DiscBox.exists_path_mem_box hx hy
  obtain ⟨q, hq⟩ := DiscBox.exists_path_mem_box hy hz
  rw [← mk_eq_boxPath p hp hx hy, ← mk_eq_boxPath q hq hy hz]
  refine Eq.trans ?_ (mk_eq_boxPath (p.trans q) (fun t => ?_) hx hz)
  · exact (Path.Homotopic.Quotient.mk_trans p q).symm
  · simp only [Path.trans_apply]
    split
    exacts [hp _, hq _]

/-- The class inside a box is the class inside any larger one. -/
theorem boxPath_mono (h : a ≤ b) (hx : x ∈ a.box) (hy : y ∈ a.box) :
    boxPath hx hy = boxPath (DiscBox.box_mono h hx) (DiscBox.box_mono h hy) :=
  mk_eq_boxPath _
    (fun t => DiscBox.box_mono h ((DiscBox.exists_path_mem_box hx hy).choose_spec t)) _ _

/-- A map of index types sends the class inside a box to the class inside the reindexed box. -/
theorem map_boxPath [Finite J] (f : J → I) (hx : x ∈ b.box) (hy : y ∈ b.box) :
    (FundamentalGroupoid.map (DiscBox.reindexMap M f)).map (boxPath hx hy) =
      boxPath (DiscBox.mem_box_reindex f hx) (DiscBox.mem_box_reindex f hy) :=
  mk_eq_boxPath ((DiscBox.exists_path_mem_box hx hy).choose.map
      (DiscBox.reindexMap M f).continuous)
    (fun t => DiscBox.mem_box_reindex f ((DiscBox.exists_path_mem_box hx hy).choose_spec t)) _ _

end BoxPath

/-- One point in each disc of a union. -/
abbrev basePoints (U : DiscOpens n M) : U.components → M :=
  fun c => (DiscPaths.point c).1

namespace BasisSystem

/-- The inverse of a composite isomorphism. -/
theorem inv_eq_comp_inv {C : Type*} [Category C] {X Y Z : C} {a : X ≅ Z} {b : X ≅ Y} {c : Y ≅ Z}
    (e : a.hom = b.hom ≫ c.hom) : a.inv = c.inv ≫ b.inv :=
  congrArg Iso.inv (show a = b ≪≫ c from Iso.ext e)

/-- A square moved past an arrow and followed by a triangle. -/
theorem conjugate_chain {C : Type*} [Category C] {A B B' C' D F : C} {p : A ⟶ B} {γ : B ⟶ C'}
    {q : C' ⟶ D} {δ : D ⟶ F} {q' : B ⟶ B'} {γ' : B' ⟶ D} {r : B' ⟶ F} (h₁ : γ ≫ q = q' ≫ γ')
    (h₂ : γ' ≫ δ = r) : (p ≫ γ) ≫ q ≫ δ = (p ≫ q') ≫ r := by
  simp only [Category.assoc, ← h₂, reassoc_of% h₁]

variable {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {Q : DiscOpens n M → Prop} {E : Type w}
  [Category.{v} E] (S : BasisSystem G Q E) (hQ : IsFiniteSubsetBasis Q) [Finite I]

/-- The comparison of the value of the extension at a union of discs, pulled back to a choice of
components, with the local system at a point of the box: pull back and move inside the box. -/
def extendedGerm (b : DiscBox n M I) {y : I → M} (hy : y ∈ b.box) :
    restrict (groupFunctorPiMap G b.index) ⋙ S.stalkAt hQ (basePoints b.disc) ≅
      S.stalkAt hQ y :=
  (S.pullAt hQ b.index (basePoints b.disc)).symm ≪≫
    (S.localSystem hQ I).functor.mapIso
      (asIso (boxPath (DiscBox.mem_box_reindex b.index (DiscSystem.mem_box_point b.disc)) hy))

/-- The comparison at a box, at one representation. -/
theorem extendedGerm_app (b : DiscBox n M I) {y : I → M} (hy : y ∈ b.box)
    (W : AlgebraicRep (groupFunctorPi k G I)) :
    (S.extendedGerm hQ b hy).hom.app W =
      (S.pullAt hQ b.index (basePoints b.disc)).inv.app W ≫
        ((S.localSystem hQ I).functor.map
          (boxPath (DiscBox.mem_box_reindex b.index (DiscSystem.mem_box_point b.disc)) hy)).app W :=
  rfl

/-- The isomorphism of the extension at an inclusion. -/
def extendedIso {U V : DiscOpens n M} (h : U ≤ V) :
    discRestrict G n M h ⋙ S.stalkAt hQ (basePoints V) ≅ S.stalkAt hQ (basePoints U) :=
  S.extendedGerm hQ (⟨V, DiscOpens.componentsMap h⟩ : DiscBox n M U.components)
    (DiscBox.box_mono (a := ⟨U, id⟩) ⟨h, rfl⟩ (DiscSystem.mem_box_point U))

/-- An inclusion followed by the comparison at a box of the smaller union is the comparison at
the image of the box in the larger one. -/
theorem extendedIso_germ {U V : DiscOpens n M} (h : U ≤ V) (f : I → U.components) {y : I → M}
    (hy : y ∈ (⟨U, f⟩ : DiscBox n M I).box) (W : AlgebraicRep (groupFunctorPi k G I)) :
    (S.extendedIso hQ h).hom.app ((restrict (groupFunctorPiMap G f)).obj W) ≫
        (S.extendedGerm hQ ⟨U, f⟩ hy).hom.app W =
      (S.extendedGerm hQ ⟨V, DiscOpens.componentsMap h ∘ f⟩
        (DiscBox.box_mono (a := ⟨U, f⟩) ⟨h, rfl⟩ hy)).hom.app W := by
  let cm := DiscOpens.componentsMap h
  have hV : basePoints V ∘ cm ∈ (⟨V, cm⟩ : DiscBox n M U.components).box :=
    DiscBox.mem_box_reindex cm (DiscSystem.mem_box_point V)
  have hU : basePoints U ∈ (⟨V, cm⟩ : DiscBox n M U.components).box :=
    DiscBox.box_mono (a := ⟨U, id⟩) ⟨h, rfl⟩ (DiscSystem.mem_box_point U)
  have hnat := NatTrans.congr_app ((S.pullIso hQ f).inv.naturality (boxPath hV hU)) W
  have hcomp := inv_eq_comp_inv (a := (S.pullAt hQ (cm ∘ f) (basePoints V)).app W)
    (b := (S.pullAt hQ f (basePoints V ∘ cm)).app W)
    (c := (S.pullAt hQ cm (basePoints V)).app ((restrict (groupFunctorPiMap G f)).obj W))
    (S.pullAt_comp hQ f cm (basePoints V) W)
  have hpath : (FundamentalGroupoid.map (DiscBox.reindexMap M f)).map (boxPath hV hU) ≫
      boxPath (DiscBox.mem_box_reindex f (DiscSystem.mem_box_point U)) hy =
        boxPath (b := ⟨V, cm ∘ f⟩) (DiscBox.mem_box_reindex f hV)
          (DiscBox.box_mono (a := ⟨U, f⟩) ⟨h, rfl⟩ hy) := by
    rw [map_boxPath]
    exact (congrArg (_ ≫ ·) (boxPath_mono (b := ⟨V, cm ∘ f⟩) ⟨h, rfl⟩
      (DiscBox.mem_box_reindex f (DiscSystem.mem_box_point U)) hy)).trans (boxPath_comp _ _ _)
  rw [extendedGerm_app, extendedGerm_app]
  refine Eq.trans ?_ (congrArg (· ≫ _) hcomp).symm
  exact conjugate_chain hnat ((NatTrans.congr_app
    ((S.localSystem hQ I).functor.map_comp _ _) W).symm.trans
      (NatTrans.congr_app (congrArg (S.localSystem hQ I).functor.map hpath) W))

/-- Pulling back along the identity is the identity. -/
theorem pullAt_id (x : I → M) (W : AlgebraicRep (groupFunctorPi k G I)) :
    (S.pullAt hQ id x).hom.app W = 𝟙 ((S.stalkAt hQ x).obj W) := by
  refine (cancel_epi ((S.pullAt hQ id x).hom.app W)).1 ?_
  exact (S.pullAt_comp hQ id id x W).symm.trans (Category.comp_id _).symm

/-- The comparison at a box with the identity choice of components, at the chosen points. -/
theorem extendedGerm_id (U : DiscOpens n M) (f : U.components → U.components) (hf : f = id)
    (hy : basePoints U ∈ (⟨U, f⟩ : DiscBox n M U.components).box)
    (W : AlgebraicRep (groupFunctorPi k G U.components)) :
    (S.extendedGerm hQ ⟨U, f⟩ hy).hom.app W =
      eqToHom (congrArg (fun q => (S.stalkAt hQ (basePoints U)).obj
        ((restrict (groupFunctorPiMap G q)).obj W)) hf) := by
  subst hf
  rw [extendedGerm_app]
  have e : (S.pullAt hQ id (basePoints U)).inv.app W = 𝟙 _ := by
    refine (cancel_epi ((S.pullAt hQ id (basePoints U)).hom.app W)).1 ?_
    refine ((S.pullAt hQ id (basePoints U)).hom_inv_id_app W).trans ?_
    exact ((congrArg (· ≫ _) (S.pullAt_id hQ _ W)).trans (Category.id_comp _)).symm
  refine (congrArg (· ≫ _) e).trans ((Category.id_comp _).trans ?_)
  exact (NatTrans.congr_app (congrArg (S.localSystem hQ U.components).functor.map
    (boxPath_self hy)) W).trans
      (NatTrans.congr_app ((S.localSystem hQ U.components).functor.map_id _) W)

/-- Equal choices of components have equal comparisons. -/
theorem extendedGerm_congr (V : DiscOpens n M) {f g : I → V.components} (e : f = g) {y : I → M}
    (hf : y ∈ (⟨V, f⟩ : DiscBox n M I).box) (hg : y ∈ (⟨V, g⟩ : DiscBox n M I).box)
    (W : AlgebraicRep (groupFunctorPi k G I)) :
    (S.extendedGerm hQ ⟨V, f⟩ hf).hom.app W =
      eqToHom (congrArg (fun q => (S.stalkAt hQ (basePoints V)).obj
        ((restrict (groupFunctorPiMap G q)).obj W)) e) ≫
          (S.extendedGerm hQ ⟨V, g⟩ hg).hom.app W := by
  subst e
  exact (Category.id_comp _).symm

/-- The extension of a system on a basis to all unions of discs. -/
@[simps app]
def extend : DiscSystem G n M E where
  app U := S.stalkAt hQ (basePoints U)
  iso h := S.extendedIso hQ h
  iso_refl U W := S.extendedGerm_id hQ U _ (DiscOpens.componentsMap_id U) _ W
  iso_trans {U V V'} h h' W :=
    (S.extendedGerm_congr hQ V' (DiscOpens.componentsMap_comp h h') _
      (DiscBox.box_mono (a := ⟨V, DiscOpens.componentsMap h⟩) ⟨h', rfl⟩
        (DiscBox.box_mono (a := ⟨U, id⟩) ⟨h, rfl⟩ (DiscSystem.mem_box_point U))) W).trans
      (congrArg (_ ≫ ·) (S.extendedIso_germ hQ h' _ _ W).symm)

/-- The extension at a member of the basis is the functor of the system. -/
def extendIso (U : {U : DiscOpens n M // Q U}) : S.app U ≅ (S.extend hQ).app U.1 :=
  (S.localSystem hQ U.1.components).germ ⟨⟨U.1, id⟩, U.2⟩ (basePoints U.1)
    (DiscSystem.mem_box_point U.1)

/-- On the boxes of the basis the comparisons of the extension are the germs. -/
theorem extendIso_germ (b : BasisBox Q I) {y : I → M} (hy : y ∈ b.box)
    (W : AlgebraicRep (groupFunctorPi k G I)) :
    (S.extendIso hQ ⟨b.1.disc, b.2⟩).hom.app ((restrict (groupFunctorPiMap G b.1.index)).obj W) ≫
        (S.extendedGerm hQ b.1 hy).hom.app W =
      ((S.localSystem hQ I).germ b y hy).hom.app W := by
  let U := b.1.disc
  let T := S.localSystem hQ I
  have hx : basePoints U ∘ b.1.index ∈ b.box :=
    DiscBox.mem_box_reindex b.1.index (DiscSystem.mem_box_point U)
  rw [extendedGerm_app]
  refine (congrArg (· ≫ _) (S.germ_pullAt hQ b.1.index ⟨⟨U, id⟩, b.2⟩ (basePoints U)
    (DiscSystem.mem_box_point U) W).symm).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((S.pullAt hQ b.1.index (basePoints U)).hom_inv_id_app_assoc W _)).trans ?_)
  exact NatTrans.congr_app (T.germ_map b _ hx hy
    (DiscBox.exists_path_mem_box hx hy).choose_spec) W

/-- On the basis the extension has the isomorphisms of the system. -/
theorem extendIso_comm {U V : {U : DiscOpens n M // Q U}} (h : U.1 ≤ V.1)
    (W : AlgebraicRep (groupFunctorPi k G U.1.components)) :
    (S.extendIso hQ V).hom.app ((discRestrict G n M h).obj W) ≫
        ((S.extend hQ).iso h).hom.app W =
      (S.iso h).hom.app W ≫ (S.extendIso hQ U).hom.app W := by
  let a : BasisBox Q U.1.components := ⟨⟨U.1, id⟩, U.2⟩
  let b : BasisBox Q U.1.components := ⟨⟨V.1, DiscOpens.componentsMap h⟩, V.2⟩
  have hab : a ≤ b := ⟨h, rfl⟩
  have hy := DiscBox.box_mono hab (DiscSystem.mem_box_point U.1)
  refine (S.extendIso_germ hQ b hy W).trans ?_
  have e := NatTrans.congr_app ((S.localSystem hQ U.1.components).map_germ hab _
    (DiscSystem.mem_box_point U.1) hy) W
  rw [NatTrans.comp_app] at e
  refine Eq.trans ?_ (congrArg (_ ≫ ·) e)
  refine Eq.trans ?_ (congrArg (fun z => _ ≫ z ≫ _)
    ((S.boxMap_app hab W).trans (Category.comp_id _))).symm
  exact ((S.iso h).hom_inv_id_app_assoc W _).symm

section Properties

/-- The extension at a union of discs is the value of the system at a box of the basis. -/
theorem exists_extendApp_iso (U : DiscOpens n M) :
    ∃ b : BasisBox Q U.components, Nonempty (S.pulled b ≅ (S.extend hQ).app U) := by
  obtain ⟨b, hb⟩ := (BasisBox.isDownDirectedCover hQ).covers (basePoints U)
  exact ⟨b, ⟨(S.localSystem hQ U.components).germ b _ hb⟩⟩

/-- The extension of a system of additive functors is additive. -/
theorem additive_extend [Preadditive E] [∀ U, (S.app U).Additive] (U : DiscOpens n M) :
    ((S.extend hQ).app U).Additive := by
  obtain ⟨b, ⟨e⟩⟩ := S.exists_extendApp_iso hQ U
  exact Functor.additive_of_iso e

/-- The extension of a system of linear functors is linear. -/
theorem linear_extend [Preadditive E] [Linear k E] [∀ U, (S.app U).Additive]
    [∀ U, (S.app U).Linear k] (U : DiscOpens n M) : ((S.extend hQ).app U).Linear k := by
  obtain ⟨b, ⟨e⟩⟩ := S.exists_extendApp_iso hQ U
  exact Functor.linear_of_iso k e

/-- The extension of a system of cocontinuous functors is cocontinuous. -/
theorem preservesColimits_extend [∀ U, PreservesColimitsOfSize.{u, u} (S.app U)]
    (U : DiscOpens n M) : PreservesColimitsOfSize.{u, u} ((S.extend hQ).app U) := by
  obtain ⟨b, ⟨e⟩⟩ := S.exists_extendApp_iso hQ U
  exact preservesColimits_of_natIso e

end Properties

end BasisSystem

end FactorizationHomology.Bridge

end

/-
Universal cocones with an action of paths from bicolimits over representatives.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.PathCocone
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Extend
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.Diagram
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SliceExtension

/-!
# Universal cocones

A bicolimit of the diagram of a functor on disks over representatives of the disks over `M`, and
enough shrinks over `M`, give a cocone on all the disks over `M` with an action of paths through
which the cocones with cocontinuous linear functors factor, with unique comparisons.

## Main results

* `DiskFunctor.LinearStructure.exists_universal`: the universal cocone.
-/

open CategoryTheory Limits Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe vC uC w

open Canon Canon.PresentableLinearCategory

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {k : Type w} [CommRing k]
  {F : DiskFunctor.{w, w + 1} hC P} (L : F.LinearStructure k)

namespace LinearStructure

/-- A functor from a value to a presentable linear category is cocontinuous and linear. -/
structure IsLinearLeg {D : {D : C // P D}} {E : PresentableLinearCategory.{w, w, w + 1} k}
    (Φ : F.obj D ⥤ E.carrier) : Prop where
  additive : letI := L.preadditive D; Φ.Additive
  linear : letI := L.preadditive D; letI := L.linear D; Φ.Linear k
  preservesColimits : PreservesColimitsOfSize.{w, w} Φ

variable {L}

theorem IsLinearLeg.of_iso {D : {D : C // P D}} {E : PresentableLinearCategory.{w, w, w + 1} k}
    {Φ Ψ : F.obj D ⥤ E.carrier} (h : L.IsLinearLeg Φ) (e : Φ ≅ Ψ) : L.IsLinearLeg Ψ := by
  let := L.preadditive D
  let := L.linear D
  have := h.additive
  have := h.linear
  have := h.preservesColimits
  have hA : Ψ.Additive := Functor.additive_of_iso e
  exact ⟨hA, Functor.linear_of_iso k e, preservesColimits_of_natIso e⟩

theorem IsLinearLeg.comp_hom {D : {D : C // P D}} {E E' : PresentableLinearCategory.{w, w, w + 1} k}
    {Φ : F.obj D ⥤ E.carrier} (h : L.IsLinearLeg Φ) (Ψ : E ⟶ E') :
    L.IsLinearLeg (Φ ⋙ Ψ.functor) := by
  let := L.preadditive D
  let := L.linear D
  have := h.additive
  have := h.linear
  have := h.preservesColimits
  have := Ψ.additive
  have := Ψ.linear
  have := Ψ.preservesColimits
  exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem IsLinearLeg.map_comp {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1)
    {E : PresentableLinearCategory.{w, w, w + 1} k} {Φ : F.obj D' ⥤ E.carrier}
    (h : L.IsLinearLeg Φ) : L.IsLinearLeg ((F.map D D').obj ⟨a⟩ ⋙ Φ) := by
  let := L.preadditive D
  let := L.linear D
  let := L.preadditive D'
  let := L.linear D'
  have := h.additive
  have := h.linear
  have := h.preservesColimits
  have := L.map_additive a
  have := L.map_linear a
  have := L.map_preservesColimits a
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end LinearStructure

namespace Representatives.Cocone

variable {M : C} {J : Type w} {R : Representatives P M J} {E E' : Type (w + 1)}
  [Category.{w} E] [Category.{w} E']

/-- A cocone on the family composed with a functor out of the vertex. -/
def postcomp (ψ : R.Cocone F E) (Φ : E ⥤ E') : R.Cocone F E' where
  app j := ψ.app j ⋙ Φ
  iso a w := Functor.isoWhiskerRight (ψ.iso a w) Φ ≪≫ Functor.associator _ _ _
  iso_comp a b c hc ha hb hc' x := by
    simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom, NatTrans.comp_app,
      Functor.whiskerRight_app, Functor.associator_hom_app, Functor.comp_map]
    erw [Category.comp_id, Category.comp_id, Category.comp_id]
    rw [← Φ.map_comp, ← Φ.map_comp, ψ.iso_comp a b c hc ha hb hc' x]

theorem postcomp_iso_app (ψ : R.Cocone F E) (Φ : E ⥤ E') {i j : J}
    (a : (R.obj i).1 ⟶ (R.obj j).1) (w : a ≫ R.incl j = R.incl i) (x : F.obj (R.obj i)) :
    ((ψ.postcomp Φ).iso a w).hom.app x = Φ.map ((ψ.iso a w).hom.app x) :=
  Category.comp_id _

/-- The components of an isomorphism of cocones on the family. -/
def appIso {ψ ψ' : R.Cocone F E} (e : ψ ≅ ψ') (j : J) : ψ.app j ≅ ψ'.app j where
  hom := e.hom.app j
  inv := e.inv.app j
  hom_inv_id := by rw [← comp_app, e.hom_inv_id, id_app]
  inv_hom_id := by rw [← comp_app, e.inv_hom_id, id_app]

/-- An isomorphism of cocones on the family composed with a functor out of the vertex. -/
def postcompIso {ψ ψ' : R.Cocone F E} (e : ψ ≅ ψ') (Φ : E ⥤ E') :
    ψ.postcomp Φ ≅ ψ'.postcomp Φ :=
  isoMk (fun j => Functor.isoWhiskerRight (appIso e j) Φ) fun {i j} a w => by
    ext x
    change Φ.map _ ≫ ((ψ'.postcomp Φ).iso a w).hom.app x =
      ((ψ.postcomp Φ).iso a w).hom.app x ≫ Φ.map _
    rw [postcomp_iso_app, postcomp_iso_app]
    exact (Φ.map_comp _ _).symm.trans
      ((congrArg Φ.map (NatTrans.congr_app (e.hom.comm a w) x)).trans (Φ.map_comp _ _))

end Representatives.Cocone

namespace LinearStructure

open Representatives

variable {L} {M : C} {J : Type w} [Preorder J] {R : Representatives P M J}
  (hR : ∀ i j, i ≤ j ↔ ∃ a : (R.obj i).1 ⟶ (R.obj j).1, a ≫ R.incl j = R.incl i)
  {D E : PresentableLinearCategory.{w, w, w + 1} k}
  {σ : L.diagram R hR ⟶ constPseudofunctor _ D}

theorem postcomp_ofDiagramCocone_iso (Φ : D ⟶ E) {i j : J} (h : i ≤ j) (x : F.obj (R.obj i)) :
    (((Cocone.ofDiagramCocone L hR σ).postcomp Φ.functor).iso (arrow R hR h)
        (arrow_incl R hR h)).hom.app x =
      (natIso (σ ≫ constPseudofunctorMap Φ) (homOfLE h)).inv.app x := by
  rw [Cocone.postcomp_iso_app, Cocone.ofDiagramCocone_iso L hR σ (homOfLE h) x]
  refine (cancel_epi (((natIso (σ ≫ constPseudofunctorMap Φ) (homOfLE h)).app x).hom)).1 ?_
  refine Eq.trans ?_ (((natIso (σ ≫ constPseudofunctorMap Φ) (homOfLE h)).app x).hom_inv_id).symm
  refine (congrArg (· ≫ _) (natIso_postcomp σ Φ (homOfLE h) x)).trans ?_
  refine (Φ.functor.map_comp _ _).symm.trans ?_
  exact (congrArg Φ.functor.map ((natIso σ (homOfLE h)).hom_inv_id_app x)).trans
    (Φ.functor.map_id _)

/-- An isomorphism of cocones on the representatives after two functors out of the bicolimit comes
from a unique isomorphism of the functors. -/
theorem existsUnique_iso_of_cocone (hσ : IsBicolimit σ) (Φ Φ' : D ⟶ E)
    (e : ∀ j : J, (σ.app ⟨j⟩).functor ⋙ Φ.functor ≅ (σ.app ⟨j⟩).functor ⋙ Φ'.functor)
    (he : ∀ {i j : J} (h : i ≤ j) (x : F.obj (R.obj i)),
      (e i).hom.app x ≫ (natIso (σ ≫ constPseudofunctorMap Φ') (homOfLE h)).inv.app x =
        (natIso (σ ≫ constPseudofunctorMap Φ) (homOfLE h)).inv.app x ≫
          (e j).hom.app (((F.map _ _).obj ⟨arrow R hR h⟩).obj x)) :
    ∃! θ : Φ.functor ≅ Φ'.functor,
      ∀ (j : J) (x : F.obj (R.obj j)), θ.hom.app ((σ.app ⟨j⟩).functor.obj x) = (e j).hom.app x := by
  have := hσ E
  let m : σ ≫ constPseudofunctorMap Φ ≅ σ ≫ constPseudofunctorMap Φ' :=
    coconeIsoOfComponents (F := L.diagram R hR) e fun {i j} f x => by
      let a := ((natIso (σ ≫ constPseudofunctorMap Φ) f).app x)
      let b := ((natIso (σ ≫ constPseudofunctorMap Φ') f).app x)
      refine (cancel_mono b.inv).1 ?_
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) b.hom_inv_id).trans
        ((Category.comp_id _).trans ?_))
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (a.hom ≫ ·) (he (leOfHom f) x).symm)
      exact (a.hom_inv_id_assoc _).symm
  refine ⟨((coconePostcomp σ E).preimage m.hom).iso, fun j x => ?_, fun θ hθ => ?_⟩
  · exact congrArg (fun z => z.iso.hom.app x)
      (congrArg (fun z => z.as.app ⟨j⟩) ((coconePostcomp σ E).map_preimage m.hom))
  · have h : (coconePostcomp σ E).map (PresentableLinearCategory.isoMk θ : Φ ≅ Φ').hom = m.hom :=
      Pseudofunctor.StrongTrans.homCategory.ext fun U =>
        PresentableLinearCategory.hom₂_ext fun x => hθ U.as x
    have key : (PresentableLinearCategory.isoMk θ : Φ ≅ Φ').hom =
        (coconePostcomp σ E).preimage m.hom :=
      (coconePostcomp σ E).map_injective (h.trans ((coconePostcomp σ E).map_preimage m.hom).symm)
    exact congrArg (fun z => z.iso) key

/-- The data of a universal cocone with an action of paths. -/
structure IsUniversal (G : F.PathCocone M D.carrier) : Prop where
  isLinearLeg : ∀ (X : {D : C // P D}) (f : X.1 ⟶ M), L.IsLinearLeg (G.cocone.leg X f)
  exists_factor : ∀ (E : PresentableLinearCategory.{w, w, w + 1} k)
    (G' : F.PathCocone M E.carrier), (∀ X f, L.IsLinearLeg (G'.cocone.leg X f)) →
      ∃ Φ : D ⟶ E, Nonempty (G.postcomp Φ.functor ≅ G')
  existsUnique : ∀ (E : PresentableLinearCategory.{w, w, w + 1} k) (Φ Φ' : D ⟶ E)
    (e : G.postcomp Φ.functor ≅ G.postcomp Φ'.functor), ∃! θ : Φ.functor ≅ Φ'.functor,
      ∀ X f x, θ.hom.app ((G.cocone.leg X f).obj x) = (e.hom.hom.app X f).app x

/-- An isomorphism of cocones is one of cocones with actions of paths, given enough shrinks. -/
def pathCoconeIso (S : F.ShrinkSystem M) {E : Type (w + 1)} [Category.{w} E]
    {G G' : F.PathCocone M E} (e : G.cocone ≅ G'.cocone) : G ≅ G' where
  hom := ⟨e.hom, fun X _ _ γ => S.move_comp_app e.hom G.action G'.action X γ⟩
  inv := ⟨e.inv, fun X _ _ γ => S.move_comp_app e.inv G'.action G.action X γ⟩
  hom_inv_id := PathCocone.hom_ext fun X f => by
    rw [PathCocone.comp_app, ← SliceCocone.comp_app, e.hom_inv_id, SliceCocone.id_app,
      PathCocone.id_app]
  inv_hom_id := PathCocone.hom_ext fun X f => by
    rw [PathCocone.comp_app, ← SliceCocone.comp_app, e.inv_hom_id, SliceCocone.id_app,
      PathCocone.id_app]

/-- A cocone with an action of paths that restricts to a bicolimit over representatives is
universal, given enough shrinks. -/
theorem isUniversal_of_restriction (S : F.ShrinkSystem M) (hσ : IsBicolimit σ)
    (P₀ : F.PathCocone M D.carrier)
    (i₀ : (R.restriction F D.carrier).obj P₀.cocone ≅ Cocone.ofDiagramCocone L hR σ) :
    L.IsUniversal P₀ := by
  let ψ := Cocone.ofDiagramCocone L hR σ
  let G₀ := P₀.cocone
  have hψ : ∀ j, L.IsLinearLeg (ψ.app j) := fun j =>
    ⟨(σ.app ⟨j⟩).additive, (σ.app ⟨j⟩).linear, (σ.app ⟨j⟩).preservesColimits⟩
  have hG : ∀ X f, L.IsLinearLeg (G₀.leg X f) := fun X f =>
    (((hψ _).of_iso (Cocone.appIso i₀ (R.rep X f)).symm).map_comp (R.toRep X f)).of_iso
      (G₀.cell (R.toRep X f) _ f (R.toRep_incl X f)).symm
  refine ⟨hG, fun E G' hG' => ?_, fun E Φ Φ' e => ?_⟩
  · let ψ' := (R.restriction F E.carrier).obj G'.cocone
    have hψ' : ∀ j, L.IsLinearLeg (ψ'.app j) := fun j => hG' _ _
    let τ := Cocone.toDiagramCocone L hR ψ' (fun j => (hψ' j).additive)
      (fun j => (hψ' j).linear) (fun j => (hψ' j).preservesColimits)
    have := hσ E
    let Φ := (coconePostcomp σ E).objPreimage τ
    let m : σ ≫ constPseudofunctorMap Φ ≅ τ := (coconePostcomp σ E).objObjPreimageIso τ
    let i₁ : ψ.postcomp Φ.functor ≅ ψ' := Cocone.isoMk
      (fun j => (m.hom.as.app ⟨j⟩).iso) fun {i j} a w => by
        obtain ⟨h, rfl⟩ : ∃ h, a = arrow R hR h := ⟨_, eq_arrow R hR a w⟩
        ext x
        simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
        rw [postcomp_ofDiagramCocone_iso hR Φ h x]
        let b := (natIso (σ ≫ constPseudofunctorMap Φ) (homOfLE h)).app x
        refine (cancel_epi b.hom).1 ?_
        refine Eq.trans ?_ (b.hom_inv_id_assoc _).symm
        refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
          (modification_natIso m.hom (homOfLE h) x).symm)).trans ?_
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
        refine (congrArg (· ≫ _) (Cocone.natIso_toDiagramCocone L hR ψ' _ _ _ (homOfLE h) x)).trans
          ?_
        exact (ψ'.iso (arrow R hR h) _).inv_hom_id_app x
    exact ⟨Φ, ⟨pathCoconeIso S ((R.restriction F E.carrier).preimageIso
      (Cocone.postcompIso i₀ Φ.functor ≪≫ i₁))⟩⟩
  · let e₀ : (R.restriction F E.carrier).obj (P₀.postcomp Φ.functor).cocone ≅
        (R.restriction F E.carrier).obj (P₀.postcomp Φ'.functor).cocone :=
      (R.restriction F E.carrier).mapIso
        { hom := e.hom.hom
          inv := e.inv.hom
          hom_inv_id := SliceCocone.hom_ext fun X f => (PathCocone.appIso e X f).hom_inv_id
          inv_hom_id := SliceCocone.hom_ext fun X f => (PathCocone.appIso e X f).inv_hom_id }
    let e₁ : ψ.postcomp Φ.functor ≅ ψ.postcomp Φ'.functor :=
      (Cocone.postcompIso i₀ Φ.functor).symm ≪≫ e₀ ≪≫ Cocone.postcompIso i₀ Φ'.functor
    obtain ⟨θ, hθ, huniq⟩ := existsUnique_iso_of_cocone hR hσ Φ Φ'
      (fun j => Cocone.appIso e₁ j) fun {i j} h x => by
        have := NatTrans.congr_app (e₁.hom.comm (arrow R hR h) (arrow_incl R hR h)) x
        simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at this
        rw [postcomp_ofDiagramCocone_iso hR Φ h x,
          postcomp_ofDiagramCocone_iso hR Φ' h x] at this
        exact this
    have key : ∀ (η : Φ.functor ≅ Φ'.functor),
        (∀ X f x, η.hom.app ((G₀.leg X f).obj x) = (e.hom.hom.app X f).app x) ↔
          ∀ (j : J) (x : F.obj (R.obj j)), η.hom.app ((σ.app ⟨j⟩).functor.obj x) =
            (e₁.hom.app j).app x := fun η => by
      have hj : ∀ (j : J) (x : F.obj (R.obj j)),
          η.hom.app ((σ.app ⟨j⟩).functor.obj x) = (e₁.hom.app j).app x ↔
            η.hom.app ((G₀.leg (R.obj j) (R.incl j)).obj x) =
              (e.hom.hom.app (R.obj j) (R.incl j)).app x := fun j x => by
        let u := (Cocone.appIso i₀ j).app x
        have hn : Φ.functor.map u.hom ≫ η.hom.app _ = η.hom.app _ ≫ Φ'.functor.map u.hom :=
          η.hom.naturality u.hom
        have he₁ : (e₁.hom.app j).app x = Φ.functor.map u.inv ≫
            (e.hom.hom.app (R.obj j) (R.incl j)).app x ≫ Φ'.functor.map u.hom := rfl
        rw [he₁]
        constructor
        · intro h
          refine (cancel_mono (Φ'.functor.mapIso u).hom).1 ?_
          refine hn.symm.trans ((congrArg (_ ≫ ·) h).trans ?_)
          exact (Φ.functor.mapIso u).hom_inv_id_assoc _
        · intro h
          refine (cancel_epi (Φ.functor.mapIso u).hom).1 (hn.trans ?_)
          refine Eq.trans ?_ ((Φ.functor.mapIso u).hom_inv_id_assoc _).symm
          exact congrArg (· ≫ _) h
      refine ⟨fun h j x => (hj j x).2 (h _ _ x), fun h => ?_⟩
      have hmap : (R.restriction F E.carrier).map (PathCocone.whiskerIso P₀ η).hom.hom =
          (R.restriction F E.carrier).map e.hom.hom :=
        Cocone.hom_ext fun j => NatTrans.ext (funext fun x => (hj j x).1 (h j x))
      intro X f x
      exact congrArg (fun m : (P₀.postcomp Φ.functor).cocone ⟶ (P₀.postcomp Φ'.functor).cocone =>
        (m.app X f).app x) ((R.restriction F E.carrier).map_injective hmap)
    exact ⟨θ, (key θ).2 hθ, fun η hη => huniq η ((key η).1 hη)⟩

/-- A bicolimit over representatives and enough shrinks give a universal cocone with an action of
paths. -/
theorem exists_universal (S : F.ShrinkSystem M) (hσ : IsBicolimit σ) :
    ∃ G : F.PathCocone M D.carrier, L.IsUniversal G := by
  let ψ := Cocone.ofDiagramCocone L hR σ
  let G₀ := (R.restriction F D.carrier).objPreimage ψ
  exact ⟨⟨G₀, S.pathAction G₀⟩, isUniversal_of_restriction hR S hσ ⟨G₀, S.pathAction G₀⟩
    ((R.restriction F D.carrier).objObjPreimageIso ψ)⟩

end LinearStructure

end FactorizationHomology.Bridge.DiskFunctor

end

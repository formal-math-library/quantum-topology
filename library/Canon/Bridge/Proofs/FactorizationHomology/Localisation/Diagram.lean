/-
The diagram of presentable linear categories of a functor on disks over representatives.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.Cocone
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.Representatives
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# The diagram of a functor on disks

A functor on disks whose values are presentable linear categories and whose functors are
cocontinuous and linear gives, over representatives of the disks over `M` ordered by the maps
over `M`, a diagram of presentable linear categories.

## Main results

* `DiskFunctor.LinearStructure`: the structures on the values.
* `DiskFunctor.LinearStructure.diagram`: the diagram.
* `DiskFunctor.Representatives.Cocone.ofDiagramCocone`, `Cocone.toDiagramCocone`: its cocones
  and the cocones on the representatives.
-/

open CategoryTheory Limits Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe vC uC w

open Canon Canon.PresentableLinearCategory

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop}

variable (k : Type w) [CommRing k] in
/-- Presentable linear structures on the values of a functor on disks, for which its functors are
cocontinuous and linear. -/
structure LinearStructure (F : DiskFunctor.{w, w + 1} hC P) where
  /-- The addition of the morphisms at a value. -/
  preadditive : ∀ D, Preadditive (F.obj D)
  /-- The scalars at a value. -/
  linear : ∀ D, @Linear k _ (F.obj D) _ (preadditive D)
  isLocallyPresentable : ∀ D, IsLocallyPresentable.{w} (F.obj D)
  map_additive : ∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1),
    letI := preadditive D; letI := preadditive D'; ((F.map D D').obj ⟨a⟩).Additive
  map_linear : ∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1),
    letI := preadditive D; letI := preadditive D'; letI := linear D; letI := linear D'
    ((F.map D D').obj ⟨a⟩).Linear k
  map_preservesColimits : ∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1),
    PreservesColimitsOfSize.{w, w} ((F.map D D').obj ⟨a⟩)

variable {k : Type w} [CommRing k] {F : DiskFunctor.{w, w + 1} hC P} (L : F.LinearStructure k)

namespace LinearStructure

/-- The presentable linear category at an object. -/
abbrev value (D : {D : C // P D}) : PresentableLinearCategory.{w, w, w + 1} k where
  carrier := F.obj D
  preadditive := L.preadditive D
  linear := L.linear D
  isLocallyPresentable := L.isLocallyPresentable D

/-- The morphism of presentable linear categories of a morphism. -/
abbrev hom {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) : L.value D ⟶ L.value D' where
  functor := (F.map D D').obj ⟨a⟩
  additive := L.map_additive a
  linear := L.map_linear a
  preservesColimits := L.map_preservesColimits a

theorem mapId_comp_of_eq {D D' : {D : C // P D}} {e : D.1 ⟶ D.1} (he : e = 𝟙 D.1)
    (g : D.1 ⟶ D'.1) (h : e ≫ g = g) (x : F.obj D) :
    (F.mapComp e g g h).hom.app x ≫ ((F.map D D').obj ⟨g⟩).map
      ((eqToIso (congrArg (fun a => (F.map D D).obj ⟨a⟩) he) ≪≫ F.mapId D).hom.app x) = 𝟙 _ := by
  subst he
  simpa using F.mapId_comp g x

theorem mapComp_id_of_eq {D D' : {D : C // P D}} {e : D'.1 ⟶ D'.1} (he : e = 𝟙 D'.1)
    (f : D.1 ⟶ D'.1) (h : f ≫ e = f) (x : F.obj D) :
    (F.mapComp f e f h).hom.app x ≫
      (eqToIso (congrArg (fun a => (F.map D' D').obj ⟨a⟩) he) ≪≫ F.mapId D').hom.app
        (((F.map D D').obj ⟨f⟩).obj x) = 𝟙 _ := by
  subst he
  simpa using F.mapComp_id f x

section Diagram

variable {M : C} {J : Type w} [Preorder J] (R : Representatives P M J)
  (hR : ∀ i j, i ≤ j ↔ ∃ a : (R.obj i).1 ⟶ (R.obj j).1, a ≫ R.incl j = R.incl i)

/-- The map of representatives of an inequality. -/
def arrow {i j : J} (h : i ≤ j) : (R.obj i).1 ⟶ (R.obj j).1 :=
  ((hR i j).1 h).choose

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
theorem arrow_incl {i j : J} (h : i ≤ j) : arrow R hR h ≫ R.incl j = R.incl i :=
  ((hR i j).1 h).choose_spec

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
theorem eq_arrow {i j : J} (a : (R.obj i).1 ⟶ (R.obj j).1) (w : a ≫ R.incl j = R.incl i) :
    a = arrow R hR ((hR i j).2 ⟨a, w⟩) :=
  (R.mono j).right_cancellation _ _ (w.trans (arrow_incl R hR _).symm)

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
theorem arrow_refl (i : J) : arrow R hR (le_refl i) = 𝟙 (R.obj i).1 :=
  (eq_arrow R hR (𝟙 _) (Category.id_comp _)).symm

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
theorem arrow_comp {i j l : J} (h : i ≤ j) (h' : j ≤ l) :
    arrow R hR h ≫ arrow R hR h' = arrow R hR (h.trans h') :=
  eq_arrow R hR _ (by rw [Category.assoc, arrow_incl, arrow_incl])

/-- The functor of a representative at the equality with itself is the identity. -/
def arrowId (i : J) :
    (F.map (R.obj i) (R.obj i)).obj ⟨arrow R hR (le_refl i)⟩ ≅ 𝟭 (F.obj (R.obj i)) :=
  eqToIso (congrArg (fun a => (F.map (R.obj i) (R.obj i)).obj ⟨a⟩) (arrow_refl R hR i)) ≪≫
    F.mapId (R.obj i)

/-- The diagram of the values at the representatives. -/
def diagram : LocallyDiscrete J ⥤ᵖ PresentableLinearCategory.{w, w, w + 1} k :=
  pseudofunctorOfIsLocallyDiscrete (fun i => L.value (R.obj i.as))
    (fun f => L.hom (arrow R hR (leOfHom f.as)))
    (fun i => PresentableLinearCategory.isoMk (arrowId R hR i.as))
    (fun f g => PresentableLinearCategory.isoMk
      (F.mapComp _ _ _ (arrow_comp R hR (leOfHom f.as) (leOfHom g.as))))
    (fun {i j l m} f g h => hom₂_ext fun x => by
      have hA := F.mapComp_assoc (arrow R hR (leOfHom f.as)) (arrow R hR (leOfHom g.as))
        (arrow R hR (leOfHom h.as)) _ _ _ (arrow_comp R hR (leOfHom f.as) (leOfHom g.as))
        (arrow_comp R hR (leOfHom g.as) (leOfHom h.as))
        (arrow_comp R hR ((leOfHom f.as).trans (leOfHom g.as)) (leOfHom h.as))
        (arrow_comp R hR (leOfHom f.as) ((leOfHom g.as).trans (leOfHom h.as))) x
      refine Eq.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.id_comp _))) ?_
      erw [reassoc_of% hA, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
      rfl)
    (fun {i j} f => hom₂_ext fun x => by
      refine Eq.trans (congrArg (_ ≫ ·) (Category.comp_id _)) ?_
      exact mapId_comp_of_eq (arrow_refl R hR i.as) _ _ x)
    (fun {i j} f => hom₂_ext fun x => by
      refine Eq.trans (congrArg (_ ≫ ·) (Category.comp_id _)) ?_
      exact mapComp_id_of_eq (arrow_refl R hR j.as) _ _ x)

theorem pushId_diagram (i : J) :
    pushId (L.diagram R hR) i = arrowId R hR i :=
  rfl

theorem pushComp_diagram {i j l : J} (f : i ⟶ j) (g : j ⟶ l) :
    pushComp (L.diagram R hR) f g =
      F.mapComp _ _ _ (arrow_comp R hR (leOfHom f) (leOfHom g)) :=
  rfl

end Diagram

end LinearStructure

namespace Representatives.Cocone

open LinearStructure

variable {M : C} {J : Type w} {R : Representatives P M J}

section Identity

variable {E : Type (w + 1)} [Category.{w} E] (ψ : R.Cocone F E)

/-- The comparison of a cocone on the family at an identity. -/
theorem iso_id (j : J) (x : F.obj (R.obj j)) :
    (ψ.iso (𝟙 (R.obj j).1) (Category.id_comp _)).hom.app x =
      (ψ.app j).map ((F.mapId (R.obj j)).inv.app x) := by
  have h := ψ.iso_comp (𝟙 (R.obj j).1) (𝟙 _) (𝟙 _) (Category.id_comp _) (Category.id_comp _)
    (Category.id_comp _) (Category.id_comp _) x
  rw [cancel_epi] at h
  let I := (ψ.iso (𝟙 (R.obj j).1) (Category.id_comp _)).hom
  have hn := I.naturality ((F.mapId (R.obj j)).hom.app x)
  have h₂ := congrArg (ψ.app j).map (F.mapId_comp (𝟙 (R.obj j).1) x)
  rw [Functor.map_comp] at h₂
  simp only [Functor.comp_map] at hn
  rw [← cancel_epi ((ψ.app j).map ((F.mapId (R.obj j)).hom.app x)), ← Functor.map_comp,
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  refine (hn.trans ?_)
  rw [show I.app (((F.map _ _).obj ⟨𝟙 (R.obj j).1⟩).obj x) = _ from h]
  exact h₂.trans ((ψ.app j).map_id _)

theorem iso_id_of_eq {j : J} {e : (R.obj j).1 ⟶ (R.obj j).1} (he : e = 𝟙 (R.obj j).1)
    (w : e ≫ R.incl j = R.incl j) (x : F.obj (R.obj j)) :
    (ψ.iso e w).hom.app x = (ψ.app j).map
      ((eqToIso (congrArg (fun a => (F.map (R.obj j) (R.obj j)).obj ⟨a⟩) he) ≪≫
        F.mapId (R.obj j)).inv.app x) := by
  subst he
  simpa using ψ.iso_id j x

theorem inv_iso_id_of_eq {j : J} {e : (R.obj j).1 ⟶ (R.obj j).1} (he : e = 𝟙 (R.obj j).1)
    (w : e ≫ R.incl j = R.incl j) (x : F.obj (R.obj j)) :
    (ψ.iso e w).inv.app x = (ψ.app j).map
      ((eqToIso (congrArg (fun a => (F.map (R.obj j) (R.obj j)).obj ⟨a⟩) he) ≪≫
        F.mapId (R.obj j)).hom.app x) := by
  rw [← cancel_epi ((ψ.iso e w).hom.app x), Iso.hom_inv_id_app, ψ.iso_id_of_eq he,
    ← Functor.map_comp, Iso.inv_hom_id_app]
  exact ((ψ.app j).map_id _).symm

theorem inv_iso_comp {i j l : J} (a : (R.obj i).1 ⟶ (R.obj j).1) (b : (R.obj j).1 ⟶ (R.obj l).1)
    (c : (R.obj i).1 ⟶ (R.obj l).1) (hc : a ≫ b = c) (ha : a ≫ R.incl j = R.incl i)
    (hb : b ≫ R.incl l = R.incl j) (hc' : c ≫ R.incl l = R.incl i) (x : F.obj (R.obj i)) :
    (ψ.iso c hc').inv.app x = (ψ.app l).map ((F.mapComp a b c hc).hom.app x) ≫
      (ψ.iso b hb).inv.app (((F.map (R.obj i) (R.obj j)).obj ⟨a⟩).obj x) ≫
        (ψ.iso a ha).inv.app x := by
  rw [← cancel_epi ((ψ.iso c hc').hom.app x), Iso.hom_inv_id_app,
    ← ψ.iso_comp_assoc a b c hc ha hb hc' x, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]

end Identity

/-- The law of a cocone on a diagram, for the inverses of the comparisons. -/
theorem comp_inv_of_eq {A B B' E : Type*} [Category A] [Category B] [Category B'] [Category E]
    {a : A ⥤ B} {b : B ⥤ B'} {c : A ⥤ B'} {p : A ⥤ E} {q : B ⥤ E} {r : B' ⥤ E}
    {θ : c ≅ a ⋙ b} (α : a ⋙ q ≅ p) (β : b ⋙ r ≅ q) (γ : c ⋙ r ≅ p) {x : A}
    (h : γ.hom.app x = r.map (θ.hom.app x) ≫ β.hom.app (a.obj x) ≫ α.hom.app x) :
    (α.inv.app x ≫ q.map (𝟙 _)) ≫ β.inv.app (a.obj x) ≫ r.map (𝟙 _) =
      (γ.inv.app x ≫ r.map (𝟙 _)) ≫ r.map (θ.hom.app x) := by
  simp only [CategoryTheory.Functor.map_id]
  erw [Category.comp_id, Category.comp_id, Category.comp_id]
  rw [← cancel_epi (γ.hom.app x), Iso.hom_inv_id_app_assoc, h]
  simp

variable [Preorder J]
  (hR : ∀ i j, i ≤ j ↔ ∃ a : (R.obj i).1 ⟶ (R.obj j).1, a ≫ R.incl j = R.incl i)

/-- The cocone on the representatives of a cocone on the diagram. -/
def ofDiagramCocone {E : PresentableLinearCategory.{w, w, w + 1} k}
    (σ : L.diagram R hR ⟶ constPseudofunctor _ E) : R.Cocone F E.carrier where
  app j := (σ.app ⟨j⟩).functor
  iso {i j} a w := (natIso σ (homOfLE ((hR i j).2 ⟨a, w⟩))).symm ≪≫
    Functor.isoWhiskerRight (eqToIso (congrArg (fun a => (F.map (R.obj i) (R.obj j)).obj ⟨a⟩)
      (eq_arrow R hR a w).symm)) _
  iso_comp {i j l} a b c hc ha hb hc' x := by
    have key := natIso_comp σ (homOfLE ((hR i j).2 ⟨a, ha⟩)) (homOfLE ((hR j l).2 ⟨b, hb⟩)) x
    obtain ⟨ha', rfl⟩ : ∃ h, a = arrow R hR h := ⟨_, eq_arrow R hR a ha⟩
    obtain ⟨hb', rfl⟩ : ∃ h, b = arrow R hR h := ⟨_, eq_arrow R hR b hb⟩
    obtain ⟨hc'', rfl⟩ : ∃ h, c = arrow R hR h := ⟨_, eq_arrow R hR c hc'⟩
    rw [pushComp_diagram] at key
    exact comp_inv_of_eq (natIso σ (homOfLE ha')) (natIso σ (homOfLE hb'))
      (natIso σ (homOfLE hc'')) key

theorem ofDiagramCocone_iso {E : PresentableLinearCategory.{w, w, w + 1} k}
    (σ : L.diagram R hR ⟶ constPseudofunctor _ E) {i j : J} (f : i ⟶ j) (x : F.obj (R.obj i)) :
    ((ofDiagramCocone L hR σ).iso (arrow R hR (leOfHom f)) (arrow_incl R hR _)).hom.app x =
      (natIso σ f).inv.app x := by
  change (natIso σ f).inv.app x ≫ (σ.app ⟨j⟩).functor.map (𝟙 _) = _
  exact (congrArg (_ ≫ ·) ((σ.app ⟨j⟩).functor.map_id _)).trans (Category.comp_id _)

/-- The cocone on the diagram of a cocone on the representatives with cocontinuous linear
functors. -/
def toDiagramCocone {E : PresentableLinearCategory.{w, w, w + 1} k} (ψ : R.Cocone F E.carrier)
    (ha : ∀ j, letI := L.preadditive (R.obj j); (ψ.app j).Additive)
    (hl : ∀ j, letI := L.preadditive (R.obj j); letI := L.linear (R.obj j)
      (ψ.app j).Linear k)
    (hc : ∀ j, PreservesColimitsOfSize.{w, w} (ψ.app j)) :
    L.diagram R hR ⟶ constPseudofunctor _ E :=
  mkCocone (F := L.diagram R hR)
    (fun j => { functor := ψ.app j, additive := ha j, linear := hl j, preservesColimits := hc j })
    (fun f => (ψ.iso (arrow R hR (leOfHom f)) (arrow_incl R hR _)).symm)
    (fun i x => by
      rw [pushId_diagram]
      exact ψ.inv_iso_id_of_eq (arrow_refl R hR i) _ x)
    (fun {i j l} f g x => by
      rw [pushComp_diagram]
      exact ψ.inv_iso_comp _ _ _ (arrow_comp R hR _ _) (arrow_incl R hR _) (arrow_incl R hR _)
        (arrow_incl R hR _) x)

theorem natIso_toDiagramCocone {E : PresentableLinearCategory.{w, w, w + 1} k}
    (ψ : R.Cocone F E.carrier)
    (ha : ∀ j, letI := L.preadditive (R.obj j); (ψ.app j).Additive)
    (hl : ∀ j, letI := L.preadditive (R.obj j); letI := L.linear (R.obj j)
      (ψ.app j).Linear k)
    (hc : ∀ j, PreservesColimitsOfSize.{w, w} (ψ.app j)) {i j : J} (f : i ⟶ j)
    (x : F.obj (R.obj i)) :
    (natIso (toDiagramCocone L hR ψ ha hl hc) f).hom.app x =
      (ψ.iso (arrow R hR (leOfHom f)) (arrow_incl R hR _)).inv.app x :=
  (natIso_app (F := L.diagram R hR) (toDiagramCocone L hR ψ ha hl hc) f x).trans
    (Category.comp_id _)

end Representatives.Cocone

end FactorizationHomology.Bridge.DiskFunctor

end

/-
Functors and isomorphisms on the base of a trivial fibration.
-/
import Canon.Lemmas.CircleCore.States.Homotopies

/-!
# Descent along trivial fibrations

A map of simplicial spaces that lifts against all monomorphisms is an equivalence of homotopy
categories. So a span whose left leg is such a map gives a functor, and isomorphisms of functors on
the left end are given by their values at the objects that come from the middle.

## Main definitions and results

* `AdditionalLemmas.CircleCore.isoOfTotal`, `AdditionalLemmas.CircleCore.isoOfTotal_app`
* `AdditionalLemmas.CircleCore.spanFunctor`: the functor of a span.
* `AdditionalLemmas.CircleCore.spanIso`, `AdditionalLemmas.CircleCore.spanIso_natural`: its value at an object
  that comes from the middle.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- Equal composites have equal values. -/
theorem objMap_objMap_eq {X Y Y' Z : NUpleSimplicialSpace.{0} 1} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (w : f ≫ g = f' ≫ g') (e : X.Obj) :
    objMap g (objMap f e) = objMap g' (objMap f' e) :=
  congrArg (fun t => objMap t e) w

/-- The functor of a composite, on morphisms. -/
theorem map_comp_map_hom {X Y Z : NUpleSimplicialSpace.{0} 1} (f : X ⟶ Y) (g : Y ⟶ Z)
    {x x' : hoCat X} (φ : x ⟶ x') :
    (hoCat.map g).map ((hoCat.map f).map φ) = (hoCat.map (f ≫ g)).map φ :=
  (eq_of_heq (Functor.hcongr_hom (hoCat.map_comp f g) φ)).symm

variable {P Y Q : NUpleSimplicialSpace.{0} 1} {p : P ⟶ Y}
  (hp : (MorphismProperty.monomorphisms (NUpleSimplicialSpace.{0} 1)).rlp p)
  {D : Type*} [Category* D]

section Isomorphisms

variable {F G : hoCat Y ⥤ D}
  (θ : ∀ e : P.Obj, F.obj (hoCat.mk (objMap p e)) ≅ G.obj (hoCat.mk (objMap p e)))
  (hθ : ∀ (e e' : P.Obj) (φ : hoCat.mk e ⟶ hoCat.mk e'),
    F.map ((hoCat.map p).map φ) ≫ (θ e').hom = (θ e).hom ≫ G.map ((hoCat.map p).map φ))

/-- An isomorphism of functors on the base of a trivial fibration, from its values at the objects
that come from the source. -/
def isoOfTotal : F ≅ G :=
  have := isEquivalence_hoCat_map_of_rlp hp
  ((Functor.whiskeringLeft _ _ D).obj (hoCat.map p)).preimageIso
    (NatIso.ofComponents (fun e => θ e.as) fun φ => hθ _ _ φ)

theorem isoOfTotal_app (e : P.Obj) :
    (isoOfTotal hp θ hθ).app (hoCat.mk (objMap p e)) = θ e := by
  have := isEquivalence_hoCat_map_of_rlp hp
  exact Iso.ext (congrArg (fun t => t.app (hoCat.mk e))
    (((Functor.whiskeringLeft _ _ D).obj (hoCat.map p)).map_preimage
      (NatIso.ofComponents (fun e => θ e.as) fun φ => hθ _ _ φ :
        hoCat.map p ⋙ F ≅ hoCat.map p ⋙ G).hom))

end Isomorphisms

variable (q : P ⟶ Q) (F : hoCat Q ⥤ D)

/-- The functor of a span whose left leg is a trivial fibration, followed by `F`. -/
def spanFunctor : hoCat Y ⥤ D :=
  have := isEquivalence_hoCat_map_of_rlp hp
  (hoCat.map p).inv ⋙ hoCat.map q ⋙ F

variable {q}

/-- Its value at an object that comes from the middle of the span. -/
def spanIso (e : P.Obj) {y : Y.Obj} {z : Q.Obj} (h : objMap p e = y) (h' : objMap q e = z) :
    (spanFunctor hp q F).obj (hoCat.mk y) ≅ F.obj (hoCat.mk z) :=
  have := isEquivalence_hoCat_map_of_rlp hp
  eqToIso (congrArg (fun t => (spanFunctor hp q F).obj (hoCat.mk t)) h.symm) ≪≫
    (hoCat.map q ⋙ F).mapIso ((hoCat.map p).asEquivalence.unitIso.symm.app (hoCat.mk e)) ≪≫
      eqToIso (congrArg (fun t => F.obj (hoCat.mk t)) h')

/-- The value is natural. -/
theorem spanIso_natural {Z : NUpleSimplicialSpace.{0} 1} {e : Z ⟶ P} {y : Z ⟶ Y} {z : Z ⟶ Q}
    (h : e ≫ p = y) (h' : e ≫ q = z) {t t' : Z.Obj} (φ : hoCat.mk t ⟶ hoCat.mk t') :
    (spanFunctor hp q F).map ((hoCat.map y).map φ) ≫ (spanIso hp F (objMap e t')
      (congrArg (fun f => objMap f t') h) (congrArg (fun f => objMap f t') h')).hom =
        (spanIso hp F (objMap e t) (congrArg (fun f => objMap f t) h)
          (congrArg (fun f => objMap f t) h')).hom ≫ F.map ((hoCat.map z).map φ) := by
  subst h h'
  have := isEquivalence_hoCat_map_of_rlp hp
  have key (t : Z.Obj) : (spanIso hp F (objMap e t) (y := objMap (e ≫ p) t)
      (z := objMap (e ≫ q) t) rfl rfl).hom = (hoCat.map q ⋙ F).map
        ((hoCat.map p).asEquivalence.unitIso.inv.app (hoCat.mk (objMap e t))) :=
    (Category.id_comp _).trans (Category.comp_id _)
  exact (congrArg₂ (· ≫ ·) (congrArg (spanFunctor hp q F).map (map_comp_map_hom e p φ).symm)
    (key t')).trans ((((hoCat.map q ⋙ F).map_comp _ _).symm.trans
      ((congrArg (hoCat.map q ⋙ F).map
        ((hoCat.map p).asEquivalence.unitIso.inv.naturality ((hoCat.map e).map φ))).trans
          ((hoCat.map q ⋙ F).map_comp _ _))).trans
            (congrArg₂ (· ≫ ·) (key t).symm (congrArg F.map (map_comp_map_hom e q φ))))

variable {P' Y' : NUpleSimplicialSpace.{0} 1} {p' : P' ⟶ Y'}
  (hp' : (MorphismProperty.monomorphisms (NUpleSimplicialSpace.{0} 1)).rlp p') {g : P' ⟶ P}
  {f : Y' ⟶ Y} {q' : P' ⟶ Q} (w : g ≫ p = p' ≫ f) (w' : g ≫ q = q')

/-- The functor of a span is natural in the span. -/
def spanMap : hoCat.map f ⋙ spanFunctor hp q F ≅ spanFunctor hp' q' F :=
  isoOfTotal hp' (fun e => spanIso hp F (objMap g e) (congrArg (fun t => objMap t e) w)
      (congrArg (fun t => objMap t e) w') ≪≫ (spanIso hp' F e rfl rfl).symm) fun e e' φ => by
    have h₁ := spanIso_natural hp F w w' φ
    have h₂ := spanIso_natural hp' F (Category.id_comp p') (Category.id_comp q') φ
    refine (congrArg (· ≫ _) (congrArg (spanFunctor hp q F).map (map_comp_map_hom p' f φ))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
    exact (Iso.comp_inv_eq _).2 ((Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 h₂)).symm

/-- Its values. -/
def spanMapIso (M : Y'.Obj) {l : Y.Obj} (h : objMap f M = l) :
    (spanFunctor hp q F).obj (hoCat.mk l) ≅ (spanFunctor hp' q' F).obj (hoCat.mk M) :=
  eqToIso (congrArg (fun t => (spanFunctor hp q F).obj (hoCat.mk t)) h.symm) ≪≫
    (spanMap hp F hp' w w').app (hoCat.mk M)

theorem spanMapIso_eq (e : P'.Obj) {M : Y'.Obj} {l : Y.Obj} {z : Q.Obj} (h : objMap f M = l)
    (he : objMap p' e = M) (hz : objMap q' e = z) (he' : objMap p (objMap g e) = l)
    (hz' : objMap q (objMap g e) = z) : spanMapIso hp F hp' w w' M h =
      spanIso hp F (objMap g e) he' hz' ≪≫ (spanIso hp' F e he hz).symm := by
  subst h he hz
  refine (Iso.refl_trans _).trans ?_
  unfold spanMap
  exact isoOfTotal_app hp' _ _ e

theorem spanMapIso_natural {Z : NUpleSimplicialSpace.{0} 1} {M : Z ⟶ Y'} {l : Z ⟶ Y}
    (h : M ≫ f = l) {t t' : Z.Obj} (φ : hoCat.mk t ⟶ hoCat.mk t') :
    (spanFunctor hp q F).map ((hoCat.map l).map φ) ≫
        (spanMapIso hp F hp' w w' (objMap M t') (congrArg (fun f => objMap f t') h)).hom =
      (spanMapIso hp F hp' w w' (objMap M t) (congrArg (fun f => objMap f t) h)).hom ≫
        (spanFunctor hp' q' F).map ((hoCat.map M).map φ) := by
  subst h
  have key (t : Z.Obj) : (spanMapIso hp F hp' w w' (l := objMap (M ≫ f) t) (objMap M t) rfl).hom =
      (spanMap hp F hp' w w').hom.app (hoCat.mk (objMap M t)) := Category.id_comp _
  exact (congrArg₂ (· ≫ ·) (congrArg (spanFunctor hp q F).map (map_comp_map_hom M f φ).symm)
    (key t')).trans (((spanMap hp F hp' w w').hom.naturality ((hoCat.map M).map φ)).trans
      (congrArg (· ≫ _) (key t).symm))

/-- Maps of spans compose. -/
theorem spanMapIso_comp {P₁ Y₁ : NUpleSimplicialSpace.{0} 1} {p₁ : P₁ ⟶ Y₁}
    (hp₁ : (MorphismProperty.monomorphisms (NUpleSimplicialSpace.{0} 1)).rlp p₁) {g₁ : P₁ ⟶ P'}
    {f₁ : Y₁ ⟶ Y'} {q₁ : P₁ ⟶ Q} (w₁ : g₁ ≫ p' = p₁ ≫ f₁) (w₁' : g₁ ≫ q' = q₁) {g₂ : P₁ ⟶ P}
    (hg : g₁ ≫ g = g₂) {f₂ : Y₁ ⟶ Y} (hf : f₁ ≫ f = f₂) {T : Y₁.Obj} {M : Y'.Obj} {l : Y.Obj}
    (h : objMap f M = l) (hM : objMap f₁ T = M) :
    spanMapIso hp F hp' w w' M h ≪≫ spanMapIso hp' F hp₁ w₁ w₁' T hM =
      spanMapIso hp F hp₁ (g := g₂) (f := f₂)
        (by rw [← hg, ← hf, Category.assoc, w, reassoc_of% w₁])
        (by rw [← hg, Category.assoc, w', w₁']) T (by rw [← h, ← hM, ← hf]; rfl) := by
  subst hg hf h hM
  obtain ⟨s, hs⟩ := exists_section hp₁
  have he : objMap p₁ (objMap s T) = T := congrArg (fun t => objMap t T) hs
  have h₁ := (objMap_objMap_eq w₁ (objMap s T)).trans (congrArg (objMap f₁) he)
  have h₂ := congrArg (fun t => objMap t (objMap s T)) w₁'
  rw [spanMapIso_eq hp F hp' w w' (objMap g₁ (objMap s T)) rfl h₁ h₂
    ((objMap_objMap_eq w _).trans (congrArg (objMap f) h₁))
      ((congrArg (fun t => objMap t (objMap g₁ (objMap s T))) w').trans h₂),
    spanMapIso_eq hp' F hp₁ w₁ w₁' (objMap s T) rfl he rfl h₁ h₂,
    spanMapIso_eq hp F hp₁ _ _ (objMap s T) _ he rfl]
  · simp only [Iso.trans_assoc, Iso.symm_self_id_assoc]
    rfl

end AdditionalLemmas.CircleCore

end

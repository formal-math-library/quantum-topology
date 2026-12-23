import Canon.Lemmas.Checks.Localization.Evaluation
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.CoherentReindex

/-!
# Restriction along a functor of shapes on localisations

Let the morphisms of the localisation of a category of diagrams of simplicial sets be the path
components of the simplicial sets of homotopy coherent natural transformations.  Restriction of the
diagrams along a functor of shapes induces a functor of the localisations, and on morphisms it is
the restriction of coherent transformations.

## Main definitions and results

* `Checks.DiagramLocalization.restriction`: the restriction of coherent transformations.
* `Checks.DiagramLocalization.restriction_eq`: it is the induced functor.
-/

universe u v v'

open CategoryTheory Simplicial Opposite HigherCat

namespace Checks.DiagramLocalization

variable {D D' : Type} [SmallCategory D] [SmallCategory D']

/-- Restriction of coherent transformations along a functor of shapes, between diagrams identified
with the restricted ones. -/
def restriction (s : D' ⥤ D) {F G : D ⥤ SSet.{u}} {F' G' : D' ⥤ SSet.{u}} (i : F' ≅ s ⋙ F)
    (j : G' ≅ s ⋙ G) : coherentNat F G ⟶ coherentNat F' G' :=
  coherentNat.reindex s F G ≫ coherentNat.precomp i.hom _ ≫ coherentNat.postcomp _ j.inv

variable {C C' H H' : Type*} [Category* C] [Category* C'] [Category.{v} H] [Category.{v'} H']
  {U : C ⥤ D ⥤ SSet.{u}} {U' : C' ⥤ D' ⥤ SSet.{u}} {s : D' ⥤ D} {R : C ⥤ C'}
  (i : R ⋙ U' ≅ U ⋙ (Functor.whiskeringLeft _ _ SSet.{u}).obj s)

/-- Restriction commutes with composition in front. -/
theorem precomp_restriction {a a' b : C} (f : a ⟶ a') :
    coherentNat.precomp (U.map f) (U.obj b) ≫ restriction s (i.app a) (i.app b) =
      restriction s (i.app a') (i.app b) ≫ coherentNat.precomp (U'.map (R.map f)) _ := by
  have h : coherentNat.precomp (Functor.whiskerLeft s (U.map f)) (s ⋙ U.obj b) ≫
      coherentNat.precomp (i.hom.app a) _ =
        coherentNat.precomp (i.hom.app a') _ ≫ coherentNat.precomp (U'.map (R.map f)) _ := by
    rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp]
    exact congrArg (coherentNat.precomp · _) (i.hom.naturality f).symm
  simp only [restriction, Category.assoc, coherentNat.precomp_postcomp]
  exact congrArg (coherentNat.reindex s _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _)))

/-- The identity restricts to the identity. -/
theorem restriction_id (b : C) : (restriction s (i.app b) (i.app b)).app _
    (coherentNat.ofNatTrans (𝟙 (U.obj b))) = coherentNat.ofNatTrans (𝟙 _) := by
  refine (congrArg ((coherentNat.postcomp _ (i.app b).inv).app _)
    ((coherentNat.precomp_ofNatTrans (i.app b).hom (𝟙 (s ⋙ U.obj b))).trans
      (congrArg coherentNat.ofNatTrans (Category.comp_id (i.app b).hom)))).trans ?_
  exact (coherentNat.postcomp_ofNatTrans _ _).trans
    (congrArg coherentNat.ofNatTrans (i.app b).hom_inv_id)

/-- **Restriction along a functor of shapes is the induced functor of the localisations.** -/
theorem restriction_eq (L : C ⥤ H) (W : MorphismProperty C) [L.IsLocalization W] (L' : C' ⥤ H')
    {R' : H ⥤ H'} (q : L ⋙ R' ≅ R ⋙ L') {b : C}
    (e : ∀ a, (L.obj a ⟶ L.obj b) → SSet.π₀ (coherentNat (U.obj a) (U.obj b)))
    (he : e b (𝟙 _) = SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 _)))
    (he' : ∀ {a a' : C} (g : a ⟶ a') (m : L.obj a' ⟶ L.obj b),
      e a (L.map g ≫ m) = SSet.mapπ₀ (coherentNat.precomp (U.map g) (U.obj b)) (e a' m))
    (c : ∀ a, (L'.obj a ⟶ L'.obj (R.obj b)) ≃
      SSet.π₀ (coherentNat (U'.obj a) (U'.obj (R.obj b))))
    (hc : c _ (𝟙 _) = SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 _)))
    (hc' : ∀ {a a' : C'} (g : a ⟶ a') (m : L'.obj a' ⟶ L'.obj (R.obj b)),
      c a (L'.map g ≫ m) = SSet.mapπ₀ (coherentNat.precomp (U'.map g) _) (c a' m))
    {a : C} (m : L.obj a ⟶ L.obj b) :
    c (R.obj a) (q.inv.app a ≫ R'.map m ≫ q.hom.app b) =
      SSet.mapπ₀ (restriction s (i.app a) (i.app b)) (e a m) := by
  let r (a : C) := SSet.mapπ₀ (restriction s (i.app a) (i.app b))
  let φ (a : C) (m : ULift.{v'} (L.obj a ⟶ L.obj b)) :
      ULift.{v} (R'.obj (L.obj a) ⟶ R'.obj (L.obj b)) :=
    ⟨q.hom.app a ≫ (c (R.obj a)).symm (r a (e a m.down)) ≫ q.inv.app b⟩
  have hφ {a a' : C} (f : a ⟶ a') (m : L.obj a' ⟶ L.obj b) :
      φ a ⟨L.map f ≫ m⟩ = ⟨R'.map (L.map f) ≫ (φ a' ⟨m⟩).down⟩ := by
    refine ULift.ext _ _ ?_
    have h : (c (R.obj a)).symm (r a (e a (L.map f ≫ m))) =
        L'.map (R.map f) ≫ (c (R.obj a')).symm (r a' (e a' m)) := by
      refine (c _).injective (((c _).apply_symm_apply _).trans (Eq.trans ?_ (hc' _ _).symm))
      rw [Equiv.apply_symm_apply, he']
      refine (SSet.mapπ₀_comp_apply _ _ _).symm.trans ((congrArg (SSet.mapπ₀ · (e a' m))
        (precomp_restriction i f)).trans (SSet.mapπ₀_comp_apply _ _ _))
    change q.hom.app a ≫ (c (R.obj a)).symm (r a (e a (L.map f ≫ m))) ≫ q.inv.app b =
      R'.map (L.map f) ≫ q.hom.app a' ≫ _
    rw [h, Category.assoc]
    exact (q.hom.naturality_assoc f _).symm
  have h : φ a ⟨m⟩ = ⟨R'.map m ≫ (φ b ⟨𝟙 _⟩).down⟩ :=
    (congrArg (φ a ⟨·⟩) (Category.comp_id m).symm).trans
      (LocalizedHom.app_map_eq L W (F := yoneda.obj (L.obj b) ⋙ uliftFunctor.{v'})
        (G := (R'.op ⋙ yoneda.obj (R'.obj (L.obj b))) ⋙ uliftFunctor.{v}) φ
        (fun f x => hφ f x.down) m ⟨𝟙 _⟩)
  have h₁ : (c (R.obj b)).symm (r b (e b (𝟙 _))) = 𝟙 _ :=
    (c _).injective (((c _).apply_symm_apply _).trans ((congrArg (r b) he).trans
      ((congrArg SSet.π₀.mk (restriction_id i b)).trans hc.symm)))
  have h₂ : R'.map m = q.hom.app a ≫ (c (R.obj a)).symm (r a (e a m)) ≫ q.inv.app b := by
    refine Eq.trans ?_ (congrArg ULift.down h).symm
    change R'.map m = R'.map m ≫ q.hom.app b ≫ (c (R.obj b)).symm (r b (e b (𝟙 _))) ≫ q.inv.app b
    rw [h₁]
    exact (Category.comp_id _).symm.trans (congrArg (R'.map m ≫ ·)
      ((q.hom_inv_id_app b).symm.trans (congrArg (q.hom.app b ≫ ·) (Category.id_comp _).symm)))
  refine (congrArg (c _) ?_).trans ((c (R.obj a)).apply_symm_apply _)
  rw [h₂, Category.assoc, Category.assoc, q.inv_hom_id_app]
  exact (q.inv_hom_id_app_assoc a _).trans (Category.comp_id _)

end Checks.DiagramLocalization

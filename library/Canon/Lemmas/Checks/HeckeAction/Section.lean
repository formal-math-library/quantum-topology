import Canon.Lemmas.Checks.HeckeAction.BaseColours
import Canon.Lemmas.Checks.HeckeAction.ConstantFamily
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.TensorUnitTransport
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# The module of a family with constant colours

Over base colours with one label, the families of a module over the operad of Hecke actions are the
module again.

## Main results

* `LanglandsStatement.ConstantAction.isPullback_liftSection`: a family is its base change along a
  map of bases with a section, over that section.
* `LanglandsStatement.ConstantAction.isEquivalence_lift_of_forall`: factors without content may be
  left out.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace LanglandsStatement.ConstantAction

open HeckeActionOperad

variable {V M : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {s : M ⟶ NMarked.{u + 1} Unit} {r : M ⟶ V}

theorem nerveMap_baseColours_comp : nerveMap baseColours.{u + 1} ≫ colourPositions =
    𝟙 NFin.{u + 1} :=
  congrArg (fun F : FinPtd.{u + 1} ⥤ FinPtd.{u + 1} => nerveMap F) baseColours_comp

theorem nerveMap_baseActions_comp : nerveMap baseActions.{u + 1} ≫ actingPositions =
    𝟙 (NMarked.{u + 1} Unit) :=
  congrArg (fun F : MarkedFin.{u + 1} Unit ⥤ MarkedFin.{u + 1} Unit => nerveMap F)
    baseActions_actingPoints

theorem nerveMap_baseActions_algebraPart : nerveMap baseActions.{u + 1} ≫ nerveMap algebraPart =
    NMarked.collapse ≫ nerveMap baseColours :=
  congrArg (fun F : MarkedFin.{u + 1} Unit ⥤ FactorisationOperad.{u + 1} => nerveMap F)
    baseActions_algebraPart

/-- A family as its own base change along a map of bases with a section. -/
abbrev liftSection {E S T : SSet.{u}} (p : E ⟶ S) (f : T ⟶ S) (g : S ⟶ T)
    (h : g ≫ f = 𝟙 S) : E ⟶ pullback p f :=
  pullback.lift (𝟙 E) (p ≫ g) ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
    ((congrArg (p ≫ ·) h.symm).trans (Category.assoc _ _ _).symm)))

/-- A section of a map of bases gives the family over the first base back. -/
theorem isPullback_liftSection {E S T : SSet.{u}} (p : E ⟶ S) (f : T ⟶ S) (g : S ⟶ T)
    (h : g ≫ f = 𝟙 S) : IsPullback (liftSection p f g h) p (pullback.snd p f) g := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback p f)
  rw [pullback.lift_fst, h]
  exact IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩

/-- Over the section, the base change of a simplex is the simplex. -/
theorem fst_app_liftSection {E S T : SSet.{u}} (p : E ⟶ S) (f : T ⟶ S) (g : S ⟶ T)
    (h : g ≫ f = 𝟙 S) {Δ : SimplexCategoryᵒᵖ} (x : E.obj Δ) :
    (pullback.fst p f).app Δ ((liftSection p f g h).app Δ x) = x :=
  congrArg (fun φ : E ⟶ E => φ.app Δ x) (pullback.lift_fst _ _ _)

/-- A factor in which all objects are equivalent may be left out. -/
theorem isEquivalence_lift_of_forall {X Y Z T : SSet.{u}} [Quasicategory Y] [Quasicategory Z]
    {a : X ⟶ Y} {b : X ⟶ Z} {c : X ⟶ T} (h : IsEquivalence (lift a (lift c b))) (t : T _⦋0⦌)
    (hT : ∀ {W : SSet.{u}} (f g : W ⟶ T), AreNaturallyEquivalent f g) :
    IsEquivalence (lift a b) := by
  obtain ⟨hX, -, r, h₁, h₂⟩ := h
  let j : Y ⊗ Z ⟶ Y ⊗ T ⊗ Z := Y ◁ lift (const t) (𝟙 Z)
  have hj : AreNaturallyEquivalent (lift a (lift c b)) (lift a b ≫ j) := by
    have e : lift a b ≫ j = lift a (lift (const t) b) := by
      rw [lift_whiskerLeft, comp_lift, Category.comp_id, comp_const]
    exact e ▸ (areNaturallyEquivalent_refl a).prod_lift
      ((hT c _).prod_lift (areNaturallyEquivalent_refl b))
  refine ⟨hX, quasicategory_tensorObj Y Z, j ≫ r, ?_, ?_⟩
  · exact h₁.trans ((Category.assoc (lift a b) j r) ▸ hj.comp_right r)
  · have h₃ := (h₂.comp_left j).comp_right (Y ◁ snd T Z)
    have e₁ : (j ≫ r ≫ lift a (lift c b)) ≫ Y ◁ snd T Z = (j ≫ r) ≫ lift a b := by
      rw [Category.assoc, Category.assoc, Category.assoc, lift_whiskerLeft, lift_snd]
    have e₂ : (j ≫ 𝟙 _) ≫ Y ◁ snd T Z = 𝟙 _ := by
      rw [Category.comp_id, ← MonoidalCategory.whiskerLeft_comp, lift_snd,
        MonoidalCategory.whiskerLeft_id]
    exact e₂ ▸ e₁ ▸ h₃

/-- The empty tuple of a symmetric monoidal infinity-category: there is one, up to equivalence. -/
theorem exists_vertex_fibre_zero {C : SSet.{u}} {p : C ⟶ NFin.{u}} (hp : IsSymmetricMonoidal p)
    {v : NFin.{u} _⦋0⦌} (hv : v = NFin.pt 0) : ∃ _ : (fibre p v : SSet.{u}) _⦋0⦌,
      ∀ {W : SSet.{u}} (f g : W ⟶ fibre p v), AreNaturallyEquivalent f g := by
  subst hv
  obtain ⟨F, -, -, -, G, -⟩ := hp.segal 0
  exact ⟨G.app _ (SSet.yonedaEquiv (Pi.lift fun i : Fin 0 => i.elim0)), fun f g =>
    hp.areNaturallyEquivalent_of_rho (G := fun i : Fin 0 => i.elim0) (fun i => i.elim0)
      fun i => i.elim0⟩

/-- The colours of a module are read over base colours. -/
theorem liftSection_toColours (h : r ≫ q = s ≫ NMarked.collapse) :
    liftSection s actingPositions _ nerveMap_baseActions_comp.{u} ≫ toColours h =
      r ≫ liftSection q colourPositions _ nerveMap_baseColours_comp := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, toColours, pullback.lift_fst,
      pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id, Category.id_comp]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap algebraPart)
        (pullback.lift_snd _ _ _)).trans ((Category.assoc _ _ _).trans
          ((congrArg (s ≫ ·) nerveMap_baseActions_algebraPart).trans ?_)))))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap baseColours) h.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (r ≫ ·) (pullback.lift_snd _ _ _).symm).trans
        (Category.assoc _ _ _).symm)))

/-- The comparison of the bases. -/
abbrev baseSection (q : V ⟶ NFin.{u + 1}) : pullback q (NMarked.collapse.{u + 1} (ι := Unit)) ⟶
    pullback (coloursBase q) (nerveMap algebraPart.{u + 1}) :=
  pullback.lift (pullback.fst _ _ ≫ liftSection q colourPositions _ nerveMap_baseColours_comp)
    (pullback.snd _ _ ≫ nerveMap baseActions) ((Category.assoc _ _ _).trans
      ((congrArg (pullback.fst _ _ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap baseColours)
          pullback.condition).trans ((Category.assoc _ _ _).trans
            ((congrArg (pullback.snd _ _ ≫ ·) nerveMap_baseActions_algebraPart.symm).trans
              (Category.assoc _ _ _).symm))))))

theorem isPullback_baseSection : IsPullback (baseSection q) (pullback.snd q NMarked.collapse)
    (pullback.snd (coloursBase q) (nerveMap algebraPart.{u + 1})) (nerveMap baseActions) := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  refine Eq.mpr (congrArg₂ (fun a b => IsPullback a _ _ b) (pullback.lift_fst _ _ _)
    nerveMap_baseActions_algebraPart) ?_
  exact (IsPullback.of_hasPullback q NMarked.collapse).paste_horiz
    (isPullback_liftSection q colourPositions _ nerveMap_baseColours_comp)

/-- Over base colours the map to the fibre product of the bases is that of the module. -/
theorem isPullback_liftSection_lift (h : r ≫ q = s ≫ NMarked.collapse) :
    IsPullback (liftSection s actingPositions _ nerveMap_baseActions_comp.{u})
      (pullback.lift r s h)
      (pullback.lift (toColours h) (objectsBase s) (toColours_comp h)) (baseSection q) := by
  refine IsPullback.of_bot (v₂₁ := pullback.snd _ _) (v₂₂ := pullback.snd _ _)
    (h₃₁ := nerveMap baseActions) ?_ ?_ isPullback_baseSection
  · exact Eq.mpr (congrArg₂ (fun a b => IsPullback _ a b _) (pullback.lift_snd _ _ _)
      (pullback.lift_snd _ _ _)) (isPullback_liftSection s actingPositions _
        nerveMap_baseActions_comp.{u})
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
        pullback.lift_fst_assoc, liftSection_toColours h]
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((pullback.lift_snd _ _ _).trans ?_))
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap baseActions)
          (pullback.lift_snd _ _ _))))).symm

end LanglandsStatement.ConstantAction

end

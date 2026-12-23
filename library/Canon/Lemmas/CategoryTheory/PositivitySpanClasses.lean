import Canon.Lemmas.CategoryTheory.PositivitySpan
import Mathlib.CategoryTheory.HomCongr

/-!
# Classes of maps into constant spans

For an object `Z` the constant span `(F Z, F Z, Z)` has identity legs. When `F` preserves weak
equivalences and the leg of a span `X` to its bulk is a weak equivalence, a class of maps from `X`
to the constant span is the same as a class of maps from the positive object of `X` to `Z`. The
restriction along a map of spans is transported along isomorphisms in the localization.

## Main statements

* `PositivitySpan.bijective_toPositive`: classes into a constant span are their positive parts.
* `PositivitySpan.bijective_restrict_congr`: transport of the bijectivity of a restriction.
-/

universe v v' u u'

open CategoryTheory

noncomputable section

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

namespace PositivitySpan

/-- The constant span `(F Z, F Z, Z)`. -/
@[simps]
def constant (F : D ⥤ C) (Z : D) : PositivitySpan F where
  bulk := F.obj Z
  boundary := F.obj Z
  positive := Z
  incl := 𝟙 _
  proj := 𝟙 _

/-- The constant spans, as a functor. -/
def constantFunctor (F : D ⥤ C) : D ⥤ PositivitySpan F where
  obj := constant F
  map g :=
    { bulk := F.map g, boundary := F.map g, positive := g
      incl_comm := (Category.id_comp _).trans (Category.comp_id _).symm
      proj_comm := (Category.id_comp _).trans (Category.comp_id _).symm }
  map_id _ := Hom.ext (F.map_id _) (F.map_id _) rfl
  map_comp _ _ := Hom.ext (F.map_comp _ _) (F.map_comp _ _) rfl

/-- The span with the boundary in place of the bulk. -/
def boundarySpan (F : D ⥤ C) : PositivitySpan F ⥤ PositivitySpan F where
  obj Y := { Y with bulk := Y.boundary, incl := 𝟙 _ }
  map f :=
    { bulk := f.boundary, boundary := f.boundary, positive := f.positive
      incl_comm := (Category.id_comp _).trans (Category.comp_id _).symm
      proj_comm := f.proj_comm }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map from the span with the boundary in place of the bulk to the span itself. -/
def boundarySpanTo (F : D ⥤ C) : boundarySpan F ⟶ 𝟭 (PositivitySpan F) where
  app Y :=
    { bulk := Y.incl, boundary := 𝟙 _, positive := 𝟙 _
      incl_comm := by simp [boundarySpan]
      proj_comm := by simp [boundarySpan] }
  naturality _ _ f := Hom.ext f.incl_comm.symm
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The map from the span with the boundary in place of the bulk to the constant span on the
positive object. -/
def boundarySpanToConstant (F : D ⥤ C) :
    boundarySpan F ⟶ positiveFunctor F ⋙ constantFunctor F where
  app Y :=
    { bulk := Y.proj, boundary := Y.proj, positive := 𝟙 _
      incl_comm := (Category.id_comp _).trans (Category.comp_id _).symm
      proj_comm := congrArg (Y.proj ≫ ·) (F.map_id _) }
  naturality _ _ f := Hom.ext f.proj_comm.symm f.proj_comm.symm
    ((Category.comp_id _).trans (Category.id_comp _).symm)

variable {F : D ⥤ C} {WC : MorphismProperty C} {WD : MorphismProperty D}

/-- The positive part, as a functor of the localizations. -/
abbrev positiveLift : (weakEquivalences F WC WD).Localization ⥤ WD.Localization :=
  Localization.Construction.lift (positiveFunctor F ⋙ WD.Q)
    fun _ _ f hf => WD.Q_inverts f.positive hf.2.2

/-- The positive part of a map of spans. -/
theorem toPositive_map {X Y : PositivitySpan F} (f : X ⟶ Y) :
    toPositive (WC := WC) (WD := WD) ((weakEquivalences F WC WD).Q.map f) = WD.Q.map f.positive :=
  (Category.id_comp _).trans rfl

/-- The positive part of a composite. -/
theorem toPositive_comp {X Y Z : PositivitySpan F} (x : Classes WC WD X Y)
    (y : Classes WC WD Y Z) :
    toPositive (x ≫ y : Classes WC WD X Z) = toPositive x ≫ toPositive y :=
  positiveLift.map_comp x y

/-- The positive part of a restriction. -/
theorem toPositive_restrict {X Y Z : PositivitySpan F} (r : Y ⟶ X) (x : Classes WC WD X Z) :
    toPositive (restrict r x) = WD.Q.map r.positive ≫ toPositive x :=
  (toPositive_comp _ x).trans (congrArg (· ≫ _) (toPositive_map r))

/-- Classes of maps into a constant span are their positive parts, on a span whose leg to the bulk
is a weak equivalence. -/
theorem bijective_toPositive [WC.ContainsIdentities] [WD.ContainsIdentities]
    (hF : ∀ ⦃A B : D⦄ (g : A ⟶ B), WD g → WC (F.map g)) {X : PositivitySpan F} (hX : WC X.incl)
    (Z : D) :
    Function.Bijective (toPositive : Classes WC WD X (constant F Z) → _) := by
  let W := weakEquivalences F WC WD
  let K : WD.Localization ⥤ W.Localization :=
    Localization.Construction.lift (constantFunctor F ⋙ W.Q)
      fun _ _ g hg => W.Q_inverts _ ⟨hF g hg, hF g hg, hg⟩
  let B : W.Localization ⥤ W.Localization :=
    Localization.Construction.lift (boundarySpan F ⋙ W.Q)
      fun _ _ f hf => W.Q_inverts _ ⟨hf.2.1, hf.2.1, hf.2.2⟩
  let e : B ⟶ 𝟭 W.Localization := Localization.Construction.natTransExtension
    { app := fun Y => W.Q.map ((boundarySpanTo F).app Y)
      naturality := fun Y Y' f => (W.Q.map_comp _ _).symm.trans
        ((congrArg W.Q.map ((boundarySpanTo F).naturality f)).trans (W.Q.map_comp _ _)) }
  let P : W.Localization ⥤ WD.Localization := positiveLift
  let τ : B ⟶ P ⋙ K := Localization.Construction.natTransExtension
    { app := fun Y => W.Q.map ((boundarySpanToConstant F).app Y)
      naturality := fun Y Y' f => (W.Q.map_comp _ _).symm.trans
        ((congrArg W.Q.map ((boundarySpanToConstant F).naturality f)).trans (W.Q.map_comp _ _)) }
  have he : ∀ Y, e.app (W.Q.obj Y) = W.Q.map ((boundarySpanTo F).app Y) := fun Y =>
    congr_app (Localization.Construction.whiskerLeft_natTransExtension _) Y
  have hτ : ∀ Y, τ.app (W.Q.obj Y) = W.Q.map ((boundarySpanToConstant F).app Y) := fun Y =>
    congr_app (Localization.Construction.whiskerLeft_natTransExtension _) Y
  have hXw : W ((boundarySpanTo F).app X) := ⟨hX, WC.id_mem _, WD.id_mem _⟩
  let i := Localization.Construction.wIso ((boundarySpanTo F).app X) hXw
  let L : (WD.Q.obj X.positive ⟶ WD.Q.obj Z) → Classes WC WD X (constant F Z) := fun v =>
    i.inv ≫ W.Q.map ((boundarySpanToConstant F).app X) ≫ K.map v
  have hL : ∀ y, L (toPositive y) = y := fun y => by
    have hc : (boundarySpanToConstant F).app (constant F Z) =
        (boundarySpanTo F).app (constant F Z) := Hom.ext rfl rfl rfl
    have h₁ := τ.naturality y
    have h₂ := e.naturality y
    rw [hτ, hτ, hc] at h₁
    rw [he, he] at h₂
    refine (congrArg (i.inv ≫ ·) (h₁.symm.trans h₂)).trans ?_
    exact i.inv_hom_id_assoc y
  have hP : ∀ v, toPositive (L v) = v := fun v => by
    have hK : P.map (K.map v) = v := by
      have h := Functor.congr_hom (Localization.Construction.uniq (K ⋙ P) (𝟭 _) rfl) v
      exact h.trans ((Category.id_comp _).trans (Category.comp_id _))
    have hi : P.map i.hom = 𝟙 _ := (toPositive_map _).trans (WD.Q.map_id _)
    have hi' : P.map i.inv = 𝟙 _ := by
      have h := (P.map_comp i.hom i.inv).symm.trans (by rw [i.hom_inv_id, P.map_id])
      rw [hi] at h
      exact (Category.id_comp _).symm.trans h
    refine (P.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hi' ((P.map_comp _ _).trans
      (congrArg₂ (· ≫ ·) ((toPositive_map _).trans (WD.Q.map_id _)) hK))).trans ?_)
    exact (Category.id_comp _).trans (Category.id_comp _)
  exact ⟨fun y y' h => (hL y).symm.trans ((congrArg L h).trans (hL y')), fun v => ⟨L v, hP v⟩⟩

/-- The bijectivity of restriction along a map passes along isomorphisms in the localization of
the two spans and of the target. -/
theorem bijective_restrict_congr {X Y X' Y' Z Z' : PositivitySpan F} (r : Y ⟶ X) (r' : Y' ⟶ X')
    (a : (weakEquivalences F WC WD).Q.obj X ≅ (weakEquivalences F WC WD).Q.obj X')
    (b : (weakEquivalences F WC WD).Q.obj Y ≅ (weakEquivalences F WC WD).Q.obj Y')
    (c : (weakEquivalences F WC WD).Q.obj Z ≅ (weakEquivalences F WC WD).Q.obj Z')
    (h : b.hom ≫ (weakEquivalences F WC WD).Q.map r' =
      (weakEquivalences F WC WD).Q.map r ≫ a.hom)
    (hr : Function.Bijective (restrict r' : Classes WC WD X' Z' → Classes WC WD Y' Z')) :
    Function.Bijective (restrict r : Classes WC WD X Z → Classes WC WD Y Z) := by
  have e : (b.homCongr c) ∘ (restrict r : Classes WC WD X Z → Classes WC WD Y Z) =
      restrict r' ∘ (a.homCongr c) := by
    funext x
    have h' : b.inv ≫ (weakEquivalences F WC WD).Q.map r =
        (weakEquivalences F WC WD).Q.map r' ≫ a.inv :=
      (Iso.eq_comp_inv a).2 (by rw [Category.assoc, ← h, Iso.inv_hom_id_assoc])
    simp only [Function.comp_apply, restrict, Iso.homCongr_apply]
    refine (congrArg (b.inv ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ _) h').trans (Category.assoc _ _ _)
  have he : Function.Bijective ((b.homCongr c) ∘ (restrict r : Classes WC WD X Z → _)) :=
    e ▸ hr.comp (a.homCongr c).bijective
  exact ((b.homCongr c).comp_bijective _).1 he

end PositivitySpan

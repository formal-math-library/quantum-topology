import Canon.Lemmas.CategoryTheory.PositivitySpanClasses

/-!
# The squares of a class of maps of spans

A class of maps of spans over a functor `F` that preserves weak equivalences has components at the
bulk, the boundary and the positive object, and the two squares of the legs commute in the
localization.

## Main statements

* `PositivitySpan.exists_boundary`: the boundary component and the two squares.
* `PositivitySpan.toBulk_restrict`: the bulk component of a restriction.
-/

universe v v' u u'

open CategoryTheory

noncomputable section

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {F : D ⥤ C}
  {WC : MorphismProperty C} {WD : MorphismProperty D}

namespace PositivitySpan

/-- The bulk part, as a functor of the localizations. -/
abbrev bulkLift : (weakEquivalences F WC WD).Localization ⥤ WC.Localization :=
  Localization.Construction.lift (bulkFunctor F ⋙ WC.Q)
    fun _ _ f hf => WC.Q_inverts f.bulk hf.1

/-- The bulk part of a map of spans. -/
theorem toBulk_map {X Y : PositivitySpan F} (f : X ⟶ Y) :
    toBulk (WC := WC) (WD := WD) ((weakEquivalences F WC WD).Q.map f) = WC.Q.map f.bulk :=
  (Category.id_comp _).trans rfl

/-- The bulk part of a restriction. -/
theorem toBulk_restrict {X Y Z : PositivitySpan F} (r : Y ⟶ X) (x : Classes WC WD X Z) :
    toBulk (restrict r x) = WC.Q.map r.bulk ≫ toBulk x :=
  ((bulkLift (F := F) (WC := WC) (WD := WD)).map_comp _ x).trans
    (congrArg (· ≫ _) (toBulk_map r))

/-- A class of maps of spans has a component at the boundary, with which the squares of both legs
commute. -/
theorem exists_boundary (hF : WD.IsInvertedBy (F ⋙ WC.Q)) {X Z : PositivitySpan F}
    (y : Classes WC WD X Z) :
    ∃ b : WC.Q.obj X.boundary ⟶ WC.Q.obj Z.boundary,
      WC.Q.map X.incl ≫ toBulk y = b ≫ WC.Q.map Z.incl ∧
        b ≫ WC.Q.map Z.proj =
          WC.Q.map X.proj ≫ (Localization.Construction.lift (F ⋙ WC.Q) hF).map (toPositive y) := by
  let W := weakEquivalences F WC WD
  let B : W.Localization ⥤ WC.Localization :=
    Localization.Construction.lift (boundarySpan F ⋙ bulkFunctor F ⋙ WC.Q)
      fun _ _ f hf => WC.Q_inverts f.boundary hf.2.1
  let G := Localization.Construction.lift (F ⋙ WC.Q) hF
  let τ : B ⟶ bulkLift := Localization.Construction.natTransExtension
    { app := fun Y => WC.Q.map Y.incl
      naturality := fun Y Y' f => (WC.Q.map_comp _ _).symm.trans
        ((congrArg WC.Q.map f.incl_comm.symm).trans (WC.Q.map_comp _ _)) }
  let σ : B ⟶ positiveLift ⋙ G := Localization.Construction.natTransExtension
    { app := fun Y => WC.Q.map Y.proj
      naturality := fun Y Y' f => (WC.Q.map_comp _ _).symm.trans
        ((congrArg WC.Q.map f.proj_comm.symm).trans (WC.Q.map_comp _ _)) }
  have hτ : ∀ Y, τ.app (W.Q.obj Y) = WC.Q.map Y.incl := fun Y =>
    congr_app (Localization.Construction.whiskerLeft_natTransExtension _) Y
  have hσ : ∀ Y, σ.app (W.Q.obj Y) = WC.Q.map Y.proj := fun Y =>
    congr_app (Localization.Construction.whiskerLeft_natTransExtension _) Y
  have h₁ := τ.naturality y
  have h₂ := σ.naturality y
  rw [hτ, hτ] at h₁
  rw [hσ, hσ] at h₂
  exact ⟨B.map y, h₁.symm, h₂⟩

end PositivitySpan

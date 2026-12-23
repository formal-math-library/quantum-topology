/-
Induction of p-DG modules is left adjoint to restriction.
-/
import Canon.Lemmas.Checks.PDG.Resolution
import Mathlib.CategoryTheory.Functor.Derived.Adjunction
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived

/-!
# Derived induction and restriction

For every morphism `φ : B → A` of p-DG algebras over a field there is an induction
`D(B) → D(A)`, which on modules left orthogonal to the quasi-isomorphisms is `A ⊗_B -`
(`Checks.PDGResolution.exists_isInduction`), and the inductions are exactly the left adjoints of the
restriction `D(A) → D(B)` (`Checks.PDGResolution.isInduction_iff_adjunction`).
-/

noncomputable section

open CategoryTheory

namespace Checks.PDGResolution

open PDG

section General

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {D₁ : Type u₃} [Category.{v₃} D₁] {D₂ : Type u₄} [Category.{v₄} D₂]

/-- If every object receives a morphism of `W` from a left orthogonal one, it does so
functorially. -/
theorem exists_resolution_functor {W : MorphismProperty C₁}
    (h : ∀ X : C₁, ∃ (Y : C₁) (e : Y ⟶ X), W e ∧ W.LeftOrthogonal Y) :
    ∃ (R : C₁ ⥤ C₁) (ε : R ⟶ 𝟭 C₁), (∀ X, W (ε.app X)) ∧ ∀ X, W.LeftOrthogonal (R.obj X) := by
  choose R e he hR using h
  choose m hm using fun (X Y : C₁) (f : X ⟶ Y) => (hR X (e Y) (he Y)).2 (e X ≫ f)
  dsimp only at hm
  exact ⟨{ obj := R
           map := fun {X Y} f => m X Y f
           map_id := fun X => (hR X (e X) (he X)).1 (by simp [hm])
           map_comp := fun {X Y Z} f g => (hR X (e Z) (he Z)).1 (by simp [hm, reassoc_of% hm]) },
    { app := e, naturality := fun X Y f => hm X Y f }, he, hR⟩

/-- A left derived functor does not change the values on orthogonal objects, if there are enough of
them. -/
theorem isIso_app_of_leftOrthogonal {W : MorphismProperty C₁} (L : C₁ ⥤ D₁) [L.IsLocalization W]
    {S : C₁ ⥤ D₂} {R : C₁ ⥤ C₁} (ε : R ⟶ 𝟭 C₁) (hε : ∀ X, W (ε.app X))
    (hR : ∀ X, W.LeftOrthogonal (R.obj X)) {S' : D₁ ⥤ D₂} (θ : L ⋙ S' ⟶ S)
    [S'.IsLeftDerivedFunctor θ W] {Y : C₁} (hY : W.LeftOrthogonal Y) : IsIso (θ.app Y) := by
  obtain ⟨F, θ', hF, hθ'⟩ :=
    MorphismProperty.exists_isLeftDerivedFunctor_of_leftOrthogonal L S ε hε hR
  have := hθ' _ hY
  have h := Functor.leftDerivedNatTrans_app S' F θ θ' W (𝟙 _) Y
  have hi : IsIso (Functor.leftDerivedNatTrans S' F θ θ' W (𝟙 _)) :=
    inferInstanceAs (IsIso (Functor.leftDerivedNatIso S' F θ θ' W (Iso.refl _)).hom)
  rw [NatTrans.id_app, Category.comp_id] at h
  rw [← h]
  infer_instance

/-- A left derived functor of a left adjoint is left adjoint to the functor that the right adjoint
induces on the localisations, if there are enough orthogonal objects. -/
theorem nonempty_adjunction_of_isLeftDerivedFunctor {W₁ : MorphismProperty C₁}
    {W₂ : MorphismProperty C₂} (L₁ : C₁ ⥤ D₁) [L₁.IsLocalization W₁] (L₂ : C₂ ⥤ D₂)
    [L₂.IsLocalization W₂] {S : C₁ ⥤ C₂} {T : C₂ ⥤ C₁} (adj : S ⊣ T) {S' : D₁ ⥤ D₂} {T' : D₂ ⥤ D₁}
    (sq : T ⋙ L₁ ≅ L₂ ⋙ T') {R : C₁ ⥤ C₁} (ε : R ⟶ 𝟭 C₁) (hε : ∀ X, W₁ (ε.app X))
    (hR : ∀ X, W₁.LeftOrthogonal (R.obj X)) (θ : L₁ ⋙ S' ⟶ S ⋙ L₂)
    [S'.IsLeftDerivedFunctor θ W₁] : Nonempty (S' ⊣ T') := by
  have : (S' ⋙ T').IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight θ T') W₁ :=
    Functor.isLeftDerivedFunctor_of_isIso_app L₁ W₁ ε hε _ _ fun X => by
      have := isIso_app_of_leftOrthogonal L₁ ε hε hR θ (hR X)
      dsimp
      infer_instance
  have : T'.IsRightDerivedFunctor sq.hom W₂ :=
    Functor.isRightDerivedFunctor_of_inverts W₂ T' sq.symm
  have : (T' ⋙ S').IsRightDerivedFunctor
      (Functor.whiskerRight sq.hom S' ≫ (Functor.associator _ _ _).hom) W₂ :=
    Functor.isRightDerivedFunctor_of_inverts W₂ _
      (Functor.isoWhiskerRight sq S' ≪≫ Functor.associator _ _ _).symm
  exact ⟨adj.derived W₁ W₂ θ sq.hom⟩

end General

section Field

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}

/-- Over a field the modules of the homotopy category are resolved functorially by orthogonal
ones. -/
theorem exists_homotopy_resolution (B : Alg k p δ) :
    ∃ (R : HomotopyCategory B ⥤ HomotopyCategory B) (ε : R ⟶ 𝟭 (HomotopyCategory B)),
      (∀ X, quasiIso B (ε.app X)) ∧ ∀ X, (quasiIso B).LeftOrthogonal (R.obj X) :=
  exists_resolution_functor fun X => by
    obtain ⟨P, f, -, hf, hP⟩ := exists_resolution X.as
    exact ⟨_, (toHomotopy B).map f, ⟨f, hf, rfl⟩, hP⟩

variable (φ : AlgHom B A)

/-- There is an induction along every morphism of p-DG algebras over a field. -/
theorem exists_isInduction : ∃ F : DerivedCategory B ⥤ DerivedCategory A, IsInduction φ F := by
  obtain ⟨R, ε, hε, hR⟩ := exists_homotopy_resolution B
  obtain ⟨F, θ, hθ, -⟩ := MorphismProperty.exists_isLeftDerivedFunctor_of_leftOrthogonal
    (quasiIso B).Q (inductionTensorHomotopy φ ⋙ (quasiIso A).Q) ε hε hR
  exact ⟨F, θ, hθ⟩

/-- **The inductions along `φ` are the left adjoints of the restriction along `φ`.** -/
theorem isInduction_iff_adjunction (F : DerivedCategory B ⥤ DerivedCategory A) :
    IsInduction φ F ↔ Nonempty (F ⊣ restrictDerived φ) := by
  obtain ⟨R, ε, hε, hR⟩ := exists_homotopy_resolution B
  refine ⟨fun ⟨θ, hθ⟩ => ?_, fun ⟨adj⟩ => isInduction_of_adjunction φ adj ε hε hR⟩
  let F' : (quasiIso B).Localization ⥤ (quasiIso A).Localization := F
  let θ' : (quasiIso B).Q ⋙ F' ⟶ inductionTensorHomotopy φ ⋙ (quasiIso A).Q := θ
  have : F'.IsLeftDerivedFunctor θ' (quasiIso B) := hθ
  exact nonempty_adjunction_of_isLeftDerivedFunctor (W₁ := quasiIso B) (W₂ := quasiIso A)
    (quasiIso B).Q (quasiIso A).Q (AlgHom.inductionHomotopyAdjunction φ)
    (T' := restrictDerived φ) (eqToIso (Localization.Construction.fac _ _)).symm ε hε hR θ'

end Field

end Checks.PDGResolution

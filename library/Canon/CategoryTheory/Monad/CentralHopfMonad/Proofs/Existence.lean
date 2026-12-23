/-
Proof that the centralizer of a rigid category is a Hopf monad.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.Statements
import Canon.Lemmas.CategoryTheory.CentralMonad.Antipode
import Canon.Lemmas.CategoryTheory.CentralMonad.Fusion
import Canon.Lemmas.CategoryTheory.CentralMonad.Bimonad
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# The central Hopf monad exists

* `CategoryTheory.Centralizer.exists_unique_structure_isHopfMonad_proved`.
-/

universe w w' v u

namespace CategoryTheory.Centralizer

open MonoidalCategory Limits CentralMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The monad of every structure on a centralizer is a Hopf monad: its fusion operators are
those of the conjugation coends. -/
theorem Structure.isHopfMonad {Z : Centralizer C} (s : Z.Structure) :
    s.toMonad.IsHopfMonad := by
  have := s.isBimonad
  refine { isIso_leftFusion := fun X Y => ?_, isIso_rightFusion := fun X Y => ?_ }
  · change IsIso (s.δ X ((Z.cowedge Y).pt) ≫ (Z.cowedge X).pt ◁ s.μ.app Y)
    rw [s.δ_eq, s.μ_app]
    exact isIso_comul_mu_left Z.conjCoend X Y
  · change IsIso (s.δ ((Z.cowedge X).pt) Y ≫ s.μ.app X ▷ (Z.cowedge Y).pt)
    rw [s.δ_eq, s.μ_app]
    exact isIso_comul_mu_right Z.conjCoend X Y

/-- The left antipode of the central Hopf monad. -/
noncomputable def Structure.leftAntipode {Z : Centralizer C} (s : Z.Structure) :
    s.toMonad.LeftAntipode where
  app X := CentralMonad.antipode Z.conjCoend X
  naturality f := by
    change Z.map (rightAdjointMate (Z.map f)) ≫ _ = _
    rw [map_eq, map_eq]
    exact antipode_naturality Z.conjCoend f
  evaluation X := by
    change Z.map (rightAdjointMate (s.η.app X) ▷ X ≫ ε_ X (Xᘁ : C)) ≫ s.ε =
      s.δ _ X ≫ (Z.map (rightAdjointMate (s.μ.app X)) ≫
        CentralMonad.antipode Z.conjCoend (Z.cowedge X).pt) ▷ (Z.cowedge X).pt ≫
          ε_ (Z.cowedge X).pt ((Z.cowedge X).ptᘁ : C)
    rw [s.η_app, s.μ_app, s.ε_eq, s.δ_eq, map_eq, map_eq]
    exact antipode_evaluation Z.conjCoend X
  coevaluation X := by
    change s.ε ≫ η_ X (Xᘁ : C) ≫ s.η.app X ▷ (Xᘁ : C) =
      Z.map (η_ (Z.cowedge X).pt ((Z.cowedge X).ptᘁ : C)) ≫ s.δ _ _ ≫ (s.μ.app X ⊗ₘ _)
    rw [s.η_app, s.μ_app, s.ε_eq, s.δ_eq, map_eq]
    exact antipode_coevaluation Z.conjCoend X

/-- The right antipode of the central Hopf monad. -/
noncomputable def Structure.rightAntipode {Z : Centralizer C} (s : Z.Structure) :
    s.toMonad.RightAntipode where
  app X := CentralMonad.antipode' Z.conjCoend X
  naturality f := by
    change Z.map (leftAdjointMate (Z.map f)) ≫ _ = _
    rw [map_eq, map_eq]
    exact antipode'_naturality Z.conjCoend f
  evaluation X := by
    change Z.map (X ◁ leftAdjointMate (s.η.app X) ≫ ε_ (ᘁX : C) X) ≫ s.ε =
      s.δ X _ ≫ (Z.cowedge X).pt ◁ (Z.map (leftAdjointMate (s.μ.app X)) ≫
        CentralMonad.antipode' Z.conjCoend (Z.cowedge X).pt) ≫
          ε_ (ᘁ((Z.cowedge X).pt)) (Z.cowedge X).pt
    rw [s.η_app, s.μ_app, s.ε_eq, s.δ_eq, map_eq, map_eq]
    exact antipode'_evaluation Z.conjCoend X
  coevaluation X := by
    change s.ε ≫ η_ (ᘁX : C) X ≫ (ᘁX : C) ◁ s.η.app X =
      Z.map (η_ (ᘁ((Z.cowedge X).pt)) (Z.cowedge X).pt) ≫ s.δ _ _ ≫ (_ ⊗ₘ s.μ.app X)
    rw [s.η_app, s.μ_app, s.ε_eq, s.δ_eq, map_eq]
    exact antipode'_coevaluation Z.conjCoend X

/-- Existence of the central Hopf monad.

Route: each `∨Y ⊗ - ⊗ Y` is a left adjoint, since tensoring with a dualisable object is one
(`CategoryTheory.tensorLeftAdjunction`, `CategoryTheory.tensorRightAdjunction`). The extended
factorization property of the source is the universality of the coends
(`CategoryTheory.Centralizer.existsUnique_desc`), applied twice for `Z(Z(V))`
(`CategoryTheory.CentralMonad.u_u_hom_ext`). As in the source it gives the structure maps, their
uniqueness (`CategoryTheory.Centralizer.uniqueStructure`) and the laws of the monad and of the
comonoidal structure (`CategoryTheory.Centralizer.Structure.μ_assoc`,
`CategoryTheory.Centralizer.Structure.δ_assoc`). Departures: that the multiplication is comonoidal
is not computed on the universal families: it follows since `Z(V)` carries the free central object,
the left adjoint of the forgetful functor of the centre (`CategoryTheory.CentralMonad.mu_comul`).
For the antipodes the source cites the isomorphism of the category of modules of `Z` with the
centre, the duals there, and the theorem that a bimonad has antipodes when its modules have duals;
here only the action of `Z` on a central object (`CategoryTheory.CentralMonad.counit`) and the duals
of the centre are used: the antipodes are the actions on the duals of free central objects
(`CategoryTheory.CentralMonad.antipode`, `CategoryTheory.CentralMonad.antipode'`), and their laws
are checked. The fusion operators, which are invertible in the source because there are antipodes,
are inverted through the half-braidings (`CategoryTheory.CentralMonad.isIso_comul_mu_left`,
`CategoryTheory.CentralMonad.isIso_comul_mu_right`). -/
theorem exists_unique_structure_isHopfMonad_proved (Z : Centralizer C) :
    (∀ (Y : C) (J : Type w) [Category.{w'} J],
      PreservesColimitsOfShape J (tensorLeft (Yᘁ : C) ⋙ tensorRight Y)) ∧
    Nonempty (Unique Z.Structure) ∧
    ∀ s : Z.Structure,
      ((∀ V, Z.functor.map (s.μ.app V) ≫ s.μ.app V = s.μ.app (Z.functor.obj V) ≫ s.μ.app V) ∧
        (∀ V, s.η.app (Z.functor.obj V) ≫ s.μ.app V = 𝟙 _) ∧
        ∀ V, Z.functor.map (s.η.app V) ≫ s.μ.app V = 𝟙 _) ∧
      ((∀ U V W, s.δ (U ⊗ V) W ≫ s.δ U V ▷ Z.functor.obj W ≫ (α_ _ _ _).hom =
          Z.functor.map (α_ U V W).hom ≫ s.δ U (V ⊗ W) ≫ Z.functor.obj U ◁ s.δ V W) ∧
        (∀ V, (λ_ (Z.functor.obj V)).inv =
          Z.functor.map (λ_ V).inv ≫ s.δ (𝟙_ C) V ≫ s.ε ▷ Z.functor.obj V) ∧
        ∀ V, (ρ_ (Z.functor.obj V)).inv =
          Z.functor.map (ρ_ V).inv ≫ s.δ V (𝟙_ C) ≫ Z.functor.obj V ◁ s.ε) ∧
      s.toMonad.IsHopfMonad ∧
      Nonempty s.toMonad.LeftAntipode ∧ Nonempty s.toMonad.RightAntipode := by
  refine ⟨fun Y J _ => ?_, ⟨Z.uniqueStructure⟩, fun s =>
    ⟨⟨s.μ_assoc, s.η_μ, s.map_η_μ⟩, ⟨s.δ_assoc, s.δ_left_counit, s.δ_right_counit⟩,
      s.isHopfMonad, ⟨s.leftAntipode⟩, ⟨s.rightAntipode⟩⟩⟩
  have := (tensorLeftAdjunction Y (Yᘁ : C)).leftAdjoint_preservesColimits.{w', w}
  have := (tensorRightAdjunction Y (Yᘁ : C)).leftAdjoint_preservesColimits.{w', w}
  infer_instance

end CategoryTheory.Centralizer

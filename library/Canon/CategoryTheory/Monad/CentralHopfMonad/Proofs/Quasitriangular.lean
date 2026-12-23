/-
Proof that the central Hopf monad is quasitriangular.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.Proofs.Existence
import Canon.CategoryTheory.Monad.CentralHopfMonad.Proofs.ModulesBraiding
import Canon.CategoryTheory.Monad.CentralHopfMonad.Statements
import Canon.Lemmas.CategoryTheory.CentralMonad.OfCentralizerRMatrix

/-!
# The central Hopf monad is quasitriangular

* `CategoryTheory.Centralizer.Structure.isRMatrix`: the canonical family is an R-matrix.
* `CategoryTheory.Centralizer.isRMatrix_rMatrix_proved`.
-/

universe v u

namespace CategoryTheory.Centralizer

open MonoidalCategory CentralMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {Z : Centralizer C}

/-- The canonical family of the central Hopf monad is an R-matrix. -/
theorem Structure.isRMatrix (s : Z.Structure) [s.toMonad.IsHopfMonad] :
    s.toMonad.IsRMatrix s.rMatrix where
  natural {X X' Y Y'} f g := by
    change _ ≫ s.rMatrix X' Y' = s.rMatrix X Y ≫ (Z.map g ⊗ₘ Z.map f)
    rw [s.rMatrix_eq, s.rMatrix_eq, map_eq, map_eq]
    exact rMatrix_naturality Z.conjCoend f g
  comm_δ X Y := by
    change Z.map (s.rMatrix X Y) ≫ s.δ _ _ ≫ (s.μ.app Y ⊗ₘ s.μ.app X) =
      s.δ X Y ≫ s.rMatrix _ _ ≫ (s.μ.app Y ⊗ₘ s.μ.app X)
    rw [s.rMatrix_eq, s.rMatrix_eq, s.δ_eq, s.δ_eq, s.μ_app, s.μ_app, map_eq]
    exact rMatrix_comul Z.conjCoend X Y
  tensor_left X Y W := by
    change s.rMatrix _ W ≫ (Z.cowedge W).pt ◁ s.δ X Y = _ ≫ X ◁ s.rMatrix Y W ≫ _ ≫
      s.rMatrix X (Z.cowedge W).pt ▷ _ ≫ (s.μ.app W ▷ _) ▷ _ ≫ _
    rw [s.rMatrix_eq, s.rMatrix_eq, s.rMatrix_eq, s.δ_eq, s.μ_app]
    have h := rMatrix_tensor_left Z.conjCoend X Y W
    rw [tensorHom_id] at h
    exact h
  tensor_right X Y W := by
    change s.rMatrix X _ ≫ s.δ Y W ▷ (Z.cowedge X).pt = _ ≫ s.rMatrix X Y ▷ W ≫ _ ≫
      (Z.cowedge Y).pt ◁ s.rMatrix (Z.cowedge X).pt W ≫
        (Z.cowedge Y).pt ◁ (Z.cowedge W).pt ◁ s.μ.app X ≫ _
    rw [s.rMatrix_eq, s.rMatrix_eq, s.rMatrix_eq, s.δ_eq, s.μ_app]
    exact rMatrix_tensor_right Z.conjCoend X Y W
  unit_left X := by
    change s.rMatrix _ X ≫ (Z.cowedge X).pt ◁ s.ε ≫ _ = _ ≫ s.η.app X
    rw [s.rMatrix_eq, s.ε_eq, s.η_app]
    change ((Z.conjCoend (𝟙_ C)).u X ≫ (Z.conjCoend X).ι ▷ (Z.conjCoend (𝟙_ C)).T) ≫
      (Z.conjCoend X).T ◁ comulUnit Z.conjCoend ≫ (ρ_ (Z.conjCoend X).T).hom =
        (λ_ X).hom ≫ (Z.conjCoend X).ι
    rw [Category.assoc, ← whisker_exchange_assoc, ← Category.assoc, u_comulUnit]
    simp
  unit_right X := by
    change s.rMatrix X _ ≫ s.ε ▷ (Z.cowedge X).pt ≫ _ = _ ≫ s.η.app X
    rw [s.rMatrix_eq, s.ε_eq, s.η_app]
    change ((Z.conjCoend X).u (𝟙_ C) ≫ (Z.conjCoend (𝟙_ C)).ι ▷ (Z.conjCoend X).T) ≫
      comulUnit Z.conjCoend ▷ (Z.conjCoend X).T ≫ (λ_ (Z.conjCoend X).T).hom =
        (ρ_ X).hom ≫ (Z.conjCoend X).ι
    rw [Category.assoc, ← comp_whiskerRight_assoc, ι_comulUnit, id_whiskerRight, Category.id_comp]
    simp [ConjCoend.ι]

/-- Quasitriangularity of the central Hopf monad.

Route: the structure is that of the monad of free central objects
(`CategoryTheory.Centralizer.uniqueStructure`, `Structure.isHopfMonad`), and its laws are checked on
the universal families (`Structure.μ_assoc`, `Structure.δ_assoc`). `R_{X,Y}` is the universal family
followed by the inclusion; the three identities are checked on the universal family
(`CentralMonad.rMatrix_comul`, `CentralMonad.rMatrix_tensor_left`,
`CentralMonad.rMatrix_tensor_right`), where the source carries the braiding of the centre to the
modules by its theorem on doubles of Hopf monads and reads `R` off by its theorem that braidings of
modules are R-matrices. The morphism `(s ⊗ r) R_{M,N}` is the half-braiding of the module `(M, r)`,
hence invertible (`CentralMonad.isIso_rMatrix_action`), and the hexagons are its multiplicativity.
-/
theorem isRMatrix_rMatrix_proved (Z : Centralizer C) :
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
      ∃ _ : s.toMonad.IsHopfMonad,
      s.toMonad.IsRMatrix s.rMatrix ∧
      letI := Monad.Algebra.monoidalCategory (T := s.toMonad)
      ∃ b : BraidedCategory s.toMonad.Algebra, ∀ M N : s.toMonad.Algebra,
        (b.braiding M N).hom.f = s.rMatrix M.A N.A ≫ (N.a ⊗ₘ M.a) :=
  ⟨⟨Z.uniqueStructure⟩, fun s =>
    have := s.isHopfMonad
    ⟨⟨s.μ_assoc, s.η_μ, s.map_η_μ⟩, ⟨s.δ_assoc, s.δ_left_counit, s.δ_right_counit⟩,
      this, s.isRMatrix, s.modulesBraiding, s.modulesBraidingIso_hom_f⟩⟩

end CategoryTheory.Centralizer

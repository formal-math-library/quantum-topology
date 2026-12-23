/-
The central Hopf monad of a rigid category, its R-matrix, and the centre as its modules.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.Monad
import Canon.CategoryTheory.Monad.CentralHopfMonad.RMatrix

/-!
# Statements on the central Hopf monad

For a rigid monoidal category `C` with a centralizer `Z`:

* `CategoryTheory.Centralizer.exists_unique_structure_isHopfMonad`: `Z` is a Hopf monad;
* `CategoryTheory.Centralizer.isRMatrix_rMatrix`: it is quasitriangular, and its modules are
  braided;
* `CategoryTheory.Centralizer.center_isomorphic_modules`: the centre is isomorphic to its
  category of modules as a braided monoidal category.
-/

universe w w' v u

namespace CategoryTheory.Centralizer

open MonoidalCategory Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- Existence of the central Hopf monad: in a rigid category the functors `∨Y ⊗ - ⊗ Y` preserve
colimits, and for every choice `Z` of the coends `∫^X ∨X ⊗ V ⊗ X` there is exactly one structure
`(μ, η, Z₂, Z₀)` with the defining equations on the legs; it satisfies the laws of a monad and
of an opmonoidal functor, and with it `Z` is a bimonad whose fusion operators are invertible,
that is, a Hopf monad, and it has a left and a right antipode.

Catalogue: qt-thm-w-existence-of-the-central-hopf-monad-double-of-th
First proved or stated (we believe): Day, Street (2007), Centres of monoidal categories of functors (the monad); Bruguières, Virelizier (2012), Quantum double of Hopf monads and categorical centers (Hopf monad structure). -/
theorem exists_unique_structure_isHopfMonad (Z : Centralizer C) :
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
      Nonempty s.toMonad.LeftAntipode ∧ Nonempty s.toMonad.RightAntipode := sorry

/-- Quasitriangularity of the central Hopf monad: the equations on the legs alone have exactly
one solution `(μ, η, Z₂, Z₀)`, which then satisfies the laws of a monad and of an opmonoidal
functor and makes `Z` a Hopf monad, the family `R_{X,Y} = (η_Y ⊗ i^X_Y)(coev_Y ⊗ X ⊗ Y)` is an
R-matrix for it, and `(s ⊗ r) R_{M,N}` for modules `(M, r)`, `(N, s)` is a braiding of the
monoidal category of modules.

Catalogue: qt-thm-w-quasitriangularity-of-the-central-hopf-monad-of
First proved or stated (we believe): Bruguières, Virelizier (2012), Quantum double of Hopf monads and categorical centers. -/
theorem isRMatrix_rMatrix (Z : Centralizer C) :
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
        (b.braiding M N).hom.f = s.rMatrix M.A N.A ≫ (N.a ⊗ₘ M.a) := sorry

/-- The centre of a rigid category is isomorphic to the category of modules of its central Hopf
monad: `(M, σ) ↦ (M, r_σ)`, with `r_σ` the only morphism with
`r_σ i^M_Y = (ev_Y ⊗ M)(∨Y ⊗ σ_Y)`, is a functor over `C`, an isomorphism of categories that is
strict monoidal and carries the braiding of the centre to `(s ⊗ r) R_{M,N}`, which is a braiding
of the modules.

Catalogue: qt-thm-w-centre-of-a-rigid-category-is-isomorphic-to-modu
First proved or stated (we believe): Day, Street (2007), Centres of monoidal categories of functors; Bruguières, Virelizier (2012), Quantum double of Hopf monads and categorical centers. -/
theorem center_isomorphic_modules (Z : Centralizer C) :
    Nonempty (Unique Z.Structure) ∧
    ∀ s : Z.Structure, ∃ _ : s.toMonad.IsBimonad,
      letI := Monad.Algebra.monoidalCategory (T := s.toMonad)
      (∀ M : Center C, ∃! r : (Z.cowedge M.1).pt ⟶ M.1,
        ∀ Y : C, Z.ι M.1 Y ≫ r =
          (α_ _ _ _).hom ≫ (Yᘁ : C) ◁ (M.2.β Y).hom ≫ (α_ _ _ _).inv ≫ ε_ Y Yᘁ ▷ M.1 ≫
            (λ_ M.1).hom) ∧
      ∃ (b : BraidedCategory s.toMonad.Algebra)
        (r : Center.forget C ⋙ s.toMonad.toFunctor ⟶ Center.forget C)
        (hu : ∀ M, s.toMonad.η.app ((Center.forget C).obj M) ≫ r.app M = 𝟙 _)
        (ha : ∀ M, s.toMonad.μ.app ((Center.forget C).obj M) ≫ r.app M =
          s.toMonad.map (r.app M) ≫ r.app M),
        (∀ M N : s.toMonad.Algebra,
          (b.braiding M N).hom.f = s.rMatrix M.A N.A ≫ (N.a ⊗ₘ M.a)) ∧
        (∀ M : Center C, r.app M = Z.centerAction M) ∧
        letI := b
        let F := s.toMonad.liftToAlgebra (Center.forget C) r hu ha
        F ⋙ s.toMonad.forget = Center.forget C ∧
        (∃ G : s.toMonad.Algebra ⥤ Center C, F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _) ∧
        ∃ _ : F.Braided,
          (Functor.LaxMonoidal.ε F).f = 𝟙 (𝟙_ C) ∧
          ∀ M N : Center C, (Functor.LaxMonoidal.μ F M N).f = 𝟙 (M.1 ⊗ N.1) := sorry

end CategoryTheory.Centralizer

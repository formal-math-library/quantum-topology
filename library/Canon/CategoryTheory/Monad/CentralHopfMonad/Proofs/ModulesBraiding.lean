/-
The braiding of the modules of the central Hopf monad.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.Monad
import Canon.Lemmas.CategoryTheory.CentralMonad.OfCentralizerRMatrix
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braiding of the modules of the central Hopf monad

For a structure on a centralizer of a rigid category the morphisms `(s ⊗ r) R_{M,N}` are the
components of a braiding of the monoidal category of modules.
-/

open CategoryTheory MonoidalCategory CentralMonad

universe v u

namespace CategoryTheory.Centralizer.Structure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
variable {Z : Centralizer C} (s : Z.Structure)

/-- The action of a module as an action of the monad of conjugation coends: unital. -/
theorem algebra_unit (M : s.toMonad.Algebra) : (Z.conjCoend M.A).ι ≫ M.a = 𝟙 M.A :=
  (s.η_app M.A).symm ▸ M.unit

/-- The action of a module as an action of the monad of conjugation coends: associative. -/
theorem algebra_assoc (M : s.toMonad.Algebra) :
    CentralMonad.map Z.conjCoend M.a ≫ M.a = mu Z.conjCoend M.A ≫ M.a := by
  rw [← s.μ_app, ← map_eq]
  exact M.assoc.symm

/-- A morphism of modules commutes with the actions. -/
theorem algebra_hom {M N : s.toMonad.Algebra} (f : M ⟶ N) :
    CentralMonad.map Z.conjCoend f.f ≫ N.a = M.a ≫ f.f := by
  rw [← map_eq]
  exact f.h

/-- The braiding morphism of two modules is that of the monad of conjugation coends. -/
theorem rMatrix_tensorHom_eq (M N : s.toMonad.Algebra) :
    s.rMatrix M.A N.A ≫ (N.a ⊗ₘ M.a) =
      CentralMonad.rMatrix Z.conjCoend M.A N.A ≫ (N.a ⊗ₘ M.a) := by
  rw [rMatrix_eq]
  rfl

variable [s.toMonad.IsBimonad]

attribute [local instance] Monad.Algebra.monoidalCategory

/-- The isomorphism of modules `(s ⊗ r) R_{M,N}`. -/
noncomputable def modulesBraidingIso (M N : s.toMonad.Algebra) : M ⊗ N ≅ N ⊗ M :=
  haveI : IsIso (s.rMatrix M.A N.A ≫ (N.a ⊗ₘ M.a)) := by
    rw [rMatrix_tensorHom_eq]
    exact isIso_rMatrix_action Z.conjCoend M.a N.a (s.algebra_unit M) (s.algebra_assoc M)
      (s.algebra_unit N)
  Monad.Algebra.isoMk (asIso (s.rMatrix M.A N.A ≫ (N.a ⊗ₘ M.a))) (by
    show Z.map (s.rMatrix M.A N.A ≫ (N.a ⊗ₘ M.a)) ≫ s.δ N.A M.A ≫ (N.a ⊗ₘ M.a) =
      (s.δ M.A N.A ≫ (M.a ⊗ₘ N.a)) ≫ s.rMatrix M.A N.A ≫ (N.a ⊗ₘ M.a)
    rw [map_eq, rMatrix_tensorHom_eq, δ_eq, δ_eq]
    exact rMatrix_action_linear Z.conjCoend M.a N.a (s.algebra_assoc M) (s.algebra_assoc N))

/-- The underlying morphism of `modulesBraidingIso`. -/
theorem modulesBraidingIso_hom_f (M N : s.toMonad.Algebra) :
    (s.modulesBraidingIso M N).hom.f = s.rMatrix M.A N.A ≫ (N.a ⊗ₘ M.a) :=
  rfl

/-- The underlying morphism of `modulesBraidingIso`, as a family of the first action. -/
theorem modulesBraidingIso_hom_f' (M N : s.toMonad.Algebra) :
    (s.modulesBraidingIso M N).hom.f =
      CentralMonad.rMatrix Z.conjCoend M.A N.A ≫ (N.a ⊗ₘ M.a) :=
  rMatrix_tensorHom_eq s M N

/-- The braiding of the modules of the central Hopf monad. -/
@[instance_reducible]
noncomputable def modulesBraiding : BraidedCategory s.toMonad.Algebra where
  braiding := s.modulesBraidingIso
  braiding_naturality_right M {N N'} g := Monad.Algebra.Hom.ext (by
    show (𝟙 M.A ⊗ₘ g.f) ≫ (s.modulesBraidingIso M N').hom.f =
      (s.modulesBraidingIso M N).hom.f ≫ (g.f ⊗ₘ 𝟙 M.A)
    rw [modulesBraidingIso_hom_f', modulesBraidingIso_hom_f']
    exact rMatrix_action_natural Z.conjCoend M.a M.a N.a N'.a (𝟙 _) g.f
      (by rw [CentralMonad.map_id]; exact (Category.id_comp _).trans (Category.comp_id _).symm) (s.algebra_hom g))
  braiding_naturality_left {M M'} f N := Monad.Algebra.Hom.ext (by
    show (f.f ⊗ₘ 𝟙 N.A) ≫ (s.modulesBraidingIso M' N).hom.f =
      (s.modulesBraidingIso M N).hom.f ≫ (𝟙 N.A ⊗ₘ f.f)
    rw [modulesBraidingIso_hom_f', modulesBraidingIso_hom_f']
    exact rMatrix_action_natural Z.conjCoend M.a M'.a N.a N.a f.f (𝟙 _) (s.algebra_hom f)
      (by rw [CentralMonad.map_id]; exact (Category.id_comp _).trans (Category.comp_id _).symm))
  hexagon_forward L M N := Monad.Algebra.Hom.ext (by
    show (α_ L.A M.A N.A).hom ≫ (s.modulesBraidingIso L (M ⊗ N)).hom.f ≫
        (α_ M.A N.A L.A).hom =
      ((s.modulesBraidingIso L M).hom.f ⊗ₘ 𝟙 N.A) ≫ (α_ M.A L.A N.A).hom ≫
        (𝟙 M.A ⊗ₘ (s.modulesBraidingIso L N).hom.f)
    rw [tensorHom_id, id_tensorHom, modulesBraidingIso_hom_f', modulesBraidingIso_hom_f',
      modulesBraidingIso_hom_f']
    show (α_ L.A M.A N.A).hom ≫ (CentralMonad.rMatrix Z.conjCoend L.A (M.A ⊗ N.A) ≫
      ((s.δ M.A N.A ≫ (M.a ⊗ₘ N.a)) ⊗ₘ L.a)) ≫ _ = _
    rw [δ_eq, rMatrix_action_hexagon_right Z.conjCoend L.a M.a N.a (s.algebra_assoc L)
      (s.algebra_unit M) (s.algebra_unit N)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id])
  hexagon_reverse L M N := Monad.Algebra.Hom.ext (by
    show (α_ L.A M.A N.A).inv ≫ (s.modulesBraidingIso (L ⊗ M) N).hom.f ≫
        (α_ N.A L.A M.A).inv =
      (𝟙 L.A ⊗ₘ (s.modulesBraidingIso M N).hom.f) ≫ (α_ L.A N.A M.A).inv ≫
        ((s.modulesBraidingIso L N).hom.f ⊗ₘ 𝟙 M.A)
    rw [tensorHom_id, id_tensorHom, modulesBraidingIso_hom_f', modulesBraidingIso_hom_f',
      modulesBraidingIso_hom_f']
    show (α_ L.A M.A N.A).inv ≫ (CentralMonad.rMatrix Z.conjCoend (L.A ⊗ M.A) N.A ≫
      (N.a ⊗ₘ (s.δ L.A M.A ≫ (L.a ⊗ₘ M.a)))) ≫ _ = _
    rw [δ_eq, rMatrix_action_hexagon_left Z.conjCoend L.a M.a N.a (s.algebra_unit N)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id])

end CategoryTheory.Centralizer.Structure

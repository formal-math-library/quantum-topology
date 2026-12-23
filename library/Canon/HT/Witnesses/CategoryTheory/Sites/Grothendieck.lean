import Canon.CategoryTheory.Sites.Grothendieck
import Canon.CategoryTheory.Sites.Grothendieck.Sanity
import Mathlib.Algebra.Category.CommAlgCat.Basic

universe v u

open CategoryTheory Opposite

namespace HT.Witnesses.CategoryTheory.Sites.Grothendieck

section Epimorphic

variable (A : Type u) [Category.{v} A]

/-- The epimorphic topology on `A ⥤ Type v`: a sieve covers `X` when it contains every map from a
corepresentable `Spec a ⟶ X`, that is, when its members are jointly surjective on points. -/
def epiTopology : GrothendieckTopology (A ⥤ Type v) where
  sieves X := {S | ∀ (a : A) (f : coyoneda.obj (op a) ⟶ X), S f}
  top_mem' _ _ _ := trivial
  pullback_stable' _ _ _ g hS a f := hS a (f ≫ g)
  transitive' X S hS R hR a f := by
    have h := hR (hS a f) a (𝟙 _)
    rwa [Sieve.pullback_apply, Category.id_comp] at h

theorem mem_epiTopology_iff {X : A ⥤ Type v} (S : Sieve X) :
    S ∈ epiTopology A X ↔ ∀ (a : A) (f : coyoneda.obj (op a) ⟶ X), S f :=
  Iff.rfl

/-- The epimorphic topology is local on affines. -/
theorem epiTopology_isCorepresentableLocal : (epiTopology A).IsCorepresentableLocal := by
  intro X S hS a f
  have h := hS a f a (𝟙 _)
  rwa [Sieve.pullback_apply, Category.id_comp] at h

end Epimorphic

/-- Goerss's topology given by covering families on `ℤ`-functors `CommAlgCat ℤ ⥤ Type`: the
jointly surjective families of the epimorphic topology. -/
theorem epiTopology_isCoveringFamilyTopology :
    (epiTopology (CommAlgCat.{0} ℤ)).toPretopology.IsCoveringFamilyTopology :=
  GrothendieckTopology.toPretopology_isCoveringFamilyTopology _
    (epiTopology_isCorepresentableLocal _)

/-- The model is not the indiscrete topology: the empty family does not cover `Spec ℤ`. -/
theorem bot_not_mem_epiTopology :
    (⊥ : Presieve (coyoneda.obj (op (CommAlgCat.of ℤ ℤ)))) ∉
      (epiTopology (CommAlgCat.{0} ℤ)).toPretopology _ := by
  intro h
  have h' := h (CommAlgCat.of ℤ ℤ) (𝟙 _)
  rw [Sieve.generate_apply] at h'
  obtain ⟨_, _, _, hg, _⟩ := h'
  exact hg

/-- The model is not the indiscrete topology `⊤`, in which the empty family covers. -/
theorem epiTopology_ne_top : epiTopology (CommAlgCat.{0} ℤ) ≠ ⊤ := by
  intro h
  apply bot_not_mem_epiTopology
  change Sieve.generate ⊥ ∈ epiTopology (CommAlgCat.{0} ℤ) _
  rw [h]
  exact GrothendieckTopology.top_covering

end HT.Witnesses.CategoryTheory.Sites.Grothendieck

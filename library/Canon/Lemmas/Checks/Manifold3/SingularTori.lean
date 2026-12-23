/-
Atoroidal 3-manifolds and tori with a base point.
-/
import Canon.Lemmas.Manifold3.Retract
import Canon.Manifold3.Atoroidal
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Singular tori with one base point

## Main results

* `Checks.SingularTori.injective_map_iff`: whether a map is injective on fundamental groups does not
  depend on the base point in a path-connected space.
* `Checks.SingularTori.isAtoroidal_iff`: a space is atoroidal when every map from a torus that is
  injective on the fundamental group at one point is homotopic to a map into the boundary.
-/

open CategoryTheory Function

namespace Checks.SingularTori

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map that is injective on the fundamental group at `p` is so at every point that a path joins
to `p`. -/
theorem injective_map_of_path (f : C(X, Y)) {p q : X} (γ : Path p q)
    (h : Injective (FundamentalGroup.map f p)) : Injective (FundamentalGroup.map f q) := by
  let e : FundamentalGroupoid.mk p ≅ FundamentalGroupoid.mk q := (Groupoid.isoEquivHom ..).symm ⟦γ⟧
  intro a b hab
  have h1 : (FundamentalGroupoid.map f).map a = (FundamentalGroupoid.map f).map b := hab
  have h2 : e.hom ≫ a ≫ e.inv = e.hom ≫ b ≫ e.inv := h (by
    show (FundamentalGroupoid.map f).map _ = (FundamentalGroupoid.map f).map _
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, h1])
  exact (cancel_epi e.hom).1 ((cancel_mono e.inv).1 (by simpa only [Category.assoc] using h2))

/-- Injectivity on fundamental groups does not depend on the base point. -/
theorem injective_map_iff [PathConnectedSpace X] (f : C(X, Y)) (p q : X) :
    Injective (FundamentalGroup.map f p) ↔ Injective (FundamentalGroup.map f q) :=
  ⟨injective_map_of_path f (PathConnectedSpace.somePath p q),
    injective_map_of_path f (PathConnectedSpace.somePath q p)⟩

/-- **Atoroidal spaces, with one base point**: a map from any torus that is injective on the
fundamental group at one point can be deformed into the boundary. -/
theorem isAtoroidal_iff : Manifold3.IsAtoroidal X ↔
    ∀ (T : Type) [TopologicalSpace T], Nonempty (T ≃ₜ Circle × Circle) → ∀ (f : C(T, X)) (p : T),
      Injective (FundamentalGroup.map f p) → ∃ H : C(T × unitInterval, X),
        (∀ t, H (t, 0) = f t) ∧ ∀ t, H (t, 1) ∈ TopManifold.boundary 3 X := by
  refine ⟨fun h T _ ⟨e⟩ f p hf => ?_, fun h f hf => ?_⟩
  · have : PathConnectedSpace T := e.symm.surjective.pathConnectedSpace e.symm.continuous
    obtain ⟨g, ⟨F⟩, hg⟩ := h (f.comp (e.symm : C(Circle × Circle, T))) fun x => by
      have h1 := ((injective_map_iff f p (e.symm x)).1 hf).comp
        (FundamentalGroup.map_injective_of_leftInverse (e.symm : C(Circle × Circle, T))
          (e : C(T, Circle × Circle)) e.apply_symm_apply x)
      intro a b hab
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      exact h1 hab
    refine ⟨⟨fun z => F (z.2, e z.1), by fun_prop⟩, fun t => ?_, fun t => ?_⟩
    · simp
    · simpa using hg (e t)
  · obtain ⟨H, h0, h1⟩ := h (Circle × Circle) ⟨.refl _⟩ f 1 (hf 1)
    exact ⟨⟨fun t => H (t, 1), by fun_prop⟩, ⟨{
      toFun := fun q => H (q.2, q.1)
      continuous_toFun := by fun_prop
      map_zero_left := h0
      map_one_left := fun t => rfl }⟩, h1⟩

end Checks.SingularTori

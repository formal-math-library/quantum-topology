/-
Inverses of classes of 3-morphisms along lines.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Labels
import Canon.Lemmas.FusionFieldTheory.Boundary.LinearHoms
import Canon.Lemmas.FusionFieldTheory.Dualizable.FunctorCategory.Bimodule
import Canon.Lemmas.FusionFieldTheory.Dualizable.RegularLine

/-!
# The two idempotent partners of a class of 3-morphisms

Let `η : f ⟶ g` be a non-zero bimodule transformation between functors of semisimple bimodule
categories over separable tensor categories, such that the transformations back form a line.  Then
exactly one class `e` of 3-morphisms back has `η e η = η`, and exactly one has `e η e = e` without
it.

* `FusionFieldTheory.Dualizable.existsUnique_three_regular`.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace TensorCat

namespace FusionFieldTheory.Dualizable

universe w

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {C D : FinTensorCat.{w, w, w + 1} k}

/-- A non-zero class with a line of classes back has exactly one inverse and exactly one
degenerate partner there. -/
theorem existsUnique_three_regular (hC : IsSeparable k C.carrier) (hD : IsSeparable k D.carrier)
    {M N : FinBimodCat k C D} [IsSemisimple M.carrier] [IsSemisimple N.carrier] {f g : M ⟶ N}
    {η : f ⟶ g} (hη : η ≠ 0) (hline : ∀ a b : g ⟶ f, a ≠ 0 → ∃ c : k, b = c • a) :
    (∃! e : (threeFunctor P M N).obj g ⟶ (threeFunctor P M N).obj f,
        (threeFunctor P M N).map η ≫ e ≫ (threeFunctor P M N).map η =
          (threeFunctor P M N).map η) ∧
      ∃! e : (threeFunctor P M N).obj g ⟶ (threeFunctor P M N).obj f,
        e ≫ (threeFunctor P M N).map η ≫ e = e ∧
          (threeFunctor P M N).map η ≫ e ≫ (threeFunctor P M N).map η ≠
            (threeFunctor P M N).map η := by
  let T := threeFunctor P M N
  let E := (Functor.FullyFaithful.ofFullyFaithful T).homEquiv (X := g) (Y := f)
  obtain ⟨h₁, h₀⟩ := existsUnique_regular_of_line hη hline (exists_bimodule_regular hC hD η)
  constructor
  · refine E.existsUnique_congr (fun {a} => ?_) |>.1 h₁
    simp [E, T, ← Functor.map_comp, T.map_injective.eq_iff]
  · refine E.existsUnique_congr (fun {a} => ?_) |>.1 h₀
    simp [E, T, ← Functor.map_comp, T.map_injective.eq_iff]

end FusionFieldTheory.Dualizable

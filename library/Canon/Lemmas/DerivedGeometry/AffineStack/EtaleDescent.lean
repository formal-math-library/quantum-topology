import Canon.Lemmas.DerivedGeometry.AffineStack.ConerveLimit
import Canon.Lemmas.DerivedGeometry.AffineStack.SpecLocal
import Canon.Lemmas.DerivedGeometry.FlatDescent.AnimatedDescent
import Canon.Lemmas.InfinityCat.LocalAlongTransformation

/-!
# Flat descent for affine prestacks

When semifree algebras model animated algebras, the points of an affine prestack over an
augmented Čech conerve of an étale faithfully flat map are the limit of those over the conerve:
the conerve comes from one of semifree algebras, which is a limit cone.

## Main results

* `DerivedGeometry.Prestack.isLocalAlong_spec_of_areNaturallyEquivalent`;
* `DerivedGeometry.Prestack.hasEtaleDescent_spec`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
  InfinityCat.ConeCylinder

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- An affine prestack is local along a cone of animated algebras that is naturally equivalent to
a limit cone of dg algebras. -/
theorem isLocalAlong_spec_of_areNaturallyEquivalent (hT : InfinityCat.IsEquivalence (toAnimated k))
    (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) [Quasicategory (DGAlgebra k)]
    {P : Type (u + 1)} [Category.{u + 1} P] {B : SSet.{u + 1}}
    (φ : nerve (WithInitial P) ≅ B) {Y : B ⟶ DGAlgebra k} {X : B ⟶ animatedAlgebras k}
    (hYX : AreNaturallyEquivalent (Y ≫ toAnimated k) X) (ι : nerve P ⟶ B)
    (hι : inclMap P ≫ φ.hom = ι)
    (hc : IsLimitCone (stdSimplex.isTerminalObj₀.from (DGAlgebra k)) (φ.hom ≫ Y)) :
    IsLocalAlong (Over.homMk ι rfl : Over.mk (ι ≫ X) ⟶ Over.mk X) (Spec A).1 := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨H, h₀, h₁, hH⟩ := hYX
  have key : ∀ {f g : B ⟶ animatedAlgebras k}, ι₀ ≫ H = f → ι₁ ≫ H = g →
      IsLocalAlong (Over.homMk ι rfl : Over.mk (ι ≫ f) ⟶ Over.mk f) (Spec A).1 →
        IsLocalAlong (Over.homMk ι rfl : Over.mk (ι ≫ g) ⟶ Over.mk g) (Spec A).1 := by
    rintro f g rfl rfl
    exact (isLocalAlong_iff_of_isInvertibleTransformation (Spec A).2 ι H hH).1
  exact key h₀ h₁ (isLocalAlong_spec_of_isLimitCone hT A φ Y ι hι hc)

variable [Algebra ℚ k]

/-- **The points of an affine prestack satisfy étale descent.** -/
theorem hasEtaleDescent_spec (hT : InfinityCat.IsEquivalence (toAnimated k))
    (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) : HasEtaleDescent (Spec A).1 := by
  intro A₀ B₀ f _ hf X hX
  have := quasicategory_dgAlgebra k
  obtain ⟨R, S, φ, Y, hφ, hY, -, hYX⟩ := exists_conerve_of_animated hT f hf hX
  exact isLocalAlong_spec_of_areNaturallyEquivalent hT A augmentedNerveIso hYX _ rfl
    (isLimitCone_conerve Y hφ hY)

end DerivedGeometry.Prestack

end

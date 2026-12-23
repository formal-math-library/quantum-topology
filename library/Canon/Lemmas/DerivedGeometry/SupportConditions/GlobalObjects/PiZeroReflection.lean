import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# Discrete animated algebras are the algebras of their components

On the animated algebras with homotopy discrete values the identity is naturally equivalent to
taking components and then the discrete animated algebra of the algebra of components.

## Main results

* `DerivedGeometry.exists_piZeroReflection`: the natural equivalence.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The animated algebras with discrete values. -/
abbrev discreteObjects : (animatedAlgebras k).Subcomplex :=
  InfinityCat.fullSubcomplex _ (discreteAnimatedObjects k)

/-- **Discrete animated algebras are the algebras of their components**, naturally. -/
theorem exists_piZeroReflection :
    ∃ Φ : (discreteObjects k : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k,
      ι₀ ≫ Φ = (discreteObjects k).ι ∧
      ι₁ ≫ Φ = (discreteObjects k).ι ≫ animatedAlgebras.piZero k ≫
        animatedAlgebras.ofAlgebraFunctor k ∧
      IsInvertibleTransformation Φ := by
  have hq : Quasicategory (presheafQCat k).obj := (presheafQCat k).property
  have := animatedAlgebras.quasicategory k
  obtain ⟨J, hJ, -, -, G, -, hGJ⟩ := exists_isEquivalence_toDiscrete k
  let D := InfinityCat.fullSubcomplex (presheafQCat k).obj (discreteVertices k)
  let r : (discreteObjects k : SSet.{u + 1}) ⟶ (D : SSet.{u + 1}) :=
    Subcomplex.lift ((discreteObjects k).ι ≫ animatedAlgebras.ι k)
      (range_le_fullSubcomplex _ fun c => (mem_discreteAnimatedObjects_iff k c.1).1
        ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 c.2))
  let i : (D : SSet.{u + 1}) ⟶ animatedAlgebras k :=
    Subcomplex.homOfLE fun m x hx v => (hx v).1
  have hi : J ≫ i = animatedAlgebras.ofAlgebraFunctor k :=
    (cancel_mono (InfinityCat.fullSubcomplex (presheafQCat k).obj (animatedVertices k)).ι).1
      ((Category.assoc _ _ _).trans hJ)
  have hr : r ≫ i = (discreteObjects k).ι :=
    (cancel_mono (InfinityCat.fullSubcomplex (presheafQCat k).obj (animatedVertices k)).ι).1
      ((Category.assoc _ _ _).trans (Subcomplex.lift_ι _ _))
  -- every discrete object is the algebra of some algebra, which is then its components
  have h₁ : AreNaturallyEquivalent (discreteObjects k).ι
      ((r ≫ G) ≫ animatedAlgebras.ofAlgebraFunctor k) := by
    rw [← hr, ← hi]
    have h := ((hGJ.comp_left r).comp_right i).symm
    simpa using h
  have h₂ : AreNaturallyEquivalent ((discreteObjects k).ι ≫ animatedAlgebras.piZero k)
      (r ≫ G) := by
    refine AreNaturallyEquivalent.trans (h₁.comp_right (animatedAlgebras.piZero k)) ?_
    simpa using (areNaturallyEquivalent_ofAlgebraFunctor_piZero k).comp_left (r ≫ G)
  refine h₁.trans ?_
  simpa using (h₂.comp_right (animatedAlgebras.ofAlgebraFunctor k)).symm

end DerivedGeometry

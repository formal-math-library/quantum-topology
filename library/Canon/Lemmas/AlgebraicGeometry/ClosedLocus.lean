/-
Closed subschemes cut out by conditions on points.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Variety
import Canon.Lemmas.AlgebraicGeometry.ClosedCondition

/-!
# Closed loci of points

Let a condition on the points of a scheme over `ℂ` with values in algebras be cut out, over each
point `g` with values in `A`, by an ideal of `A`: a point deduced from `g` by `f : A → B` satisfies
it exactly when `f` kills the ideal.  Then there is a closed subscheme whose points are the points
with the condition.

## Main result

* `AlgebraicGeometry.exists_closedImmersion_of_ideal`
-/

noncomputable section

open CategoryTheory Opposite

namespace AlgebraicGeometry

variable {Y : Scheme.{0}} {p : Y ⟶ Spec (.of ℂ)}

/-- **A condition cut out by ideals is a closed subscheme.** -/
theorem exists_closedImmersion_of_ideal
    (C : ∀ (A : Type) [CommRing A] [Algebra ℂ A], complexAlgebraPoints p A → Prop)
    (hC : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (g : complexAlgebraPoints p A),
      ∃ I : Ideal A, ∀ (B : Type) [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B)
        (g' : complexAlgebraPoints p B), g'.1 = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ g.1 →
          (C B g' ↔ I ≤ RingHom.ker f.toRingHom)) :
    ∃ (X : Scheme.{0}) (ι : X ⟶ Y), IsClosedImmersion ι ∧
      ∀ (A : Type) [CommRing A] [Algebra ℂ A] (g : complexAlgebraPoints p A),
        (∃ h, g.1 = h ≫ ι) ↔ C A g := by
  let C' : ∀ A : CommRingCat.{0}, (Spec A ⟶ Y) → Prop := fun A g =>
    letI : Algebra ℂ A := (Spec.preimage (g ≫ p)).hom.toAlgebra
    ∀ h, C A ⟨g, h⟩
  have hC' : ∀ (A : CommRingCat.{0}) (g : Spec A ⟶ Y), ∃ I : Ideal A,
      ∀ (B : CommRingCat.{0}) (f : A ⟶ B), C' B (Spec.map f ≫ g) ↔ I ≤ RingHom.ker f.hom := by
    intro A g
    let : Algebra ℂ A := (Spec.preimage (g ≫ p)).hom.toAlgebra
    obtain ⟨I, hI⟩ := hC A ⟨g, (Spec.map_preimage (g ≫ p)).symm⟩
    refine ⟨I, fun B f => ?_⟩
    let aB : Algebra ℂ B := (Spec.preimage ((Spec.map f ≫ g) ≫ p)).hom.toAlgebra
    let f' : A →ₐ[ℂ] B :=
      { f.hom with
        commutes' := fun r => RingHom.congr_fun (congrArg CommRingCat.Hom.hom
          (show Spec.preimage (g ≫ p) ≫ f = Spec.preimage ((Spec.map f ≫ g) ≫ p) from
            Spec.map_injective (by
              rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Category.assoc]))) r }
    exact Iff.trans ⟨fun h => h (Spec.map_preimage _).symm, fun h _ => h⟩
      (hI B f' ⟨Spec.map f ≫ g, (Spec.map_preimage _).symm⟩ rfl)
  obtain ⟨X, ι, hι, hX⟩ := exists_isClosedImmersion_forall_factors_iff C' hC'
  refine ⟨X, ι, hι, fun A _ alg g => ?_⟩
  have halg : (Spec.preimage (g.1 ≫ p)).hom.toAlgebra = alg := by
    refine Algebra.algebra_ext _ _ fun r => ?_
    show (Spec.preimage (g.1 ≫ p)).hom r = (CommRingCat.ofHom (algebraMap ℂ A)).hom r
    rw [show Spec.preimage (g.1 ≫ p) = CommRingCat.ofHom (algebraMap ℂ A) from
      Spec.map_injective ((Spec.map_preimage _).trans g.2)]
  refine Iff.trans ⟨fun ⟨h, hh⟩ => ⟨h, hh.symm⟩, fun ⟨h, hh⟩ => ⟨h, hh.symm⟩⟩
    ((hX (.of A) g.1).trans ?_)
  show (letI : Algebra ℂ A := (Spec.preimage (g.1 ≫ p)).hom.toAlgebra
    ∀ h, C A ⟨g.1, h⟩) ↔ _
  rw [halg]
  exact ⟨fun h => h g.2, fun h _ => h⟩

end AlgebraicGeometry

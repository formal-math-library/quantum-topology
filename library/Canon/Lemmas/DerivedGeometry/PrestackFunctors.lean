import Canon.DerivedGeometry.DG.Comparison
import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.FurtherTheory.PrestackYoneda.Straightening
import Canon.Lemmas.InfinityCat.CoherentApexNerve
import Canon.Lemmas.InfinityCat.SpacesEdgeEquivalence
import Canon.Lemmas.InfinityCat.MappingSpaces.Opposite
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityFoundations.LeftFibrationFibre
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Prestacks are functors to spaces

Left fibrations over an infinity-category are the functors from it to spaces.  So prestacks are the
functors to spaces from any infinity-category that is equivalent to animated algebras, such as the
connective commutative dg algebras over a ring that contains the rationals.

See more: Lurie, *Higher topos theory*, Theorem 2.2.1.2, and *Spectral algebraic geometry*,
Proposition 25.1.2.2.

## Main results

* `DerivedGeometry.Prestack.exists_equivalence_of_isEquivalence`
* `DerivedGeometry.Prestack.exists_equivalence_dgFunctors`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial InfinityCat
open CobordismGeneral.Localisation SSet Opposite

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- **Prestacks are functors to spaces** from an infinity-category `C` with an equivalence `E` to
animated algebras.  If the prestack `Y` belongs to the functor `F`, then the space of points of `Y`
over `E B` is equivalent to `F B`. -/
theorem Prestack.exists_equivalence_of_isEquivalence {C : SSet.{u + 1}} {E : C ⟶ animatedAlgebras k}
    (hE : IsEquivalence E) :
    ∃ Φ : (ihom (SSet.uliftFunctor.{u + 2, u + 1}.obj C)).obj
        SSet.infinityCategoryOfSpaces.{u + 1} ⟶ prestacks k,
      IsEquivalence Φ ∧ ∀ (F : SSet.uliftFunctor.{u + 2, u + 1}.obj C ⟶ _) (Y : Prestack k)
        (e : Edge (Φ.app _ (diagramVertex F)) (CoherentNerve.vertexOf Y)), IsInvertibleEdge e →
        ∀ B, ∃ f : Limits.pullback Y.proj (SSet.const (E.app _ B) : Δ[0] ⟶ _) ⟶
          simplexSpace (F.app (op ⦋0⦌) (ULift.up B)) 0,
            InfinityFoundations.IsHomotopyEquivalence f := by
  obtain ⟨Φ, hΦ, hv⟩ := FurtherTheory.PrestackYoneda.exists_straightening_along hE
  refine ⟨Φ, hΦ, fun F Y e he B => ?_⟩
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u + 1}
  have h₁ := nonempty_hoIso_of_edge (e.map (InfinityFoundations.leftFibrationFibre (E.app _ B)))
    (he.map _)
  have h₂ : Nonempty (_ ≅ (hoFunctor.obj.equiv _).symm (F.app _ (ULift.up B))) :=
    (congrArg (fun z => Nonempty (_ ≅ (hoFunctor.obj.equiv _).symm z))
      (evalAt_app_diagramVertex F (ULift.up B))).mp
        (nonempty_hoIso_app_of_diagramVertex (hv B) (diagramVertex F))
  obtain ⟨e', he'⟩ := exists_isInvertibleEdge_of_iso (h₁.some.symm ≪≫ h₂.some)
  obtain ⟨f, hf⟩ := exists_isHomotopyEquivalence_of_isInvertibleEdge he'
  let i := (InfinityFoundations.isPullback_pullbackOver (SSet.const (E.app _ B) : Δ[0] ⟶ _)
    Y.obj).isoPullback
  exact ⟨i.inv ≫ f.hom, IsHomotopyEquivalence.of_arrow_iso hf i (Iso.refl _)
    ((Category.comp_id _).trans (i.hom_inv_id_assoc _).symm)⟩

/-- **Prestacks are functors of connective commutative dg algebras** over a ring that contains the
rationals.  If the prestack `Y` belongs to the functor `F`, then the space of points of `Y` over the
animated algebra of a dg algebra `B` is equivalent to `F B`. -/
theorem Prestack.exists_equivalence_dgFunctors (k : Type u) [CommRing k] [Algebra ℚ k] :
    ∃ Φ : (ihom (SSet.uliftFunctor.{u + 2, u + 1}.obj (DGAlgebra k))).obj
        SSet.infinityCategoryOfSpaces.{u + 1} ⟶ prestacks k,
      IsEquivalence Φ ∧ ∀ F (Y : Prestack k)
        (e : Edge (Φ.app _ (diagramVertex F)) (CoherentNerve.vertexOf Y)), IsInvertibleEdge e →
        ∀ B, ∃ f : Limits.pullback Y.proj (SSet.const ((toAnimated k).app _ B) : Δ[0] ⟶ _) ⟶
          simplexSpace (F.app (op ⦋0⦌) (ULift.up B)) 0,
            InfinityFoundations.IsHomotopyEquivalence f :=
  exists_equivalence_of_isEquivalence (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)

end DerivedGeometry

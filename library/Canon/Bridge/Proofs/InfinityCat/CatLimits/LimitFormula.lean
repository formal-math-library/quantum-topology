import Canon.Bridge.Proofs.InfinityCat.CatLimits.SectionsComparison
import Canon.Bridge.Proofs.InfinityCat.CatLimits.UniversalLimitLegs
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas

/-!
# Limits of infinity-categories are coCartesian sections

A small diagram of infinity-categories has a limit, and every limit is equivalent to the
infinity-category of coCartesian sections of every fibration that the diagram classifies, the
projections being the evaluations.

See more: Lurie, *Higher topos theory*, Corollary 3.3.3.2.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat.CatLimits

variable {K : SSet.{u}} (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})

/-- **Limits of infinity-categories are infinity-categories of coCartesian sections.** -/
theorem exists_isEquivalence_sections {X : SSet.{u}} {q : X ⟶ K} {e : catElements p ⟶ X}
    (he : IsClassifyingEquivalence p q e) (c : DiagramLimit p) :
    ∃ θ : (CatInfty.obj c.apex).obj ⟶
        (coCartesianSections q (fst K (Δ[0] : SSet.{u})) : SSet.{u}),
      IsEquivalence θ ∧ ∀ k : K _⦋0⦌,
        AreNaturallyEquivalentOver q
          (θ ≫ coCartesianSectionsEval q (fst K (Δ[0] : SSet.{u})) k)
          ((CatInfty.functor (c.leg ⟨k⟩)).hom ≫ catElements.inclusion p k ≫ e) := by
  have hp := isCoCartesianFibration_catElementsProj p
  have := hp.1
  let a := eqToHom (congrArg (fun v => (CatInfty.obj v).obj) (universalLimit_apex p))
  have : Quasicategory (CatInfty.obj (universalLimit p).apex).obj :=
    (CatInfty.obj (universalLimit p).apex).property
  refine CatTransfer.exists_limit_formula hp (θ₀ := a ≫ coneSections p)
    ((isEquivalence_of_isIso a).comp (isEquivalence_coneSections p)) (fun k => ?_) he c
  refine (congrArg (fun F => AreNaturallyEquivalentOver (catElements.proj p) F _)
    ((Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (coneSections_eval p k)).trans
      (Category.assoc _ _ _).symm))).mpr ?_
  exact CatTransfer.areNaturallyEquivalentOver_of_const
    (areNaturallyEquivalent_universalLimit_leg p k) _ k
    (CatTransfer.catElements_inclusion_proj p k)

end InfinityCat.CatLimits

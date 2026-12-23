import Canon.Lemmas.ComparisonTheorems.RelativeTensor.EndsCofinal
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.OrderedIntervals
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.Proofs.CollarPair
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.Proofs.EndsLocalization
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.Proofs.PairColimits
import Canon.Lemmas.FactorizationHomology.AssocRL.Proofs.ModulePair
import Canon.Lemmas.FactorizationHomology.AssocRL.ToAssocRL
import Canon.Lemmas.InfinityCat.OperadAlgebraVertices
import Canon.FurtherNotions.IntervalModules.Statements

/-!
# Relative tensor products as colimits over the disks in an interval: proof

## Main result

* `ComparisonTheorems.IntervalModules.colimit_discs_iff_isRelativeTensorProduct_proved`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat FactorizationHomology
  ComparisonTheorems.IntervalAlgebra IntervalOp AssocRL FurtherTheory

namespace ComparisonTheorems.IntervalModules

/-- **The relative tensor product over an interval.**  The colimits of the values of a locally
constant symmetric monoidal functor on the disc-like open subsets of `[-1, 1]` are the relative
tensor products of the two modules that it yields.

Route: the argument of Ayala and Francis for their Lemma 3.11 and Corollary 3.12.
* Their equivalence (5), by which functors on the disks over `[-1, 1]` are algebras with a right and
  a left module, is used in one direction, `IntervalAlgebra.exists_isOperadMap`.  In place of
  contractible spaces of embeddings there are families of intervals, of which `AssocRL` is a
  localization.
* The first half of Lemma 3.11 shows by Quillen's Theorem A that the subsets with both end points
  are cofinal.  In the ordinary category of subsets they are so among those with a gap,
  `RelativeTensor.isCofinal_containsEnds`.  Departure: over all subsets the two colimits are
  compared by shrinking each subset away from the end points that it does not contain, which a
  locally constant functor does not notice,
  `FurtherNotions.GluedExcision.isColimitCocone_containsEnds_iff`.  So they are cofinal in every
  localization at the isotopy equivalences, `RelativeTensor.isCofinal_containsEnds_comp`.
* The second half says that the count of gaps is an equivalence of ∞-categories.  On the ordinary
  category it is a localization, and so it is cofinal, `RelativeTensor.isCofinal_gaps`.
* Corollary 3.12 is `colimits_of_intervals`.  There `exists_isBarConstruction` gives the two-sided
  bar construction, and `areNaturallyEquivalent_bar` compares it with the values on the subsets with
  both end points.
* Construction 2.21, for a collar-gluing, is `exists_isPreimageFunctor_of_isCollarGluing`.

Theorem 4.4.2.8 of Lurie's *Higher algebra* is not used, since the relative tensor product is
defined as the geometric realisation of the bar construction. -/
theorem colimit_discs_iff_isRelativeTensorProduct_proved {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1})
    [InfinityCat.IsSymmetricMonoidal q] :
    let J : Set ℝ := Set.Icc (-1) 1
    let P : SSet.{u + 1} := nerve (IntervalOp.Disc.{u} J)
    let ends : nerve BothEnds.{u}.FullSubcategory ⟶ P := nerveMap BothEnds.ι
    let Below : ObjectProperty (IntervalOp.Disc.{u} J) := fun U =>
      ∃ U', BothEnds U' ∧ Nonempty (U ⟶ U')
    let Claim : ∀ T : (IntervalOp.{u} J).1 ⟶ V, IsSymMonFunctor (IntervalOp J).2 q T → Prop :=
      fun T hT => (∃ E, IsAlgebraOf J q E T) ∧ ∀ E, IsAlgebraOf J q E T →
        (∀ X, (∃ c : P ⊗ Δ[1] ⟶ _, ι₀ ≫ c = valueDiagram hT ∧ IsColimitCocone c X) ↔
          IsRelativeTensorProduct q E X) ∧
        (∃ S, IsBarConstruction q E S) ∧
        ∀ S, IsBarConstruction q E S →
          AreEquivalentFunctors (ends ≫ valueDiagram hT) (gaps ≫ S) ∧
          ∀ (c : P ⊗ Δ[1] ⟶ _) X, ι₀ ≫ c = valueDiagram hT → ι₁ ≫ c = SSet.const X →
            (IsColimitCocone c X ↔ IsColimitCocone (ends ▷ Δ[1] ≫ c) X) ∧
            (∃ h, ι₀ ≫ h = S ∧ ι₁ ≫ h = SSet.const X ∧
              AreEquivalentFunctors (ends ▷ Δ[1] ≫ c) (gaps ▷ Δ[1] ≫ h)) ∧
            ∀ h, ι₀ ≫ h = S → ι₁ ≫ h = SSet.const X →
              AreEquivalentFunctors (ends ▷ Δ[1] ≫ c) (gaps ▷ Δ[1] ≫ h) →
                (IsColimitCocone c X ↔ IsColimitCocone h X)
    (∀ (D : SSet.{u + 1}) (L : P ⟶ D), InfinityCat.IsLocalization L (isotopyEquivalences J) →
      InfinityCat.IsCofinal (ends ≫ L)) ∧
    (∃ h : BothEnds.{u} ≤ Below, InfinityCat.IsCofinal (nerveMap (ObjectProperty.ιOfLE h))) ∧
    InfinityCat.IsCofinal gaps.{u} ∧
    (∀ T (hT : IsSymMonFunctor (IntervalOp J).2 q T), IntervalOp.IsLocallyConstant J T →
      Claim T hT) ∧
    ∀ (n : ℕ) (W : Type u) [TopologicalSpace W] (f : C(W, ℝ)), IsCollarGluing n f →
      IsGluedManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1) → IsGluedManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1) →
      IsGluedManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ) → ∃ R c R₀ c₀, IsPreimageFunctor n J f R c ∧
        IsPreimageFunctor n Set.univ (ContinuousMap.snd : C((f ⁻¹' {(0 : ℝ)}) × ℝ, ℝ)) R₀ c₀ ∧
        ∀ F : (GluedMfldOp.{u} n).1 ⟶ V, IsSymMonFunctor (GluedMfldOp n).2 q F →
          IsModulePair q (R₀ ≫ F) (R ≫ F) ∧
            ∃ hT : IsSymMonFunctor (IntervalOp J).2 q (R ≫ F), Claim (R ≫ F) hT := by
  intro J P ends Below Claim
  have hClaim (T) (hT : IsSymMonFunctor (IntervalOp J).2 q T)
      (hT' : IntervalOp.IsLocallyConstant J T) : Claim T hT := by
    obtain ⟨E, hE, h⟩ := exists_isOperadMap hT hT'
    exact ⟨⟨E, hE, hT, hT', h⟩,
      fun E h => colimits_of_intervals ⟨‹_›, hT, hT'⟩ h.1 h.2.2.2⟩
  refine ⟨fun _ _ => RelativeTensor.isCofinal_containsEnds_comp,
    RelativeTensor.isCofinal_containsEnds, RelativeTensor.isCofinal_gaps, hClaim,
    fun n W _ f hf left right collar => ?_⟩
  obtain ⟨R, c, R₀, c₀, hR, hR₀, hF⟩ :=
    exists_isPreimageFunctor_of_isCollarGluing (q := q) hf left right collar
  refine ⟨R, c, R₀, c₀, hR, hR₀, fun F hF' => ?_⟩
  obtain ⟨-, hT, -⟩ := hF F hF'
  exact ⟨hF F hF', hT.2.1, hClaim _ hT.2.1 hT.2.2⟩

end ComparisonTheorems.IntervalModules

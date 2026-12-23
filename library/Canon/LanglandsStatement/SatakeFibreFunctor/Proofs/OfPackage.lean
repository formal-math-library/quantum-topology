import Canon.LanglandsStatement.SatakeFibreFunctor.Proofs.Assembly
import Canon.LanglandsStatement.SatakeFibreFunctor.Proofs.WeightData
import Canon.Lemmas.LanglandsSatake.AdjointRealisation
import Canon.Lemmas.LanglandsSatake.Fibre.AmbientFundamentalClass
import Canon.Lemmas.LanglandsSatake.Pinning.LowestWeight
import Canon.Lemmas.LanglandsSatake.Semisimple.CohomologyExact
import Canon.Lemmas.LanglandsStatement.Satake.InclusionExact

/-!
# The fibre functor theorem from convolution on cohomology

Once every realisation and family of fundamental classes has a monoidal structure on the category
by convolution and one on cohomology that adds degrees and weights, with the cups as derivations
and lifts of the exchange, the fibre functor theorem holds: the cups detect the lowest weights.

## Main results

* `LanglandsSatake.satakeFibreFunctor_of_monoidal`: the theorem from these inputs.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  ClassicalLanglands DerivedGeometry

namespace LanglandsSatake

open LanglandsStatement

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt
  MatrixRealisation.smooth_latticeAmbient MatrixRealisation.isProper_latticeAmbient

/-- **The fibre functor theorem from convolution on cohomology.** -/
theorem satakeFibreFunctor_of_monoidal {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : HopfAlgebra.BorelTorus k H X)
    (hmon : ∀ (ρ : MatrixRealisation k H)
      [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
      [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] (d : ℕ → ℕ)
      (γ : ∀ n, Abelian.Ext (DModule.structureSheaf (ρ.latticeAmbient (n + 1) k)).obj
        ((pushforwardDModule (ρ.ambientInclusion n k)).obj
          (DModule.structureSheaf (ρ.latticeAmbient n k)).obj) (d n)),
      (∀ n, IsFundamentalClass (γ n)) →
      ∃ M : MonoidalCategory (ρ.SatakeCategory P),
        (∃ _ : MonoidalPreadditive (ρ.SatakeCategory P),
          MonoidalLinear k (ρ.SatakeCategory P)) ∧
        ρ.IsConvolutionProduct P (fun A B => A ⊗ B) ∧
        ∃ μ : (ρ.cohomology P γ).Monoidal,
          (ρ.cohomologyGrading P γ).IsMonoidal ∧
          (∀ wt : (ρ.cohomology P γ).Grading (X →+ ℤ),
            (∀ A l, wt.part A l = ρ.closureWeightPart P γ A l) → wt.IsMonoidal) ∧
          (∀ i, (ρ.cohomology P γ).IsMonoidalDerivation
            (ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ))) ∧
          ∀ A B : ρ.SatakeCategory P, ∃ s : A ⊗ B ⟶ B ⊗ A,
            Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map s =
              (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
                Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A) :
    (∃ (ρ : MatrixRealisation k H) (j : Fin ρ.count), ρ.IsAdjointRepresentation j) ∧
    ∀ (ρ : MatrixRealisation k H) (j : Fin ρ.count), ρ.IsAdjointRepresentation j →
    letI := fun n =>
      SheafOfModules.hasExt.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))
    ∃ (_ : ∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k)))
      (_ : ∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))),
    (∀ n, ∃ (e : ℕ) (γ : Abelian.Ext (DModule.structureSheaf (ρ.latticeAmbient (n + 1) k)).obj
        ((pushforwardDModule (ρ.ambientInclusion n k)).obj
          (DModule.structureSheaf (ρ.latticeAmbient n k)).obj) e),
      IsFundamentalClass γ) ∧
    ∀ (d : ℕ → ℕ) (γ : ∀ n, Abelian.Ext (DModule.structureSheaf (ρ.latticeAmbient (n + 1) k)).obj
        ((pushforwardDModule (ρ.ambientInclusion n k)).obj
          (DModule.structureSheaf (ρ.latticeAmbient n k)).obj) (d n)),
      (∀ n, IsFundamentalClass (γ n)) →
    ∃ (_ : HasFiniteProducts (ρ.SatakeCategory P)) (_ : HasKernels (ρ.SatakeCategory P))
      (_ : HasCokernels (ρ.SatakeCategory P)) (_ : IsNormalMonoCategory (ρ.SatakeCategory P))
      (_ : IsNormalEpiCategory (ρ.SatakeCategory P)),
    letI : Abelian (ρ.SatakeCategory P) := {}
    (∀ l, P.IsDominant l → ∃ A, ρ.IsIntersectionCohomologySystem P l A) ∧
    (∀ A, ρ.IsSumOfIntersectionCohomology P A) ∧
    (∀ (n : ℕ) (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))),
      ρ.IsSatakeModule P n A → ∀ l : X →+ ℤ,
        Function.Bijective ((ρ.weightFunctorToClosure P n l).app A).hom ∧
          Set.BijOn ((deRhamRestriction (ρ.latticeAmbient n k)
            (ρ.isClosed_semiInfiniteClosure P n l) (l P.twoRho)).app A).hom
            (ρ.closureWeights P n l A) Set.univ) ∧
    (ρ.cohomology P γ).Faithful ∧ PreservesFiniteLimits (ρ.cohomology P γ) ∧
    PreservesFiniteColimits (ρ.cohomology P γ) ∧
    ∃ (M : MonoidalCategory (ρ.SatakeCategory P))
      (hc : ρ.CommutesWithCup γ (fun n => ρ.determinantClass j n))
      (wt : (ρ.cohomology P γ).Grading (X →+ ℤ)),
      (∀ A l, wt.part A l = ρ.closureWeightPart P γ A l) ∧
      (∃ _ : MonoidalPreadditive (ρ.SatakeCategory P), MonoidalLinear k (ρ.SatakeCategory P)) ∧
      ρ.IsConvolutionProduct P (fun A B => A ⊗ B) ∧
      ∃ μ : (ρ.cohomology P γ).Monoidal,
        (ρ.cohomologyGrading P γ).IsMonoidal ∧ wt.IsMonoidal ∧
        (ρ.cohomology P γ).IsMonoidalDerivation (ρ.cohomologyCupMap P hc) ∧
        ∃ (S : SymmetricCategory (ρ.SatakeCategory P))
          (hS : ∀ A B : ρ.SatakeCategory P,
            Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map (β_ A B).hom =
              (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
                Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A),
          (∀ S' : SymmetricCategory (ρ.SatakeCategory P),
            (letI := S'; ∀ A B : ρ.SatakeCategory P,
              Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map (β_ A B).hom =
                (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
                  Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A) → S' = S) ∧
          letI : (ρ.cohomology P γ).Braided := { μ with braided := hS }
          Functor.IsNeutralTannakian k (ρ.cohomology P γ) := by
  refine ⟨exists_isAdjointRepresentation_of_isReductive hG, fun ρ j _ => ?_⟩
  have hl := fun n => ρ.preservesFiniteLimits_pushforward_ambientInclusion (k := k) n
  have hr := fun n => ρ.preservesFiniteColimits_pushforward_ambientInclusion (k := k) n
  refine ⟨hl, hr, fun n => ρ.exists_isFundamentalClass_ambientInclusion (k := k) n,
    fun d γ hγ => ?_⟩
  have := finite_cohomology hG P ρ γ hγ
  have := faithful_cohomology hG P ρ γ hγ
  obtain ⟨_, _⟩ := exact_cohomology hG P ρ γ hγ
  obtain ⟨wt, hc, hwt, -, hsupp, htop, hone, htwo, hcup⟩ := exists_weightData hG P ρ γ hγ
  obtain ⟨M, hlin, hconv, μ, hdeg, hwtmon, hder, hswap⟩ := hmon ρ d γ hγ
  refine fibreFunctor_clauses hG P ρ j γ wt hwt hsupp htop hone htwo hc hcup
    (fun m y A hm hy hym hneg hA => ?_) M hlin hconv μ hdeg (hwtmon wt hwt) hder hswap
  obtain ⟨i, v, hv, hne⟩ :=
    exists_place_cohomologyCupMap_ne_zero hG P ρ hγ m y A hm hy hym hneg hA
  exact ⟨i, v, (hwt A y).symm ▸ hv, hne⟩

end LanglandsSatake

end

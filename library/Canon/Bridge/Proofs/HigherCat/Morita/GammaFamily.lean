import Canon.Bridge.Proofs.HigherCat.Morita.FamilySpan
import Canon.Bridge.Proofs.HigherCat.Morita.GammaDiagrams
import Canon.Bridge.Proofs.InfinityCat.Powers.Fibrations
import Canon.Bridge.Proofs.InfinityCat.Powers.Restrictions

/-!
# The `Γ`-object of composite algebras of a symmetric monoidal infinity-category

Let `q` be symmetric monoidal and let the infinity-category with `n` tensor products coming from
`q` have good relative tensor products. When the slice sections along the smash products with the
cut functor map to the relative nerves by categorical equivalences, the powers of `q` have a
`Γ`-object of composite algebras whose values are uple Segal spaces, with product conditions, and
whose value at `⟨1⟩` is linked to the space of composite algebras.

## Main results

* `HigherCat.Bridge.hasBarColimits_gammaDiagrams_one`
* `HigherCat.Bridge.exists_isAlgGamma_of_comparison`
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat
open Canon (MultiSimplex moritaSpace)
open InfinityCat.Rectification

namespace InfinityCat

variable {n : ℕ} {C C' : SSet.{u}} (p : C ⟶ NDelta.{u} n) [SSet.InnerFibration p]

/-- Goodness in every direction corresponds along a categorical equivalence over the base. -/
theorem forall_hasGood_comp_iff_of_isCategoricalEquivalence (f : C' ⟶ C)
    [SSet.InnerFibration (f ≫ p)] (hf : SSet.IsCategoricalEquivalence_o f) :
    (∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (f ≫ p) k r → HasGoodRelativeTensorProducts r) ↔
    ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r := by
  obtain ⟨P, σ, τ, c, hσ, hτ, hbase, -, -⟩ := exists_span_of_isCategoricalEquivalence p f hf
  rw [← forall_hasGoodRelativeTensorProducts_comp_iff_of_rlp hσ (f ≫ p), ← hbase,
    forall_hasGoodRelativeTensorProducts_comp_iff_of_rlp hτ p]

end InfinityCat

namespace HigherCat.Bridge

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} (hq : InfinityCat.IsSymmetricMonoidal q) {n : ℕ}

include hq

/-- Slice sections along smash products are inner fibrations over the base. -/
theorem innerFibration_gammaSections (m : SegalGamma) :
    SSet.InnerFibration (gammaSections.proj q n m) := by
  have sq := IsPullback.of_hasPullback q (nerveMap ((gammaIndex.{u} n).obj m))
  obtain ⟨e, he, -, hrlp⟩ :=
    exists_trivialFibration_sectionsAlong hq.isCoCartesianFibration sq
  have : SSet.InnerFibration (pullback.snd q (nerveMap ((gammaIndex.{u} n).obj m))) :=
    ⟨MorphismProperty.of_isPullback sq hq.isCoCartesianFibration.1.mem⟩
  show SSet.InnerFibration (alongBase q _)
  rw [← he]
  exact (innerFibration_comp_iff_of_rlp hrlp _).2 this

/-- The powers are inner fibrations over the base. -/
theorem innerFibration_deltaPower_proj (m : SegalGamma) :
    SSet.InnerFibration (deltaPower.proj q n m) :=
  (isCoCartesianFibration_deltaPower_proj hq.isCoCartesianFibration m).1

variable (hψ : ∀ m, SSet.IsCategoricalEquivalence_o ((gammaToRelative q n).app m))
  {C : SSet.{u}} {p : C ⟶ NDelta.{u} n} (hpq : IsDeltaOfSymmetric q p)
  (hgood : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)

include hψ hpq hgood

/-- The rectified diagram at `⟨1⟩` has bar colimits in every direction. -/
theorem hasBarColimits_gammaDiagrams_one (i : Fin n) :
    Canon.HasBarColimits
      ((MultiSimplex.lineThrough i).op ⋙ (gammaDiagrams q n).obj (1 : ℕ)) := by
  have := innerFibration_deltaPower_proj hq (n := n) (1 : ℕ)
  have := innerFibration_diagramBase (quasicategory_gammaDiagrams hq (n := n) (1 : ℕ))
  have := innerFibration_gammaSections hq (n := n) (1 : ℕ)
  have : SSet.InnerFibration ((gammaToPower q n).app (1 : ℕ) ≫ deltaPower.proj q n (1 : ℕ)) := by
    rw [gammaToPower_proj]
    infer_instance
  have : SSet.InnerFibration
      ((gammaToRelative q n).app (1 : ℕ) ≫ diagramBase ((gammaDiagrams q n).obj (1 : ℕ))) := by
    rw [gammaToRelative_diagramBase]
    infer_instance
  obtain ⟨e, he, hrlp⟩ := exists_trivialFibration_deltaPower_one q hq.isCoCartesianFibration hpq
  have h₁ := (forall_hasGoodRelativeTensorProducts_comp_iff_of_rlp hrlp p).2 hgood
  rw [he] at h₁
  have h₂ := (@forall_hasGood_comp_iff_of_isCategoricalEquivalence n _ _
    (deltaPower.proj q n (1 : ℕ)) ‹_› ((gammaToPower q n).app (1 : ℕ)) ‹_›
    (isCategoricalEquivalence_gammaToPower q n hq.isCoCartesianFibration (1 : ℕ))).2 h₁
  replace h₂ := (congrArg (fun g => ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsUnderlyingMonoidal g k r → HasGoodRelativeTensorProducts r)
      ((gammaToPower_proj q n (1 : ℕ)).trans
        (gammaToRelative_diagramBase q n (1 : ℕ)).symm)).mp h₂
  have h₃ : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (diagramBase ((gammaDiagrams q n).obj (1 : ℕ))) k r →
        HasGoodRelativeTensorProducts r :=
    (@forall_hasGood_comp_iff_of_isCategoricalEquivalence n _ _
      (diagramBase ((gammaDiagrams q n).obj (1 : ℕ))) ‹_› ((gammaToRelative q n).app (1 : ℕ)) ‹_›
      (hψ (1 : ℕ))).1 h₂
  obtain ⟨E, hE⟩ := exists_gammaDiagrams_one hq (n := n)
  generalize (gammaDiagrams q n).obj (1 : ℕ) = G at hE h₃ ⊢
  subst hE
  obtain ⟨W, r, hr⟩ : ∃ (W : SSet.{u}) (r : W ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (diagramBase E.diagram) i r :=
    ⟨_, pullback.snd (diagramBase E.diagram) (NDelta.incl.{u} i), isDeltaMonoidal_diagramBase E, _,
      IsPullback.of_hasPullback _ _⟩
  exact (hasGoodRelativeTensorProducts_iff_hasBarColimits E i hr).1 (h₃ i W r hr)

/-- The powers have a `Γ`-object of composite algebras of uple Segal spaces with product
conditions, linked at `⟨1⟩` to every space of composite algebras of the infinity-category with
`n` tensor products coming from `q`. -/
theorem exists_isAlgGamma_of_comparison (hn : 1 ≤ n) [SSet.InnerFibration p] :
    ∃ Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1),
      IsAlgGamma q n Y ∧ (∀ m, IsNUpleSegal (Y.obj m)) ∧
      (∀ (m : ℕ) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ), IsWeakEquivalence
        (Pi.lift fun β : Fin m => (Y.map (SegalGamma.segalMorphism m β)).app K)) ∧
      ∀ Y₀ : NUpleSimplicialSpace.{u} (n + 1), IsAlgUple p Y₀ →
        Relation.EqvGen LevelwiseLink (Y.obj (1 : ℕ)) Y₀ := by
  have hbar := hasBarColimits_gammaDiagrams_one hq hψ hpq hgood
  have : ∀ m : SegalGamma, SSet.InnerFibration (deltaPower.proj q n m) :=
    innerFibration_deltaPower_proj hq
  have : ∀ m, SSet.InnerFibration
      ((gammaToRelative q n).app m ≫ diagramBase ((gammaDiagrams q n).obj m)) := fun m => by
    rw [gammaToRelative_diagramBase]
    exact innerFibration_gammaSections hq m
  have : ∀ m : SegalGamma, @SSet.InnerFibration ((deltaPowerFunctor q n).obj m) _
      (deltaPower.proj q n m) := innerFibration_deltaPower_proj hq
  obtain ⟨h, hmap, hseg, hprod⟩ := exists_predFamily_of_span
    (quasicategory_gammaDiagrams hq) (hasStableFamilies_gammaDiagrams hq hbar hn)
    (isComposite_iff_isStableAlg_gammaDiagrams hq hbar hn)
    (X := deltaPowerFunctor q n) (π := fun m => deltaPower.proj q n m)
    (fun f => deltaPowerMap_proj q n f) (gammaToPower q n) (gammaToRelative q n)
    (fun m => (gammaToPower_proj q n m).trans (gammaToRelative_diagramBase q n m).symm)
    (isCategoricalEquivalence_gammaToPower q n hq.isCoCartesianFibration) hψ
  refine ⟨_, isAlgGamma_predFamily q h hmap,
    fun m => hseg m (isNUpleSegal_moritaSpace_gammaDiagrams hq hbar hn m),
    fun m K => hprod _ K (isWeakEquivalence_moritaSpace_segal hq hbar hn m K), fun Y₀ hY₀ => ?_⟩
  obtain ⟨e, he, hrlp⟩ := exists_trivialFibration_deltaPower_one q hq.isCoCartesianFibration hpq
  have hc : ∀ I M, DeltaAlg.IsComposite (deltaPower.proj q n (1 : ℕ)) I M ↔
      DeltaAlg.IsComposite p I (M ≫ e) := fun I M => by
    rw [← he]
    exact DeltaAlg.isComposite_comp_iff_of_rlp hrlp p I M
  have hp : PredStable p (DeltaAlg.IsComposite p) :=
    predStable_of_rlp hrlp he (h (1 : ℕ)) fun I M _ => hc I M
  obtain ⟨i⟩ := nonempty_iso_predUple hp hY₀
  exact .trans _ (predUple hp) _
    (.rel _ _ (levelwiseLink_predUple_of_rlp hrlp he (h (1 : ℕ)) hp fun I M _ => hc I M))
    (.rel _ _ (levelwiseLink_of_iso (kanComplex_predUple_obj hp) i.symm))

end HigherCat.Bridge

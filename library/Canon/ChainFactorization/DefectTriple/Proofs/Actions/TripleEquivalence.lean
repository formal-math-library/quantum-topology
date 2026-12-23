/-
Algebras on disks with a marked subspace as pairs of an algebra and an action.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Actions.PullbackPairs
import Canon.ChainFactorization.DefectTriple.Proofs.Actions.PairComparison
import Canon.ChainFactorization.DefectTriple.Proofs.MarkedConservative
import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal

/-!
# Algebras on disks with a marked subspace and actions of given algebra part

Both the algebras on disks with a marked subspace and the pairs of an algebra over `n`-cubes and
an action with algebra part its value are monadic over pairs of algebras over `n`-cubes and
`d`-cubes.  So a comparison into the actions that keeps free objects gives an equivalence
(Ayala, Francis and Tanaka, *Factorization homology of stratified spaces*, Proposition 4.8).

## Main results

* `FieldTheoryResults.DefectTriple.exists_equivalence_actionPairs`.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat FactorizationHomology ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- **An equivalence with pairs with actions**, from a comparison functor that keeps free
objects. -/
theorem exists_equivalence_actionPairs {d n : ℕ} (h : d ≤ n) {V : SSet.{1}} {q : V ⟶ NFin.{1}}
    [IsSymmetricMonoidal q]
    {rn : (FunTensor (markedDiskOp.proj d n) q : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1})}
    {rd : (FunTensor (markedDiskOp.proj d n) q : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} d) q : SSet.{1})}
    (hn : IsRestrictionAlong (cubeFamilies.proj n) (markedDiskOp.proj d n) q (plainCubes d n) rn)
    (hd : IsRestrictionAlong (cubeFamilies.proj d) (markedDiskOp.proj d n) q (markedSlices h) rd)
    (g : (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) ⟶
      FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) q)
    (Ψ : (FunTensor (markedDiskOp.proj d n) q : SSet.{1}) ⟶
      (FunBitensor moduleEnvelope (cubeFamilies.proj.{1} d) q : SSet.{1}))
    (hΨd : AreNaturallyEquivalent (Ψ ≫ restrictToModuleColour (cubeFamilies.proj.{1} d) q) rd)
    (hΨA : AreNaturallyEquivalent (Ψ ≫ restrictToAlgebraFamilies (cubeFamilies.proj.{1} d) q)
      (rn ≫ g))
    (hfree : ∀ Φ : (FunTensor (markedDiskOp.proj d n) q : SSet.{1}) ⟶
        pullback (restrictToAlgebraFamilies (cubeFamilies.proj.{1} d) q) g,
      Φ ≫ pairsForget (restrictToModuleColour _ q) (restrictToAlgebraFamilies _ q) g =
          CartesianMonoidalCategory.lift rn rd →
      AreNaturallyEquivalent Ψ (Φ ≫ pullback.fst _ g) →
      ∀ x, ∃ (y : (FunTensor (markedDiskOp.proj d n) q : SSet.{1}) _⦋0⦌)
        (e : Edge x ((Φ ≫ pairsForget (restrictToModuleColour _ q)
          (restrictToAlgebraFamilies _ q) g).app _ y)),
        IsUniversalArrow (Φ ≫ pairsForget _ _ g) e ∧
          IsUniversalArrow (pairsForget _ _ g) (d := Φ.app _ y) e) :
    ∃ Φ₀ : (FunTensor (markedDiskOp.proj d n) q : SSet.{1}) ⟶
        pullback (restrictToAlgebraFamilies (cubeFamilies.proj.{1} d) q) g,
      IsEquivalence Φ₀ ∧ AreNaturallyEquivalent (Φ₀ ≫ pullback.snd _ _) rn ∧
        AreNaturallyEquivalent
          (Φ₀ ≫ pullback.fst _ _ ≫ restrictToModuleColour (cubeFamilies.proj.{1} d) q) rd := by
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have : InnerFibration q := hq.1
  have : Quasicategory (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) :=
    SectionKan.quasicategory_fullSections q _ _
  have : InnerFibration (cubeFamilies.proj.{1} d) :=
    (isCoCartesianFibration_cubeFamilies d).1
  obtain ⟨Φ, hΦ, hΦU, -⟩ := exists_isEquivalence_pairs
    (fd := restrictToModuleColour (cubeFamilies.proj.{1} d) q)
    (rA := restrictToAlgebraFamilies (cubeFamilies.proj.{1} d) q) (g := g)
    (isIsofibration_restrictColours _ q) (isConservative_pairsWithActions g)
    (hasPreservedRealization_pairsWithActions g) (isConservative_restrictionPair h hn hd)
    (hasPreservedRealization_restrictionPair h hn hd) Ψ hΨd hΨA hfree
  refine ⟨Φ, hΦ, ?_, ?_⟩
  · have e := congrArg (· ≫ fst _ _) hΦU
    simp only [Category.assoc, lift_fst] at e
    rw [e]
    exact areNaturallyEquivalent_refl _
  · have e := congrArg (· ≫ snd _ _) hΦU
    simp only [Category.assoc, lift_snd] at e
    rw [e]
    exact areNaturallyEquivalent_refl _

end FieldTheoryResults.DefectTriple

end

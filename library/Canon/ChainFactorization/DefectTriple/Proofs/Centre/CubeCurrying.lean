import Canon.ChainFactorization.DefectTriple.Proofs.Centre.ActionTransport
import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.SSet.ConeSpaceInitial
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.SplitCurrying

/-!
# Centres from sections of the power along single cubes

The power of a symmetric monoidal infinity-category along the single cubes is one again, and a
final inert-preserving section on split families of it that is the algebra at the module colour
gives a centre of the algebra.

## Main results

* `FieldTheoryResults.DefectTriple.isSymmetricMonoidal_cubePowers`
* `FieldTheoryResults.DefectTriple.exists_isCentre_of_pointedSplitSections`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The power along the single cubes is symmetric monoidal. -/
theorem isSymmetricMonoidal_cubePowers (n : ℕ) {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : IsSymmetricMonoidal q) :
    IsSymmetricMonoidal (partPowers.proj (cubeFamilies.proj.{u} n) q (singleCubes.{u} n)) :=
  have := quasicategory_cubeFamilies.{u} n
  have : Quasicategory (singleCubes.{u} n : SSet.{u}) := quasicategory_fullSubcomplex _
  isSymmetricMonoidal_markedPowers hq (isPartitionFamily_braiding_smashProj _)

/-- **A final section of the power gives a centre.** -/
theorem exists_isCentre_of_pointedSplitSections (n : ℕ) {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : IsCoCartesianFibration q)
    (B : (FunTensor (cubeFamilies.proj.{u} n) q : SSet.{u}) _⦋0⦌)
    (h : ∀ b, (partPowers.proj (cubeFamilies.proj.{u} n) q (singleCubes.{u} n)).app _ b =
        NFin.pt 1 →
      lift (𝟙 (singleCubes.{u} n : SSet.{u})) (SSet.const b.1) ≫ powers.eval q _ =
        (singleCubes.{u} n).ι ≫ (homVertexEquiv _ V).symm B.1 →
      ∃ z, IsHomTerminal
        (pointedSplitSections (cubeFamilies.proj.{u} n) q (singleCubes.{u} n) b : SSet.{u}) z) :
    ∃ Z : (algebraActions (cubeFamilies.proj.{u} n) q B : SSet.{u}) _⦋0⦌,
      IsCentre (cubeFamilies.proj.{u} n) q B Z := by
  obtain ⟨b, hb, hbB⟩ := exists_partPowers_vertex (E₁ := singleCubes.{u} n)
    ((homVertexEquiv _ V).symm B.1) ((vertex_mem_fullSubcomplex_iff _).1 B.2.2)
  obtain ⟨z, hz⟩ := h b hb hbB
  obtain ⟨φ, -, hφ⟩ := exists_splitCurrying_isIso hq
    (isCoCartesianFibration_cubeFamilies.{u} n).1 _ b hb hbB
  obtain ⟨i, -, hX, hY, G, h₁, h₂⟩ := exists_cubeActions_isEquivalence n hq B
  have hw := (isStronglyFinal_iff_isStronglyInitial_op _).1
    ((isStronglyFinal_iff_isHomTerminal _).2 ((isHomTerminal_iff_of_iso (asIso φ) z).2 hz))
  have hG : IsEquivalence G := ⟨hY, hX, i, h₂.symm, h₁.symm⟩
  refine ⟨G.app _ (φ.app _ z), (isStronglyFinal_iff_isHomTerminal _).1
    ((isStronglyFinal_iff_isStronglyInitial_op _).2 ?_)⟩
  exact hG.op.isStronglyInitial_app hw

end FieldTheoryResults.DefectTriple

end

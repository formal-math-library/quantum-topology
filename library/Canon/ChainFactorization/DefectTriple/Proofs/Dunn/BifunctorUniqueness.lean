import Canon.ChainFactorization.DefectTriple.Proofs.Additivity.CubeUniqueness
import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.FunctorClasses
import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.PowersSegal
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate

/-!
# Bifunctors are determined on grids

An algebra over little cubes is determined by its values on grids, so in the powers of the target
by either variable a bifunctor on algebra colours and little cubes is determined by its values on
grids: by the intervals of grids in the first variable, as the algebra colours are equivalent to
little intervals, and by the boxes of grids in the second (Lurie, *Higher algebra*, 5.1.2.2).

## Main results

* `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_of_grid_left`
* `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_of_grid_right`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {A L V : SSet.{u}} {r : A ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}

/-- A composite of symmetric monoidal functors is one. -/
theorem isSymMonFunctor_comp {B W : SSet.{u}} {s : B ⟶ NFin.{u}} {w : W ⟶ NFin.{u}}
    {F : A ⟶ B} {G : B ⟶ W} (hF : IsSymMonFunctor r s F) (hG : IsSymMonFunctor s w G) :
    IsSymMonFunctor r w (F ≫ G) :=
  ⟨by rw [Category.assoc, hG.1, hF.1], fun e he => hG.2 _ (hF.2 e he)⟩

variable [IsSymmetricMonoidal q]

/-- Two maps of two variables, symmetric monoidal in the first, on a source equivalent to little
intervals are equivalent if they are so on grids of intervals. -/
theorem areNaturallyEquivalentOver_of_grid_left [Quasicategory L] {p : L ⟶ NFin.{u}}
    {j : nerve (CubeGrid.{u} 1) ⟶ A} {π : (cubeFamilies.{u} 1 : SSet.{u}) ⟶ A}
    {σ : A ⟶ (cubeFamilies.{u} 1 : SSet.{u})} (hπ : IsSymMonFunctor (cubeFamilies.proj 1) r π)
    (hσπ : AreNaturallyEquivalentOver r (σ ≫ π) (𝟙 A))
    (hπj : AreNaturallyEquivalentOver r (CubeGrid.toCubeFamilies 1 ≫ π) j)
    (b b' : A ⊗ L ⟶ V) (hb : b ≫ q = smashProj r p) (hb' : b' ≫ q = smashProj r p)
    (hbc : ∀ e l, IsCoCartesianEdge r e → IsCoCartesianEdge q (b.app _ (e, L.σ 0 l)))
    (hbc' : ∀ e l, IsCoCartesianEdge r e → IsCoCartesianEdge q (b'.app _ (e, L.σ 0 l)))
    (h : AreNaturallyEquivalentOver q (j ▷ L ≫ b) (j ▷ L ≫ b')) :
    AreNaturallyEquivalentOver q b b' := by
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q))
  have := hq.1
  let β := (β_ L NFin.{u}).hom ≫ smashProj (𝟙 NFin.{u}) p
  have hW := isSymmetricMonoidal_powers (q := q) (β := β) inferInstance
    (isPartitionFamily_braiding_smashProj p)
  have hWc := hW.isCoCartesianFibration
  have := hWc.1
  have lifts : ∀ c : A ⊗ L ⟶ V, c ≫ q = smashProj r p →
      (∀ e l, IsCoCartesianEdge r e → IsCoCartesianEdge q (c.app _ (e, L.σ 0 l))) →
      ∃ m : A ⟶ powers q β, IsSymMonFunctor r (powers.proj q β) m ∧
        L ◁ m ≫ powers.eval q β = (β_ L A).hom ≫ c := fun c hc hcc => by
    obtain ⟨m, hm, he⟩ := exists_powers_hom q β r ((β_ L A).hom ≫ c)
      (by rw [Category.assoc, hc, whiskerLeft_braiding_smashProj])
    exact ⟨m, ⟨hm, fun e hec => isCoCartesianEdge_powers hq fun l =>
      (congrArg (IsCoCartesianEdge q) (ConcreteCategory.congr_hom (NatTrans.congr_app he (op ⦋1⦌))
        ((L.σ 0 l, e) : (L ⊗ A : SSet.{u}) _⦋1⦌))).mpr (hcc e l hec)⟩, he⟩
  obtain ⟨m, hm, he⟩ := lifts b hb hbc
  obtain ⟨m', hm', he'⟩ := lifts b' hb' hbc'
  have hj : AreNaturallyEquivalentOver (powers.proj q β) (j ≫ m) (j ≫ m') := by
    refine areNaturallyEquivalentOver_of_eval hq
      (by rw [Category.assoc, Category.assoc, hm.1, hm'.1]) ?_
    rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc, he, he',
      BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc]
    exact CatTransfer.areNaturallyEquivalentOver_comp_left _ h
  have ht : ∀ {m₀ : A ⟶ powers q β}, IsSymMonFunctor r (powers.proj q β) m₀ →
      AreNaturallyEquivalentOver (powers.proj q β) (CubeGrid.toCubeFamilies 1 ≫ π ≫ m₀)
        (j ≫ m₀) := fun {m₀} hm₀ => by
    rw [← Category.assoc]
    exact CatTransfer.areNaturallyEquivalentOver_comp_right m₀ hm₀.1 hπj
  have hK := areNaturallyEquivalentOver_of_toCubeFamilies le_rfl hW
    (isSymMonFunctor_comp hπ hm) (isSymMonFunctor_comp hπ hm')
    (CatTransfer.areNaturallyEquivalentOver_trans hWc (ht hm)
      (CatTransfer.areNaturallyEquivalentOver_trans hWc hj
        (CatTransfer.areNaturallyEquivalentOver_symm hWc (ht hm'))))
  have hs : ∀ {m₀ : A ⟶ powers q β}, IsSymMonFunctor r (powers.proj q β) m₀ →
      AreNaturallyEquivalentOver (powers.proj q β) (σ ≫ π ≫ m₀) m₀ := fun {m₀} hm₀ => by
    have := CatTransfer.areNaturallyEquivalentOver_comp_right m₀ hm₀.1 hσπ
    rwa [Category.assoc, Category.id_comp] at this
  have hmm := CatTransfer.areNaturallyEquivalentOver_trans hWc
    (CatTransfer.areNaturallyEquivalentOver_symm hWc (hs hm))
    (CatTransfer.areNaturallyEquivalentOver_trans hWc
      (CatTransfer.areNaturallyEquivalentOver_comp_left σ hK) (hs hm'))
  have hfin := CatTransfer.areNaturallyEquivalentOver_comp_left (β_ A L).hom
    (areNaturallyEquivalentOver_eval hmm)
  rwa [he, he', SymmetricCategory.symmetry_assoc, SymmetricCategory.symmetry_assoc] at hfin

/-- For `d ≥ 1` two bifunctors on `A` and little `d`-cubes are equivalent if they are so on grids
of boxes in the second variable. -/
theorem areNaturallyEquivalentOver_of_grid_right [Quasicategory A] [InnerFibration r] {d : ℕ} (hd : 1 ≤ d)
    (b b' : A ⊗ (cubeFamilies.{u} d : SSet.{u}) ⟶ V)
    (hb : b ≫ q = smashProj r (cubeFamilies.proj d))
    (hb' : b' ≫ q = smashProj r (cubeFamilies.proj d))
    (hbc : ∀ e e', IsCoCartesianEdge r e → IsCoCartesianEdge (cubeFamilies.proj d) e' →
      IsCoCartesianEdge q (b.app (op ⦋1⦌) (e, e')))
    (hbc' : ∀ e e', IsCoCartesianEdge r e → IsCoCartesianEdge (cubeFamilies.proj d) e' →
      IsCoCartesianEdge q (b'.app (op ⦋1⦌) (e, e')))
    (h : AreNaturallyEquivalentOver q (A ◁ CubeGrid.toCubeFamilies d ≫ b)
      (A ◁ CubeGrid.toCubeFamilies d ≫ b')) :
    AreNaturallyEquivalentOver q b b' := by
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q))
  have := hq.1
  let β := smashProj r (𝟙 NFin.{u})
  have hW := isSymmetricMonoidal_powers (q := q) (β := β) inferInstance
    (isPartitionFamily_smashProj r)
  have lifts : ∀ c : A ⊗ (cubeFamilies.{u} d : SSet.{u}) ⟶ V,
      c ≫ q = smashProj r (cubeFamilies.proj d) →
      (∀ e e', IsCoCartesianEdge r e → IsCoCartesianEdge (cubeFamilies.proj d) e' →
        IsCoCartesianEdge q (c.app (op ⦋1⦌) (e, e'))) →
      ∃ m : (cubeFamilies.{u} d : SSet.{u}) ⟶ powers q β,
        IsSymMonFunctor (cubeFamilies.proj d) (powers.proj q β) m ∧
        A ◁ m ≫ powers.eval q β = c := fun c hc hcc => by
    obtain ⟨m, hm, he⟩ := exists_powers_hom q β (cubeFamilies.proj d) c
      (by rw [hc, whiskerLeft_smashProj])
    exact ⟨m, ⟨hm, fun e hec => isCoCartesianEdge_powers hq fun a =>
      (congrArg (IsCoCartesianEdge q) (ConcreteCategory.congr_hom (NatTrans.congr_app he (op ⦋1⦌))
        ((A.σ 0 a, e) : (A ⊗ (cubeFamilies.{u} d : SSet.{u}) : SSet.{u}) _⦋1⦌))).mpr
        (hcc _ e (isCoCartesianEdge_σ_zero (D := FinPtd.{u}) ‹InnerFibration r› a) hec)⟩, he⟩
  obtain ⟨m, hm, he⟩ := lifts b hb hbc
  obtain ⟨m', hm', he'⟩ := lifts b' hb' hbc'
  have ht : AreNaturallyEquivalentOver (powers.proj q β) (CubeGrid.toCubeFamilies d ≫ m)
      (CubeGrid.toCubeFamilies d ≫ m') := by
    refine areNaturallyEquivalentOver_of_eval hq
      (by rw [Category.assoc, Category.assoc, hm.1, hm'.1]) ?_
    rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc, he, he']
    exact h
  have hfin := areNaturallyEquivalentOver_eval
    (areNaturallyEquivalentOver_of_toCubeFamilies hd hW hm hm' ht)
  rwa [he, he'] at hfin

end FieldTheoryResults.DefectTriple

end

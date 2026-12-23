import Canon.BraidRep.UniversalAnyons.Statements
import Canon.Lemmas.BraidRep.SmallRank.TLUniversal
import Canon.Lemmas.BraidRep.SmallRank.FibFibDense
import Canon.Lemmas.BraidRep.SmallRank.CableUniversal
import Canon.Lemmas.JonesRep.Cable.ModelSevenTwo
import Canon.Lemmas.JonesRep.Cable.ModelNineTwo
import Canon.Lemmas.JonesRep.Cable.ModelNineThree
import Canon.Lemmas.JonesRep.Cable.SeedModels
import Canon.Lemmas.JonesRep.Cable.SeedNineThree

/-!
# Universal anyons among the unitary modular categories of small rank: proof

The statement of `Canon.BraidRep.UniversalAnyons.Statements` is assembled from the lemmas of
`Canon.Lemmas.BraidRep.SmallRank` and `Canon.Lemmas.JonesRep.Cable`.

In each of the categories one simple object `V` is of Temperley–Lieb type at some `r`: the
other simple objects form a family `W 1, …, W (r - 1)` (with repetitions) in which `V ⊗ W ℓ`
is the sum of `W (ℓ - 1)` and `W (ℓ + 1)`. Such an object is self-dual, its braiding has the
form of the Kauffman bracket, and the braid group acts on the spaces `Hom(W ℓ, V^{⊗n})` as in
the sectors of the path model at `r`, whose closed image is known. This gives the objects of
Temperley–Lieb type themselves. The remaining objects `β`, `ω` and `ρ` are members `W (m + 1)`
of the families, summands of `V^{⊗m}` cut out by the Jones–Wenzl idempotent: the braid group
of `n` strands acts on `Hom(W ℓ, W (m + 1)^{⊗n})` as the braids of `n` cables of `m` strands
act on a subspace of a sector of the path model, the cable space. This space has a basis
indexed by the walks on a coarser graph, in which a crossing of two neighbouring cables changes
one vertex of the walk through a unitary matrix depending on the two vertices next to it. The
closed image of the braid group in this coarse model is computed through its Lie algebra, in
all sectors at once and by induction on the number of cables.
-/

universe v u

namespace BraidRep

open CategoryTheory MonoidalCategory TensorCat

/-- Universality of the anyons of small rank, proved.

Route: the source deduces the theorem from the work of Freedman, Larsen and Wang on the
two-eigenvalue problem, of Larsen, Rowell and Wang on the N-eigenvalue problem and of Larsen
and Wang, with the irreducibility criteria of Tuba and Wenzl (their Lemma 5.5) and of Hong,
Rowell and Wang (their Proposition 6.1). Departure: none of these results is used or
formalised; each is replaced as follows.

* The universality of `φ` and `τ` of `(A₁, 3)`, of the Fibonacci anyon, of the two objects `α`
  and of the two `τ`'s of `Fib × Fib`, which the source takes from Freedman, Larsen and Wang:
  each of these objects is of Temperley–Lieb type (`BraidRep.SmallRank.isTLType_fibonacci`,
  `BraidRep.SmallRank.isTLType_a13`, `BraidRep.SmallRank.isTLType_a15Half`,
  `BraidRep.SmallRank.isTLType_a17Half`), and an object of Temperley–Lieb type at `r ≥ 5`,
  `r ≠ 6, 10`, is braiding universal (`BraidRep.SmallRank.IsTLType.isBraidingUniversal`): the
  spaces `Hom(W ℓ, V^{⊗n})` have a basis of fusion trees in which the braid group acts as in
  the path model (`BraidRep.SmallRank.IsTLType.exists_pathBasis`), and the closed image of the
  braid group in the path model contains the special unitary groups of the sectors
  (`JonesRep.jointDense`).
* The irreducibility of the braid representations of `β`, `ω`, `ρ`, which the source takes from
  the braiding eigenvalues by the criteria of Tuba–Wenzl and Hong–Rowell–Wang: these objects
  are the members `W 3` at `r = 7` and `W 3`, `W 4` at `r = 9` of the families, and
  `Hom(W ℓ, W (m + 1)^{⊗n})` is the cable space of the path model
  (`BraidRep.SmallRank.IsTLType.closureContainsSU_homRep_cable`), with the coarse basis
  (`JonesRep.Cable.cableBraid_mulVec_coarse`). The crossing of two cables has the eigenvalues
  `JonesRep.Cable.lam` (`JonesRep.Cable.cableBraid_mulVec_two_of_eq`). At three cables the first
  generator is diagonal with these eigenvalues and only the scalars commute with the first two
  generators (`JonesRep.Cable.eq_smul_one_of_commute_of_topAdm`,
  `JonesRep.eq_smul_one_of_commute_of_braid`, `JonesRep.eq_smul_one_of_commute_of_col_ne_zero`).
* The density for `β`, `ω`, `ρ`, for which the source refers to Freedman–Larsen–Wang or
  Larsen–Rowell–Wang: at three cables a product of the first generator and the adjoint of the
  second has no scalar power, its trace not being a sum of roots of unity
  (`JonesRep.pow_ne_one_of_card_three_of_seven` and its companions), so the Lie algebra of the
  closed image is not scalar in any sector, and it is then all of the traceless skew-Hermitian
  matrices of each sector (`JonesRep.mem_of_normalised`, `JonesRep.mem_of_normalised_of_coupled`,
  `JonesRep.Face.dense_of_sectors`): `JonesRep.Cable.dense_seven_two_three`,
  `JonesRep.Cable.dense_nine_two_three`, `JonesRep.Cable.dense_nine_three_three`. One more
  cable keeps this property (`JonesRep.Cable.dense_succ_of_table`): a subspace of a sector that
  is maximal among those carrying the full special unitary Lie algebra is stable under the last
  generator, hence under the projector on the top channel of the last two cables, a polynomial
  in it (`JonesRep.Cable.exists_topGen_eq_aeval`), and is therefore the whole sector
  (`JonesRep.Face.chase`, `JonesRep.forall_mem_of_chase_col`); two places of the model `(9, 2)`
  at four cables are treated separately (`JonesRep.Cable.mem_sectorImage_lastBlock_seven`,
  `JonesRep.Cable.exists_mem_su_lastBlock`). This gives `JonesRep.Cable.dense_seven_two`,
  `JonesRep.Cable.dense_nine_two`, `JonesRep.Cable.dense_nine_three`, and the objects are
  braiding universal by `BraidRep.SmallRank.IsTLType.isBraidingUniversal_member_of_dense`
  (`BraidRep.SmallRank.isBraidingUniversal_a15Half_two_of_dense`,
  `BraidRep.SmallRank.isBraidingUniversal_a17Half_two_of_dense`,
  `BraidRep.SmallRank.isBraidingUniversal_a17Half_three_of_dense`).
* The clause on `τ × τ`, which the source states without proof: `BraidRep.fibFib_clause`. The
  two factors are of Temperley–Lieb type at `r = 5`, the space of `τ × τ` is the tensor product
  of the spaces of the factors with the diagonal action, and the closed image of the braid group
  contains the products of the special unitary groups of two different sectors of the path model
  (`BraidRep.fibFib_closureContainsSUTensor`).
* Other versions: every step uses only the fusion rules, the unitary structure and the braiding
  of the category, so all unitary modular categories with these fusion rules are covered at
  once. -/
theorem isBraidingUniversal_of_smallRank_fusionRules_proved {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [IsFusion ℂ C]
    [DaggerCategory C] [IsUnitaryModular C] :
    (∀ L : Fin 2 → C, HasFusionRules ℂ FusionRules.fibonacci L → IsBraidingUniversal (L 1)) ∧
    (∀ L : Fin 3 → C, HasFusionRules ℂ FusionRules.a15Half L → ∀ i : Fin 3, i ≠ 0 →
      IsBraidingUniversal (L i)) ∧
    (∀ L : Fin 4 → C, HasFusionRules ℂ FusionRules.a17Half L → ∀ i : Fin 4, i ≠ 0 →
      IsBraidingUniversal (L i)) ∧
    (∀ L : Fin 4 → C, HasFusionRules ℂ FusionRules.a13 L →
      IsBraidingUniversal (L 1) ∧ IsBraidingUniversal (L 2)) ∧
    ∀ L : Fin 4 → C, HasFusionRules ℂ FusionRules.fibFib L →
      IsBraidingUniversal (L 1) ∧ IsBraidingUniversal (L 2) ∧ ¬ IsBraidingUniversal (L 3) ∧
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        Nonempty (((homRep ℂ (L 0) (L 1) n).tprod (homRep ℂ (L 2) (L 2) n)).Equiv
          (homRep ℂ (L 2) (L 3) n)) ∧
        (homRep ℂ (L 2) (L 3) n).IsIrreducible ∧
        JonesRep.ClosureContainsSUTensor (homRep ℂ (L 0) (L 1) n) (homRep ℂ (L 2) (L 2) n) ∧
        ¬ JonesRep.ClosureContainsSU (homRep ℂ (L 2) (L 3) n) := by
  refine ⟨fun L h => SmallRank.isBraidingUniversal_fibonacci h, fun L h i hi => ?_,
    fun L h i hi => ?_, fun L h => ⟨SmallRank.isBraidingUniversal_a13_one h,
      SmallRank.isBraidingUniversal_a13_two h⟩, fun L h => ?_⟩
  · fin_cases i
    · exact absurd rfl hi
    · exact SmallRank.isBraidingUniversal_a15Half_one h
    · exact SmallRank.isBraidingUniversal_a15Half_two_of_dense h
        (JonesRep.Cable.dense_seven_two JonesRep.Cable.dense_seven_two_three)
  · fin_cases i
    · exact absurd rfl hi
    · exact SmallRank.isBraidingUniversal_a17Half_one h
    · exact SmallRank.isBraidingUniversal_a17Half_two_of_dense h
        (JonesRep.Cable.dense_nine_two JonesRep.Cable.dense_nine_two_three)
    · exact SmallRank.isBraidingUniversal_a17Half_three_of_dense h
        (JonesRep.Cable.dense_nine_three JonesRep.Cable.dense_nine_three_three)
  · obtain ⟨h3, hn⟩ := fibFib_clause h
    exact ⟨SmallRank.isBraidingUniversal_fibFib_one h, SmallRank.isBraidingUniversal_fibFib_two h,
      h3, hn⟩

end BraidRep

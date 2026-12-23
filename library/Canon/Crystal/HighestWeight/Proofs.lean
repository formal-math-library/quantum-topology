/-
Proof of Kashiwara's theorem on the crystal bases of the negative part and of the integrable
modules.
-/
import Canon.Crystal.HighestWeight.Statements
import Canon.Lemmas.Crystal.Loop.OutputTransport
import Canon.Lemmas.Crystal.TorusKashiwara

/-!
# Existence and uniqueness of crystal bases: proof

The proof is Kashiwara's induction on the height of the weights (the grand loop), run on the
integrable modules `V(λ)`; the negative part is reached afterwards, through the modules with
large highest weight.
-/

namespace QuantumGroup

open scoped Pointwise

/-- Route: Kashiwara's grand loop (Kashiwara, On crystal bases of the `q`-analogue of universal
enveloping algebras, Section 4), an induction on the height `l` of `ξ` for the weights `λ - ξ`,
through the tensor products `V(λ) ⊗ V(μ)`.  The loop is run on the space of `V(λ)` with its
structure of a module over the quantum group of the root lattice datum, for the family of the
numbers `⟨h_i, λ⟩` (`QuantumGroup.IntegrableModule.RootForm`).
The induction hypothesis is `QuantumGroup.IntegrableModule.RootForm.LoopInv`, for all `λ` at once:
in height at most `l`, `ẽ_i` preserves `L(λ)`, sends a monomial `f̃_{i_1} ⋯ f̃_{i_r} v_λ` to a
monomial or to `0` modulo `q L(λ)`, `f̃_i ẽ_i` fixes modulo `q L(λ)` the monomials that `ẽ_i` does
not send into `q L(λ)`, and the polarization of `V(λ)` has values without pole at `0` on `L(λ)` and
makes the classes of the monomials orthonormal at `q = 0`.  The step is
`QuantumGroup.IntegrableModule.RootForm.LoopInv.succ`, put together from
`QuantumGroup.IntegrableModule.RootForm.LoopInv.raiseStable_succ`,
`QuantumGroup.IntegrableModule.RootForm.LoopInv.raiseMonomial_succ`,
`QuantumGroup.IntegrableModule.RootForm.LoopInv.lowerRaise_succ` and
`QuantumGroup.IntegrableModule.RootForm.formOrthonormal_succ`, and the hypothesis holds at every
height by `QuantumGroup.IntegrableModule.RootForm.loopInv`.
The results that the published proof cites, and the lemmas that stand for them here.
The decomposition of an integrable module into `i`-strings: `Crystal.stringSum_bijective`.
The theorem on the tensor product of two modules of quantum `sl₂`, which gives the action of `ẽ_i`
and `f̃_i` on a tensor of two strings modulo `q`:
`QuantumGroup.IntegrableModule.RootForm.tensorKashiwaraF_tmul_sub_mem` and
`QuantumGroup.IntegrableModule.RootForm.tensorKashiwaraE_tmul_sub_mem`.
The polarization of `V(λ)`, for which the generator F_i is adjoint to q_i⁻¹ K_i E_i:
`QuantumGroup.IntegrableModule.RootForm.polarization` and
`QuantumGroup.IntegrableModule.RootForm.polarization_opF`.
The morphisms `Φ : V(λ + μ) → V(λ) ⊗ V(μ)` and `S : V(λ) ⊗ V(μ) → V(λ)` of the published proof are
`QuantumGroup.IntegrableModule.RootForm.tensorMap` and
`QuantumGroup.IntegrableModule.RootForm.tensorProj`, with
`QuantumGroup.IntegrableModule.RootForm.productForm_tensorMap` (`Φ` is an isometry); the morphism
`Ψ : V(λ) ⊗ V(μ) → V(λ + μ)` is `QuantumGroup.IntegrableModule.RootForm.tensorAdjoint`, the adjoint
of `Φ` on a weight space on which the polarization is nondegenerate, with
`QuantumGroup.IntegrableModule.RootForm.LoopInv.tensorAdjoint_mem` and
`QuantumGroup.IntegrableModule.RootForm.LoopInv.mem_smul_of_tensorMap_mem_succ`.
From the loop, `QuantumGroup.IntegrableModule.RootForm.isCrystalBasis_of_loopInv` gives the crystal
basis of `V(λ)` for the parts `V(λ)_{λ - ν}`; the statements on the negative part and on the maps
`P ↦ P • v_λ` follow in
`QuantumGroup.IntegrableModule.RootForm.LoopOutput.crystal_basis_existence_uniqueness` from
`QuantumGroup.IntegrableModule.RootForm.loopOutput`.
The crystal basis of the negative part in the sense of the notion of the statement is
`QuantumGroup.IntegrableModule.RootForm.LoopOutput.lusztigIsCrystalBasis`.
The passage to the module, the operators, the lattice and the set of classes of the statement is
`QuantumGroup.IntegrableModule.RootForm.LoopOutput.crystal_theorem_of_eq`, which states the
conclusions of the loop on `V(λ)` for any operators, lattice and set of classes equal to those of
the loop, and for any family of subspaces such that every part `V(λ)_{λ - ν}` lies in one of them.
Its hypotheses hold for the data of the statement: the module of the statement has the same space,
and its operators for the torus `q ^ h` are those of the loop by
`QuantumGroup.IntegrableModule.kashiwaraE_eq` and `QuantumGroup.IntegrableModule.kashiwaraF_eq`;
the lattice and the crystal of the statement are by definition the span of the monomials in these
operators and the set of their nonzero classes; the parts of `V(λ)` of weight `λ - ν` lie in
weight spaces of this torus by `QuantumGroup.IntegrableModule.weightSpace_le_uq_weightSpace`, and a
crystal basis stays one for a coarser family of subspaces, `Crystal.IsCrystalBasis.mono_weight`.
The loop gives the decomposition
of `L(λ)` and `B(λ)` along the parts themselves:
`QuantumGroup.IntegrableModule.RootForm.LoopOutput.exists_sum_smul_vector` and
`QuantumGroup.IntegrableModule.RootForm.LoopOutput.exists_smul_vector_of_mem_crystal`.
The normalisations of the two lattices are
`QuantumGroup.LusztigAlgebraB.mem_crystalLattice_inf_weightSpace_zero_iff` and
`QuantumGroup.IntegrableModule.RootForm.ratFunc_smul_vector_mem_crystalLattice_iff`.
The loop and its consequences are proved for classes in the quotient of the whole space by `q L`;
they are read in `L / q L` through `Crystal.toAmbient`, with
`QuantumGroup.LusztigAlgebraB.isCrystalBasis_iff_ambient` and
`QuantumGroup.isCrystalBasis_iff_ambient` for the two notions of a crystal basis.  The two
uniqueness statements are then `QuantumGroup.LusztigAlgebraB.eq_crystalLattice_of_stable` and
`QuantumGroup.IntegrableModule.RootForm.eq_crystalLattice_of_image_toAmbient`, and the induced map
on the classes with its properties is
`QuantumGroup.IntegrableModule.RootForm.LoopOutput.exists_inducedMap`.
Departures.  The published loop carries fourteen statements, on `V(λ)` and on the negative part
together; here the loop carries only the statements on the modules listed above, and the statements
on the negative part are deduced afterwards
(`QuantumGroup.IntegrableModule.RootForm.LoopOutput.isCrystalBasis`) from the projections
`V(λ + μ) → V(λ)`, `QuantumGroup.IntegrableModule.RootForm.weightProj`, and from the comparison of
Kashiwara's operators of the negative part with those of `V(λ)` for `λ` large,
`QuantumGroup.IntegrableModule.RootForm.exists_forall_kashiwara_smul_vector_sub_mem`; the
polarization of the negative part is not used.  The map `Ψ` is only defined for the weights `λ + μ`
up to which `V(λ + μ)` has no singular vector, which holds for large multiples of a fixed weight
(`QuantumGroup.IntegrableModule.RootForm.exists_noSingular`), and the general highest weight is
reached by the projections.  The uniqueness of the two crystal bases is not taken from the
classification of the crystal bases of integrable modules but proved directly for a pair generated
by one vector, `Crystal.IsCrystalBasis.eq_monomialSpan_of_stable`, with its consequence
`Crystal.IsCrystalBasis.eq_monomialSpan` for crystal bases.  The argument uses of the pair `(L, B)`
only that `L` is stable under the operators and that `B` is linearly independent and sent into
`B ∪ {0}` by the `f̃_i`; clause 1 is therefore stated for all such pairs of the negative part.  The
loop is run for the families of numbers `⟨h_i, λ⟩`, not for weights: the modules `V(λ)` of the
statement, for all weight lattices, are reached by the passage above. -/
theorem crystal_basis_existence_uniqueness_proved {I : Type*} [Nonempty I] (C : CartanDatum I)
    {Λ : Type*} [AddCommGroup Λ] (W : WeightLattice C Λ) :
    LusztigAlgebraB.IsCrystalBasis C (LusztigAlgebraB.crystalLattice C)
        (LusztigAlgebraB.crystal C) ∧
      (∀ x : LusztigAlgebraB C,
        x ∈ LusztigAlgebraB.crystalLattice C ∧ x ∈ LusztigAlgebraB.weightSpace C 0 ↔
          x ∈ Submodule.span Crystal.regularAtZero {(1 : LusztigAlgebraB C)}) ∧
      (∃ u : LusztigAlgebraB.crystalLattice C, (u : LusztigAlgebraB C) = 1 ∧
        Submodule.Quotient.mk u ∈ LusztigAlgebraB.crystal C) ∧
      (∀ (L : Submodule Crystal.regularAtZero (LusztigAlgebraB C))
          (B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))),
        (∀ i, ∀ x ∈ L, LusztigAlgebraB.kashiwaraE C i x ∈ L) →
          (∀ i, ∀ x ∈ L, LusztigAlgebraB.kashiwaraF C i x ∈ L) →
          LinearIndependent ℚ
            (fun b : B => (b : ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))) →
          (∀ (i : I) (x y : L), (y : LusztigAlgebraB C) = LusztigAlgebraB.kashiwaraF C i x →
            Submodule.Quotient.mk x ∈ B →
              Submodule.Quotient.mk y ∈ B ∨
                (Submodule.Quotient.mk y :
                  ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) = 0) →
          (∀ x : LusztigAlgebraB C, x ∈ L ∧ x ∈ LusztigAlgebraB.weightSpace C 0 ↔
            x ∈ Submodule.span Crystal.regularAtZero {(1 : LusztigAlgebraB C)}) →
          (∃ u : L, (u : LusztigAlgebraB C) = 1 ∧ Submodule.Quotient.mk u ∈ B) →
          L = LusztigAlgebraB.crystalLattice C ∧
            ∀ (x : L) (y : LusztigAlgebraB.crystalLattice C), (x : LusztigAlgebraB C) = y →
              (Submodule.Quotient.mk x ∈ B ↔
                Submodule.Quotient.mk y ∈ LusztigAlgebraB.crystal C)) ∧
      ∀ (lam : Λ) (hlam : W.IsDominant lam),
        W.IsCrystalBasis (IntegrableModule W lam hlam)
            (IntegrableModule.crystalLattice W lam hlam) (IntegrableModule.crystal W lam hlam) ∧
          (∀ x ∈ IntegrableModule.crystalLattice W lam hlam,
            ∃ (s : Finset (I →₀ ℕ)) (P : (I →₀ ℕ) → LusztigAlgebraB C),
              (∀ ν ∈ s, P ν ∈ LusztigAlgebraB.weightSpace C ν ∧
                P ν • IntegrableModule.vector W lam hlam ∈
                  IntegrableModule.crystalLattice W lam hlam) ∧
              x = ∑ ν ∈ s, P ν • IntegrableModule.vector W lam hlam) ∧
          (∀ b ∈ IntegrableModule.crystal W lam hlam,
            ∃ ν, ∃ P ∈ LusztigAlgebraB.weightSpace C ν,
            ∃ y : IntegrableModule.crystalLattice W lam hlam,
              (y : IntegrableModule W lam hlam) = P • IntegrableModule.vector W lam hlam ∧
                Submodule.Quotient.mk y = b) ∧
          (∀ c : RatFunc ℚ,
            c • IntegrableModule.vector W lam hlam ∈ IntegrableModule.crystalLattice W lam hlam ↔
              c ∈ Crystal.regularAtZero) ∧
          (∃ u : IntegrableModule.crystalLattice W lam hlam,
            (u : IntegrableModule W lam hlam) = IntegrableModule.vector W lam hlam ∧
              Submodule.Quotient.mk u ∈ IntegrableModule.crystal W lam hlam) ∧
          (∀ (L : Submodule Crystal.regularAtZero (IntegrableModule W lam hlam))
              (B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))),
            W.IsCrystalBasis (IntegrableModule W lam hlam) L B →
              (∀ c : RatFunc ℚ, c • IntegrableModule.vector W lam hlam ∈ L ↔
                c ∈ Crystal.regularAtZero) →
              (∃ u : L,
                (u : IntegrableModule W lam hlam) = IntegrableModule.vector W lam hlam ∧
                  Submodule.Quotient.mk u ∈ B) →
              L = IntegrableModule.crystalLattice W lam hlam ∧
                ∀ (x : L) (y : IntegrableModule.crystalLattice W lam hlam),
                  (x : IntegrableModule W lam hlam) = y →
                    (Submodule.Quotient.mk x ∈ B ↔
                      Submodule.Quotient.mk y ∈ IntegrableModule.crystal W lam hlam)) ∧
          (∀ y : IntegrableModule W lam hlam, y ∈ IntegrableModule.crystalLattice W lam hlam ↔
            ∃ P ∈ LusztigAlgebraB.crystalLattice C,
              P • IntegrableModule.vector W lam hlam = y) ∧
          (∀ (i : I), ∀ P ∈ LusztigAlgebraB.crystalLattice C,
            LusztigAlgebraB.kashiwaraF C i P • IntegrableModule.vector W lam hlam -
                W.kashiwaraF (IntegrableModule W lam hlam) i
                  (P • IntegrableModule.vector W lam hlam) ∈
              (RatFunc.X : RatFunc ℚ) • IntegrableModule.crystalLattice W lam hlam) ∧
          ∃ π : (↥(LusztigAlgebraB.crystalLattice C) ⧸
              Submodule.comap (LusztigAlgebraB.crystalLattice C).subtype
                ((RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C)) →
              (↥(IntegrableModule.crystalLattice W lam hlam) ⧸
                Submodule.comap (IntegrableModule.crystalLattice W lam hlam).subtype
                  ((RatFunc.X : RatFunc ℚ) • IntegrableModule.crystalLattice W lam hlam)),
            (∀ (P : LusztigAlgebraB.crystalLattice C)
                (y : IntegrableModule.crystalLattice W lam hlam),
              (y : IntegrableModule W lam hlam) =
                  (P : LusztigAlgebraB C) • IntegrableModule.vector W lam hlam →
                π (Submodule.Quotient.mk P) = Submodule.Quotient.mk y) ∧
            π '' LusztigAlgebraB.crystal C = IntegrableModule.crystal W lam hlam ∪ {0} ∧
            Set.BijOn π {b | b ∈ LusztigAlgebraB.crystal C ∧ π b ≠ 0}
              (IntegrableModule.crystal W lam hlam) ∧
            (∀ (i : I) (P Q : LusztigAlgebraB.crystalLattice C)
                (y y' : IntegrableModule.crystalLattice W lam hlam),
              (Q : LusztigAlgebraB C) = LusztigAlgebraB.kashiwaraF C i P →
              (y' : IntegrableModule W lam hlam) =
                W.kashiwaraF (IntegrableModule W lam hlam) i y →
              π (Submodule.Quotient.mk P) = Submodule.Quotient.mk y →
              π (Submodule.Quotient.mk Q) = Submodule.Quotient.mk y') ∧
            ∀ (i : I) (P Q : LusztigAlgebraB.crystalLattice C)
                (y y' : IntegrableModule.crystalLattice W lam hlam),
              Submodule.Quotient.mk P ∈ LusztigAlgebraB.crystal C →
              π (Submodule.Quotient.mk P) ≠ 0 →
              (Q : LusztigAlgebraB C) = LusztigAlgebraB.kashiwaraE C i P →
              (y' : IntegrableModule W lam hlam) =
                W.kashiwaraE (IntegrableModule W lam hlam) i y →
              π (Submodule.Quotient.mk P) = Submodule.Quotient.mk y →
              π (Submodule.Quotient.mk Q) = Submodule.Quotient.mk y' := by
  have h := IntegrableModule.RootForm.loopOutput C
  refine ⟨h.lusztigIsCrystalBasis, LusztigAlgebraB.mem_crystalLattice_inf_weightSpace_zero_iff C,
    ⟨⟨1, Crystal.mem_monomialSpan_self (LusztigAlgebraB.kashiwaraF C) 1⟩, rfl,
      (LusztigAlgebraB.mk_mem_crystal_iff C _).mpr (LusztigAlgebraB.mk_one_mem_monomialResidues C)⟩,
    fun _ _ hLe hLf hBind hBf _ hB =>
      LusztigAlgebraB.eq_crystalLattice_of_stable C h.isCrystalBasis hLe hLf hBind hBf hB,
    fun lam hlam => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    h.crystal_theorem_of_eq (IntegrableModule.labels W lam)
      (e := W.kashiwaraE (IntegrableModule W lam hlam))
      (f := W.kashiwaraF (IntegrableModule W lam hlam))
      (IntegrableModule.kashiwaraE_eq W lam hlam) (IntegrableModule.kashiwaraF_eq W lam hlam)
      (W' := weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        W.torusDatum (IntegrableModule W lam hlam))
      (fun ν => ⟨_, IntegrableModule.weightSpace_le_uq_weightSpace C
        (IntegrableModule.labels W lam) W.torusDatum
        (IntegrableModule.eval_torus_root W lam hlam) ν⟩)
      (IntegrableModule.crystalLattice W lam hlam) rfl
      (IntegrableModule.crystal W lam hlam) rfl
  refine ⟨?_, h2, h3, h4, h5, fun L B hLB _ hB => h6 L B ?_ hB, h7, h8, h9⟩
  · rw [WeightLattice.IsCrystalBasis, isCrystalBasis_iff_ambient]
    exact h1
  · rw [WeightLattice.IsCrystalBasis, isCrystalBasis_iff_ambient] at hLB
    exact hLB

end QuantumGroup

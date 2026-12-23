import Canon.DrinfeldCategory.KohnoDrinfeld.Statements
import Canon.Bridge.Proofs.DrinfeldCategory.Braided
import Canon.Bridge.Proofs.DrinfeldCategory.EssSurj
import Canon.Bridge.Proofs.DrinfeldCategory.Existence
import Canon.Bridge.Proofs.DrinfeldCategory.Integration
import Canon.Bridge.Proofs.DrinfeldCategory.RootDatum
import Canon.Bridge.Proofs.DrinfeldCategory.Weights
import Canon.Bridge.Proofs.QuantumGroup.Hadic.Braiding
import Canon.Lemmas.LinearAlgebraicGroup.MaximalTorus
import Canon.Other.Proofs.QuantumGroup.DrinfeldCategory.Proofs

/-!
# Proof of the Kohno–Drinfeld theorem
-/

noncomputable section

open CategoryTheory LinearAlgebraicGroup QuantumGroup

open scoped MonoidalCategory TensorProduct Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

-- the instances that the statement finds, ahead of those that the lemmas import
attribute [local instance 1100] CharZero.infinite Module.IsNoetherian.finite
  instIsTorsionFreeOfIsDomainOfNoZeroSMulDivisors IsSimpleModule.instIsNoetherian
attribute [local instance 1200] Module.Finite.matrix FiniteDimensional.finiteDimensional_self

/-- **Kohno–Drinfeld theorem.**

Route: the source derives the theorem from Drinfeld's theorem on quasi-triangular quasi-Hopf
deformations, which identifies `U_ħ(𝔤)` with `U(𝔤)⟦ħ⟧` twisted by the Knizhnik–Zamolodchikov
associator; that argument is `Canon.WeightRepresentation.kohno_drinfeld_proved` for the weight
representations of a reductive root datum with a normalised form. In it Whitehead's theorem, by
which the two are isomorphic as algebras, is `Canon.IsFormalDeformation.exists_lieHom_lift`,
Drinfeld's uniqueness of the associator and the braiding up to twisting is
`Canon.FiniteType.IsTrivialisedHopf.exists_gauge_eq`, and the Knizhnik–Zamolodchikov series is one
of his associators by `Canon.FiniteType.isDrinfeldSeries_kzSeries`. A group, torus, form and base
give such a datum on the character lattice (`Bridge.FormalRep.exists_groupMatch`). The step from
the group, implicit in the source, is
`Bridge.FormalRep.IsGroupMatch.toWeightFunctor`: the formal representations of the group are the
weight representations at one, fully faithfully by generation of the Lie algebra, essentially
surjectively because modules with weights in the character lattice integrate
(`Bridge.FormalRep.exists_isDifferential_of_isWeightDiagonal`), and braided because the Casimir
tensor acts as the Casimir tensor of the form on the lattice
(`Bridge.FormalRep.IsGroupMatch.nonempty_braided_toWeightFunctor`). On the quantum side the
weight representations of the h-adic quantum group are those of the datum
(`Bridge.HadicWeight.IsRootMatch.equivalence`). -/
theorem kohno_drinfeld_proved {n : Type} [Fintype n] [DecidableEq n] {ι : Type} [Fintype ι]
    [DecidableEq ι] (G T : Subgroup (GL n ℂ)) (hG : IsReductive G)
    (hconn : @IsConnected (GL n ℂ) (zariskiTopology n ℂ) (G : Set (GL n ℂ)))
    (hT : IsMaximalTorus G T) :
    (lieSubalgebra G T).IsCartanSubalgebra ∧
      ∀ κ : LinearMap.BilinForm ℂ (lieAlgebra G), κ.Nondegenerate → κ.IsSymm →
        κ.lieInvariant (lieAlgebra G) → (lieSubalgebra G T).IsLongRootNormalized κ →
        ∀ α : ι → Module.Dual ℂ (lieSubalgebra G T), (lieSubalgebra G T).IsRootBase α →
          ∃ (_ : IsCartanForm ((lieSubalgebra G T).dualForm κ) α)
            (_ : Fact (∀ i, α i ∈ characterLattice G T))
            (_ : MonoidalCategory (IsFormalRep G).FullSubcategory)
            (_ : BraidedCategory (IsFormalRep G).FullSubcategory)
            (_ : BraidedCategory
              (HadicWeightRep (characterLattice G T) ((lieSubalgebra G T).dualForm κ) α)),
            TopologicallyFreeLieModule.IsDrinfeldCategory (IsFormalRep G)
              (2 • LieAlgebra.casimirTensor κ)
              (LieAlgebra.kzAssociator (lieAlgebra G) (2 • LieAlgebra.casimirTensor κ)) ∧
            (∀ M N : HadicWeightRep (characterLattice G T) ((lieSubalgebra G T).dualForm κ) α,
              HadicWeightRep.IsRMatrixBraiding (β_ M N).hom) ∧
            ∃ (F : (IsFormalRep G).FullSubcategory ⥤
                HadicWeightRep (characterLattice G T) ((lieSubalgebra G T).dualForm κ) α)
              (_ : F.Braided) (_ : F.Additive), F.Linear (PowerSeries ℂ) ∧ F.IsEquivalence := by
  refine ⟨hT.isCartanSubalgebra hG, fun κ hnd hsym hinv hnorm α hα => ?_⟩
  obtain ⟨D, R, L, B, Ψ, h, hB, hr⟩ :=
    Bridge.FormalRep.exists_groupMatch hG hT hnd hsym hinv hnorm hα
  have hw := Bridge.FormalRep.isWeightDiagonal_classicalAction (G := G) (T := T) hT
  obtain ⟨⟨M, b, hM⟩, ⟨b', hb'⟩, hKD⟩ :=
    Canon.WeightRepresentation.kohno_drinfeld_proved R h.reductive L B hB
  obtain ⟨F, hFb, hFa, hFl, hFe⟩ := hKD M b b' hM hb'
  have ht : LieAlgebra.IsSymmInvariantTensor ℂ (2 • LieAlgebra.casimirTensor κ) := by
    obtain ⟨hcomm, hlie⟩ := LieAlgebra.isSymmInvariantTensor_casimirTensor_of_isSymm κ hsym hinv
    exact ⟨by rw [map_nsmul, hcomm], fun x => by rw [lie_nsmul, hlie, smul_zero]⟩
  obtain ⟨M', β', hD⟩ :=
    Bridge.FormalRep.exists_isDrinfeldCategory_kzAssociator ht
  obtain ⟨hΦ⟩ := h.nonempty_braided_toWeightFunctor hw M' β' hD M b hM
  let _ := M
  let _ := b
  let _ := b'
  have := hr.isCartanForm
    ⟨(hT.isDatum hG hnd hsym hinv).dualForm_comm⟩ hα.2.2.1
  have := hr.fact_root_mem
  let β'' := hr.braidedCategory
  have hκ : ∀ μ ν, Canon.QuantumGroup.expPairing B μ ν = hadicPow (HadicWeightRep.pairing
      ((lieSubalgebra G T).dualForm κ) ((characterLattice G T).subtype μ)
      ((characterLattice G T).subtype ν)) := fun μ ν => by
    rw [Bridge.HadicWeight.hadicPow_eq, HadicWeightRep.pairing, ← h.form, ← h.form, h.form_symm ν μ,
      add_self_div_two]
    rfl
  let _ := hr.fromFunctorBraided
  have := h.toWeightFunctor_additive hw
  have := h.toWeightFunctor_linear hw
  have := h.toWeightFunctor_faithful hw
  have := h.toWeightFunctor_full hw
  have := h.toWeightFunctor_essSurj hw fun V _ _ _ σ hσ =>
    Bridge.FormalRep.exists_isDifferential_of_isWeightDiagonal hG hconn hT σ hσ
  have : (h.toWeightFunctor hw).IsEquivalence := {}
  refine ⟨inferInstance, hr.fact_root_mem, M', β', β'', hD,
    hr.isRMatrixBraiding_braidedCategory hκ hb',
    (h.toWeightFunctor hw ⋙ F) ⋙ hr.fromFunctor, inferInstance, inferInstance, inferInstance,
    inferInstance⟩

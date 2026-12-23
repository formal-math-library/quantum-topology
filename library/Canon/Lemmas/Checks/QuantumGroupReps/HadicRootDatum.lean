/-
The weight representations for any data with a Cartan matrix of finite type are the
representations of the quantum group of a reductive group.
-/
import Canon.Lemmas.Checks.QuantumGroupReps.HadicEquivalence
import Canon.Lemmas.Checks.QuantumGroupReps.RootDatumOfForm

/-!
# Every admitted form is that of a reductive group

The weight representations of an h-adic quantum group are defined for any group `Λ` of linear
forms, any form `B` and any simple roots `α` with a symmetrized Cartan matrix.  If `Λ` is finitely
generated and the form takes the values `α_i · α_j = d_i a_ij` of a normalised Cartan matrix of
finite type on the simple roots, then they are the representations `Rep_ħ^fd(G)` of the reductive
group `G` with the weights in `Λ` that are integral for the coroots of `B`, the roots `α` and the
coroots of `B`.

* `Checks.QuantumGroupReps.exists_isEquivalence_formalLusztigRep`: the equivalence.
-/

open CategoryTheory QuantumGroup QuantumGroup.HadicWeightRep

noncomputable section

namespace Checks.QuantumGroupReps

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- **The weight representations for every admitted form are those of the quantum group of a
reductive group.** The functor keeps the module, the weights and the operators `E i` and `F i`. -/
theorem exists_isEquivalence_formalLusztigRep (hΛ : Λ.FG) {D : CartanDatum ι} (hD : D.IsFiniteType)
    (hn : D.IsNormalized) (hB : ∀ i j, B (α i) (α j) = D.pairing i j) :
    ∃ (_ : Module.Free ℤ (integralWeights Λ B α)) (_ : Module.Finite ℤ (integralWeights Λ B α))
      (G : ReductiveDatum ι (integralWeights Λ B α))
      (F : HadicWeightRep Λ B α ⥤ FormalLusztigRep G),
      (∀ i, (G.root i : Module.Dual ℂ 𝔥) = α i) ∧
        (∀ i (x : integralWeights Λ B α), B (α i) x = G.rootPairing i x) ∧ F.IsEquivalence ∧
        ∀ M, ∃ e : M.M ≃ₗ[PowerSeries ℂ] (F.obj M).obj.V,
          (∀ x : integralWeights Λ B α,
            (weightSpace M.H x).map e.toLinearMap = (F.obj M).obj.weight x) ∧
          (∀ i v, e (M.E i v) = (F.obj M).obj.ρ (RestrictedUq.E _ _ _ i 1) (e v)) ∧
          ∀ i v, e (M.F i v) = (F.obj M).obj.ρ (RestrictedUq.F _ _ _ i 1) (e v) := by
  obtain ⟨hfree, hfin, G, -, h₁⟩ := exists_hasRootDatum (B := B) (α := α) hΛ hD hn hB
  obtain ⟨B', hB'⟩ := exists_isRootForm_of_isFiniteType (G := G)
  have h₂ := hasRootDatum_weightForm G B'
  refine ⟨hfree, hfin, G, h₁.functor h₂ ⋙ toFormal G B', h₁.apply_root, h₁.form_root, inferInstance,
    fun M => ⟨LinearEquiv.refl _ _, fun x => ?_, fun i v => ?_, fun i v => ?_⟩⟩
  · refine (Submodule.map_id _).trans (h₁.weightSpace_change h₂ M x).symm
  · exact (LinearMap.congr_fun (action_E (h₁.change h₂ M) i) v).symm
  · exact (LinearMap.congr_fun (action_F (h₁.change h₂ M) i) v).symm

end Checks.QuantumGroupReps

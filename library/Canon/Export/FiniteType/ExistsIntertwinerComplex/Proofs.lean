import Canon.Bridge.Proofs.Export.FiniteType.DrinfeldKohno
import Canon.Bridge.Proofs.Export.FiniteType.StandardForm
import Canon.Export.FiniteType.ExistsIntertwinerComplex.Statements
import Canon.Lemmas.Export.FiniteType.BraidingUnique
import Canon.Lemmas.Lie.BasisRootBase

/-!
# Drinfeld–Kohno at a complex parameter: proof

Proof of the statement in `Statements`.
-/

open scoped TensorProduct

open QuantumGroup

namespace Export

attribute [local instance 0] Module.Flat.isTorsionFree

/-- **Drinfeld–Kohno theorem** at a complex parameter.

Route: existence and uniqueness of the normalised form are `Export.StandardForm.exists_form` and
`Export.StandardForm.eq_of_forms`; the monodromy, the braiding and the intertwiner are
`Export.DrinfeldKohno.exists_monodromy_braiding_intertwiner`, from the other part of the library's
`Canon.FiniteType.KZ.exists_intertwiner_complex` on Serre's Lie algebra of the datum; every other
braiding is that one by `Export.RMatrixUnique.eq_of_isRMatrixBraiding`. -/
theorem exists_intertwiner_kzMonodromy_rMatrix_proved {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSemisimple ℂ g] {H : LieSubalgebra ℂ g} (b : LieAlgebra.Basis ι H)
    (C : CartanDatum ι) (hA : ∀ i j, C.cartan i j = b.A j i) (hC : C.IsFiniteType)
    (hd : Finset.univ.gcd C.d = 1)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] (ħ : ℂ)
    (hħ : ∀ r : ℚ, ħ ≠ (Real.pi : ℂ) * Complex.I * r) {n : ℕ} (hn : 1 ≤ n)
    (s : ℂˣ) (hs : (s : ℂ) = Complex.exp (ħ / (2 * C.index)))
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    [Module (Uq ℂ (s ^ C.index) (RootDatum.rootLattice C)) W]
    [IsScalarTower ℂ (Uq ℂ (s ^ C.index) (RootDatum.rootLattice C)) W]
    (ρW : Uq ℂ (s ^ C.index) (RootDatum.rootLattice C) →ₐ[ℂ] Module.End ℂ (ℂ ⊗[ℂ] V))
    (hW : ∃ hq, IsQuantumDeformation b V C hA (s ^ C.index) hq ρW)
    (χ : (ℂ ⊗[ℂ] V) ≃ₗ[ℂ] W) (hχ : ∀ a x, χ (ρW a x) = a • χ x) :
    ∃ t : g ⊗[ℂ] g,
      (∃ B : LinearMap.BilinForm ℂ g, B.IsSymm ∧ B.lieInvariant g ∧ B.Nondegenerate ∧
        (∀ i, (C.d i : ℂ) * B (b.e i) (b.f i) = 1) ∧ LieAlgebra.casimirTensor B = t) ∧
      (∀ B : LinearMap.BilinForm ℂ g, B.IsSymm → B.lieInvariant g → B.Nondegenerate →
        (∀ i, (C.d i : ℂ) * B (b.e i) (b.f i) = 1) → LieAlgebra.casimirTensor B = t) ∧
      (∃ ρ : Braid.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n V))ˣ, KZ.IsMonodromyRep V ħ t n ρ) ∧
      (∃ c : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W, IsRMatrixBraiding C s c) ∧
      ∀ ρ : Braid.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n V))ˣ, KZ.IsMonodromyRep V ħ t n ρ →
        ∀ c : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W, IsRMatrixBraiding C s c →
          ∃ e : (⨂[ℂ]^n V) ≃ₗ[ℂ] ⨂[ℂ]^n W, ∀ i : Fin (n - 1),
            e.toLinearMap ∘ₗ (ρ (Braid.BraidGroup.σ i)).val =
              TensorPower.adjacentOperator ℂ W n i c ∘ₗ e.toLinearMap := by
  obtain ⟨B, hsymm, hinv, hnd, hB⟩ := StandardForm.exists_form hA hC
  obtain ⟨hq, hdef⟩ := hW
  have hK : ∀ (x : ι → ℤ) (v : V), (∀ i, ⁅b.h i, v⁆ = (x i : ℂ) • v) → ∀ i,
      Uq.K ℂ (s ^ C.index) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) •
          ((TensorProduct.lid ℂ V).symm ≪≫ₗ χ) v =
        ((((s ^ C.index) ^ C.d i) ^ x i : ℂˣ) : ℂ) • ((TensorProduct.lid ℂ V).symm ≪≫ₗ χ) v := by
    intro x v hv i
    let μ : Module.Dual ℂ H := b.corootBasis.constr ℂ fun j => (x j : ℂ)
    have hμ : ∀ j, μ (b.h' j) = x j := fun j => by
      rw [← b.corootBasis_apply, Module.Basis.constr_basis]
    have hmem : v ∈ LieModule.weightSpace V (μ : H → ℂ) := by
      rw [LieModule.mem_weightSpace]
      intro y
      induction b.corootBasis.mem_span y using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        rw [b.corootBasis_apply, hμ]
        exact hv j
      | zero => simp
      | add y z _ _ hy hz => rw [add_lie, hy, hz, map_add, add_smul]
      | smul r y _ hy => rw [smul_lie, hy, map_smul, smul_eq_mul, smul_smul]
    rw [LinearEquiv.trans_apply, TensorProduct.lid_symm_apply, ← hχ,
      hdef μ x hμ _ (Submodule.tmul_mem_baseChange_of_mem 1 hmem) i, map_smul]
  obtain ⟨hmon, c₀, hc₀, hint⟩ := DrinfeldKohno.exists_monodromy_braiding_intertwiner hA hC hd
    hsymm hinv hnd hB hħ hs hn _ hK
  refine ⟨_, ⟨B, hsymm, hinv, hnd, hB, rfl⟩, fun B' hs' hi' _ hB' => ?_, hmon, ⟨c₀, hc₀⟩,
    fun ρ hρ c hc => ?_⟩
  · rw [StandardForm.eq_of_forms hA hC hs' hsymm hi' hinv fun i =>
      mul_left_cancel₀ (Nat.cast_ne_zero.2 (C.d_pos i).ne') ((hB' i).trans (hB i).symm)]
  · rw [RMatrixUnique.eq_of_isRMatrixBraiding hc hc₀]
    exact hint ρ hρ

end Export

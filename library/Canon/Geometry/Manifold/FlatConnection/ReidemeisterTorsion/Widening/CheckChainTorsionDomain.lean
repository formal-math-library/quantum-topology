import Canon.Geometry.Manifold.FlatConnection.ReidemeisterTorsion

namespace LieGroup

open Set
open scoped Manifold ContDiff TensorProduct Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]

/-- The chain complex and cycles that a torsion model hands to `Matrix.chainTorsion` lie in its
domain. Write `δ i` for the transposed coboundary matrix `Cᵢ₊₁ → Cᵢ` of the dual chain complex,
`Cᵢ = ℝ^(c i · dim 𝔤)`. Then: `δ i ∘ δ (i + 1) = 0`; `Cⱼ = 0` for `j > dim M`; every `z (i + 1) a`
is a cycle; the classes of the `z i a` modulo the boundaries `im δ i` are linearly independent; and
together with the boundaries they span the cycles (all of `C₀` in degree `0`). So the classes of
the `z i` form a basis of the homology, and the value of `TorsionModel.torsion` does not hang on
the cells that `Matrix.chainTorsion` chooses.
See more: ohtsuki-problems-invariants, §7.2, unnumbered.
Catalogue: qt-con-reidemeister-torsion. -/
theorem TorsionModel.chainTorsion_domain
    {A : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G} (m : TorsionModel I I' A) :
    (∀ i, (m.T.coboundaryMatrix m.U m.b i)ᵀ * (m.T.coboundaryMatrix m.U m.b (i + 1))ᵀ = 0) ∧
    (∀ j, Module.finrank ℝ E' < j → m.T.c j * Module.finrank ℝ E = 0) ∧
    (∀ i a, (m.T.coboundaryMatrix m.U m.b i)ᵀ *ᵥ m.z (i + 1) a = 0) ∧
    (∀ i, LinearIndependent ℝ (fun a ↦
      (LinearMap.range (m.T.coboundaryMatrix m.U m.b i)ᵀ.mulVecLin).mkQ (m.z i a))) ∧
    Submodule.span ℝ (range (m.z 0)) ⊔
      LinearMap.range (m.T.coboundaryMatrix m.U m.b 0)ᵀ.mulVecLin = ⊤ ∧
    ∀ i, Submodule.span ℝ (range (m.z (i + 1))) ⊔
      LinearMap.range (m.T.coboundaryMatrix m.U m.b (i + 1))ᵀ.mulVecLin =
        LinearMap.ker (m.T.coboundaryMatrix m.U m.b i)ᵀ.mulVecLin := by
  refine ⟨m.transpose_mul_transpose, fun j hj ↦ by rw [m.T.c_eq_zero j hj, zero_mul],
    fun i a ↦ ?_, fun i ↦ ?_, m.span_zero, m.span_succ⟩
  · have hz : m.z (i + 1) a ∈ LinearMap.ker (m.T.coboundaryMatrix m.U m.b i)ᵀ.mulVecLin := by
      rw [← m.span_succ i]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨a, rfl⟩)
    exact LinearMap.mem_ker.1 hz
  have hmat : ∀ φ : Fin (m.T.c i) → E, (m.T.coboundaryMatrix m.U m.b i) *ᵥ
      (fun t ↦ m.b.repr (φ (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2) =
      fun r ↦ m.b.repr (m.T.coboundary m.U i φ (finProdFinEquiv.symm r).1)
        (finProdFinEquiv.symm r).2 := by
    intro φ
    let L : (Fin (m.T.c i) → E) →ₗ[ℝ] (Fin (m.T.c (i + 1)) → E) :=
      { toFun := m.T.coboundary m.U i
        map_add' := fun φ ψ ↦ funext fun s ↦ by
          simp only [SmoothDeltaComplex.coboundary, Pi.add_apply, map_add, smul_add,
            Finset.sum_add_distrib]
          abel
        map_smul' := fun c φ ↦ funext fun s ↦ by
          simp only [SmoothDeltaComplex.coboundary, Pi.smul_apply, map_smul, RingHom.id_apply,
            smul_add, Finset.smul_sum]
          exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _) }
    have hφ : φ = ∑ t : Fin (m.T.c i * Module.finrank ℝ E),
        m.b.repr (φ (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2 •
          Pi.single (finProdFinEquiv.symm t).1 (m.b (finProdFinEquiv.symm t).2) := by
      rw [finProdFinEquiv.symm.sum_comp (fun p : Fin (m.T.c i) × Fin (Module.finrank ℝ E) ↦
        m.b.repr (φ p.1) p.2 • (Pi.single p.1 (m.b p.2) : Fin (m.T.c i) → E)),
        Fintype.sum_prod_type]
      funext s
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero]
      rw [Finset.sum_eq_single s (fun t _ ht ↦ by simp [Ne.symm ht]) (by simp)]
      simp only [↓reduceIte]
      exact (m.b.sum_repr (φ s)).symm
    funext r
    conv_rhs => rw [hφ]
    change _ = m.b.repr (L (∑ t, _) (finProdFinEquiv.symm r).1) _
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Finsupp.coe_finsetSum,
      Finsupp.coe_smul, smul_eq_mul, Matrix.mulVec, dotProduct,
      SmoothDeltaComplex.coboundaryMatrix]
    exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
  obtain ⟨v, hv⟩ : ∃ v : Fin (Module.finrank ℝ (twistedCohomology I I' A i)) →
      Fin (m.T.c i * Module.finrank ℝ E) → ℝ, ∀ a', v a' = fun t ↦
        m.b.repr (m.T.deRhamMap m.U i (m.rep i a' : M → E' [⋀^Fin i]→L[ℝ] E)
          (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2 :=
    ⟨_, fun _ ↦ rfl⟩
  have hcoc : ∀ a', (m.T.coboundaryMatrix m.U m.b i) *ᵥ v a' = 0 := fun a' ↦ by
    rw [hv, hmat, m.coboundary_deRhamMap i a']
    funext r
    simp
  have hpair : ∀ a a', m.z i a ⬝ᵥ v a' = if a = a' then 1 else 0 := fun a a' ↦ by
    rw [hv]
    exact m.pairing i a a'
  rw [Fintype.linearIndependent_iff]
  intro g hg a'
  have hmem : ∑ a, g a • m.z i a ∈
      LinearMap.range (m.T.coboundaryMatrix m.U m.b i)ᵀ.mulVecLin := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
    simpa only [map_smul] using hg
  obtain ⟨w, hw⟩ := hmem
  rw [Matrix.mulVecLin_apply] at hw
  have h1 : (∑ a, g a • m.z i a) ⬝ᵥ v a' = g a' := by
    simp [sum_dotProduct, smul_dotProduct, hpair]
  rw [← h1, ← hw, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hcoc, dotProduct_zero]

end LieGroup

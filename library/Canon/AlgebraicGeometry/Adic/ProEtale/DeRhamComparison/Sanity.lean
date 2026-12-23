import Canon.AlgebraicGeometry.Adic.ProEtale.DeRhamComparison
import Canon.AlgebraicGeometry.Perfectoid.PeriodSheaf.Sanity
import Canon.Lemmas.ComplementaryLemmas.PeriodRing.LineFiltered

noncomputable section

namespace DeRhamComparisonSanity

open TensorProduct PeriodSheaf PeriodSheaf.Sanity ComplementaryLemmas ComplementaryLemmas.PeriodSheafSanity

universe u

section Generic

variable (p : ℕ) {W A Ainf O Ω : Type u} [CommRing W] [CommRing A] [Algebra W A] [CommRing Ainf]
  [Algebra W Ainf] [CommRing O] [Algebra W O] [IsAdicComplete (Ideal.span {(p : O)}) O]
  [AddCommGroup Ω] [Module A Ω] [Module W Ω] [IsScalarTower W A Ω]

/-- Characterisation (`B_dR⁺ ⊗ E^{∇=0} ⊆ M₀`): for a horizontal section `e` of `E` and
`b ∈ B_dR⁺`, `b ⊗ e` is a section of the auxiliary local system `M₀`.
Catalogue: nt-con-the-auxiliary-b-dr-local-system-m0-associated-to-e-with-the. -/
theorem toOBdRPlus_tmul_mem_auxLocalSystem (ι : A →ₐ[W] O) (θ : Ainf →ₐ[W] O)
    {d : Derivation W A Ω} {E : Type u} [AddCommGroup E] [Module (Localization.Away (p : A)) E]
    (F : Module.FilteredConnection (derivationInvertP p d) E) (b : BdRPlus (thetaInvertP p θ))
    {e : E} (he : F.toFun e = 0) :
    BdRPlus.toOBdRPlus p ι θ b ⊗ₜ e ∈ auxLocalSystem p ι θ F := by
  rw [auxLocalSystem, deRhamLattice, AddMonoidHom.mem_ker, connectionTensor, pullbackConnection,
    liftAddHom_tmul]
  simp only [AddMonoidHom.mk'_apply]
  rw [he, map_zero, add_zero, connection_toOBdRPlus, zero_tmul]

/-- The zero filtered `O_X`-module with integrable connection `E = 0`. -/
def zeroConn (d : Derivation W A Ω) : Module.FilteredConnection d PUnit.{u + 1} where
  toFun := 0
  leibniz _ _ := Subsingleton.elim _ _
  integrable := ⟨0, fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _,
    fun _ => rfl⟩
  finite := inferInstance
  projective := inferInstance
  fil _ := ⊥
  fil_antitone _ _ _ := le_rfl
  fil_separated := iInf_const
  fil_exhaustive := eq_top_iff.mpr fun x _ => by rw [Subsingleton.elim x 0]; exact zero_mem _
  fil_complemented _ := isComplemented_bot
  griffiths _ _ _ := ⟨0, Subsingleton.elim _ _⟩

/-- The zero `OB_dR⁺`-module with integrable connection, on a module with one element. -/
def zeroOBModule (ι : A →ₐ[W] O) (θ : Ainf →ₐ[W] O) (d : Derivation W A Ω) (M : Type*)
    [AddCommGroup M] [Module (OBdRPlus p ι θ) M] [Subsingleton M] : OBdRPlusModule p ι θ d M where
  toFun := 0
  leibniz _ _ := Subsingleton.elim _ _
  integrable := ⟨0, fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _,
    fun _ => rfl⟩
  finite := inferInstance
  free := inferInstance

end Generic

section Disc

open Polynomial

variable (p : ℕ) [Fact p.Prime] {W Ainf O : Type u} [CommRing W] [CommRing Ainf] [Algebra W Ainf]
  [IsAdicComplete (Ideal.span {(p : Ainf)}) Ainf] [CommRing O] [Algebra W O]
  [IsAdicComplete (Ideal.span {(p : O)}) O] (ι : CompletedPlus W[X] p →ₐ[W] O)
  (θ : Ainf →ₐ[W] O) {τ : Ainf} (hτ : θ τ = ι (algebraMap W[X] _ X))
  {d : Derivation W (CompletedPlus W[X] p) (CompletedPlus W[X] p)}
  (hd : d (algebraMap W[X] _ X) = 1)

include hτ hd

/-- On the closed disc, `M₀ = B_dR⁺` for `E = O_X` with the trivial connection.
Catalogue: nt-con-the-auxiliary-b-dr-local-system-m0-associated-to-e-with-the. -/
theorem tmul_one_mem_auxLocalSystem_iff (x : OBdRPlus p ι θ) :
    x ⊗ₜ (1 : Localization.Away (p : CompletedPlus W[X] p)) ∈ auxLocalSystem p ι θ
        (lineFilteredConnection (derivationInvertP p d) ι_mul_ι_tensorProduct_self 0) ↔
      x ∈ (BdRPlus.toOBdRPlus p ι θ).range :=
  tmul_one_mem_deRhamLattice_zero_iff p ι θ hτ hd x

/-- On the closed disc, `M₀` is free of rank one over `B_dR⁺` for `E = O_X` with any connection, and its
generator `u ⊗ 1` generates `OB_dR⁺ ⊗ E`.
Catalogue: nt-con-the-auxiliary-b-dr-local-system-m0-associated-to-e-with-the. -/
theorem exists_generator_auxLocalSystem
    (ω : Localization.Away (p : CompletedPlus W[X] p) ⊗[CompletedPlus W[X] p]
      CompletedPlus W[X] p) :
    ∃ u : (OBdRPlus p ι θ)ˣ, ∀ x : OBdRPlus p ι θ,
      x ⊗ₜ (1 : Localization.Away (p : CompletedPlus W[X] p)) ∈ auxLocalSystem p ι θ
          (lineFilteredConnection (derivationInvertP p d) ι_mul_ι_tensorProduct_self ω) ↔
        ∃ b, x = BdRPlus.toOBdRPlus p ι θ b * u :=
  exists_generator_deRhamLattice p ι θ hτ hd ω

/-- Non-instance (the connection of `E` counts in `∇_{𝕄₀} = ∇ ⊗ 1 + 1 ⊗ ∇_E`): on the closed disc, for
`E = O_X` with `∇ f = d f + f dT`, the element `1 ⊗ 1` is not in `M₀`.
Catalogue: nt-con-the-auxiliary-b-dr-local-system-m0-associated-to-e-with-the. -/
theorem one_tmul_one_not_mem_auxLocalSystem [Nontrivial (Localization.Away (p : O))] :
    (1 : OBdRPlus p ι θ) ⊗ₜ (1 : Localization.Away (p : CompletedPlus W[X] p)) ∉
      auxLocalSystem p ι θ (lineFilteredConnection (derivationInvertP p d)
        ι_mul_ι_tensorProduct_self (1 ⊗ₜ 1)) := by
  intro h
  have h1 := (tmul_one_mem_deRhamLattice_iff p ι θ d (1 ⊗ₜ 1) 1).mp h
  rw [Derivation.map_one_eq_zero, zero_add, one_smul, omegaToOBdRPlus,
    LinearMap.liftBaseChange_tmul, one_smul] at h1
  refine X_tmul_one_not_mem_range p ι θ hτ ((connection_eq_zero_iff p ι θ hτ hd _).mp ?_)
  rw [connection_algebraMap, connectionInfOB_tmul, hd]
  exact h1

end Disc

end DeRhamComparisonSanity

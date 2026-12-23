/-
Poles of the currents of the Yangian on arbitrary modules, and eigenvectors for its eigenvalues.
-/
import Canon.Lemmas.ConformalBlock.Factorisation.PairRepresentation
import Canon.Lemmas.QuantumGroup.GTL.Spectrum
import Canon.Lemmas.QuantumGroup.Yangian.EvalSlTwo

/-!
# Poles and eigenvalues of the currents of the Yangian

A series that is not rational has every number as a pole, and no rational one has.  So the pole
set of a module is everything exactly when one of its currents is not rational, as on the Yangian
itself.  On a finite-dimensional module the eigenvalues of the `ξ_{i,r}` have eigenvectors, so that
eigenvectors see all zeros and poles of the eigenvalues.

## Main results

* `Checks.YangianPoles.poleSet_eq_univ_iff`, with the example `Checks.YangianPoles.poleSet_self`.
* `Checks.YangianPoles.exists_eigenvector`.
* `Checks.YangianPoles.mem_eigenvalueZerosPoles_iff`.
-/

noncomputable section

namespace Checks.YangianPoles

open LinearRecurrence Polynomial QuantumGroup QuantumGroup.Yangian

/-! ### Series that are not rational -/

section

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- A rational series has finitely many poles. -/
theorem poles_finite {c : ℕ → M} {g : ℂ[X]} (hg : IsGeneratingPoly g c) (h0 : g ≠ 0) :
    (RationalSeries.poles c).Finite :=
  g.roots.toFinset.finite_toSet.subset fun a ha => by
    simpa [h0] using ha g hg

/-- Every number is a pole of a series exactly when only the zero polynomial makes the series
polynomial. -/
theorem poles_eq_univ_iff (c : ℕ → M) :
    RationalSeries.poles c = Set.univ ↔ ∀ g : ℂ[X], IsGeneratingPoly g c → g = 0 := by
  refine ⟨fun h g hg => ?_, fun h => Set.eq_univ_of_forall fun a g hg => ?_⟩
  · by_contra h0
    exact Set.infinite_univ (h ▸ poles_finite hg h0)
  · rw [h g hg, eval_zero]

end

variable {I : Type*} (C : CartanDatum I) (ħ : ℂ) (V : Type*) [AddCommGroup V] [Module ℂ V]
  [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V]

/-- The pole set of a module is everything exactly when one of the series `ξ_i(u)`, `ξ_i(u)⁻¹` and
`x^±_i(u)` is not rational on it. -/
theorem poleSet_eq_univ_iff [Finite I] :
    poleSet C ħ V = Set.univ ↔
      ∃ i, (∀ g : ℂ[X], IsGeneratingPoly g (fun r => ħ • xiOp C ħ V i r) → g = 0) ∨
        (∀ g : ℂ[X], IsGeneratingPoly g (xiInvOp C ħ V i) → g = 0) ∨
        ∃ s, ∀ g : ℂ[X], IsGeneratingPoly g (fun r => ħ • xOp C ħ V s i r) → g = 0 := by
  constructor
  · intro h
    by_contra! hcon
    refine Set.infinite_univ (h ▸ Set.finite_iUnion fun i => ?_ : (Set.univ : Set ℂ).Finite)
    obtain ⟨⟨g, hg, h0⟩, ⟨g', hg', h0'⟩, hx⟩ := hcon i
    refine ((poles_finite hg h0).union (poles_finite hg' h0')).union (Set.finite_iUnion fun s => ?_)
    obtain ⟨g'', hg'', h0''⟩ := hx s
    exact poles_finite hg'' h0''
  · rintro ⟨i, h⟩
    refine Set.eq_univ_of_forall fun a => Set.mem_iUnion.2 ⟨i, ?_⟩
    rcases h with h | h | ⟨s, h⟩
    · exact Or.inl (Or.inl (((poles_eq_univ_iff _).2 h).ge trivial))
    · exact Or.inl (Or.inr (((poles_eq_univ_iff _).2 h).ge trivial))
    · exact Or.inr (Set.mem_iUnion.2 ⟨s, ((poles_eq_univ_iff _).2 h).ge trivial⟩)

/-- Example: on the Yangian of `𝔰𝔩₂` itself every number is a pole. -/
theorem poleSet_self {ħ : ℂ} (hħ : ħ ≠ 0) :
    poleSet CartanDatum.slTwo ħ (Yangian CartanDatum.slTwo ħ) = Set.univ := by
  refine Set.eq_univ_of_forall fun a => Set.mem_iUnion.2 ⟨0, Or.inl (Or.inl fun g hg => ?_)⟩
  let L : Module.End ℂ (Yangian CartanDatum.slTwo ħ) →ₗ[ℂ] YangianEvalSlTwo.Eval ħ a :=
    { toFun := fun T => T 1 • YangianEvalSlTwo.topVector ħ a
      map_add' := fun S T => by rw [LinearMap.add_apply, add_smul]
      map_smul' := fun c T => by rw [LinearMap.smul_apply, smul_assoc, RingHom.id_apply] }
  have hL : ∀ r, L (ħ • xiOp CartanDatum.slTwo ħ (Yangian CartanDatum.slTwo ħ) 0 r) =
      a ^ r • ħ • YangianEvalSlTwo.topVector ħ a := fun r => by
    rw [map_smul, smul_comm (a ^ r)]
    congr 1
    have h : xiOp CartanDatum.slTwo ħ (Yangian CartanDatum.slTwo ħ) 0 r 1 =
      xi CartanDatum.slTwo ħ 0 r := mul_one _
    change xiOp CartanDatum.slTwo ħ (Yangian CartanDatum.slTwo ħ) 0 r 1 •
      YangianEvalSlTwo.topVector ħ a = _
    rw [h]
    refine (YangianEvalSlTwo.xiOp_eval_apply r _).trans ?_
    change _ = a ^ r • (![1, 0] : Fin 2 → ℂ)
    ext j
    fin_cases j <;> simp [YangianEvalSlTwo.topVector]
  have htop : ħ • YangianEvalSlTwo.topVector ħ a ≠ 0 := smul_ne_zero hħ fun h => by
    simpa using congrFun (show (![1, 0] : Fin 2 → ℂ) = 0 from h) 0
  refine (RationalSeries.poles_pow_smul a htop).ge rfl g ?_
  simpa only [hL] using GTL.isGeneratingPoly_map hg L

/-! ### Eigenvalues -/

variable {C ħ V} [FiniteDimensional ℂ V]

/-- **Eigenvalues have eigenvectors.**  If numbers `γ_a` belong to a nonzero joint generalised
eigenspace of some of the operators `ξ_{i,r}` on a finite-dimensional module, they are the
eigenvalues of a joint eigenvector. -/
theorem exists_eigenvector {ι : Type*} (e : ι → I × ℕ) {γ : ι → ℂ}
    (h : ⨅ a, (xiOp C ħ V (e a).1 (e a).2).maxGenEigenspace (γ a) ≠ ⊥) :
    ∃ v : V, v ≠ 0 ∧ ∀ a, xiOp C ħ V (e a).1 (e a).2 v = γ a • v := by
  obtain ⟨v, hv, hv0, hc⟩ := Module.End.exists_common_eigenvector
    (fun a => xiOp C ħ V (e a).1 (e a).2)
    (fun a b => GTL.xiSeq_commute (Algebra.lsmul ℂ ℂ V) _ _ _ _) h fun a w hw => by
      rw [Submodule.mem_iInf] at hw ⊢
      exact fun b => Module.End.mapsTo_maxGenEigenspace_of_comm
        (GTL.xiSeq_commute (Algebra.lsmul ℂ ℂ V) _ _ _ _) _ (hw b)
  refine ⟨v, hv0, fun a => ?_⟩
  obtain ⟨c, hc⟩ := hc a
  suffices c = γ a by rw [hc, this]
  by_contra hne
  refine hv0 (Submodule.disjoint_def.1
    ((xiOp C ħ V (e a).1 (e a).2).disjoint_genEigenspace hne ⊤ ⊤) v ?_
      ((Submodule.mem_iInf _).1 hv a))
  exact Module.End.mem_maxGenEigenspace _ _ _ |>.2 ⟨1, by simp [hc]⟩

/-- The zeros and poles found with eigenvectors are those of all eigenvalues: of the families
`γ` of numbers with a nonzero joint generalised eigenspace. -/
theorem mem_eigenvalueZerosPoles_iff {z : ℂ} :
    z ∈ eigenvalueZerosPoles C ħ V ↔
      ∃ γ : I → ℕ → ℂ,
        (⨅ a : I × ℕ, (xiOp C ħ V a.1 a.2).maxGenEigenspace (γ a.1 a.2)) ≠ ⊥ ∧
          ∃ i, z ∈ RationalSeries.poles (fun r => ħ * γ i r) ∨
            1 + ħ * RationalSeries.value (γ i) z = 0 := by
  constructor
  · rintro ⟨i, γ, v, hv, hγ, hz⟩
    let S : Submodule ℂ V := ⨅ r, (xiOp C ħ V i r).eigenspace (γ r)
    have hvS : v ∈ S := (Submodule.mem_iInf _).2 fun r => Module.End.mem_eigenspace_iff.2 (hγ r)
    obtain ⟨w, hw, hw0, hc⟩ := Module.End.exists_common_eigenvector
      (fun a : I × ℕ => xiOp C ħ V a.1 a.2)
      (fun a b => GTL.xiSeq_commute (Algebra.lsmul ℂ ℂ V) _ _ _ _)
      (S := S) (fun h => hv ((Submodule.mem_bot ℂ).1 (h ▸ hvS))) fun a w hw => by
        rw [Submodule.mem_iInf] at hw ⊢
        exact fun r => Module.End.mapsTo_genEigenspace_of_comm
          (GTL.xiSeq_commute (Algebra.lsmul ℂ ℂ V) _ _ _ _) _ 1 (hw r)
    choose c hc using hc
    refine ⟨fun j r => c (j, r), fun h => hw0 ((Submodule.mem_bot ℂ).1 (h ▸ (Submodule.mem_iInf _).2
      fun a => (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp [hc a]⟩)), i, ?_⟩
    have hci : (fun r => c (i, r)) = γ := funext fun r => smul_left_injective ℂ hw0
      ((hc (i, r)).symm.trans (Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hw r)))
    simpa only [hci, ← congrFun hci] using hz
  · rintro ⟨γ, h, i, hz⟩
    obtain ⟨v, hv, hγ⟩ := exists_eigenvector (fun a : I × ℕ => a) (γ := fun a => γ a.1 a.2) h
    exact ⟨i, γ i, v, hv, fun r => hγ (i, r), hz⟩

end Checks.YangianPoles

end

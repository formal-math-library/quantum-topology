/-
Derivations of the ring of characters and the Poisson structures with Goldman's crossing formula.
-/
import Canon.Lemmas.Skein.GoldmanCommutator

/-!
# Derivations of the ring of characters

Trace functions generate the ring of invariant functions on the representations of a group in
`SL₂(ℂ)`, so a derivation at a representation is determined by its values on them.  On a compact
connected oriented surface there is, for every invariant form, exactly one Poisson structure with
Goldman's crossing formula.

## Main results

* `ComparisonTheorems.GoldmanBracket.derivation_ext`: derivations at a representation.
* `ComparisonTheorems.GoldmanBracket.biderivation_ext`: derivations in two arguments.
* `ComparisonTheorems.GoldmanBracket.existsUnique_isGoldmanBracket`: the Poisson structure.
-/

open CharacterVariety
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

section Derivation

variable {Γ : Type*} [Group Γ] {ρ : Γ →* Matrix.SpecialLinearGroup (Fin 2) ℂ}

/-- Two derivations at `ρ` of the invariant ring that agree on trace functions are equal. -/
theorem derivation_ext {D D' : invariantRing Γ →ₗ[ℂ] ℂ}
    (hD : ∀ a b, D (a * b) = a.1 ρ * D b + b.1 ρ * D a)
    (hD' : ∀ a b, D' (a * b) = a.1 ρ * D' b + b.1 ρ * D' a)
    (h : ∀ g, D (invariantTrace g) = D' (invariantTrace g)) : D = D' := by
  have hone : ∀ {D : invariantRing Γ →ₗ[ℂ] ℂ},
      (∀ a b, D (a * b) = a.1 ρ * D b + b.1 ρ * D a) → D 1 = 0 := fun {D} hD => by
    have := hD 1 1
    simpa using this
  have e := traceAlgebra_eq_invariantRing (G := Γ)
  refine LinearMap.ext fun ⟨f, hf⟩ => ?_
  have hf' : f ∈ traceAlgebra (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) Γ :=
    e.symm ▸ hf
  induction hf' using Algebra.adjoin_induction with
  | mem f hm =>
    obtain ⟨g, rfl⟩ := hm
    exact h g
  | algebraMap r =>
    have e : (⟨algebraMap ℂ _ r, hf⟩ : invariantRing Γ) = r • 1 :=
      Subtype.ext (Algebra.algebraMap_eq_smul_one r)
    rw [e, map_smul, map_smul, hone hD, hone hD']
  | add f f' hm hm' h1 h2 =>
    exact (map_add D ⟨f, e ▸ hm⟩ ⟨f', e ▸ hm'⟩).trans ((congrArg₂ (· + ·) (h1 _) (h2 _)).trans
      (map_add D' ⟨f, e ▸ hm⟩ ⟨f', e ▸ hm'⟩).symm)
  | mul f f' hm hm' h1 h2 =>
    refine (hD ⟨f, e ▸ hm⟩ ⟨f', e ▸ hm'⟩).trans ?_
    rw [h1, h2]
    exact (hD' _ _).symm

/-- Two bilinear maps on the invariant ring that are derivations at `ρ` in both arguments and agree
on trace functions are equal. -/
theorem biderivation_ext {D D' : invariantRing Γ →ₗ[ℂ] invariantRing Γ →ₗ[ℂ] ℂ}
    (hl : ∀ a b c, D (a * b) c = a.1 ρ * D b c + b.1 ρ * D a c)
    (hr : ∀ a b c, D a (b * c) = b.1 ρ * D a c + c.1 ρ * D a b)
    (hl' : ∀ a b c, D' (a * b) c = a.1 ρ * D' b c + b.1 ρ * D' a c)
    (hr' : ∀ a b c, D' a (b * c) = b.1 ρ * D' a c + c.1 ρ * D' a b)
    (h : ∀ g g', D (invariantTrace g) (invariantTrace g') =
      D' (invariantTrace g) (invariantTrace g')) : D = D' := by
  have h1 : ∀ g, D (invariantTrace g) = D' (invariantTrace g) := fun g =>
    derivation_ext (hr _) (hr' _) (h g)
  have h2 : D.flip = D'.flip := LinearMap.ext fun c =>
    derivation_ext (D := D.flip c) (D' := D'.flip c) (fun a b => hl a b c) (fun a b => hl' a b c)
      fun g => LinearMap.congr_fun (h1 g) c
  exact LinearMap.ext₂ fun a b => LinearMap.congr_fun₂ h2 b a

end Derivation

section Scaling

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold J ∞ F]

/-- A multiple of Goldman's bracket is Goldman's bracket of the form divided by the factor. -/
theorem exists_isGoldmanBracket_of_one {o : Manifold.Orientation J F} {x : F} (c : ℂ)
    {P : PoissonAlgebra ℂ (invariantRing (FundamentalGroup F x))} (hP : IsGoldmanBracket o x 1 P) :
    ∃ Q, IsGoldmanBracket o x c Q := by
  refine ⟨⟨c⁻¹ • P.bracket, fun a => ?_, fun a b d => ?_, fun a b d => ?_⟩,
    fun α β h γα γβ hα hβ g hg a b ha hb ρ => ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, P.bracket_self, smul_zero]
  · simp only [LinearMap.smul_apply, map_smul]
    rw [P.jacobi, smul_add, smul_add]
  · simp only [LinearMap.smul_apply]
    rw [P.leibniz, smul_add, smul_mul_assoc, mul_smul_comm]
  · have h1 := hP α β h γα γβ hα hβ g hg a b ha hb ρ
    rw [inv_one, one_mul] at h1
    exact congrArg (c⁻¹ * ·) h1

/-- **Goldman's Poisson structure.**  On a compact connected oriented surface and for every
invariant form there is exactly one Poisson structure on the ring of characters with Goldman's
crossing formula. -/
theorem existsUnique_isGoldmanBracket [T2Space F] [CompactSpace F] [ConnectedSpace F]
    (o : Manifold.Orientation J F) (x : F) (c : ℂ) : ∃! P, IsGoldmanBracket o x c P := by
  have : LocallyPathConnectedSpace F :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners J F
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨P, -, hP, -⟩ := Skein.exists_quantization_isGoldmanBracket o x
  obtain ⟨Q, hQ⟩ := exists_isGoldmanBracket_of_one c hP
  exact ⟨Q, hQ, fun Q' hQ' => hQ'.unique hQ⟩

end Scaling

end ComparisonTheorems.GoldmanBracket

end

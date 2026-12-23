/-
Representations with closed orbits and the points of the classical character variety.
-/
import Canon.Lemmas.ShortProofs.GoodLocus.CharacterVariety

/-!
# Closed orbits and the points of the character variety

The invariant functions separate the closed orbits of a reductive group.  So two representations
of the group of a closed surface with closed orbits have the same class in the character variety
exactly when they are conjugate; the good representations are such.

## Main results

* `Checks.ClosedOrbits.exists_invariant_eq_one_eq_zero`: invariants separate closed orbits.
* `Checks.ClosedOrbits.character_eq_iff`: the classes of representations with closed orbits.
-/

noncomputable section

open AffineGroup ChainFactorization.ClassicalCharacterVariety ShortProofs.GoodLocus

namespace Checks.ClosedOrbits

/-- Two closed orbits of a linearly reductive group that are different are separated by an
invariant. -/
theorem exists_invariant_eq_one_eq_zero {k H A : Type*} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    {P : RightComodule k H A} (hP : P.IsAlgebraCoaction) {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) {x y : A →ₐ[k] k} (hx : IsClosedOrbit hP x)
    (hy : IsClosedOrbit hP y) (hxy : ∀ g : Points k H k, x.comp (hP.point g.hom) ≠ y) :
    ∃ f ∈ P.invariants, x f = 1 ∧ y f = 0 := by
  have htop : RingHom.ker (orbitMap hP x) ⊔ RingHom.ker (orbitMap hP y) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨χ, hχ⟩ := Unicity.exists_algHom_ker_eq (k := k) m
    have hker : ∀ b ∈ m, χ b = 0 := fun b hb => RingHom.mem_ker.1 (hχ.symm ▸ hb)
    obtain ⟨g, hg⟩ := hx χ fun a ha => hker a (hle (Submodule.mem_sup_left ha))
    obtain ⟨g', hg'⟩ := hy χ fun a ha => hker a (hle (Submodule.mem_sup_right ha))
    refine hxy (g * g'⁻¹) ?_
    rw [point_mul, ← AlgHom.comp_assoc, ← hg, hg', AlgHom.comp_assoc, ← point_mul,
      mul_inv_cancel, point_one, AlgHom.comp_id]
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 htop)
  refine ⟨P.reynolds μ v, P.reynolds_mem_invariants hμ v, ?_, ?_⟩
  · rw [← apply_orbitMap_linear hP, ← hμ.map_one, ← map_one (orbitMap hP x), ← huv, map_add,
      RingHom.mem_ker.1 hu, zero_add]
  · rw [← apply_orbitMap_linear hP, RingHom.mem_ker.1 hv, map_zero]

variable {H : Type*} [CommRing H] [HopfAlgebra ℂ H] [IsDomain H] [Algebra.FiniteType ℂ H] {g : ℕ}

/-- Conjugate representations have the same class in the character variety. -/
theorem character_conj (h : Points ℂ H ℂ) (ρ : Representation H g) :
    (Representation.conj h ρ).character = ρ.character := by
  have hf : ∀ f : CoordinateRing H g, (Representation.conj h ρ).eval f = ρ.eval f := fun f => by
    rw [← inv_inv h, ← eval_comp_point, AlgHom.comp_apply,
      RightComodule.IsAlgebraCoaction.point_apply, RightComodule.reynolds_apply,
      RightComodule.mem_invariants.1 (mem_invariants_iff.2 f.2)]
    simp
  refine MaximalSpectrum.ext (Ideal.ext fun f => ?_)
  change (Representation.conj h ρ).eval f = 0 ↔ ρ.eval f = 0
  rw [hf]

/-- A closed orbit of representations is a closed orbit of points of their coordinate ring. -/
theorem isClosedOrbit_eval {ρ : Representation H g} (hρ : ρ.HasClosedOrbit) :
    IsClosedOrbit isAlgebraCoaction_repComodule ρ.eval := fun χ hχ => by
  obtain ⟨S, hS⟩ := hρ
  obtain ⟨σ, rfl⟩ := exists_eval_eq χ
  have hσ : σ ∈ {σ : Representation H g | ∀ f ∈ S, σ.eval f = 0} := fun f hf => by
    refine hχ f (ext_points (k := ℂ) fun h => ?_)
    rw [apply_orbitMap, map_zero, ← AlgHom.comp_apply, eval_comp_point]
    exact ((Set.ext_iff.1 hS _).1 ⟨h⁻¹, rfl⟩) f hf
  rw [← hS] at hσ
  obtain ⟨h, rfl⟩ := hσ
  exact ⟨h⁻¹, by rw [eval_comp_point, inv_inv]⟩

/-- **Classes of representations with closed orbits.**  For a connected reductive group, given by a
finitely generated domain `H` with a normalised integral, two representations with closed orbits
have the same class in the character variety exactly when they are conjugate. -/
theorem character_eq_iff {μ : H →ₗ[ℂ] ℂ} (hμ : RightComodule.IsNormalizedIntegral μ)
    {ρ σ : Representation H g} (hρ : ρ.HasClosedOrbit) (hσ : σ.HasClosedOrbit) :
    ρ.character = σ.character ↔ ∃ h, Representation.conj h ρ = σ := by
  have hA : Algebra.FiniteType ℂ (RepRing H g) := finiteType_repRing
  constructor
  · intro hρσ
    by_contra hne
    obtain ⟨f, hf, h1, h0⟩ := exists_invariant_eq_one_eq_zero isAlgebraCoaction_repComodule hμ
      (isClosedOrbit_eval hρ) (isClosedOrbit_eval hσ) fun h hh =>
        hne ⟨h⁻¹, eval_injective (by rw [← eval_comp_point, hh])⟩
    let f' : CoordinateRing H g := ⟨f, mem_invariants_iff.1 hf⟩
    have h2 : f' ∈ σ.character.asIdeal := h0
    rw [← hρσ] at h2
    exact one_ne_zero (h1.symm.trans h2)
  · rintro ⟨h, rfl⟩
    exact (character_conj h ρ).symm

end Checks.ClosedOrbits

end

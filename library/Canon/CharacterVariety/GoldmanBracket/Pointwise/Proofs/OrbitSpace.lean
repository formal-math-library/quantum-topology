/-
The tangent space of the space of characters at an irreducible representation.
-/
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.Biderivation
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.OrbitTangent
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.TangentSpace

/-!
# The tangent space of the space of characters

At an irreducible representation `ρ` of a group in `SL₂(ℂ)` where every cocycle is the first
variation of a tangent vector, the tangent space of the orbit space of the conjugation, with the
invariant functions as its regular functions, is the first cohomology of the group in `sl₂(ℂ)`.

## Main results

* `ComparisonTheorems.GoldmanBracket.exists_equiv_tangentSpace_invariantRing`: the isomorphism.
-/

open CharacterVariety Matrix groupCohomology

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

variable {π : Type} [Group π] {ρ : π →* SpecialLinearGroup (Fin 2) ℂ}

/-- **The tangent space of the orbit space.**  At an irreducible representation whose cocycles are
all first variations the first cohomology is the tangent space of the orbit space. -/
theorem exists_equiv_tangentSpace_invariantRing
    (hρ : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ t : ℂ, (ρ γ).1 *ᵥ v = t • v)
    (hs : Function.Surjective (firstVariation ρ)) :
    ∃ Θ : H1 (Rep.of (adjoint.comp ρ)) ≃ₗ[ℂ] tangentSpace (invariantRing π) Set.univ ρ,
      ∀ D f (F : coordinateRing π), F.1 = f.1 →
        (Θ (H1π _ (firstVariation ρ D))).1 f = D.1 F := by
  -- the restriction of a tangent vector to the invariant functions
  let i : invariantRing π →ₐ[ℂ] coordinateRing π := Subalgebra.inclusion fun f hf => hf.1
  let r : tangentSpace (coordinateRing π) Set.univ ρ →ₗ[ℂ]
      tangentSpace (invariantRing π) Set.univ ρ :=
    { toFun := fun D => ⟨D.1 ∘ₗ i.toLinearMap, fun f h => D.2.1 (i f) (i h), fun f hf => by
        have h : f = 0 := Subtype.ext (funext fun σ => hf σ (Set.mem_univ σ))
        rw [h, map_zero]⟩
      map_add' := fun D D' => rfl
      map_smul' := fun a D => rfl }
  have hr : ∀ D γ, (r D).1 (invariantTrace γ) = ((firstVariation ρ D γ).1 * (ρ γ).1).trace :=
    fun D γ => apply_trace D fun σ => rfl
  have hrs : Function.Surjective r := by
    intro E
    obtain ⟨u, hu, hu0, hE⟩ := exists_cocycle_of_derivation hρ E.2.1
    obtain ⟨D, hD⟩ := hs ⟨fun γ => ⟨u γ, hu0 γ⟩, (mem_cocycles₁_iff _).2 fun a b =>
      Subtype.ext ((hu a b).trans (add_comm _ _))⟩
    refine ⟨D, Subtype.ext (derivation_ext (r D).2.1 E.2.1 fun γ => ?_)⟩
    rw [hr, hD, hE]
    rfl
  let q : tangentSpace (coordinateRing π) Set.univ ρ →ₗ[ℂ] H1 (Rep.of (adjoint.comp ρ)) :=
    (H1π (Rep.of (adjoint.comp ρ))).hom ∘ₗ firstVariation ρ
  have hqs : Function.Surjective q := fun y => by
    induction y using H1_induction_on with | h u =>
    obtain ⟨D, rfl⟩ := hs u
    exact ⟨D, rfl⟩
  have hker : LinearMap.ker q = LinearMap.ker r := by
    ext D
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    exact (H1π_eq_zero_iff (firstVariation ρ D)).trans
      ⟨fun h => Subtype.ext (LinearMap.ext fun f => apply_invariant_eq_zero h f), fun h =>
        firstVariation_mem_coboundaries₁ hρ fun γ => by rw [← hr, h]; rfl⟩
  refine ⟨(q.quotKerEquivOfSurjective hqs).symm.trans ((Submodule.quotEquivOfEq _ _ hker).trans
    (r.quotKerEquivOfSurjective hrs)), fun D f F hF => ?_⟩
  have h : (q.quotKerEquivOfSurjective hqs).symm (q D) = Submodule.Quotient.mk D :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  have hF' : F = i f := Subtype.ext hF
  rw [hF']
  exact LinearMap.congr_fun (congrArg Subtype.val (congrArg (fun x =>
    (r.quotKerEquivOfSurjective hrs) (Submodule.quotEquivOfEq _ _ hker x)) h)) f

end ComparisonTheorems.GoldmanBracket

end

/-
Functions on a finite set with an action of the automorphisms of the complex numbers.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Equivariant functions to the complex numbers

Let the automorphisms of the complex numbers permute a finite set transitively, through their action
on the roots of unity of some order. The functions from the set to the complex numbers that are
compatible with these actions form a finite field extension of the field of fixed numbers, and the
elements of the set are its embeddings.

* `ComplementaryLemmas.EquivariantFunctions.functions`: the ring of equivariant functions.
* `ComplementaryLemmas.EquivariantFunctions.isField`, `ComplementaryLemmas.EquivariantFunctions.finite`: it is a
  finite field extension.
* `ComplementaryLemmas.EquivariantFunctions.bijective_eval`: its embeddings are the elements of the set.
-/

open scoped IntermediateField

namespace ComplementaryLemmas.EquivariantFunctions

/-- An automorphism outside a subgroup that contains all automorphisms with trivial action on the
roots of unity of some order moves an element that is fixed by the subgroup. -/
theorem exists_fixed_ne {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {N : ℕ}
    (hζ : ∃ ζ : Ω, IsPrimitiveRoot ζ N) (hN : N ≠ 0) {H : Subgroup Gal(Ω/K)}
    (hH : ∀ σ : Gal(Ω/K), (∀ ζ : Ω, ζ ^ N = 1 → σ ζ = ζ) → σ ∈ H) {τ : Gal(Ω/K)} (hτ : τ ∉ H) :
    ∃ z : Ω, (∀ σ ∈ H, σ z = z) ∧ τ z ≠ z := by
  set F := IntermediateField.adjoin K {ζ : Ω | ∃ n ∈ ({N} : Set ℕ), n ≠ 0 ∧ ζ ^ n = 1} with hF
  have : IsCyclotomicExtension {N} K F :=
    IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot {N} K Ω
      fun n hn _ => hn ▸ hζ
  have := IsCyclotomicExtension.finiteDimensional {N} K F
  have := IsCyclotomicExtension.isGalois {N} K F
  set res := AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) F with hres
  have hτH : res τ ∉ H.map res := by
    rintro ⟨σ, hσ, hστ⟩
    have h1 : σ⁻¹ * τ ∈ H := by
      have h2 : res (σ⁻¹ * τ) = 1 := by rw [map_mul, map_inv, hστ, inv_mul_cancel]
      exact hH _ fun ζ hζ => (AlgEquiv.restrictNormal_eq_one_iff F (σ⁻¹ * τ)).1 h2 _
        (IntermediateField.subset_adjoin K _ ⟨N, rfl, hN, hζ⟩)
    exact hτ ((mul_mem_cancel_left (inv_mem hσ)).1 h1)
  rw [← IntermediateField.fixingSubgroup_fixedField (H.map res),
    IntermediateField.mem_fixingSubgroup_iff] at hτH
  push Not at hτH
  obtain ⟨z, hz, hzτ⟩ := hτH
  rw [IntermediateField.mem_fixedField_iff] at hz
  refine ⟨z, fun σ hσ => ?_, fun h => hzτ (Subtype.ext ?_)⟩
  · exact (AlgEquiv.restrictNormalHom_apply F σ z).symm.trans
      (congrArg Subtype.val (hz _ (Subgroup.mem_map_of_mem res hσ)))
  · exact (AlgEquiv.restrictNormalHom_apply F τ z).trans h

/-- The complex numbers that are fixed by all automorphisms. -/
noncomputable abbrev base : Subfield ℂ := FixedPoints.subfield (ℂ ≃ₐ[ℚ] ℂ) ℂ

variable {S : Type*} (ρ : (ℂ ≃ₐ[ℚ] ℂ) →* Equiv.Perm S)

/-- The functions that are compatible with the actions of the automorphisms of the complex
numbers. -/
def functions : Subalgebra base (S → ℂ) where
  carrier := {f | ∀ σ s, f (ρ σ s) = σ (f s)}
  mul_mem' hf hg σ s := by simp [hf σ s, hg σ s]
  add_mem' hf hg σ s := by simp [hf σ s, hg σ s]
  algebraMap_mem' x σ _ := (x.2 σ).symm

variable {ρ}

/-- An equivariant function on an orbit is determined by one value. -/
theorem ext_of_apply (hρ : ∀ s t, ∃ σ, ρ σ s = t) {f g : functions ρ} (s : S)
    (h : f.1 s = g.1 s) : f = g := by
  refine Subtype.ext (funext fun t => ?_)
  obtain ⟨σ, rfl⟩ := hρ s t
  rw [f.2 σ s, g.2 σ s, h]

/-- The equivariant functions on an orbit form a field. -/
theorem isField (hρ : ∀ s t, ∃ σ, ρ σ s = t) [Nonempty S] : IsField (functions ρ) where
  exists_pair_ne := ⟨0, 1, fun h => by
    obtain ⟨s⟩ := ‹Nonempty S›
    exact zero_ne_one (congrArg (fun f : functions ρ => f.1 s) h)⟩
  mul_comm := mul_comm
  mul_inv_cancel {f} hf := by
    have h0 (s) : f.1 s ≠ 0 := fun h => hf (ext_of_apply hρ s h)
    exact ⟨⟨fun s => (f.1 s)⁻¹, fun σ s => (congrArg _ (f.2 σ s)).trans (map_inv₀ σ _).symm⟩,
      Subtype.ext (funext fun s => mul_inv_cancel₀ (h0 s))⟩

/-- Equivariant functions on an orbit that are linearly independent over the fixed numbers are
linearly independent over the complex numbers. -/
theorem card_le (hρ : ∀ s t, ∃ σ, ρ σ s = t) [Fintype S] [Nonempty S] (T : Finset (functions ρ))
    (hT : LinearIndependent base fun f : T => (f : functions ρ)) : T.card ≤ Fintype.card S := by
  classical
  obtain ⟨s⟩ := ‹Nonempty S›
  let ev : functions ρ →ₗ[base] ℂ :=
    { toFun f := f.1 s
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hev : Function.Injective ev := fun f g h => ext_of_apply hρ s h
  have h1 : LinearIndepOn base id (T.image ev : Set ℂ) := by
    have h1 := (hT.map' ev (LinearMap.ker_eq_bot.2 hev)).linearIndepOn_id
    have h2 : Set.range (fun f : T => (f : functions ρ)) = T := Subtype.range_coe
    rwa [Set.range_comp, h2, ← Finset.coe_image] at h1
  have h2 := FixedPoints.linearIndependent_smul_of_linearIndependent (ℂ ≃ₐ[ℚ] ℂ) ℂ h1
  let e (f : T) : (T.image ev : Set ℂ) := ⟨ev f.1, Finset.mem_image_of_mem ev f.2⟩
  have he : Function.Injective e := fun f g h => Subtype.ext (hev (congrArg Subtype.val h))
  have h3 : LinearIndependent ℂ
      (LinearMap.funLeft ℂ ℂ (fun σ : ℂ ≃ₐ[ℚ] ℂ => ρ σ s) ∘ fun f : T => f.1.1) := by
    rw [show (LinearMap.funLeft ℂ ℂ (fun σ : ℂ ≃ₐ[ℚ] ℂ => ρ σ s) ∘ fun f : T => f.1.1) =
      fun f => MulAction.toFun (ℂ ≃ₐ[ℚ] ℂ) ℂ (e f) from funext fun f => funext fun σ => f.1.2 σ s]
    exact h2.comp e he
  have h4 := (h3.of_comp _).fintype_card_le_finrank
  rwa [Fintype.card_coe, Module.finrank_fintype_fun_eq_card] at h4

/-- The equivariant functions on a finite orbit form a finite extension of the fixed numbers. -/
theorem finite (hρ : ∀ s t, ∃ σ, ρ σ s = t) [Fintype S] [Nonempty S] :
    Module.Finite base (functions ρ) ∧ Module.finrank base (functions ρ) ≤ Fintype.card S := by
  have h := rank_le (card_le hρ)
  exact ⟨Module.rank_lt_aleph0_iff.1 (h.trans_lt Cardinal.natCast_lt_aleph0),
    Module.finrank_le_of_rank_le h⟩

/-- If the automorphisms act on an orbit through the roots of unity of some order, then the
equivariant functions separate its points. -/
theorem exists_apply_ne (hρ : ∀ s t, ∃ σ, ρ σ s = t) {N : ℕ} (hN : N ≠ 0)
    (h : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, (∀ ζ : ℂ, ζ ^ N = 1 → σ ζ = ζ) → ρ σ = 1) {s t : S} (hst : s ≠ t) :
    ∃ f : functions ρ, f.1 s ≠ f.1 t := by
  have hH (σ : ℂ ≃ₐ[ℚ] ℂ) :
      σ ∈ (MulAction.stabilizer (Equiv.Perm S) s).comap ρ ↔ ρ σ s = s := Iff.rfl
  obtain ⟨τ, hτ⟩ := hρ s t
  obtain ⟨z, hz, hzτ⟩ := exists_fixed_ne ⟨_, Complex.isPrimitiveRoot_exp N hN⟩ hN
    (H := (MulAction.stabilizer (Equiv.Perm S) s).comap ρ)
    (fun σ hσ => (hH σ).2 (by rw [h σ hσ, Equiv.Perm.one_apply])) (τ := τ)
    fun hτs => hst ((hH τ).1 hτs ▸ hτ)
  have hz' {σ σ' : ℂ ≃ₐ[ℚ] ℂ} (hσ : ρ σ s = ρ σ' s) : σ z = σ' z := by
    have h1 := hz (σ⁻¹ * σ') ((hH _).2 (by
      rw [map_mul, Equiv.Perm.mul_apply, ← hσ, map_inv, Equiv.Perm.inv_eq_iff_eq]))
    rw [← h1, ← AlgEquiv.mul_apply, mul_inv_cancel_left, h1]
  choose γ hγ using hρ s
  refine ⟨⟨fun u => γ u z, fun σ u => hz' (σ' := σ * γ u) ?_⟩, fun h1 => hzτ ?_⟩
  · rw [hγ, map_mul, Equiv.Perm.mul_apply, hγ]
  · exact (hz' ((hγ t).trans hτ.symm)).symm.trans (h1.symm.trans
      (hz' (σ' := 1) ((hγ s).trans (by rw [map_one, Equiv.Perm.one_apply]))))

/-- The values of equivariant functions at a point, as a homomorphism. -/
noncomputable def eval (s : S) : functions ρ →ₐ[base] ℂ :=
  (Pi.evalAlgHom base (fun _ => ℂ) s).comp (functions ρ).val

/-- If the automorphisms act on a finite orbit through the roots of unity of some order, then its
points are the homomorphisms from the equivariant functions to the complex numbers. -/
theorem bijective_eval [Finite S] [Nonempty S] (hρ : ∀ s t, ∃ σ, ρ σ s = t) {N : ℕ} (hN : N ≠ 0)
    (h : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, (∀ ζ : ℂ, ζ ^ N = 1 → σ ζ = ζ) → ρ σ = 1) :
    Function.Bijective (eval : S → functions ρ →ₐ[base] ℂ) := by
  cases nonempty_fintype S
  let _ : Field (functions ρ) := (isField hρ).toField
  have := (finite hρ).1
  have hinj : Function.Injective (eval : S → functions ρ →ₐ[base] ℂ) := fun s t hst => by
    by_contra h1
    obtain ⟨f, hf⟩ := exists_apply_ne hρ hN h h1
    exact hf (DFunLike.congr_fun hst f)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
  refine le_antisymm (Fintype.card_le_of_injective _ hinj) ?_
  rw [AlgHom.card]
  exact (finite hρ).2

end ComplementaryLemmas.EquivariantFunctions

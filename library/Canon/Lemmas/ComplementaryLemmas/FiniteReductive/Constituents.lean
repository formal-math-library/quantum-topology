import Canon.RepresentationTheory.FiniteReductive.DeligneLusztig
import Mathlib.RepresentationTheory.Character

/-!
# Irreducible characters of a finite group and their constituents

* `isIrreducible_line`: every representation on a line is irreducible.
* `irreducibleConstituents_character`: an irreducible character has no other constituent.
* `irreducibleConstituents_comp`: constituents correspond along an isomorphism of groups.
-/

noncomputable section

universe u

namespace ComplementaryLemmas

section Irreducible

variable {K Γ : Type*} [Field K] [Group Γ]

/-- A representation is irreducible when every nonzero vector lies in no proper invariant
subspace. -/
theorem isIrreducible_of_forall {V : Type*} [AddCommGroup V] [Module K V] [Nontrivial V]
    (ρ : Representation K Γ V)
    (h : ∀ W : Submodule K V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → ∀ v ∈ W, v ≠ 0 → W = ⊤) :
    ρ.IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h ↦ bot_ne_top (α := Submodule K V)
    (congrArg Subrepresentation.toSubmodule h)⟩
  eq_bot_or_eq_top W := by
    by_cases hW : ∃ v ∈ W.toSubmodule, v ≠ 0
    · obtain ⟨v, hv, hv0⟩ := hW
      exact .inr (Subrepresentation.toSubmodule_injective
        (h W.toSubmodule (fun g _ hv ↦ W.apply_mem_toSubmodule g hv) v hv hv0))
    · push Not at hW
      exact .inl (Subrepresentation.toSubmodule_injective ((Submodule.eq_bot_iff _).2 hW))

/-- A representation on a line is irreducible. -/
instance isIrreducible_line (ρ : Representation K Γ K) : ρ.IsIrreducible :=
  isIrreducible_of_forall ρ fun W _ v hv hv0 ↦ Submodule.eq_top_iff'.2 fun w ↦ by
    simpa [hv0] using W.smul_mem (w * v⁻¹) hv

/-- The character of a representation on a line. -/
theorem character_line (ρ : Representation K Γ K) : ρ.character = fun γ ↦ ρ γ 1 := by
  funext γ
  have h : ρ γ = ρ γ 1 • LinearMap.id := LinearMap.ext_ring (by simp)
  rw [Representation.character, h, map_smul, LinearMap.trace_id]
  simp

/-- The character of the trivial representation. -/
theorem character_trivial : (Representation.trivial K Γ K).character = fun _ ↦ 1 :=
  character_line _

end Irreducible

section Character

variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {Γ : Type u} [Group Γ]
  {V W : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W]
  [Module K W] [FiniteDimensional K W]

open scoped Classical in
/-- Irreducible characters are orthonormal. -/
theorem classFunctionInner_character [Fintype Γ] (ρ : Representation K Γ V)
    (σ : Representation K Γ W) [ρ.IsIrreducible] [σ.IsIrreducible] :
    MonoidAlgebra.classFunctionInner ρ.character σ.character =
      if ρ.character = σ.character then 1 else 0 := by
  have : Invertible (Nat.card Γ : K) := invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  have h := Representation.char_orthonormal ρ σ
  have h' := Representation.char_orthonormal ρ ρ
  rw [if_pos ⟨.refl ρ⟩] at h'
  simp only [Nat.card_eq_fintype_card] at h h'
  split_ifs with h2
  · rw [← h2]
    exact h'
  · exact h.trans (if_neg fun ⟨e⟩ ↦ h2 (Representation.char_iso e).symm)

/-- An irreducible character has no other constituent. -/
theorem irreducibleConstituents_character [Finite Γ] (ρ : Representation K Γ V)
    [ρ.IsIrreducible] : irreducibleConstituents ρ.character = {ρ.character} := by
  classical
  let _ := Fintype.ofFinite Γ
  ext χ
  constructor
  · rintro ⟨⟨U, hU, rfl⟩, hχ⟩
    by_contra hn
    exact hχ ((classFunctionInner_character U.ρ ρ).trans (if_neg hn))
  · rintro rfl
    refine ⟨⟨FDRep.of ρ, ‹_›, rfl⟩, ?_⟩
    rw [classFunctionInner_character, if_pos rfl]
    exact one_ne_zero

end Character

variable {K : Type u} [Field K] {Γ Γ' : Type u} [Group Γ] [Group Γ'] [Finite Γ] [Finite Γ']

/-- The constituents of a class function along an isomorphism of groups. -/
theorem comp_mem_irreducibleConstituents (e : Γ ≃* Γ') {χ ψ : Γ' → K}
    (h : χ ∈ irreducibleConstituents ψ) : χ ∘ e ∈ irreducibleConstituents (ψ ∘ e) := by
  let _ := Fintype.ofFinite Γ
  let _ := Fintype.ofFinite Γ'
  obtain ⟨⟨V, hV, rfl⟩, hne⟩ := h
  have : Nontrivial V := not_subsingleton_iff_nontrivial.1 fun _ ↦
    have ⟨a, b, hab⟩ := hV.exists_pair_ne
    hab (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  refine ⟨⟨FDRep.of (V.ρ.comp e.toMonoidHom), ?_, rfl⟩, ?_⟩
  · refine isIrreducible_of_forall (V.ρ.comp e.toMonoidHom) fun W hW v hv hv0 ↦ ?_
    let W' : Subrepresentation V.ρ := ⟨W, fun g v hv ↦ by
      obtain ⟨g, rfl⟩ := e.surjective g
      exact hW g v hv⟩
    obtain h | h := hV.eq_bot_or_eq_top W'
    · have h' : W = ⊥ := congrArg Subrepresentation.toSubmodule h
      exact (hv0 ((Submodule.mem_bot K).1 (h' ▸ hv))).elim
    · exact congrArg Subrepresentation.toSubmodule h
  · convert hne using 1
    rw [MonoidAlgebra.classFunctionInner, MonoidAlgebra.classFunctionInner,
      Fintype.card_congr e.toEquiv]
    congr 1
    exact Fintype.sum_equiv e.toEquiv _ _ fun g ↦ by simp

/-- The constituents of a class function along an isomorphism of groups. -/
theorem irreducibleConstituents_comp (e : Γ ≃* Γ') (ψ : Γ' → K) :
    irreducibleConstituents (ψ ∘ e) = (· ∘ e) '' irreducibleConstituents ψ := by
  ext χ
  constructor
  · intro h
    refine ⟨χ ∘ e.symm, ?_, funext fun g ↦ congrArg χ (e.symm_apply_apply g)⟩
    have hψ : (ψ ∘ e) ∘ e.symm = ψ := funext fun g ↦ congrArg ψ (e.apply_symm_apply g)
    exact hψ ▸ comp_mem_irreducibleConstituents e.symm h
  · rintro ⟨χ, h, rfl⟩
    exact comp_mem_irreducibleConstituents e h

end ComplementaryLemmas

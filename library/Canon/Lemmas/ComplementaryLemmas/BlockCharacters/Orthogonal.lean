import Canon.RepresentationTheory.FiniteGroup.PerfectIsometry
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Semisimple

/-!
# The functions orthogonal to the characters of a block

* `ComplementaryLemmas.isCompl_span_blockCharacters`: over a field `K` of characteristic zero, the span of
  the characters of a block of a finite group and the functions orthogonal to them are complements
  in the space of all functions on the group.
-/

namespace ComplementaryLemmas

open MonoidAlgebra Representation

universe u v

section Decomposition

variable {K : Type*} [Field K] {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module K V]
  {ρ : Representation K G V}

/-- The group algebra acts on a subrepresentation by restriction. -/
theorem asAlgebraHom_toRepresentation (σ : Subrepresentation ρ) (a : K[G]) (v : σ.toSubmodule) :
    (σ.toRepresentation.asAlgebraHom a v : V) = ρ.asAlgebraHom a v := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single g c =>
    rw [asAlgebraHom_single, asAlgebraHom_single]
    rfl

/-- The character of a representation is the sum of those of two complementary subrepresentations.
-/
theorem character_eq_add_of_isCompl [FiniteDimensional K V] {σ τ : Subrepresentation ρ}
    (h : IsCompl σ τ) :
    ρ.character = σ.toRepresentation.character + τ.toRepresentation.character := by
  have h' : IsCompl σ.toSubmodule τ.toSubmodule :=
    ⟨disjoint_iff.2 (congrArg Subrepresentation.toSubmodule h.inf_eq_bot),
      codisjoint_iff.2 (congrArg Subrepresentation.toSubmodule h.sup_eq_top)⟩
  funext g
  let e := σ.toSubmodule.prodEquivOfIsCompl τ.toSubmodule h'
  have he : ρ g = e.conj ((σ.toRepresentation g).prodMap (τ.toRepresentation g)) := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := e.surjective v
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    exact map_add (ρ g) (w.1 : V) w.2
  change LinearMap.trace K V (ρ g) = _
  rw [he, LinearMap.trace_conj', LinearMap.trace_prodMap']
  rfl

end Decomposition

variable {K : Type u} [Field K] {G : Type v} [Group G]

/-- The characters of the irreducible modules on which `f` acts as the identity. -/
def irreducibleCharacters (f : K[G]) : Set (G → K) :=
  {χ | ∃ V : FDRep K G, IsIrreducible V.ρ ∧ asAlgebraHom V.ρ f = 1 ∧ χ = V.character}

/-- The characters of the modules on which `f` acts as the identity are sums of irreducible ones. -/
theorem character_mem_span [Finite G] (hG : (Nat.card G : K) ≠ 0) {f : K[G]} {V : Type u}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : Representation K G V)
    (hf : ρ.asAlgebraHom f = 1) : ρ.character ∈ Submodule.span K (irreducibleCharacters f) := by
  suffices ∀ n (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (ρ : Representation K G V), Module.finrank K V = n → ρ.asAlgebraHom f = 1 →
        ρ.character ∈ Submodule.span K (irreducibleCharacters f) from this _ V ρ rfl hf
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ ρ hn hf
    have : NeZero (Nat.card G : K) := ⟨hG⟩
    have : ρ.IsSemisimpleRepresentation :=
      (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).2 inferInstance
    by_cases hV : Subsingleton V
    · have : ρ.character = 0 := funext fun g =>
        (congrArg (LinearMap.trace K V) (Subsingleton.elim (ρ g) 0)).trans (map_zero _)
      rw [this]
      exact Submodule.zero_mem _
    by_cases hρ : ρ.IsIrreducible
    · exact Submodule.subset_span ⟨FDRep.of ρ, hρ, hf, rfl⟩
    obtain ⟨σ, hσ⟩ : ∃ σ : Subrepresentation ρ, σ ≠ ⊥ ∧ σ ≠ ⊤ := by
      by_contra! h
      have : Nontrivial V := not_subsingleton_iff_nontrivial.1 hV
      refine hρ { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun σ => ?_ }
      · exact bot_ne_top (congrArg Subrepresentation.toSubmodule h : (⊥ : Submodule K V) = ⊤)
      · exact or_iff_not_imp_left.2 (h σ)
    obtain ⟨τ, h⟩ := exists_isCompl σ
    have hlt (σ : Subrepresentation ρ) (hσ : σ ≠ ⊤) : Module.finrank K σ.toSubmodule < n :=
      hn ▸ Submodule.finrank_lt fun h => hσ (Subrepresentation.toSubmodule_injective h)
    have hone (σ : Subrepresentation ρ) : asAlgebraHom σ.toRepresentation f = 1 :=
      LinearMap.ext fun v => Subtype.ext <| (asAlgebraHom_toRepresentation σ f v).trans <| by
        rw [hf]
        rfl
    rw [character_eq_add_of_isCompl h]
    exact Submodule.add_mem _ (ih _ (hlt σ hσ.2) _ _ rfl (hone σ))
      (ih _ (hlt τ fun h' => hσ.1 (eq_bot_of_isCompl_top (h' ▸ h))) _ _ rfl (hone τ))

variable [Fintype G]

/-- Distinct irreducible characters are orthogonal. -/
theorem sum_irreducible_mul_eq_zero (hG : (Nat.card G : K) ≠ 0) {f : K[G]} {χ ψ : G → K}
    (hχ : χ ∈ irreducibleCharacters f) (hψ : ψ ∈ irreducibleCharacters f) (h : χ ≠ ψ) :
    ∑ g, χ g * ψ g⁻¹ = 0 := by
  obtain ⟨V, hV, -, rfl⟩ := hχ
  obtain ⟨W, hW, -, rfl⟩ := hψ
  have : Invertible (Nat.card G : K) := invertibleOfNonzero hG
  have h' := card_inv_mul_sum_char_mul_char_eq_finrank W.ρ V.ρ
  have : IsEmpty (Equiv W.ρ V.ρ) := ⟨fun e => h (char_iso e).symm⟩
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero] at h'
  exact (mul_eq_zero.1 h').resolve_left (inv_ne_zero hG)

/-- In characteristic zero an irreducible character is not orthogonal to itself. -/
theorem sum_irreducible_mul_ne_zero [CharZero K] {f : K[G]} {χ : G → K}
    (hχ : χ ∈ irreducibleCharacters f) : ∑ g, χ g * χ g⁻¹ ≠ 0 := by
  obtain ⟨V, hV, -, rfl⟩ := hχ
  have : Invertible (Nat.card G : K) := invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  have h' := FDRep.scalar_product_char_eq_finrank_equivariant V V
  intro h
  rw [h, mul_zero, eq_comm, Nat.cast_eq_zero] at h'
  have h₀ := Module.finrank_zero_iff.1 h'
  have hv (v : V) : v = 0 := congr(($(h₀.elim (CategoryTheory.CategoryStruct.id V) 0)).hom v)
  have : Subsingleton V := ⟨fun v w => (hv v).trans (hv w).symm⟩
  exact bot_ne_top (α := Subrepresentation V.ρ)
    (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))

variable (K G) in
/-- The symmetric bilinear form `(a, b) ↦ Σ_g a(g) b(g⁻¹)` on the functions on a finite group. -/
def characterForm : LinearMap.BilinForm K (G → K) :=
  LinearMap.mk₂ K (fun a b => ∑ g, a g * b g⁻¹)
    (fun a b c => by simp [add_mul, Finset.sum_add_distrib])
    (fun c a b => by simp [Finset.mul_sum, mul_assoc])
    (fun a b c => by simp [mul_add, Finset.sum_add_distrib])
    (fun c a b => by simp [Finset.mul_sum, mul_left_comm])

/-- The form on functions is symmetric. -/
theorem characterForm_isSymm : (characterForm K G).IsSymm :=
  ⟨fun a b => Fintype.sum_equiv (Equiv.inv G) _ _ fun g => by simp [mul_comm]⟩

/-- In characteristic zero the characters of a block have the same span as its irreducible
characters. -/
theorem span_blockCharacters_eq [CharZero K] (f : K[G]) :
    Submodule.span K (blockCharacters f : Set (G → K)) =
      Submodule.span K (irreducibleCharacters f) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · have h : blockCharacters f ≤ (Submodule.span K (irreducibleCharacters f)).toAddSubgroup := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro _ ⟨V, hV, rfl⟩
      exact character_mem_span (Nat.cast_ne_zero.2 Nat.card_pos.ne') V.ρ hV
    exact h
  · rintro _ ⟨V, -, hV, rfl⟩
    exact AddSubgroup.subset_closure ⟨V, hV, rfl⟩

/-- **The functions orthogonal to the characters of a block.** In characteristic zero every function
on a finite group is the sum of a combination of characters of the block and of a function
orthogonal to them, in one way. -/
theorem isCompl_span_blockCharacters [CharZero K] {f : K[G]} {N : Submodule K (G → K)}
    (hN : ∀ a, a ∈ N ↔ ∀ b ∈ blockCharacters f, (Nat.card G : K)⁻¹ * ∑ g, a g * b g⁻¹ = 0) :
    IsCompl (Submodule.span K (blockCharacters f : Set (G → K))) N := by
  have hG : (Nat.card G : K) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hN' : N = (characterForm K G).orthogonal
      (Submodule.span K (blockCharacters f : Set (G → K))) := by
    ext a
    rw [hN, LinearMap.BilinForm.mem_orthogonal_iff]
    refine ⟨fun h b hb => ?_, fun h b hb => ?_⟩
    · have h' : Submodule.span K (blockCharacters f : Set (G → K)) ≤
          LinearMap.ker ((characterForm K G).flip a) := Submodule.span_le.2 fun b hb =>
        (characterForm_isSymm.eq b a).trans
          ((mul_eq_zero.1 (h b hb)).resolve_left (inv_ne_zero hG))
      exact h' hb
    · exact mul_eq_zero_of_right _ ((characterForm_isSymm.eq a b).trans
        (h b (Submodule.subset_span hb)))
  rw [hN', LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint characterForm_isSymm.isRefl,
    Submodule.disjoint_def, span_blockCharacters_eq]
  intro a ha ha'
  obtain ⟨l, rfl⟩ := (Finsupp.mem_span_iff_linearCombination K _ _).1 ha
  suffices l = 0 by rw [this, map_zero]
  refine Finsupp.ext fun χ => ?_
  have h : characterForm K G χ (Finsupp.linearCombination K (↑) l) = 0 :=
    ha' χ (Submodule.subset_span χ.2)
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_eq_single χ] at h
  · rw [map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_right (sum_irreducible_mul_ne_zero χ.2)
  · intro ψ _ hψ
    rw [map_smul, smul_eq_mul]
    exact mul_eq_zero_of_right _
      (sum_irreducible_mul_eq_zero hG χ.2 ψ.2 fun h => hψ (Subtype.ext h.symm))
  · intro hχ
    rw [Finsupp.notMem_support_iff.1 hχ, zero_smul, map_zero]

end ComplementaryLemmas

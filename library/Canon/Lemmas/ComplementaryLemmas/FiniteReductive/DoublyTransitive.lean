import Canon.RepresentationTheory.FiniteReductive.DeligneLusztig
import Mathlib.RepresentationTheory.Character

/-!
# The characters of a doubly transitive action

For a finite group that acts doubly transitively on a finite set, the number of fixed points less
one is an irreducible character.

## Main results

* `ComplementaryLemmas.irreducibleConstituents_add`: the constituents of a combination of two irreducible
  characters.
* `ComplementaryLemmas.irreducibleConstituents_doublyTransitive`: the constituents of a combination of the
  trivial character and the number of fixed points.
-/

noncomputable section

universe u

open Representation

namespace ComplementaryLemmas

variable {K : Type u} [Field K] {Γ : Type u} [Group Γ] [Finite Γ]

section Orthogonality

variable [IsAlgClosed K] [CharZero K] {V W : Type u} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  (ρ : Representation K Γ V) (σ : Representation K Γ W) [ρ.IsIrreducible] [σ.IsIrreducible]

/-- The constituents of a combination of two irreducible characters. -/
theorem irreducibleConstituents_add (h : IsEmpty (ρ.Equiv σ)) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    irreducibleConstituents (fun g => a * ρ.character g + b * σ.character g) =
      {ρ.character, σ.character} := by
  classical
  let _ := Fintype.ofFinite Γ
  have hc : (Nat.card Γ : K) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  let _ := invertibleOfNonzero hc
  have key : ∀ {X : Type u} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
      (τ : Representation K Γ X) [τ.IsIrreducible],
      MonoidAlgebra.classFunctionInner τ.character
        (fun g => a * ρ.character g + b * σ.character g) =
          a * (if Nonempty (ρ.Equiv τ) then 1 else 0) +
            b * (if Nonempty (σ.Equiv τ) then 1 else 0) := fun τ _ => by
    rw [← char_orthonormal τ ρ, ← char_orthonormal τ σ, MonoidAlgebra.classFunctionInner,
      ← Nat.card_eq_fintype_card]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun g _ => by ring
  ext χ
  constructor
  · rintro ⟨⟨X, hX, rfl⟩, hne⟩
    by_contra hX'
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hX'
    refine hne ((key X.ρ).trans ?_)
    rw [if_neg fun ⟨e⟩ => hX'.1 (char_iso e).symm, if_neg fun ⟨e⟩ => hX'.2 (char_iso e).symm,
      mul_zero, mul_zero, add_zero]
  · rintro (rfl | rfl)
    · refine ⟨⟨FDRep.of ρ, ‹_›, rfl⟩, ?_⟩
      rw [key, if_pos ⟨.refl ρ⟩, if_neg fun ⟨e⟩ => h.false e.symm, mul_one, mul_zero, add_zero]
      exact ha
    · refine ⟨⟨FDRep.of σ, ‹_›, rfl⟩, ?_⟩
      rw [key, if_neg (not_nonempty_iff.2 h), if_pos ⟨.refl σ⟩, mul_one, mul_zero, zero_add]
      exact hb

end Orthogonality

section Permutation

variable {Ω : Type u} [Finite Ω] [MulAction Γ Ω]

variable (K Γ Ω) in
/-- The functions on a set on which a group acts. -/
def functionRep : Representation K Γ (Ω → K) where
  toFun g := LinearMap.funLeft K K fun x => g⁻¹ • x
  map_one' := LinearMap.ext fun f => funext fun x => by simp [LinearMap.funLeft_apply]
  map_mul' g h := LinearMap.ext fun f => funext fun x => by
    simp [LinearMap.funLeft_apply, mul_smul]

omit [Finite Γ] [Finite Ω] in
theorem functionRep_apply (g : Γ) (f : Ω → K) (x : Ω) : functionRep K Γ Ω g f x = f (g⁻¹ • x) := rfl

omit [Finite Γ] in
/-- The character of the functions counts the fixed points. -/
theorem character_functionRep [Fintype Ω] (g : Γ) :
    (functionRep K Γ Ω).character g = Nat.card (MulAction.fixedBy Ω g) := by
  classical
  have h : ∀ x, LinearMap.toMatrix (Pi.basisFun K Ω) (Pi.basisFun K Ω) (functionRep K Γ Ω g) x x =
      if g • x = x then 1 else 0 := fun x => by
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, functionRep_apply,
      Pi.single_apply]
    exact if_congr (inv_smul_eq_iff.trans eq_comm) rfl rfl
  rw [character, LinearMap.trace_eq_matrix_trace K (Pi.basisFun K Ω), Matrix.trace]
  simp only [Matrix.diag_apply, h, Finset.sum_boole, Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype]
  rfl

/-- The functions whose values have the sum zero. -/
def sumZeroRep [Fintype Ω] : Subrepresentation (functionRep K Γ Ω) where
  toSubmodule := LinearMap.ker (∑ x, LinearMap.proj x : (Ω → K) →ₗ[K] K)
  apply_mem_toSubmodule g f hf := by
    rw [LinearMap.mem_ker, LinearMap.sum_apply] at hf ⊢
    exact (Equiv.sum_comp (MulAction.toPerm g⁻¹) f).trans hf

omit [Finite Γ] in
/-- The character of the functions whose values have the sum zero. -/
theorem character_sumZeroRep [CharZero K] [Fintype Ω] [Nonempty Ω] (g : Γ) :
    (sumZeroRep (K := K) (Γ := Γ) (Ω := Ω)).toRepresentation.character g =
      Nat.card (MulAction.fixedBy Ω g) - 1 := by
  have hn : (Fintype.card Ω : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let s : (Ω → K) →ₗ[K] K := ∑ x, LinearMap.proj x
  have hs : ∀ f, s f = ∑ x, f x := fun f => LinearMap.sum_apply ..
  have hs1 : s 1 = Fintype.card Ω := by simp [hs]
  let E : (Ω → K) →ₗ[K] (Ω → K) := ((Fintype.card Ω : K)⁻¹ • s).smulRight 1
  have hE : ∀ f, E f = ((Fintype.card Ω : K)⁻¹ * s f) • 1 := fun f => rfl
  let P : (Ω → K) →ₗ[K] LinearMap.ker s := (LinearMap.id - E).codRestrict _ fun f => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hE, map_smul, hs1,
      smul_eq_mul, mul_right_comm, inv_mul_cancel₀ hn, one_mul, sub_self]
  have h1 : (sumZeroRep (K := K) (Γ := Γ) (Ω := Ω)).toRepresentation g =
      P ∘ₗ (functionRep K Γ Ω g ∘ₗ (LinearMap.ker s).subtype) := LinearMap.ext fun f => by
    have hf : s (functionRep K Γ Ω g f.1) = 0 := (sumZeroRep.apply_mem_toSubmodule g f.2 :)
    refine Subtype.ext ?_
    show functionRep K Γ Ω g f.1 = functionRep K Γ Ω g f.1 - E (functionRep K Γ Ω g f.1)
    rw [hE, hf, mul_zero, zero_smul, sub_zero]
  have h2 : (functionRep K Γ Ω g ∘ₗ (LinearMap.ker s).subtype) ∘ₗ P = functionRep K Γ Ω g - E :=
    LinearMap.ext fun f => by
      show functionRep K Γ Ω g (f - E f) = functionRep K Γ Ω g f - E f
      rw [map_sub, hE, map_smul]
      rfl
  rw [character, h1]
  refine (LinearMap.trace_comp_comm' _ _).trans ((congrArg (LinearMap.trace K (Ω → K)) h2).trans ?_)
  rw [map_sub, ← character_functionRep (K := K), character]
  congr 1
  refine (LinearMap.trace_smulRight _ _).trans ?_
  rw [LinearMap.smul_apply, hs1, smul_eq_mul, inv_mul_cancel₀ hn]

omit [Finite Ω] in
/-- The functions whose values have the sum zero form an irreducible representation when the action
is doubly transitive. -/
theorem isIrreducible_sumZeroRep [CharZero K] [Fintype Ω] (hΩ : 1 < Fintype.card Ω)
    (h2 : ∀ a b c d : Ω, a ≠ b → c ≠ d → ∃ g : Γ, g • a = c ∧ g • b = d) :
    (sumZeroRep (K := K) (Γ := Γ) (Ω := Ω)).toRepresentation.IsIrreducible := by
  classical
  let _ := Fintype.ofFinite Γ
  let τ := (sumZeroRep (K := K) (Γ := Γ) (Ω := Ω)).toRepresentation
  have hτ : ∀ g f x, (τ g f).1 x = f.1 (g⁻¹ • x) := fun _ _ _ => rfl
  have hsum : ∀ f : (sumZeroRep (K := K) (Γ := Γ) (Ω := Ω)).toSubmodule, ∑ x, f.1 x = 0 := fun f =>
    (LinearMap.sum_apply ..).symm.trans f.2
  have htop : ∀ W : Subrepresentation τ, W ≠ ⊥ → W = ⊤ := fun W hW => by
    obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff W.toSubmodule).1 fun h =>
      hW (Subrepresentation.ext h)
    obtain ⟨x₀, hx₀⟩ : ∃ x, f.1 x ≠ 0 := by
      by_contra! h
      exact hf0 (Subtype.ext (funext h))
    -- the average over the stabiliser of a point
    let F := ∑ g : MulAction.stabilizer Γ x₀, τ g f
    have hF : F ∈ W.toSubmodule := sum_mem fun g _ => W.apply_mem_toSubmodule g hf
    have hFx : ∀ x, F.1 x = ∑ g : MulAction.stabilizer Γ x₀, f.1 ((g : Γ)⁻¹ • x) := fun x => by
      rw [show F.1 = _ from AddSubmonoidClass.coe_finsetSum _ _, Finset.sum_apply]
      rfl
    have hF₀ : F.1 x₀ = Fintype.card (MulAction.stabilizer Γ x₀) * f.1 x₀ := by
      rw [hFx, Finset.sum_congr rfl fun g _ => congrArg f.1 (inv_smul_eq_iff.2 g.2.symm),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hF₁ : ∀ x y, x ≠ x₀ → y ≠ x₀ → F.1 x = F.1 y := fun x y hx hy => by
      obtain ⟨h, hh, rfl⟩ := h2 x₀ x x₀ y hx.symm hy.symm
      rw [hFx, hFx]
      refine Fintype.sum_equiv (Equiv.mulLeft ⟨h, hh⟩) _ _ fun g => congrArg f.1 ?_
      rw [Equiv.coe_mulLeft, Subgroup.coe_mul, mul_inv_rev, mul_smul, inv_smul_smul]
    obtain ⟨z, hz⟩ := Fintype.exists_ne_of_one_lt_card hΩ x₀
    have hFz : ∀ x, F.1 x = F.1 z + if x = x₀ then F.1 x₀ - F.1 z else 0 := fun x => by
      split_ifs with hx
      · rw [hx, add_sub_cancel]
      · rw [add_zero, hF₁ x z hx hz]
    have hne : F.1 x₀ - F.1 z ≠ 0 := fun h => by
      have : Nonempty Ω := ⟨x₀⟩
      have h1 := (Finset.sum_congr rfl fun x _ => hFz x).symm.trans (hsum F)
      simp only [h, ite_self, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_eq_zero, Nat.cast_eq_zero, Fintype.card_ne_zero, false_or] at h1
      rw [h1, sub_zero, hF₀, mul_eq_zero, Nat.cast_eq_zero] at h
      exact h.elim Fintype.card_ne_zero hx₀
    have htrans : ∀ x, ∃ g : Γ, g • x₀ = x := fun x => by
      by_cases hx : x = x₀
      · exact ⟨1, (one_smul _ _).trans hx.symm⟩
      · obtain ⟨g, hg, -⟩ := h2 x₀ x x x₀ (Ne.symm hx) hx
        exact ⟨g, hg⟩
    choose g hg using htrans
    refine Subrepresentation.ext (eq_top_iff.2 fun φ _ => ?_)
    have hφ : φ = (F.1 x₀ - F.1 z)⁻¹ • ∑ x, φ.1 x • τ (g x) F := by
      refine Subtype.ext (funext fun y => ?_)
      have h1 : ∀ x, F.1 ((g x)⁻¹ • y) = F.1 z + if y = x then F.1 x₀ - F.1 z else 0 := fun x => by
        rw [hFz, if_congr (inv_smul_eq_iff.trans (by rw [hg])) rfl rfl]
      have h2 : (∑ x, φ.1 x • τ (g x) F).1 y = ∑ x, φ.1 x * F.1 ((g x)⁻¹ • y) := by
        rw [show (∑ x, φ.1 x • τ (g x) F).1 = _ from AddSubmonoidClass.coe_finsetSum _ _,
          Finset.sum_apply]
        rfl
      show φ.1 y = (F.1 x₀ - F.1 z)⁻¹ * (∑ x, φ.1 x • τ (g x) F).1 y
      rw [h2, Finset.sum_congr rfl fun x _ => congrArg (φ.1 x * ·) (h1 x)]
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, zero_mul, zero_add,
        mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [mul_left_comm, inv_mul_cancel₀ hne, mul_one]
    rw [hφ]
    exact W.toSubmodule.smul_mem _ (sum_mem fun x _ => W.toSubmodule.smul_mem _
      (W.apply_mem_toSubmodule _ hF))
  have : Nontrivial (Subrepresentation τ) := by
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.1 hΩ
    let f : (sumZeroRep (K := K) (Γ := Γ) (Ω := Ω)).toSubmodule :=
      ⟨Pi.single a 1 - Pi.single b 1, by
        show (∑ x, LinearMap.proj x : (Ω → K) →ₗ[K] K) _ = 0
        simp [LinearMap.sum_apply]⟩
    refine ⟨⊥, ⊤, fun h => one_ne_zero (α := K) ?_⟩
    have h1 : f ∈ (⊥ : Subrepresentation τ).toSubmodule := h ▸ Submodule.mem_top
    have h2 := congrFun (congrArg Subtype.val ((Submodule.mem_bot K).1 h1)) a
    simp [f, hab] at h2
  exact ⟨fun W => or_iff_not_imp_left.2 (htop W)⟩

/-- For a doubly transitive action, the constituents of a combination of the trivial character and
the number of fixed points less one are these two characters. -/
theorem irreducibleConstituents_doublyTransitive [IsAlgClosed K] [CharZero K] (hΩ : 2 < Nat.card Ω)
    (h2 : ∀ a b c d : Ω, a ≠ b → c ≠ d → ∃ g : Γ, g • a = c ∧ g • b = d) {a b : K} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    irreducibleConstituents (fun g : Γ => a + b * (Nat.card (MulAction.fixedBy Ω g) - 1)) =
      {fun _ => 1, fun g => (Nat.card (MulAction.fixedBy Ω g) : K) - 1} := by
  let _ := Fintype.ofFinite Ω
  rw [Nat.card_eq_fintype_card] at hΩ
  have : Nonempty Ω := Fintype.card_pos_iff.1 (by omega)
  have h1 := isIrreducible_sumZeroRep (K := K) (by omega) h2
  have h0 : (trivial K Γ K).IsIrreducible :=
    { exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
      eq_bot_or_eq_top := fun W => (IsSimpleOrder.eq_bot_or_eq_top
        (W.toSubmodule : Submodule K K)).imp Subrepresentation.ext Subrepresentation.ext }
  have hc0 : (trivial K Γ K).character = fun _ => 1 := funext fun g => by
    show LinearMap.trace K K LinearMap.id = 1
    rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
  have hc1 := funext (character_sumZeroRep (K := K) (Γ := Γ) (Ω := Ω))
  have h := irreducibleConstituents_add (trivial K Γ K)
    (sumZeroRep (K := K) (Γ := Γ) (Ω := Ω)).toRepresentation ⟨fun e => ?_⟩ ha hb
  · rw [hc0, hc1] at h
    simpa only [mul_one] using h
  · have h3 := congrFun (char_iso e) 1
    rw [hc0, hc1] at h3
    beta_reduce at h3
    rw [MulAction.fixedBy_one_eq_univ, Nat.card_univ, Nat.card_eq_fintype_card,
      eq_sub_iff_add_eq, one_add_one_eq_two] at h3
    exact hΩ.ne (by exact_mod_cast h3)

end Permutation

end ComplementaryLemmas

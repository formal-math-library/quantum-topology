/-
Implementable maps come from one protocol for all inputs.
-/
import Canon.Lemmas.Anyon.LineProtocol

/-!
# One protocol for all inputs

The effect of every record of a protocol is linear, and a protocol does not know its input.  So
an implementable map that fixes two independent states and one superposition of both fixes all
their superpositions up to a scalar: no map is implementable that chooses its action by the input.

## Main results

* `Anyon.LineOperation.effect_combination`, `Anyon.applyHistory_combination`: linearity.
* `Anyon.IsLineImplementable.exists_smul_of_fixed`: uniformity in the input.
* `Anyon.exists_not_isLineImplementable_update`: a map that moves one state alone.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] [BraidedCategory C]

/-- The effect of an operation with a recorded outcome is linear. -/
theorem LineOperation.effect_combination {x : C} (op : LineOperation x) (o : SimpleClass C)
    (a b : ℂ) (Φ Ψ : LineState x) :
    op.effect o (a • Φ + b • Ψ) = a • op.effect o Φ + b • op.effect o Ψ := by
  have key : ∀ {M M' : ℕ}
      (f : chargeTensor (List.replicate M x) ⟶ chargeTensor (List.replicate M' x)),
      (Pi.single M' (applyTotal f ((a • Φ + b • Ψ) M)) : LineState x) =
        a • (Pi.single M' (applyTotal f (Φ M)) : LineState x) +
          b • (Pi.single M' (applyTotal f (Ψ M)) : LineState x) := by
    intro M M' f
    rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
    refine congrArg _ (funext fun c => ?_)
    simp [applyTotal, Preadditive.add_comp, Linear.smul_comp]
  cases op with
  | measure M i => exact key _
  | exchange M i ε =>
    simp only [LineOperation.effect]
    split_ifs
    · exact key _
    · simp
  | create p q v hv =>
    simp only [LineOperation.effect]
    split_ifs
    · exact key _
    · simp
  | remove p q v hv =>
    simp only [LineOperation.effect]
    split_ifs
    · exact key _
    · simp

/-- The effect of a record of outcomes is linear. -/
theorem applyHistory_combination {x : C} (a b : ℂ) :
    ∀ (h : List (SimpleClass C)) (P : AdaptiveProtocol (LineOperation x) (SimpleClass C))
      (Φ Ψ : LineState x), P.applyHistory LineOperation.effect h (a • Φ + b • Ψ) =
        a • P.applyHistory LineOperation.effect h Φ + b • P.applyHistory LineOperation.effect h Ψ
  | [], _, Φ, Ψ => by simp [AdaptiveProtocol.applyHistory]
  | o :: h, P, Φ, Ψ => by
    simp only [AdaptiveProtocol.applyHistory]
    cases P.next [] with
    | none => simp
    | some m =>
      simp only [Option.elim_some, m.effect_combination]
      exact applyHistory_combination a b h _ _ _

/-- An implementable map fixing two independent unit states and a proper superposition of them
fixes each of their unit superpositions up to a scalar. -/
theorem IsLineImplementable.exists_smul_of_fixed {x : C} {N : ℕ}
    {K : Submodule ℂ (TotalState (chargeTensor (List.replicate N x)))} {W : K → K}
    (hW : IsLineImplementable x N K W) {ψ φ : K} (hli : LinearIndependent ℂ ![ψ, φ])
    {a b c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hψ : totalNormSq ψ.1 = 1) (hφ : totalNormSq φ.1 = 1)
    (hξ : totalNormSq (a • ψ + b • φ : K).1 = 1) (hχ : totalNormSq (c • ψ + d • φ : K).1 = 1)
    (hWψ : W ψ = ψ) (hWφ : W φ = φ) (hWξ : W (a • ψ + b • φ) = a • ψ + b • φ) :
    ∃ u : ℂ, W (c • ψ + d • φ) = u • (c • ψ + d • φ) := by
  obtain ⟨P, hP⟩ := hW
  let e : K → LineState x := fun ζ => Pi.single N ζ.1
  have he : Function.Injective e := fun ζ ζ' h => Subtype.ext (Pi.single_injective N h)
  have hlin : ∀ (r s : ℂ) (ζ ζ' : K), e (r • ζ + s • ζ') = r • e ζ + s • e ζ' := fun r s ζ ζ' => by
    simp [e, Pi.single_add, Pi.single_smul]
  have hA : ∀ h r s, P.applyHistory LineOperation.effect h (e (r • ψ + s • φ)) =
      r • P.applyHistory LineOperation.effect h (e ψ) +
        s • P.applyHistory LineOperation.effect h (e φ) := fun h r s => by
    rw [hlin, applyHistory_combination]
  obtain ⟨⟨h, hh⟩, hne⟩ : ∃ h : {h : List (SimpleClass C) // P.next h = none},
      P.applyHistory LineOperation.effect h.1 (e (c • ψ + d • φ)) ≠ 0 := by
    by_contra! hall
    refine one_ne_zero ((hP _ hχ).2.1.unique ?_)
    simp only [e] at hall
    simp only [hall, lineNormSq_zero]
    exact hasSum_zero
  obtain ⟨α, hα⟩ := (hP ψ hψ).2.2 h hh
  obtain ⟨β, hβ⟩ := (hP φ hφ).2.2 h hh
  obtain ⟨γ, hγ⟩ := (hP _ hξ).2.2 h hh
  obtain ⟨t, ht⟩ := (hP _ hχ).2.2 h hh
  rw [hWψ] at hα
  rw [hWφ] at hβ
  rw [hWξ] at hγ
  have hαγ : α = γ ∧ β = γ := by
    have h1 : e ((a * α) • ψ + (b * β) • φ) = e ((γ * a) • ψ + (γ * b) • φ) := by
      rw [hlin, hlin, mul_smul, mul_smul, ← hα, ← hβ, ← hA, hγ]
      change γ • e (a • ψ + b • φ) = _
      rw [hlin, smul_add, smul_smul, smul_smul]
    obtain ⟨e1, e2⟩ := hli.eq_of_pair (he h1)
    exact ⟨mul_left_cancel₀ ha (e1.trans (mul_comm γ a)),
      mul_left_cancel₀ hb (e2.trans (mul_comm γ b))⟩
  have hAχ : P.applyHistory LineOperation.effect h (e (c • ψ + d • φ)) =
      α • e (c • ψ + d • φ) := by
    rw [hA, hlin, smul_add, smul_smul, smul_smul, mul_comm α c, mul_comm α d, mul_smul, mul_smul,
      ← hα, hαγ.1, ← hαγ.2, ← hβ]
  have ht0 : t ≠ 0 := fun h0 => hne (by rw [ht, h0, zero_smul])
  refine ⟨t⁻¹ * α, he ?_⟩
  rw [mul_smul]
  have hsm : ∀ (r : ℂ) (ζ : K), e (r • ζ) = r • e ζ := fun r ζ => by simp [e, Pi.single_smul]
  rw [hsm, hsm, ← hAχ, ht, ← mul_smul, inv_mul_cancel₀ ht0, one_smul]

/-- No implementable map moves one state of a two-dimensional space to a non-multiple and leaves
all others alone. -/
theorem exists_not_isLineImplementable_update {x t : C} [Simple t] {N : ℕ}
    (E : chargeTensor (List.replicate N x) ⟶ chargeTensor (List.replicate N x))
    (f g : t ⟶ chargeTensor (List.replicate N x)) (p : chargeTensor (List.replicate N x) ⟶ t)
    (hf : f ≠ 0) (hfp : f ≫ p = 0) (hgp : g ≫ p ≠ 0) (hEp : f ≫ E ≫ p ≠ 0) :
    ∃ W : (⊤ : Submodule ℂ (TotalState (chargeTensor (List.replicate N x)))) →
        (⊤ : Submodule ℂ (TotalState (chargeTensor (List.replicate N x)))),
      (∀ ψ, W ψ = ψ ∨ (W ψ).1 = applyTotal E ψ.1) ∧ ¬ IsLineImplementable x N ⊤ W := by
  classical
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso t
  set c := SimpleClass.mk t with hc
  let st : ℂ → ℂ → (⊤ : Submodule ℂ (TotalState (chargeTensor (List.replicate N x)))) :=
    fun r s => ⟨Pi.single c (e.hom ≫ (r • f + s • g)), Submodule.mem_top⟩
  let pr : (⊤ : Submodule ℂ (TotalState (chargeTensor (List.replicate N x)))) → (c.out ⟶ t) :=
    fun ζ => ζ.1 c ≫ p
  have hpr : ∀ r s, pr (st r s) = s • (e.hom ≫ g ≫ p) := fun r s => by
    simp [pr, st, hfp]
  have hg0 : e.hom ≫ g ≫ p ≠ 0 := fun h => hgp (by
    simpa using congrArg (e.inv ≫ ·) h)
  have hcomb : ∀ a b r s r' s', a • st r s + b • st r' s' = st (a * r + b * r') (a * s + b * s') :=
    fun a b r s r' s' => by
      refine Subtype.ext ?_
      simp only [st, Submodule.coe_add, Submodule.coe_smul, ← Pi.single_smul, ← Pi.single_add]
      congr 1
      simp only [← Linear.comp_smul, ← Preadditive.comp_add]
      congr 1
      module
  have hsmul : ∀ a r s, a • st r s = st (a * r) (a * s) := fun a r s => by
    simpa using hcomb a 0 r s 0 0
  have hunit : ∀ r s, r • f + s • g ≠ 0 → ∃ a : ℂ, a ≠ 0 ∧ totalNormSq (a • st r s).1 = 1 := by
    intro r s h
    obtain ⟨a, ha, hiso⟩ := exists_smul_isometry_of_ne_zero
      (show e.hom ≫ (r • f + s • g) ≠ 0 from fun h' => h (by simpa using congrArg (e.inv ≫ ·) h'))
    refine ⟨a, ha, ?_⟩
    rw [Submodule.coe_smul, ← Pi.single_smul]
    have := SimpleClass.finite_of_isFiniteAbelian (k := ℂ) (C := C)
    have := Fintype.ofFinite (SimpleClass C)
    rw [totalNormSq_eq_sum, Finset.sum_eq_single c (fun d _ hd => by
      rw [Pi.single_eq_of_ne hd]; exact (stateNormSq_eq_zero_iff _).2 rfl)
      (fun h => absurd (Finset.mem_univ c) h), Pi.single_eq_same]
    exact stateNormSq_eq_of_comp_dagger (hiso.trans (by rw [Complex.ofReal_one, one_smul]))
  have hne : ∀ r s : ℂ, s ≠ 0 → r • f + s • g ≠ 0 := fun r s hs h => by
    have h' := congrArg (· ≫ p) h
    simp [hfp, hs, hgp] at h'
  obtain ⟨a₀, ha₀, hu₀⟩ := hunit 1 0 (by simpa using hf)
  obtain ⟨a₁, ha₁, hu₁⟩ := hunit 0 1 (hne 0 1 one_ne_zero)
  obtain ⟨a₂, ha₂, hu₂⟩ := hunit 1 1 (hne 1 1 one_ne_zero)
  obtain ⟨a₃, ha₃, hu₃⟩ := hunit 1 2 (hne 1 2 two_ne_zero)
  set χ := a₀ • st 1 0
  let W := fun ψ : (⊤ : Submodule ℂ (TotalState (chargeTensor (List.replicate N x)))) =>
    if ψ = χ then (⟨applyTotal E ψ.1, Submodule.mem_top⟩ : (⊤ : Submodule ℂ _)) else ψ
  have hW : ∀ a r s : ℂ, a ≠ 0 → s ≠ 0 → W (a • st r s) = a • st r s := fun a r s ha hs => if_neg
    fun h => by
      have h' := congrArg pr h
      rw [hsmul, hpr, show χ = st (a₀ * 1) (a₀ * 0) from hsmul a₀ 1 0, hpr, mul_zero,
        zero_smul] at h'
      exact smul_ne_zero (mul_ne_zero ha hs) hg0 h'
  refine ⟨W, fun ψ => ?_, fun hImp => ?_⟩
  · by_cases h : ψ = χ
    · exact Or.inr (by simp [W, h])
    · exact Or.inl (if_neg h)
  have hχ : (-a₀ / a₁) • a₁ • st 0 1 + (a₀ / a₂) • a₂ • st 1 1 = χ := by
    rw [smul_smul, smul_smul, div_mul_cancel₀ _ ha₁, div_mul_cancel₀ _ ha₂, hcomb,
      show χ = st (a₀ * 1) (a₀ * 0) from hsmul a₀ 1 0]
    congr 1 <;> ring
  have hξ : (a₃ / a₁) • a₁ • st 0 1 + (a₃ / a₂) • a₂ • st 1 1 = a₃ • st 1 2 := by
    rw [smul_smul, smul_smul, div_mul_cancel₀ _ ha₁, div_mul_cancel₀ _ ha₂, hcomb, hsmul]
    congr 1 <;> ring
  have hli : LinearIndependent ℂ ![a₁ • st 0 1, a₂ • st 1 1] := by
    refine LinearIndependent.pair_iff.2 fun r s h => ?_
    rw [smul_smul, smul_smul, hcomb] at h
    have h' : (r * a₁ * 0 + s * a₂ * 1) • f + (r * a₁ * 1 + s * a₂ * 1) • g = 0 := by
      have h1 := congrArg (fun ζ => e.inv ≫ ζ.1 c) h
      simpa [st] using h1
    have hs : r * a₁ * 1 + s * a₂ * 1 = 0 := by_contra fun hs => hne _ _ hs h'
    rw [hs, zero_smul, add_zero, smul_eq_zero] at h'
    have : s = 0 := by simpa [hf, ha₂] using h'
    subst this
    exact ⟨by simpa [ha₁] using hs, rfl⟩
  obtain ⟨u, hu⟩ := hImp.exists_smul_of_fixed (a := a₃ / a₁) (b := a₃ / a₂) (c := -a₀ / a₁)
    (d := a₀ / a₂) hli (div_ne_zero ha₃ ha₁) (div_ne_zero ha₃ ha₂) hu₁ hu₂ (hξ ▸ hu₃) (hχ ▸ hu₀)
    (hW _ _ _ ha₁ one_ne_zero) (hW _ _ _ ha₂ one_ne_zero)
    (hξ.symm ▸ hW _ _ _ ha₃ two_ne_zero)
  rw [hχ, show W χ = _ from if_pos rfl] at hu
  have h := congrArg (fun ζ => e.inv ≫ pr ζ) hu
  simp [pr, χ, st, applyTotal, hfp, ha₀, hEp] at h

end Anyon

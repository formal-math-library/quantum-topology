import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.Flat
import Canon.CobordismProgram.Submanifolds.Proofs.Translate

/-!
# Long bordisms of invariant members

Two families of members invariant in `Y` are bordant along a vector `η` of `Y` when a family
invariant in the part of `Y` orthogonal to `η` agrees with the first far below and with the second
far above in the direction `η`.  Bordisms compose.

## Main definitions

* `CobordismProgram.Emptying.IsBordant`: bordant families.

## Main results

* `CobordismProgram.Emptying.IsBordant.trans`, `IsBordant.comp`, `IsBordant.refl`.
-/

open Set Filter Canon.Bordism
open CobordismProgram.Submanifolds
open scoped Topology InnerProductSpace

noncomputable section

namespace CobordismProgram.Emptying

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : FieldKind E} {d : ℕ} {Y : Submodule ℝ E} {η : E} {P P' : Type} [TopologicalSpace P]
  [TopologicalSpace P'] {v v' v'' : P → Member D}

/-- A sliced family invariant in the directions of `Y` orthogonal to `η` leads from the one family
of invariant members to the other in the direction `η`. -/
def IsBordant (D : FieldKind E) (d : ℕ) (Y : Submodule ℝ E) (η : E) (v v' : P → Member D) :
    Prop :=
  (∀ s, IsInvariant Y (v s) ∧ IsInvariant Y (v' s)) ∧
    ∃ (B : P → Member D) (a b : ℝ), IsSliced D d Y B ∧
      (∀ s, IsInvariant (Y ⊓ (ℝ ∙ η)ᗮ) (B s)) ∧
        ∀ s e, (⟪η, e⟫_ℝ ≤ a → B s e = v s e) ∧ (b ≤ ⟪η, e⟫_ℝ → B s e = v' s e)

/-- Translating a sliced family inside `Y` keeps it sliced. -/
theorem IsSliced.translate (hv : IsSliced D d Y v) {c : E} (hc : c ∈ Y) :
    IsSliced D d Y fun s ↦ Submanifolds.translate c (v s) := by
  refine hv.of_map (hv.isFamily.translate (ContinuousMap.const P c)) continuous_id
    (g := fun _ e ↦ e - c) (fun _ _ he ↦ he) (fun _ e ↦ ?_) fun _ R ↦ ⟨R + ‖c‖,
      Eventually.of_forall fun _ e he ↦ ?_⟩
  · rw [map_sub, Submodule.starProjection_eq_self_iff.2 hc]
    abel
  · rw [map_sub, Submodule.starProjection_eq_self_iff.2 hc]
    exact (norm_sub_le _ _).trans (by linarith)

namespace IsBordant

/-- A family of invariant members is bordant to itself. -/
theorem refl (hv : IsSliced D d Y v) (hinv : ∀ s, IsInvariant Y (v s)) :
    IsBordant D d Y η v v :=
  ⟨fun s ↦ ⟨hinv s, hinv s⟩, v, 0, 0, hv, fun s y hy e ↦ hinv s y hy.1 e,
    fun _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

/-- Bordisms pull back. -/
theorem comp (h : IsBordant D d Y η v v') (φ : C(P', P)) :
    IsBordant D d Y η (v ∘ φ) (v' ∘ φ) := by
  obtain ⟨hinv, B, a, b, hB, hBi, hBv⟩ := h
  exact ⟨fun s ↦ hinv (φ s), B ∘ φ, a, b, hB.comp φ, fun s ↦ hBi (φ s), fun s ↦ hBv (φ s)⟩

/-- Bordisms compose. -/
theorem trans (h : IsBordant D d Y η v v') (h' : IsBordant D d Y η v' v'') (hηY : η ∈ Y)
    (hη : ‖η‖ = 1) : IsBordant D d Y η v v'' := by
  classical
  obtain ⟨hinv, B, a, b, hB, hBi, hBv⟩ := h
  obtain ⟨hinv', B', a', b', hB', hBi', hBv'⟩ := h'
  set k := max a b + 2 - a' with hk
  have hηη : ⟪η, η⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hη, one_pow]
  let T : P → Member D := fun s ↦ Submanifolds.translate (k • η) (B' s)
  have hT : IsSliced D d Y T := hB'.translate (Y.smul_mem k hηY)
  have ht : ∀ e : E, ⟪η, e - k • η⟫_ℝ = ⟪η, e⟫_ℝ - k := fun e ↦ by
    rw [inner_sub_right, real_inner_smul_right, hηη, mul_one]
  have hshift : ∀ (μ : Member D), IsInvariant Y μ → ∀ e, μ (e - k • η) = μ e := fun μ hμ e ↦ by
    rw [sub_eq_add_neg, hμ _ (Y.neg_mem (Y.smul_mem k hηY))]
  let c := max a b + 1
  let B₂ : P → Member D := fun s e ↦ if ⟪η, e⟫_ℝ < c then B s e else T s e
  have hlow : ∀ s e, ⟪η, e⟫_ℝ < max a b + 2 → B₂ s e = B s e := fun s e he ↦ by
    by_cases h₁ : ⟪η, e⟫_ℝ < c
    · exact if_pos h₁
    · have hb : b ≤ ⟪η, e⟫_ℝ := by
        have := le_max_right a b
        linarith [not_lt.1 h₁]
      rw [(hBv s e).2 hb, show B₂ s e = T s e from if_neg h₁]
      show B' s (e - k • η) = _
      rw [(hBv' s _).1 (by rw [ht, hk]; linarith), hshift _ (hinv' s).1]
  have hhigh : ∀ s e, max a b < ⟪η, e⟫_ℝ → B₂ s e = T s e := fun s e he ↦ by
    by_cases h₁ : ⟪η, e⟫_ℝ < c
    · rw [show B₂ s e = B s e from if_pos h₁, (hBv s e).2 ((le_max_right a b).trans he.le)]
      show _ = B' s (e - k • η)
      rw [(hBv' s _).1 (by rw [ht, hk]; linarith), hshift _ (hinv' s).1]
    · exact if_neg h₁
  have hfam : IsFamily D d univ B₂ := by
    refine IsFamily.of_local (fun _ ↦ subset_univ _) fun e _ s ↦ ?_
    have hc : Continuous fun q : E × P ↦ ⟪η, q.1⟫_ℝ := continuous_const.inner continuous_fst
    rcases lt_or_ge ⟪η, e⟫_ℝ (max a b + 2) with h₁ | h₁
    · exact ⟨_, B, univ, isOpen_lt hc continuous_const, h₁, hB.isFamily, trivial,
        fun q hq ↦ hlow q.2 q.1 hq⟩
    · exact ⟨_, T, univ, isOpen_lt continuous_const hc, (show max a b < ⟪η, e⟫_ℝ by linarith),
        hT.isFamily, trivial, fun q hq ↦ hhigh q.2 q.1 hq⟩
  refine ⟨fun s ↦ ⟨(hinv s).1, (hinv' s).2⟩, B₂, a, max c (b' + k), ⟨hfam,
    fun s₀ R ↦ ?_⟩, fun s y hy e ↦ ?_, fun s e ↦ ⟨fun he ↦ ?_, fun he ↦ ?_⟩⟩
  · obtain ⟨C₁, h₁⟩ := hB.bounded s₀ R
    obtain ⟨C₂, h₂⟩ := hT.bounded s₀ R
    refine ⟨max C₁ C₂, ?_⟩
    filter_upwards [h₁, h₂] with s hs₁ hs₂ e he hR
    by_cases hc : ⟪η, e⟫_ℝ < c
    · refine (hs₁ e ?_ hR).trans (le_max_left _ _)
      have : (B₂ s e).isSome = true := he
      rwa [show B₂ s e = B s e from if_pos hc] at this
    · refine (hs₂ e ?_ hR).trans (le_max_right _ _)
      have : (B₂ s e).isSome = true := he
      rwa [show B₂ s e = T s e from if_neg hc] at this
  · have hy₀ : ⟪η, y⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hy.2
    have hTy : T s (e + y) = T s e := by
      show B' s (e + y - k • η) = B' s (e - k • η)
      rw [add_sub_right_comm, hBi' s y hy]
    simp only [B₂, inner_add_right, hy₀, add_zero, hBi s y hy, hTy]
  · have := le_max_left a b
    have h₁ : ⟪η, e⟫_ℝ < c := by linarith
    rw [show B₂ s e = B s e from if_pos h₁]
    exact (hBv s e).1 he
  · have h₁ : ¬ ⟪η, e⟫_ℝ < c := not_lt.2 ((le_max_left _ _).trans he)
    rw [show B₂ s e = T s e from if_neg h₁]
    show B' s (e - k • η) = _
    rw [(hBv' s _).2 (by rw [ht]; linarith [(le_max_right c (b' + k)).trans he]),
      hshift _ (hinv' s).2]

end IsBordant

end CobordismProgram.Emptying

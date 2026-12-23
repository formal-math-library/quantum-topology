/-
The exchange normal form of a stabilisation, with labelled strands.
-/
import Canon.Lemmas.Braid.ConfLoop.SlotConj
import Canon.Lemmas.Braid.ConfLoop.Stabilise
import Canon.Lemmas.Braid.PureStabilisation
import Canon.Lemmas.Braid.Stabilisation

/-!
# The exchange normal form of a stabilisation, with labels

The exchange normal form of `Canon.Lemmas.Braid.ConfLoop.Stabilise` as a single stabilisation: the
holonomy of a path of `m + 2` labelled points along which the two innermost points `A`, `B`,
with the same label, exchange their places is, up to conjugation, one stabilisation of the
holonomy of the path of `m + 1` points in which `A` and `B` are merged.

* `Braid.LStabEquiv.inclSucc_mul_σ_zpow_mul_inclSucc`: the labelled form of the algebraic
  statement: one occurrence of the last generator between two braids on one strand less.
* `Braid.Holonomy.lStabEquiv_of_exchange`: the exchange normal form with labels, and the sign of
  the stabilisation.
-/

namespace Braid

open Garside.Perm Set

variable {m : ℕ}

/-! ### One occurrence of the last generator, with labels -/

section Algebra

open BraidGroup

/-- **One occurrence of the last generator between two braids, with labels.**  A braid of
`B_{n+2}` that is a product `γ₁ * σ n ^ (±1) * γ₂`, where `γ₁` and `γ₂` come from `B_{n+1}`, with
the slots of `B_{n+1}` labelled by `ℓ` and the last slot labelled as the slot from which the
last strand of `γ₁` starts, is, up to conjugation, a stabilisation of the braid `γ₁ * γ₂` of
`B_{n+1}` with the labels `ℓ`. -/
theorem LStabEquiv.inclSucc_mul_σ_zpow_mul_inclSucc {n : ℕ} (γ₁ γ₂ : BraidGroup (n + 1))
    {e : ℤ} (he : e = 1 ∨ e = -1) {ι : Type*} (ℓ : Fin (n + 1) → ι) :
    LStabEquiv
      (⟨n + 2, inclSucc (n + 1) γ₁ * σ (n := n + 2) (Fin.last n) ^ e * inclSucc (n + 1) γ₂,
        Fin.snoc (α := fun _ => ι) ℓ (ℓ (toPerm (n + 1) γ₁ (Fin.last n)))⟩ :
          (k : ℕ) × BraidGroup k × (Fin k → ι))
      ⟨n + 1, γ₁ * γ₂, ℓ⟩ := by
  set g : BraidGroup (n + 2) :=
    inclSucc (n + 1) γ₁ * σ (n := n + 2) (Fin.last n) ^ e * inclSucc (n + 1) γ₂ with hg
  set ℓ₁ : Fin (n + 1) → ι := ℓ ∘ toPerm (n + 1) γ₁ with hℓ₁
  -- conjugate `γ₁ * γ₂` into `γ₂ * γ₁`
  have h1 : LConjEquiv (⟨n + 1, γ₁ * γ₂, ℓ⟩ : (k : ℕ) × BraidGroup k × (Fin k → ι))
      ⟨n + 1, γ₂ * γ₁, ℓ₁⟩ := by
    have h := LConjEquiv.conj γ₁ (γ₁ * γ₂) ℓ
    have hc : γ₁⁻¹ * (γ₁ * γ₂) * γ₁ = γ₂ * γ₁ := by group
    rwa [hc] at h
  -- stabilise
  have h2 : IsLabelledStabilisation
      (⟨n + 1, γ₂ * γ₁, ℓ₁⟩ : (k : ℕ) × BraidGroup k × (Fin k → ι))
      ⟨n + 2, inclSucc (n + 1) (γ₂ * γ₁) * σ (n := n + 2) (Fin.last n) ^ e,
        Fin.snoc (α := fun _ => ι) ℓ₁ (ℓ₁ (Fin.last n))⟩ := by
    refine ⟨Fin.last n, rfl, ?_⟩
    rcases he with rfl | rfl
    · exact Or.inl (by rw [zpow_one])
    · exact Or.inr (by rw [zpow_neg_one])
  -- conjugate by `γ₂`
  have h3 : LConjEquiv (⟨n + 2, inclSucc (n + 1) (γ₂ * γ₁) * σ (n := n + 2) (Fin.last n) ^ e,
        Fin.snoc (α := fun _ => ι) ℓ₁ (ℓ₁ (Fin.last n))⟩ : (k : ℕ) × BraidGroup k × (Fin k → ι))
      ⟨n + 2, g, Fin.snoc (α := fun _ => ι) ℓ₁ (ℓ₁ (Fin.last n)) ∘
        toPerm (n + 2) (inclSucc (n + 1) γ₂)⟩ := by
    have h := LConjEquiv.conj (inclSucc (n + 1) γ₂)
      (inclSucc (n + 1) (γ₂ * γ₁) * σ (n := n + 2) (Fin.last n) ^ e)
      (Fin.snoc (α := fun _ => ι) ℓ₁ (ℓ₁ (Fin.last n)))
    have hc : (inclSucc (n + 1) γ₂)⁻¹ *
        (inclSucc (n + 1) (γ₂ * γ₁) * σ (n := n + 2) (Fin.last n) ^ e) * inclSucc (n + 1) γ₂ =
        g := by
      rw [hg, map_mul]
      group
    rwa [hc] at h
  -- conjugate by the inverse of the braid itself
  have h4 := LConjEquiv.conj g⁻¹ g (Fin.snoc (α := fun _ => ι) ℓ₁ (ℓ₁ (Fin.last n)) ∘
    toPerm (n + 2) (inclSucc (n + 1) γ₂))
  have hc : g⁻¹⁻¹ * g * g⁻¹ = g := by group
  rw [hc] at h4
  have hlab : (Fin.snoc (α := fun _ => ι) ℓ₁ (ℓ₁ (Fin.last n)) ∘
      toPerm (n + 2) (inclSucc (n + 1) γ₂)) ∘ toPerm (n + 2) g⁻¹ =
      Fin.snoc (α := fun _ => ι) ℓ (ℓ (toPerm (n + 1) γ₁ (Fin.last n))) := by
    have hσ : toPerm (n + 2) (σ (n := n + 2) (Fin.last n) ^ e) =
        BraidGroup.adjSwap (n + 2) (Fin.last n) := by
      rcases he with rfl | rfl
      · rw [zpow_one, toPerm_σ]
      · rw [zpow_neg_one, toPerm_σ_inv]
    have hperm : toPerm (n + 2) (inclSucc (n + 1) γ₂) * toPerm (n + 2) g⁻¹ =
        BraidGroup.adjSwap (n + 2) (Fin.last n) * (toPerm (n + 2) (inclSucc (n + 1) γ₁))⁻¹ := by
      rw [hg, map_inv, map_mul, map_mul, hσ, mul_inv_rev, mul_inv_rev, ← mul_assoc,
        ← mul_assoc, mul_inv_cancel, one_mul, BraidGroup.adjSwap, Equiv.swap_inv]
    have hcomp : (Fin.snoc (α := fun _ => ι) ℓ₁ (ℓ₁ (Fin.last n)) ∘
        toPerm (n + 2) (inclSucc (n + 1) γ₂)) ∘ toPerm (n + 2) g⁻¹ =
        (Fin.snoc (α := fun _ => ι) ℓ₁ (ℓ₁ (Fin.last n)) ∘
          ⇑(BraidGroup.adjSwap (n + 2) (Fin.last n))) ∘
            ⇑(toPerm (n + 2) (inclSucc (n + 1) γ₁))⁻¹ := by
      funext x
      have := congrArg (fun p : Equiv.Perm (Fin (n + 2)) => p x) hperm
      simp only [Equiv.Perm.mul_apply] at this
      simp only [Function.comp_apply, this]
    rw [hcomp, snoc_comp_adjSwap ℓ₁ (Fin.last n) rfl]
    funext x
    induction x using Fin.lastCases with
    | last =>
      have h5 : (toPerm (n + 2) (inclSucc (n + 1) γ₁))⁻¹ (Fin.last (n + 1)) = Fin.last (n + 1) := by
        rw [Equiv.Perm.inv_eq_iff_eq, toPerm_inclSucc_last]
      simp only [Function.comp_apply, h5, Fin.snoc_last, hℓ₁]
    | cast j =>
      have h5 : (toPerm (n + 2) (inclSucc (n + 1) γ₁))⁻¹ j.castSucc =
          ((toPerm (n + 1) γ₁)⁻¹ j).castSucc := by
        rw [Equiv.Perm.inv_eq_iff_eq, toPerm_inclSucc_castSucc]
        simp
      rw [Function.comp_apply, h5, Fin.snoc_castSucc, Fin.snoc_castSucc, hℓ₁, Function.comp_apply]
      simp
  rw [hlab] at h4
  exact ⟨_, _, (h3.trans h4).symm, h2, h1.symm⟩

end Algebra

/-! ### The exchange normal form -/

/-- **The exchange normal form of a stabilisation, with labels.**  Under the hypotheses of
`Braid.Holonomy.exists_eq_of_exchange`, if the points of the path of `m + 2` points carry labels
with the same label on `A` and `B`, the labelled braids of the two paths, the slots labelled at
the first angle `α` and the merged path labelled through `e`, differ by one stabilisation up to
conjugation; the stabilisation is positive when `A` is the lower one of the two points whenever
they are at the same distance from the axis, and negative when it is always the higher one. -/
theorem Holonomy.lStabEquiv_of_exchange {r z : Fin (m + 2) → ℝ → ℝ}
    {r' z' : Fin (m + 1) → ℝ → ℝ} {α t₁ t₂ β : ℝ} {g : BraidGroup (m + 2)}
    {g' : BraidGroup (m + 1)} (hg : Holonomy r z α β g) (hg' : Holonomy r' z' α β g')
    (h₁ : α ≤ t₁) (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ β) {A B : Fin (m + 2)}
    {e : Fin (m + 1) → Fin (m + 2)} (he : Function.Injective e) (heB : ∀ j, e j ≠ B)
    {k₀ : Fin (m + 1)} (hk₀ : e k₀ = A)
    (hB : ∀ θ ∈ Icc α t₁, ∀ x, x ≠ B → r B θ < r x θ)
    (hA : ∀ θ ∈ Icc t₂ β, ∀ x, x ≠ A → r A θ < r x θ)
    (hpair : ∀ θ ∈ Icc t₁ t₂, ∀ x, x ≠ A → x ≠ B → r A θ < r x θ ∧ r B θ < r x θ)
    (hcA : ContinuousOn (r A) (Icc t₁ t₂)) (hcB : ContinuousOn (r B) (Icc t₁ t₂))
    (hz : (∀ θ ∈ Icc t₁ t₂, r A θ = r B θ → z A θ < z B θ) ∨
      (∀ θ ∈ Icc t₁ t₂, r A θ = r B θ → z B θ < z A θ))
    (hoth : ∀ j, j ≠ k₀ → ∀ θ ∈ Icc α β, r' j θ = r (e j) θ ∧ z' j θ = z (e j) θ)
    (hk₁ : ∀ θ ∈ Icc α t₁, r' k₀ θ = r A θ ∧ z' k₀ θ = z A θ)
    (hk₂ : ∀ θ ∈ Icc t₂ β, r' k₀ θ = r B θ ∧ z' k₀ θ = z B θ)
    (hk : ∀ θ ∈ Icc t₁ t₂, ∀ j, j ≠ k₀ → r' k₀ θ < r' j θ)
    {ι : Type*} (L : Fin (m + 2) → ι) (hL : L A = L B) :
    LStabEquiv (lbraid r z α g L) (lbraid r' z' α g' (L ∘ e)) ∧
      ((∀ θ ∈ Icc t₁ t₂, r A θ = r B θ → z A θ < z B θ) →
        Multiplicative.toAdd (BraidGroup.exponentSum (m + 2) g) =
          Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) g') + 1) ∧
      ((∀ θ ∈ Icc t₁ t₂, r A θ = r B θ → z B θ < z A θ) →
        Multiplicative.toAdd (BraidGroup.exponentSum (m + 2) g) =
          Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) g') - 1) := by
  have hαβ : α ≤ β := h₁.trans (h₁₂.trans h₂)
  have hαm : α ∈ Icc α β := ⟨le_rfl, hαβ⟩
  have hβm : β ∈ Icc α β := ⟨hαβ, le_rfl⟩
  have hself : ∀ θ ∈ Icc α β, SamePattern (fun a => r a θ) (fun a => z a θ) (fun a => r a θ)
      (fun a => z a θ) := fun θ hθ a b hab => by
    rcases hg.ne_or_ne hθ hab with h | h
    · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 h))
    · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 h))
  -- the slots at the angle `α`: the point `B` is in the last slot
  obtain ⟨π, hπ, hπB⟩ := exists_perm_castSucc_last he heB
  have hrα : ∀ j, r' j α = r (e j) α ∧ z' j α = z (e j) α := fun j => by
    by_cases hj : j = k₀
    · rw [hj, hk₀]
      exact hk₁ α ⟨le_rfl, h₁⟩
    · exact hoth j hj α hαm
  have hsα : slotPerm (fun a => r a α) (fun a => z a α) =
      π * extLast (slotPerm (fun j => r' j α) (fun j => z' j α)) := by
    have h1 := slotPerm_relabel (hself α hαm) π
    have h2 := slotPerm_eq_extLast (r := (fun a => r a α) ∘ π) (z := (fun a => z a α) ∘ π)
      (fun j => by
        rw [radialKey_lt_iff]
        left
        simp only [Function.comp_apply]
        rw [hπ, hπB]
        exact hB α ⟨le_rfl, h₁⟩ (e j) (heB j))
    have h3 : ((fun a => r a α) ∘ π) ∘ Fin.castSucc = fun j => r' j α := by
      funext j
      simp only [Function.comp_apply]
      rw [hπ, (hrα j).1]
    have h4 : ((fun a => z a α) ∘ π) ∘ Fin.castSucc = fun j => z' j α := by
      funext j
      simp only [Function.comp_apply]
      rw [hπ, (hrα j).2]
    rw [h3, h4] at h2
    exact eq_mul_of_inv_mul_eq (h1.symm.trans h2)
  have hlabα : L ∘ slotPerm (fun a => r a α) (fun a => z a α) =
      Fin.snoc (α := fun _ => ι) ((L ∘ e) ∘ slotPerm (fun j => r' j α) (fun j => z' j α))
        (L B) := by
    rw [hsα]
    funext x
    induction x using Fin.lastCases with
    | last => simp [hπB]
    | cast j => simp [hπ]
  -- the slot of `A` at the angle `β` is the last one
  have hsβ : slotPerm (fun a => r a β) (fun a => z a β) (Fin.last (m + 1)) = A :=
    slotPerm_last_of_innermost (hself β hβm) (hA β ⟨h₂, le_rfl⟩)
  have hperm := hg.toPerm_eq
  obtain ⟨γ₁, γ₂, ε, hε, rfl, rfl, hεA⟩ := hg.exists_eq_of_exchange hg' h₁ h₁₂ h₂ he heB hk₀ hB hA
    hpair hcA hcB hz hoth hk₁ hk₂ hk
  -- the last strand of `γ₁` starts in the slot of the point `k₀`
  have hσ : BraidGroup.toPerm (m + 2) (BraidGroup.σ (n := m + 2) (Fin.last m) ^ ε) =
      BraidGroup.adjSwap (m + 2) (Fin.last m) := by
    rcases hε with rfl | rfl
    · rw [zpow_one, BraidGroup.toPerm_σ]
    · rw [zpow_neg_one, BraidGroup.toPerm_σ_inv]
  have hlast : BraidGroup.adjSwap (m + 2) (Fin.last m) (Fin.last (m + 1)) =
      (Fin.last m).castSucc := by
    have e1 : (⟨(Fin.last m).val, by omega⟩ : Fin (m + 2)) = (Fin.last m).castSucc := rfl
    have e2 : (⟨(Fin.last m).val + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
    rw [BraidGroup.adjSwap, e1, e2, Equiv.swap_apply_right]
  have hp₀ : slotPerm (fun j => r' j α) (fun j => z' j α)
      (BraidGroup.toPerm (m + 1) γ₁ (Fin.last m)) = k₀ := by
    have h1 := congrArg (fun p : Equiv.Perm (Fin (m + 2)) => p (Fin.last (m + 1))) hperm
    simp only [map_mul, Equiv.Perm.mul_apply, hσ, BraidGroup.toPerm_inclSucc_last, hlast,
      BraidGroup.toPerm_inclSucc_castSucc, hsβ] at h1
    have h2 : slotPerm (fun a => r a α) (fun a => z a α)
        (BraidGroup.toPerm (m + 1) γ₁ (Fin.last m)).castSucc = A := by
      rw [h1]
      simp
    rw [hsα, Equiv.Perm.mul_apply, extLast_castSucc, hπ, ← hk₀] at h2
    exact he h2
  have key := LStabEquiv.inclSucc_mul_σ_zpow_mul_inclSucc γ₁ γ₂ hε
    ((L ∘ e) ∘ slotPerm (fun j => r' j α) (fun j => z' j α))
  have hval : ((L ∘ e) ∘ slotPerm (fun j => r' j α) (fun j => z' j α))
      (BraidGroup.toPerm (m + 1) γ₁ (Fin.last m)) = L B := by
    simp only [Function.comp_apply]
    rw [hp₀, hk₀, hL]
  rw [hval, ← hlabα] at key
  refine ⟨key, fun hlow => ?_, fun hhigh => ?_⟩
  · simp only [BraidGroup.toAdd_exponentSum_mul, BraidGroup.exponentSum_inclSucc,
      BraidGroup.toAdd_exponentSum_σ_zpow, hεA.1 hlow]
    ring
  · simp only [BraidGroup.toAdd_exponentSum_mul, BraidGroup.exponentSum_inclSucc,
      BraidGroup.toAdd_exponentSum_σ_zpow, hεA.2 hhigh]
    ring

end Braid

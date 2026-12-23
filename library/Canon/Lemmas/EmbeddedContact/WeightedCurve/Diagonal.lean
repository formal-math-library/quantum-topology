import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Bases

/-!
# Diagonal sequences

A property of sequences that holds near each point of a space with a countable basis, after passing
to a subsequence, holds everywhere for one subsequence.

## Main results

* `EmbeddedContact.exists_strictMono_eq_comp`: the diagonal of successive subsequences.
* `EmbeddedContact.exists_strictMono_forall`
-/

open Filter Topology

namespace EmbeddedContact

/-- The diagonal of successive subsequences is a subsequence of each of them, from some place on. -/
theorem exists_strictMono_eq_comp {χ φ : ℕ → ℕ → ℕ} (hχ : ∀ i, StrictMono (χ i))
    (hφ : ∀ i, φ (i + 1) = φ i ∘ χ i) (i : ℕ) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ n, i ≤ n → φ n n = φ i (κ n) := by
  -- the composites of the successive choices
  let c : ℕ → ℕ → ℕ := fun d => Nat.rec id (fun d f => f ∘ χ (i + d)) d
  have hc (d) : StrictMono (c d) := by
    induction d with
    | zero => exact strictMono_id
    | succ d ih => exact ih.comp (hχ _)
  have hφc (d) : φ (i + d) = φ i ∘ c d := by
    induction d with
    | zero => rfl
    | succ d ih => rw [← Nat.add_assoc, hφ, ih]; rfl
  refine ⟨fun n => if n < i then n else c (n - i) n, strictMono_nat_of_lt_succ fun n => ?_,
    fun n hn => ?_⟩
  · split_ifs with h1 h2 h2
    · exact Nat.lt_succ_self n
    · exact (Nat.lt_succ_self n).trans_le (hc _).le_apply
    · omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h1)
      rw [Nat.add_sub_cancel_left, Nat.add_assoc, Nat.add_sub_cancel_left]
      exact hc d ((Nat.lt_succ_self _).trans_le (hχ _).le_apply)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    dsimp only
    rw [if_neg hn.not_gt, Nat.add_sub_cancel_left, hφc]
    rfl

/-- **Diagonal sequences**: a property that holds near each point after passing to a subsequence
holds everywhere for one subsequence. -/
theorem exists_strictMono_forall {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    {Ω : Set Y} {P : (ℕ → ℕ) → Y → Prop}
    (h : ∀ φ ψ χ : ℕ → ℕ, ∀ y, P φ y → StrictMono χ → ψ =ᶠ[atTop] φ ∘ χ → P ψ y)
    (h' : ∀ φ, StrictMono φ → ∀ y ∈ Ω, ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ᶠ z in 𝓝 y, P (φ ∘ χ) z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ y ∈ Ω, P φ y := by
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · exact ⟨id, strictMono_id, fun y => (hY.false y).elim⟩
  obtain ⟨b, hb, -, hb'⟩ := TopologicalSpace.exists_countable_basis Y
  obtain ⟨B₀, hB₀, -⟩ := hb'.exists_subset_of_mem_open (Set.mem_univ y₀) isOpen_univ
  obtain ⟨B, rfl⟩ := hb.exists_eq_range ⟨B₀, hB₀⟩
  -- pass to a subsequence for each basis set, if there is one
  have h1 (i : ℕ) (φ : ℕ → ℕ) : ∃ χ : ℕ → ℕ, StrictMono χ ∧
      ((∃ χ' : ℕ → ℕ, StrictMono χ' ∧ ∀ z ∈ B i, P (φ ∘ χ') z) → ∀ z ∈ B i, P (φ ∘ χ) z) := by
    by_cases h2 : ∃ χ' : ℕ → ℕ, StrictMono χ' ∧ ∀ z ∈ B i, P (φ ∘ χ') z
    · obtain ⟨χ, hχ, h3⟩ := h2
      exact ⟨χ, hχ, fun _ => h3⟩
    · exact ⟨id, strictMono_id, fun h3 => (h2 h3).elim⟩
  choose χ hχ hχ' using h1
  let φ : ℕ → ℕ → ℕ := fun i => Nat.rec id (fun i f => f ∘ χ i f) i
  have hφ := exists_strictMono_eq_comp (χ := fun i => χ i (φ i)) (φ := φ) (fun i => hχ i _)
    fun i => rfl
  have hΦ : StrictMono fun n => φ n n := by
    obtain ⟨κ, hκ, hκ'⟩ := hφ 0
    exact (funext fun n => hκ' n n.zero_le : (fun n => φ n n) = κ) ▸ hκ
  refine ⟨fun n => φ n n, hΦ, fun y hy => ?_⟩
  obtain ⟨χ', h2, h3⟩ := h' _ hΦ y hy
  obtain ⟨_, ⟨i, rfl⟩, hi, hi'⟩ := hb'.mem_nhds_iff.1 h3
  obtain ⟨κ, hκ, hκ'⟩ := hφ i
  obtain ⟨κ₁, hκ₁, hκ₁'⟩ := hφ (i + 1)
  refine h _ _ _ y (hχ' i (φ i) ⟨κ ∘ χ', hκ.comp h2, fun z hz => h _ _ id z (hi' hz) strictMono_id
    ?_⟩ y hi) hκ₁ (eventually_atTop.2 ⟨i + 1, hκ₁'⟩)
  exact eventually_atTop.2 ⟨i, fun n hn => (hκ' _ (hn.trans h2.le_apply)).symm⟩

end EmbeddedContact

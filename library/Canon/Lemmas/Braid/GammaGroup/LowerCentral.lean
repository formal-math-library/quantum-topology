/-
The lower central series of the pure braid group inside the braid group.
-/
import Canon.Lemmas.Braid.GammaGroup.Shift
import Mathlib.GroupTheory.Nilpotent

/-!
# The lower central series of the pure braid group inside the braid group

Mathlib's `Subgroup.lowerCentralSeries S` is the lower central series of a subgroup `S`, taken
in the ambient group and numbered from `0`.

* `Subgroup.commutator_commutator_le_of_rotate`: the three subgroups lemma modulo a normal
  subgroup.
* `Subgroup.commutator_lowerCentralSeries_le`: `⁅γ_i, γ_j⁆ ≤ γ_{i + j + 1}`.
* `Subgroup.map_mem_lowerCentralSeries`: a homomorphism that maps `S` into `T` maps the terms
  of the lower central series of `S` into those of `T`.
* `Braid.lowerCentralSeries_pureBraidGroup_normal`,
  `Braid.commutatorElement_mem_lowerCentralSeries_add`, `Braid.shiftHom_mem_lowerCentralSeries`:
  the three facts for braids: normality in the braid group, commutators, blocks.
-/

namespace Subgroup

variable {G : Type*} [Group G]

/-- **The three subgroups lemma** modulo a normal subgroup `N`: if `⁅⁅H₂, H₃⁆, H₁⁆` and
`⁅⁅H₃, H₁⁆, H₂⁆` lie in `N`, then so does `⁅⁅H₁, H₂⁆, H₃⁆`. -/
theorem commutator_commutator_le_of_rotate {H₁ H₂ H₃ N : Subgroup G} [N.Normal]
    (h1 : ⁅⁅H₂, H₃⁆, H₁⁆ ≤ N) (h2 : ⁅⁅H₃, H₁⁆, H₂⁆ ≤ N) : ⁅⁅H₁, H₂⁆, H₃⁆ ≤ N := by
  have key : ∀ A B C : Subgroup G, ⁅⁅A, B⁆, C⁆ ≤ N ↔
      ⁅⁅A.map (QuotientGroup.mk' N), B.map (QuotientGroup.mk' N)⁆,
        C.map (QuotientGroup.mk' N)⁆ = ⊥ := by
    intro A B C
    rw [← map_commutator, ← map_commutator, map_eq_bot_iff, QuotientGroup.ker_mk']
  rw [key] at h1 h2 ⊢
  exact commutator_commutator_eq_bot_of_rotate h1 h2

/-- In a group, the commutator of the terms `i` and `j` of the lower central series lies in the
term `i + j + 1` (the terms are numbered from `0`). -/
theorem top_commutator_lowerCentralSeries_le (G : Type*) [Group G] (i j : ℕ) :
    ⁅(⊤ : Subgroup G).lowerCentralSeries i, (⊤ : Subgroup G).lowerCentralSeries j⁆ ≤
      (⊤ : Subgroup G).lowerCentralSeries (i + j + 1) := by
  induction j generalizing i with
  | zero => exact le_rfl
  | succ j ih =>
    rw [lowerCentralSeries_succ _ j, commutator_comm]
    refine commutator_commutator_le_of_rotate ?_ ?_
    · rw [commutator_comm ⊤, ← lowerCentralSeries_succ]
      have h := ih (i + 1)
      rwa [show i + 1 + j + 1 = i + (j + 1) + 1 by omega] at h
    · exact commutator_mono (ih i) le_rfl

/-- The commutator of the terms `i` and `j` of the lower central series of a subgroup lies in
the term `i + j + 1` (the terms are numbered from `0`). -/
theorem commutator_lowerCentralSeries_le (S : Subgroup G) (i j : ℕ) :
    ⁅S.lowerCentralSeries i, S.lowerCentralSeries j⁆ ≤ S.lowerCentralSeries (i + j + 1) := by
  rw [← top_subtype_lowerCentralSeries S i, ← top_subtype_lowerCentralSeries S j,
    ← top_subtype_lowerCentralSeries S (i + j + 1), ← map_commutator]
  exact map_mono (top_commutator_lowerCentralSeries_le S i j)

/-- A homomorphism that maps `S` into `T` maps the terms of the lower central series of `S`
into those of `T`. -/
theorem map_mem_lowerCentralSeries {G' : Type*} [Group G'] (f : G →* G') {S : Subgroup G}
    {T : Subgroup G'} (hf : S.map f ≤ T) {n : ℕ} {p : G} (hp : p ∈ S.lowerCentralSeries n) :
    f p ∈ T.lowerCentralSeries n := by
  have h : f p ∈ (S.map f).lowerCentralSeries n := by
    rw [← map_lowerCentralSeries]
    exact mem_map_of_mem f hp
  exact lowerCentralSeries_mono n hf h

end Subgroup

namespace Braid

/-- The terms of the lower central series of the pure braid group are normal in the braid
group. -/
theorem lowerCentralSeries_pureBraidGroup_normal (N d : ℕ) :
    ((PureBraidGroup N).lowerCentralSeries d).Normal :=
  inferInstance

/-- Commutators add the degrees of the lower central series (numbered from `0` as in
Mathlib). -/
theorem commutatorElement_mem_lowerCentralSeries_add {G : Type*} [Group G] (H : Subgroup G)
    {i j : ℕ} {a b : G} (ha : a ∈ H.lowerCentralSeries i) (hb : b ∈ H.lowerCentralSeries j) :
    a * b * a⁻¹ * b⁻¹ ∈ H.lowerCentralSeries (i + j + 1) :=
  Subgroup.commutator_lowerCentralSeries_le H i j (Subgroup.commutator_mem_commutator ha hb)

/-- A block of a pure braid in a term of the lower central series of the pure braid group lies
in the same term of the lower central series of the larger pure braid group. -/
theorem shiftHom_mem_lowerCentralSeries (s : ℕ) {n N : ℕ} (h : s + n ≤ N) {d : ℕ}
    {p : BraidGroup n} (hp : p ∈ (PureBraidGroup n).lowerCentralSeries d) :
    BraidGroup.shiftHom s h p ∈ (PureBraidGroup N).lowerCentralSeries d :=
  Subgroup.map_mem_lowerCentralSeries (BraidGroup.shiftHom s h) (by
    rintro _ ⟨x, hx, rfl⟩
    exact shiftHom_mem_pureBraidGroup s h hx) hp

end Braid

/-
Slopes along which the far side of a torus can be replaced.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.SlopeClass
import Canon.Lemmas.Manifold3.CyclicSurgery.Counting
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.LinearCombination

/-!
# Admissible slopes

A slope of the second torus is admissible for a slope `r` of the first if every homomorphism of
the group which kills both has cyclic image.  With the compressing slope `c` of `r`, the slopes at
distance one from `c` are admissible, and all are when the torus carries the group after `r` is
killed.  So outside every finite set some slope is admissible for two slopes, unless both have
compressing slopes and these differ.

## Main definitions

* `Manifold3.CyclicSurgery.IsCompressingFor`: the compressing slope of a slope.

## Main results

* `Manifold3.CyclicSurgery.exists_admissible_slope`
-/

noncomputable section

open Set

namespace Manifold3.CyclicSurgery

variable {G : Type} [Group G] (ι : FundamentalGroup (Circle × Circle) (1, 1) →* G) (ρ : G)

/-- When `ρ` is killed, so is the class `c` of the torus, and what is left when the torus is killed
is cyclic. -/
structure IsCompressingFor (c : ℤ × ℤ) : Prop where
  isCoprime : IsCoprime c.1 c.2
  kills : ∀ (H : Type) [Group H] (φ : G →* H), φ ρ = 1 → φ (ι (slopeClass c)) = 1
  isCyclic : ∀ (H : Type) [Group H] (φ : G →* H), φ ρ = 1 → φ.comp ι = 1 → IsCyclic φ.range

/-- Two slopes at distance one generate the torus. -/
theorem exists_eq_mul_of_det_eq_one {t c : ℤ × ℤ} (h : t.1 * c.2 - t.2 * c.1 = 1)
    (P : FundamentalGroup (Circle × Circle) (1, 1)) :
    ∃ m n : ℤ, P = slopeClass t ^ m * slopeClass c ^ n := by
  obtain ⟨s, rfl⟩ := exists_slopeClass_eq P
  refine ⟨s.1 * c.2 - s.2 * c.1, t.1 * s.2 - t.2 * s.1, ?_⟩
  rw [← slopeClass_zsmul, ← slopeClass_zsmul, ← slopeClass_add]
  refine congrArg slopeClass (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination -s.1 * h
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination -s.2 * h

/-- Outside a finite set there is a coprime pair at distance one from a given one. -/
theorem exists_det_eq_one_notMem {c : ℤ × ℤ} (hc : IsCoprime c.1 c.2) (E : Finset (ℤ × ℤ)) :
    ∃ t : ℤ × ℤ, IsCoprime t.1 t.2 ∧ t ∉ E ∧ t.1 * c.2 - t.2 * c.1 = 1 := by
  obtain ⟨x, y, hxy⟩ := id hc
  let f : ℤ → ℤ × ℤ := fun n => (y, -x) + n • c
  have hdet : ∀ n, (f n).1 * c.2 - (f n).2 * c.1 = 1 := fun n => by
    simp only [f, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination hxy
  have hinj : Function.Injective f := fun m n hmn => by
    have h1 := congrArg Prod.fst hmn
    have h2 := congrArg Prod.snd hmn
    simp only [f, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    have : m * (x * c.1 + y * c.2) = n * (x * c.1 + y * c.2) := by
      linear_combination x * h1 + y * h2
    rwa [hxy, mul_one, mul_one] at this
  obtain ⟨-, ⟨n, rfl⟩, hn⟩ := (infinite_range_of_injective hinj).exists_notMem_finset E
  exact ⟨f n, ⟨c.2, -c.1, by linear_combination hdet n⟩, hn, hdet n⟩

variable {ι ρ}

/-- The slopes at distance one from the compressing slope are admissible. -/
theorem IsCompressingFor.isCyclic_range {c : ℤ × ℤ} (hc : IsCompressingFor ι ρ c) {t : ℤ × ℤ}
    (ht : t.1 * c.2 - t.2 * c.1 = 1) {H : Type} [Group H] (φ : G →* H) (hρ : φ ρ = 1)
    (hφ : φ (ι (slopeClass t)) = 1) : IsCyclic φ.range := by
  refine hc.isCyclic H φ hρ (MonoidHom.ext fun P => ?_)
  obtain ⟨m, n, rfl⟩ := exists_eq_mul_of_det_eq_one ht P
  rw [map_mul, map_zpow, map_zpow, MonoidHom.comp_apply, MonoidHom.comp_apply, hφ,
    hc.kills H φ hρ, one_zpow, one_zpow, one_mul, MonoidHom.one_apply]

/-- When the torus carries the group, every slope is admissible. -/
theorem isCyclic_range_of_range_le {t : ℤ × ℤ} (ht : IsCoprime t.1 t.2)
    (hS : ∀ (H : Type) [Group H] (φ : G →* H), φ ρ = 1 → φ.range ≤ (φ.comp ι).range) {H : Type}
    [Group H] (φ : G →* H) (hρ : φ ρ = 1) (hφ : φ (ι (slopeClass t)) = 1) :
    IsCyclic φ.range := by
  obtain ⟨x, y, hxy⟩ := id ht
  have hd : t.1 * ((-y, x) : ℤ × ℤ).2 - t.2 * ((-y, x) : ℤ × ℤ).1 = 1 := by
    linear_combination hxy
  refine ⟨⟨(⟨φ (ι (slopeClass (-y, x))), _, rfl⟩ : φ.range), fun g => ?_⟩⟩
  obtain ⟨P, hP⟩ := hS H φ hρ g.2
  obtain ⟨m, n, rfl⟩ := exists_eq_mul_of_det_eq_one hd P
  refine ⟨n, Subtype.ext ?_⟩
  rw [SubgroupClass.coe_zpow, ← hP, MonoidHom.comp_apply, map_mul ι, map_zpow ι, map_zpow ι,
    map_mul φ, map_zpow φ, map_zpow φ, hφ, one_zpow, one_mul]

/-- **An admissible slope for two slopes.** Let `c₁` and `c₂` be compressing slopes of `ρ₁` and
`ρ₂`, and let the torus carry the group after either class is killed or else the other side of
the torus have the property `Q`.  If two compressing slopes with `Q` agree up to sign, then
outside every finite set some slope is admissible for both. -/
theorem exists_admissible_slope {ρ₁ ρ₂ : G} {c₁ c₂ : ℤ × ℤ} (hc₁ : IsCompressingFor ι ρ₁ c₁)
    (hc₂ : IsCompressingFor ι ρ₂ c₂) {Q₁ Q₂ : Prop}
    (h₁ : (∀ (H : Type) [Group H] (φ : G →* H), φ ρ₁ = 1 → φ.range ≤ (φ.comp ι).range) ∨ Q₁)
    (h₂ : (∀ (H : Type) [Group H] (φ : G →* H), φ ρ₂ = 1 → φ.range ≤ (φ.comp ι).range) ∨ Q₂)
    (hQ : Q₁ → Q₂ → slopeDistance c₁ c₂ = 0) (E : Finset (ℤ × ℤ)) :
    ∃ t : ℤ × ℤ, IsCoprime t.1 t.2 ∧ t ∉ E ∧
      ∀ (H : Type) [Group H] (φ : G →* H), φ (ι (slopeClass t)) = 1 → φ ρ₁ = 1 ∨ φ ρ₂ = 1 →
        IsCyclic φ.range := by
  rcases h₁ with s₁ | q₁
  · obtain ⟨t, ht, htE, hd⟩ := exists_det_eq_one_notMem hc₂.isCoprime E
    exact ⟨t, ht, htE, fun H _ φ hφ h => h.elim (isCyclic_range_of_range_le ht s₁ φ · hφ)
      (hc₂.isCyclic_range hd φ · hφ)⟩
  obtain ⟨t, ht, htE, hd⟩ := exists_det_eq_one_notMem hc₁.isCoprime E
  refine ⟨t, ht, htE, fun H _ φ hφ h => h.elim (hc₁.isCyclic_range hd φ · hφ) fun hρ => ?_⟩
  rcases h₂ with s₂ | q₂
  · exact isCyclic_range_of_range_le ht s₂ φ hρ hφ
  rcases eq_or_eq_neg_of_slopeDistance_eq_zero hc₁.isCoprime hc₂.isCoprime (hQ q₁ q₂) with rfl | rfl
  · exact hc₂.isCyclic_range hd φ hρ hφ
  refine hc₂.isCyclic H φ hρ (MonoidHom.ext fun P => ?_)
  obtain ⟨m, n, rfl⟩ := exists_eq_mul_of_det_eq_one hd P
  have hneg : φ (ι (slopeClass c₁)) = 1 := by
    have h' := hc₂.kills H φ hρ
    rw [← neg_one_zsmul, slopeClass_zsmul, map_zpow, map_zpow, zpow_neg_one, inv_eq_one] at h'
    exact h'
  rw [map_mul, map_zpow, map_zpow, MonoidHom.comp_apply, MonoidHom.comp_apply, hφ, hneg, one_zpow,
    one_zpow, one_mul, MonoidHom.one_apply]

end Manifold3.CyclicSurgery

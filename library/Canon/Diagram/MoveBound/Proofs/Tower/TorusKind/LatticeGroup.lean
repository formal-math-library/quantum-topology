/-
A group that holds a lattice of a group of rank two is peripheral only with it.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.Peripheral

/-!
# Groups that hold a lattice

Two independent elements of a free abelian group of rank two span a subgroup of finite index: a
power of each element, with exponent their determinant, lies in their span.  So a group that holds
the conjugates of a lattice of a group that is not peripheral is not peripheral.

## Main results

* `LowDimensionalTopology.Tower.exists_pow_eq_zpow_mul_zpow`: the power in the span.
* `LowDimensionalTopology.Tower.not_isPeripheral_of_lattice`.
-/

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **Two independent elements of a free abelian group of rank two span a power of each
element.** -/
theorem exists_pow_eq_zpow_mul_zpow {G : Type*} [Group G] {Λ : Subgroup G}
    (θ : Λ ≃* Multiplicative (ℤ × ℤ)) {a b : G} (ha : a ∈ Λ) (hb : b ∈ Λ)
    (hind : ∀ i j : ℤ, a ^ i * b ^ j = 1 → i = 0 ∧ j = 0) {g : G} (hg : g ∈ Λ) :
    ∃ (m : ℕ) (i j : ℤ), m ≠ 0 ∧ g ^ m = a ^ i * b ^ j := by
  set v := (θ ⟨a, ha⟩).toAdd
  set w := (θ ⟨b, hb⟩).toAdd
  set p := (θ ⟨g, hg⟩).toAdd
  have key : ∀ l i j : ℤ, l • p = i • v + j • w → g ^ l = a ^ i * b ^ j := fun l i j h => by
    have h' : θ (⟨g, hg⟩ ^ l) = θ (⟨a, ha⟩ ^ i * ⟨b, hb⟩ ^ j) := by
      apply Multiplicative.toAdd.injective
      simp only [map_mul θ, map_zpow θ, toAdd_mul, toAdd_zpow]
      exact h
    simpa using congrArg Subtype.val (θ.injective h')
  have hzero : ∀ i j : ℤ, i • v + j • w = 0 → i = 0 ∧ j = 0 := fun i j h =>
    hind i j (((key 0 i j (by rw [h, zero_smul])).symm.trans (zpow_zero g)))
  have hdet : v.1 * w.2 - w.1 * v.2 ≠ 0 := by
    intro h0
    obtain ⟨h1, h2⟩ := hzero w.2 (-v.2) (by ext <;> simp <;> linarith)
    obtain ⟨h3, h4⟩ := hzero w.1 (-v.1) (by ext <;> simp <;> linarith)
    obtain ⟨h5, -⟩ := hzero 1 0 (by
      ext <;> simp [neg_eq_zero.1 h2, neg_eq_zero.1 h4])
    exact one_ne_zero h5
  set d := v.1 * w.2 - w.1 * v.2 with hd
  have hs : ∀ s : ℤ, (s * d) • p =
      (s * (p.1 * w.2 - p.2 * w.1)) • v + (s * (v.1 * p.2 - v.2 * p.1)) • w := fun s => by
    ext <;> simp [hd] <;> ring
  have habs : (d.natAbs : ℤ) = d.sign * d := by
    rw [Int.natCast_natAbs, Int.sign_mul_self_eq_abs]
  refine ⟨d.natAbs, d.sign * (p.1 * w.2 - p.2 * w.1), d.sign * (v.1 * p.2 - v.2 * p.1),
    Int.natAbs_ne_zero.2 hdet, ?_⟩
  rw [← zpow_natCast, habs]
  exact key _ _ _ (hs d.sign)

/-- **A group that holds the conjugates of a lattice of a group that is not peripheral is not
peripheral.** -/
theorem not_isPeripheral_of_lattice {X : Type} [TopologicalSpace X] {x₀ : X}
    {Λ L : Subgroup (FundamentalGroup X x₀)} (θ : Λ ≃* Multiplicative (ℤ × ℤ))
    (hΛ : ¬ IsPeripheral x₀ Λ) {k a b : FundamentalGroup X x₀} (ha : a ∈ Λ) (hb : b ∈ Λ)
    (hind : ∀ i j : ℤ, a ^ i * b ^ j = 1 → i = 0 ∧ j = 0)
    (hL : ∀ i j : ℤ, k * (a ^ i * b ^ j) * k⁻¹ ∈ L) : ¬ IsPeripheral x₀ L := fun h => by
  refine hΛ ((h.map_conj k⁻¹).of_pow_mem fun g hg => ?_)
  obtain ⟨m, i, j, hm, he⟩ := exists_pow_eq_zpow_mul_zpow θ ha hb hind hg
  refine ⟨m, hm, Subgroup.mem_map.2 ⟨_, hL i j, ?_⟩⟩
  rw [he, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  group

end LowDimensionalTopology.Tower

end

/-
Automorphisms of the free product of groups of order two that are inner on the even part.
-/
import Canon.Lemmas.Braid.SphereOrbifold
import Mathlib.Tactic.Group

/-!
# Maps that agree on products of two generators

In a free product of groups of order two only the identity commutes with the products of two
generators taken from three, so involutions with the same pairwise products as the generators are
the generators.

## Main results

* `InvolutionProduct.eq_one_of_commute_gen_mul_gen`.
* `InvolutionProduct.eq_gen_of_mul_eq`.
-/

namespace InvolutionProduct

variable {α : Type*} [DecidableEq α]

/-- An element that commutes with two products of neighbours is the identity. -/
theorem eq_one_of_commute_gen_mul_gen {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {g : InvolutionProduct α} (h₁ : Commute g (gen a * gen b))
    (h₂ : Commute g (gen b * gen c)) : g = 1 := by
  have e : ∀ x y : α, gen x * gen y = ([x, y].map gen).prod := fun x y => by simp
  rw [e] at h₁ h₂
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1
    (mem_zpowers_of_commute (by simp [hab]) (by simp) h₁)
  obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1
    (mem_zpowers_of_commute (by simp [hbc]) (by simp) h₂)
  simp only [← e] at hl ⊢
  have hr : dihedral b c (gen b * gen c) = Equiv.addRight (-1 : ℤ) := by
    ext t
    simp [dihedral_gen, hbc.symm]
    ring
  have hs : dihedral b c (gen a * gen b) = Equiv.neg ℤ := by
    ext t
    simp [dihedral_gen, hab, hac]
  have h0 := congrArg (fun x => dihedral b c x (0 : ℤ)) hl
  have hfix : (Equiv.neg ℤ ^ m) 0 = 0 :=
    Function.IsFixedPt.perm_zpow (show Equiv.neg ℤ 0 = 0 from neg_zero) m
  simp only [map_zpow, hr, hs, zpow_addRight_zero, hfix] at h0
  rw [← hl, neg_eq_zero.1 h0, zpow_zero]

/-- Elements whose pairwise products are those of the generators are the generators. -/
theorem eq_gen_of_mul_eq {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {s : Set α} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (y : α → InvolutionProduct α)
    (h : ∀ i ∈ s, ∀ j ∈ s, y i * y j = gen i * gen j) {i : α} (hi : i ∈ s) : y i = gen i := by
  have hsq : ∀ i ∈ s, y i * y i = 1 := fun i hi => by rw [h i hi i hi, gen_mul_gen]
  set k := gen a * y a
  have hk : ∀ i ∈ s, y i = gen i * k := fun i hi => by
    have := congrArg (· * y a) (h i hi a ha)
    simpa [k, mul_assoc, hsq a ha] using this
  have hflip : ∀ i ∈ s, gen i * k * gen i = k⁻¹ := fun i hi => by
    have := hsq i hi
    rw [hk i hi, ← mul_assoc] at this
    exact eq_inv_of_mul_eq_one_left this
  have hcomm : ∀ i ∈ s, ∀ j ∈ s, Commute k (gen i * gen j) := fun i hi j hj => by
    have h1 : gen i * gen j * k * (gen i * gen j)⁻¹ = k := by
      rw [mul_inv_rev, gen_inv, gen_inv, show gen i * gen j * k * (gen j * gen i) =
        gen i * (gen j * k * gen j) * gen i by group, hflip j hj, ← inv_inj, mul_inv_rev,
        mul_inv_rev, inv_inv, gen_inv, ← mul_assoc, hflip i hi]
    exact (mul_inv_eq_iff_eq_mul.1 h1).symm
  rw [hk i hi, eq_one_of_commute_gen_mul_gen hab hbc hac (hcomm a ha b hb) (hcomm b hb c hc),
    mul_one]

end InvolutionProduct

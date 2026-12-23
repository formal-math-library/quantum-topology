/-
Crossed homomorphisms from an equivariant map on the kernel of a character.
-/
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic.Group
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Module.LinearMap.End

/-!
# An equivariant map on the kernel of a character

Let `χ : π →* G` be a homomorphism to an abelian group which acts on a rational vector space `W`
so that only `1` fixes a nonzero vector, and `h` an additive map on the kernel of `χ` with
`h (a κ a⁻¹) = χ a • h κ`.  For a fixed `c`, `γ ↦ h (c γ c⁻¹ γ⁻¹)` is a crossed homomorphism
that vanishes at `c` and is `χ c • h κ - h κ` on the kernel, so `h` is controlled by the values of
one crossed homomorphism on generators.

## Main results

* `CassonGordon.crossed_mem_of_closure`: values on generators control a crossed homomorphism.
* `CassonGordon.kerMap_eq_zero_of_central`: a central element with value `≠ 1` kills `h`.
* `CassonGordon.exists_kerMap_mem`: three elements with product one over a central one with value
  `1`: `h` is in every invariant finite dimensional subspace containing one vector, and is zero
  when one of the elements with `x ^ n z = 1` has value `1`.
-/

open Subgroup

namespace CassonGordon

variable {π G : Type*} [Group π] [CommGroup G] {W : Type*} [AddCommGroup W] [Module ℚ W]
  (ρ : G →* Module.End ℚ W) (χ : π →* G) {D : π → W}
  (hD : ∀ a b, D (a * b) = D a + ρ (χ a) (D b))

include hD in
/-- A crossed homomorphism vanishes at one. -/
theorem crossed_one : D 1 = 0 := by
  simpa using hD 1 1

include hD in
/-- A crossed homomorphism takes values in every invariant subspace containing its values on
generators. -/
theorem crossed_mem_of_closure {s : Set π} (hs : closure s = ⊤) {S : Submodule ℚ W}
    (hS : ∀ t, ∀ w ∈ S, ρ t w ∈ S) (h : ∀ x ∈ s, D x ∈ S) (γ : π) : D γ ∈ S := by
  refine closure_induction (k := s) (p := fun x _ => D x ∈ S) h ?_ ?_ ?_
    (hs.symm ▸ mem_top γ : γ ∈ closure s)
  · rw [crossed_one ρ χ hD]
    exact S.zero_mem
  · exact fun x y _ _ hx hy => (hD x y).symm ▸ S.add_mem hx (hS _ _ hy)
  · intro x _ hx
    have h1 := hD x⁻¹ x
    rw [inv_mul_cancel, crossed_one ρ χ hD, eq_comm, add_eq_zero_iff_eq_neg] at h1
    rw [h1]
    exact S.neg_mem (hS _ _ hx)

include hD in
/-- A crossed homomorphism at commuting elements. -/
theorem crossed_commute {a b : π} (h : Commute a b) :
    D a + ρ (χ a) (D b) = D b + ρ (χ b) (D a) := by
  rw [← hD, ← hD, h.eq]

include hD in
/-- A crossed homomorphism at the powers of an element of value one. -/
theorem crossed_zpow {a : π} (ha : χ a = 1) (n : ℤ) : D (a ^ n) = n • D a := by
  induction n with
  | zero => rw [zpow_zero, crossed_one ρ χ hD, zero_smul]
  | succ k ih =>
    rw [zpow_add_one, hD, ih, map_zpow, ha, one_zpow, map_one, Module.End.one_apply, add_smul,
      one_smul]
  | pred k ih =>
    have h := hD (a ^ (-(k : ℤ) - 1)) a
    rw [zpow_sub_one, inv_mul_cancel_right, ih, ← zpow_sub_one, map_zpow, ha, one_zpow, map_one,
      Module.End.one_apply] at h
    rw [sub_smul, one_smul, h, add_sub_cancel_right]

variable (h : χ.ker → W) (hadd : ∀ x y, h (x * y) = h x + h y)
  (hconj : ∀ (a : π) (κ : χ.ker),
    h ⟨a * κ * a⁻¹, (MonoidHom.normal_ker χ).conj_mem _ κ.2 a⟩ = ρ (χ a) (h κ))

include hadd hconj in
/-- **The crossed homomorphism of an equivariant map on the kernel.** -/
theorem exists_crossed (c : π) : ∃ D : π → W, (∀ a b, D (a * b) = D a + ρ (χ a) (D b)) ∧
    D c = 0 ∧ ∀ κ : χ.ker, D κ = ρ (χ c) (h κ) - h κ := by
  have hmem : ∀ γ, c * γ * c⁻¹ * γ⁻¹ ∈ χ.ker := fun γ => by
    simp [MonoidHom.mem_ker]
  have h1 : h 1 = 0 := by simpa using hadd 1 1
  refine ⟨fun γ => h ⟨_, hmem γ⟩, fun a b => ?_, ?_, fun κ => ?_⟩
  · rw [← hconj a ⟨_, hmem b⟩, ← hadd]
    refine congrArg h (Subtype.ext ?_)
    simp only [MulMemClass.coe_mul]
    group
  · rw [← h1]
    refine congrArg h (Subtype.ext ?_)
    simp
  · have h2 : h κ⁻¹ = -h κ := eq_neg_of_add_eq_zero_left (by rw [← hadd, inv_mul_cancel, h1])
    rw [← hconj c κ, sub_eq_add_neg, ← h2, ← hadd]
    exact congrArg h (Subtype.ext rfl)

variable (hfix : ∀ t, t ≠ 1 → ∀ w, ρ t w = w → w = 0)

include hadd hconj hfix in
/-- An element of value other than one that commutes with generators kills an equivariant map. -/
theorem kerMap_eq_zero_of_central {s : Set π} (hs : closure s = ⊤) {z : π}
    (hz : ∀ a ∈ s, Commute a z) (hχz : χ z ≠ 1) (κ : χ.ker) : h κ = 0 := by
  obtain ⟨D, hD, hDz, hDκ⟩ := exists_crossed ρ χ h hadd hconj z
  refine hfix _ hχz _ (sub_eq_zero.1 ?_)
  rw [← hDκ κ]
  refine (Submodule.mem_bot ℚ).1 (crossed_mem_of_closure ρ χ hD hs (S := ⊥) (fun t w hw => ?_)
    (fun a ha => ?_) _)
  · rw [(Submodule.mem_bot ℚ).1 hw, map_zero]
    exact Submodule.zero_mem _
  · have h1 := crossed_commute ρ χ hD (hz a ha)
    rw [hDz, map_zero, add_zero, zero_add] at h1
    exact (Submodule.mem_bot ℚ).2 (hfix _ hχz _ h1.symm)

include hadd hconj hfix in
/-- Generators `a`, `b`, `c` with product one and a central `z` of value one, `a` not of value
one: there is a vector such that `h` takes its values in every invariant finite dimensional
subspace containing it, and the vector is zero if `b` or `c` has value one. -/
theorem exists_kerMap_mem {a b c z : π} (hgen : closure {a, b, c, z} = ⊤) (habc : a * b * c = 1)
    (haz : Commute a z) (hz : χ z = 1) (ha : χ a ≠ 1) {nb nc : ℤ} (hnb : nb ≠ 0) (hnc : nc ≠ 0)
    (hb : b ^ nb * z = 1) (hc : c ^ nc * z = 1) :
    ∃ w : W, (χ b = 1 ∨ χ c = 1 → w = 0) ∧
      ∀ S : Submodule ℚ W, FiniteDimensional ℚ S → (∀ t, ∀ x ∈ S, ρ t x ∈ S) → w ∈ S →
        ∀ κ : χ.ker, h κ ∈ S := by
  obtain ⟨D, hD, hDa, hDκ⟩ := exists_crossed ρ χ h hadd hconj a
  have hDz : D z = 0 := by
    have h1 := crossed_commute ρ χ hD haz
    rw [hDa, map_zero, add_zero, zero_add] at h1
    exact hfix _ ha _ h1
  -- values of elements of value one
  have hzero : ∀ {x : π} {n : ℤ}, n ≠ 0 → x ^ n * z = 1 → χ x = 1 → D x = 0 := by
    intro x n hn hx hχx
    have h1 := hD (x ^ n) z
    rw [hx, crossed_one ρ χ hD, hDz, map_zero, add_zero, crossed_zpow ρ χ hD hχx n,
      ← Int.cast_smul_eq_zsmul ℚ] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left (by exact_mod_cast hn)
  have hrel : ρ (χ a) (D b) + ρ (χ a) (ρ (χ b) (D c)) = 0 := by
    have h1 := hD (a * b) c
    rw [habc, crossed_one ρ χ hD, hD a b, hDa, zero_add, map_mul, map_mul,
      Module.End.mul_apply] at h1
    exact h1.symm
  have hinv : ∀ (t : G) w, ρ t⁻¹ (ρ t w) = w := fun t w => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hbc : D b = -ρ (χ b) (D c) := by
    rw [← map_add] at hrel
    have h1 := congrArg (ρ (χ a)⁻¹) hrel
    rw [hinv, map_zero] at h1
    exact eq_neg_of_add_eq_zero_left h1
  refine ⟨D c, ?_, fun S hfin hS hw κ => ?_⟩
  · rintro (hb1 | hc1)
    · rw [hzero hnb hb hb1, hb1, map_one, Module.End.one_apply, eq_comm, neg_eq_zero] at hbc
      exact hbc
    · exact hzero hnc hc hc1
  have hmem : D κ ∈ S := crossed_mem_of_closure ρ χ hD hgen hS (fun x hx => by
    rcases hx with rfl | rfl | rfl | rfl
    · exact hDa ▸ S.zero_mem
    · exact hbc ▸ S.neg_mem (hS _ _ hw)
    · exact hw
    · exact hDz ▸ S.zero_mem) _
  rw [hDκ] at hmem
  -- the difference of the action and the identity is onto the invariant subspace
  let L : S →ₗ[ℚ] S :=
    ((ρ (χ a) - 1 : Module.End ℚ W).domRestrict S).codRestrict S fun x => by
      show ρ (χ a) (x : W) - x ∈ S
      exact S.sub_mem (hS _ _ x.2) x.2
  have hsurj : Function.Surjective L :=
    LinearMap.surjective_of_injective ((injective_iff_map_eq_zero L).2 fun x hx =>
      Subtype.ext (hfix _ ha _ (sub_eq_zero.1 (congrArg Subtype.val hx))))
  obtain ⟨y, hy⟩ := hsurj ⟨_, hmem⟩
  have hy' : ρ (χ a) (y : W) - y = ρ (χ a) (h κ) - h κ := congrArg Subtype.val hy
  have hdiff : h κ - y = 0 := hfix _ ha _ (by
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub]
    exact hy'.symm)
  rw [sub_eq_zero.1 hdiff]
  exact y.2

end CassonGordon

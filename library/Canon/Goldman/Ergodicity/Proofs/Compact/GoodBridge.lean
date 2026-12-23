/-
The two twist flows of a good handle span the kernel of the linearised commutator.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.HandleFixed

/-!
# Flows of a good handle

The velocities that the flows of a handle `(a, b)` give are in the kernel of the linearised
commutator, contain `(0, b x)` for the vectors `x` fixed by `a`, and have as first components the
`a y`, `y` in a set `S` of vectors fixed by the values that the second letter takes along its flow.
If only the `h - b h`, `h` fixed by `a`, are orthogonal to `S`, they fill the kernel.

## Main results

* `Goldman.CompactErgodicity.eq_ker_handleMap_of_good`: the kernel is filled.
-/

open Function Module Set
open scoped commutatorElement

noncomputable section

namespace Goldman.CompactErgodicity

variable {Γ : Type*} [Group Γ] {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {ρ : Representation ℝ Γ V} {a b : Γ} {B : LinearMap.BilinForm ℝ V}
  (hB : ∀ (k : Γ) x y, B (ρ k x) (ρ k y) = B x y) (hsym : B.IsSymm)
  (hpos : ∀ x, x ≠ 0 → 0 < B x x)

include hB hsym hpos in
/-- **A good handle.** Directions that contain `(0, b x)` for the `x` fixed by `a` and project onto
`a y` for `y` in `S` fill the kernel of the linearised commutator when only the `h - b h`, `h`
fixed by `a`, are orthogonal to `S`. -/
theorem eq_ker_handleMap_of_good {L : Submodule ℝ (V × V)}
    (hL : L ≤ LinearMap.ker (handleMap ρ a b)) (hb : ∀ x, ρ a x = x → (0, ρ b x) ∈ L) {S : Set V}
    (hS : ∀ y ∈ S, ρ a y ∈ L.map (LinearMap.fst ℝ V V))
    (hgood : ∀ c, (∀ y ∈ S, B c y = 0) → ∃ h, ρ a h = h ∧ c = h - ρ b h) :
    L = LinearMap.ker (handleMap ρ a b) := by
  refine le_antisymm hL ?_
  rintro ⟨x, y⟩ hxy
  have hinv : ∀ k v, ρ k (ρ k⁻¹ v) = v := fun k v => by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hinv' : ∀ k v, ρ k⁻¹ (ρ k v) = v := fun k v => by
    simp
  -- the first component is reached
  let P := (L.map (LinearMap.fst ℝ V V)).comap (ρ a)
  set x' := ρ a⁻¹ x with hx'
  have hmem : x' ∈ P := by
    rw [← LinearMap.BilinForm.orthogonal_orthogonal (nondegenerate_of_pos hpos) hsym.isRefl P]
    intro c hc
    obtain ⟨h, hh, rfl⟩ := hgood c fun z hz =>
      (hsym.eq c z).trans (hc z (Submodule.mem_comap.2 (hS z hz)))
    have e : x' - ρ b x' = ρ (b * a⁻¹ * b⁻¹) y - y := by
      have h0 : handleMap ρ a b (x, y) = 0 := hxy
      have e1 := congrArg (ρ a⁻¹) h0
      simp only [handleMap, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, LinearMap.sub_apply, LinearMap.id_apply, map_add, map_sub, map_zero,
        ← Module.End.mul_apply, ← map_mul] at e1
      rw [show a⁻¹ * (a * b * a⁻¹) = b * a⁻¹ by group, inv_mul_cancel, map_one,
        Module.End.one_apply, show a⁻¹ * ⁅a, b⁆ = b * a⁻¹ * b⁻¹ by
          rw [commutatorElement_def]; group,
        map_mul, Module.End.mul_apply, ← hx'] at e1
      rw [← sub_eq_zero, ← e1]
      abel
    have hha : ρ a⁻¹ h = h := by
      conv_lhs => rw [← hh]
      exact hinv' a h
    show B (h - ρ b h) x' = 0
    calc B (h - ρ b h) x' = B (ρ b h) (ρ b x') - B (ρ b h) x' := by
          rw [map_sub, LinearMap.sub_apply, hB]
      _ = - B (ρ b h) (ρ (b * a⁻¹ * b⁻¹) y - y) := by rw [← map_sub, ← e, ← map_neg, neg_sub]
      _ = 0 := by
        have e2 : B (ρ b h) y = B h (ρ b⁻¹ y) := by
          conv_lhs => rw [← hinv b y]
          rw [hB]
        have e3 : B h (ρ a⁻¹ (ρ b⁻¹ y)) = B h (ρ b⁻¹ y) := by
          conv_lhs => rw [← hha]
          rw [hB]
        rw [map_sub, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hB, e2, e3,
          sub_self, neg_zero]
  obtain ⟨⟨x₁, y₁⟩, hp, hx₁⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hmem)
  rw [LinearMap.fst_apply, hx', hinv] at hx₁
  subst hx₁
  -- the second component then differs by a fixed vector
  have hd : ρ a (y - y₁) = ρ ⁅a, b⁆ (y - y₁) := by
    have h2 := sub_mem hxy (hL hp)
    simp [handleMap, sub_eq_zero] at h2
    rw [map_sub, map_sub]
    exact h2
  have hfix : ρ a (ρ b⁻¹ (y - y₁)) = ρ b⁻¹ (y - y₁) := by
    have e1 := congrArg (ρ (a * b⁻¹ * a⁻¹)) hd
    simp only [← Module.End.mul_apply, ← map_mul, commutatorElement_def] at e1 ⊢
    rw [show a * b⁻¹ * a⁻¹ * a = a * b⁻¹ by group,
      show a * b⁻¹ * a⁻¹ * (a * b * a⁻¹ * b⁻¹) = b⁻¹ by group] at e1
    exact e1
  have h3 := add_mem hp (hb _ hfix)
  rwa [Prod.mk_add_mk, add_zero, hinv, add_sub_cancel] at h3

end Goldman.CompactErgodicity

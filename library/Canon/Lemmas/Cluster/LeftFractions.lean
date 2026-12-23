import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Field.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Canon.Lemmas.RingTheory.OreOfMonomialBasis

/-!
# Left fractions of a subalgebra of a skew field

For a subalgebra `W` of a skew field in which any two non-zero elements have a non-zero common
left multiple, the left fractions `a⁻¹ * b` with `a`, `b` in `W` form a subalgebra closed under
inverses. Subalgebras spanned by a linearly independent family of monomials, multiplying up to
scalars like their exponents, have such common multiples.
-/

namespace Cluster

variable {k : Type*} [CommRing k] {F : Type*} [DivisionRing F] [Algebra k F]

/-- In a subalgebra of a skew field that is spanned by a linearly independent family of
monomials, whose products are scalar multiples of the monomials of the sums of the exponents,
any two non-zero elements have a non-zero common left multiple. -/
theorem exists_left_common_multiple_of_monomials {Γ : Type*} [AddCommMonoid Γ]
    (W : Subalgebra k F) (M : Γ → F)
    (hW : Subalgebra.toSubmodule W = Submodule.span k (Set.range M))
    (hli : LinearIndependent k M) (hmul : ∀ x y, ∃ c : k, M x * M y = c • M (x + y))
    {a b : F} (ha : a ∈ W) (hb : b ∈ W) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    ∃ u ∈ W, ∃ w ∈ W, u ≠ 0 ∧ w ≠ 0 ∧ u * a = w * b := by
  have : Nontrivial k := (algebraMap k F).domain_nontrivial
  have hmem : ∀ x, M x ∈ W := fun x => by
    have h : M x ∈ Subalgebra.toSubmodule W := hW ▸ Submodule.subset_span ⟨x, rfl⟩
    exact h
  let e : Γ → W := fun x => ⟨M x, hmem x⟩
  have hli' : LinearIndependent k e := LinearIndependent.of_comp W.val.toLinearMap hli
  have hmap : Submodule.map W.val.toLinearMap (Submodule.span k (Set.range e)) =
      Submodule.span k (Set.range M) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hsp : ⊤ ≤ Submodule.span k (Set.range e) := by
    rintro ⟨x, hx⟩ -
    have hx' : x ∈ Submodule.span k (Set.range M) := hW ▸ hx
    rw [← hmap] at hx'
    obtain ⟨y, hy, hyx⟩ := hx'
    have hyeq : y = ⟨x, hx⟩ := Subtype.ext hyx
    exact hyeq ▸ hy
  obtain ⟨u, w, hu, hw, h⟩ := MonomialBasis.exists_left_common_multiple
    (Module.Basis.mk hli' hsp) (a := (⟨a, ha⟩ : W)) (b := (⟨b, hb⟩ : W))
    (by
      intro x y
      obtain ⟨c, hc⟩ := hmul x y
      refine ⟨c, ?_⟩
      simp only [Module.Basis.mk_apply]
      exact Subtype.ext hc)
    (fun h0 => ha0 (congrArg Subtype.val h0)) (fun h0 => hb0 (congrArg Subtype.val h0))
  exact ⟨u, u.2, w, w.2, fun h0 => hu (Subtype.ext h0), fun h0 => hw (Subtype.ext h0),
    congrArg Subtype.val h⟩

/-- The left fractions of a subalgebra of a skew field with common left multiples form a
subalgebra closed under inverses. -/
theorem exists_subalgebra_of_left_common_multiple (W : Subalgebra k F)
    (hOre : ∀ a ∈ W, ∀ b ∈ W, a ≠ 0 → b ≠ 0 → ∃ u ∈ W, ∃ w ∈ W, u ≠ 0 ∧ w ≠ 0 ∧ u * a = w * b) :
    ∃ D : Subalgebra k F, W ≤ D ∧ (∀ x ∈ D, x⁻¹ ∈ D) ∧
      ∀ x ∈ D, ∃ a ∈ W, ∃ b ∈ W, a ≠ 0 ∧ x = a⁻¹ * b := by
  have hzero : ∃ a ∈ W, ∃ b ∈ W, a ≠ 0 ∧ (0 : F) = a⁻¹ * b :=
    ⟨1, W.one_mem, 0, W.zero_mem, one_ne_zero, by simp⟩
  have hmulmem : ∀ {x y : F}, (∃ a ∈ W, ∃ b ∈ W, a ≠ 0 ∧ x = a⁻¹ * b) →
      (∃ a ∈ W, ∃ b ∈ W, a ≠ 0 ∧ y = a⁻¹ * b) → ∃ a ∈ W, ∃ b ∈ W, a ≠ 0 ∧ x * y = a⁻¹ * b := by
    rintro x y ⟨a, ha, b, hb, ha0, rfl⟩ ⟨c, hc, d, hd, hc0, rfl⟩
    by_cases hb0 : b = 0
    · subst hb0
      simpa using hzero
    · obtain ⟨u, hu, w, hw, hu0, -, h⟩ := hOre b hb c hc hb0 hc0
      refine ⟨u * a, W.mul_mem hu ha, w * d, W.mul_mem hw hd, mul_ne_zero hu0 ha0, ?_⟩
      have h1 : b * c⁻¹ = u⁻¹ * w := by
        rw [eq_inv_mul_iff_mul_eq₀ hu0, ← mul_assoc, h, mul_assoc, mul_inv_cancel₀ hc0, mul_one]
      rw [mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc u⁻¹, ← h1]
      simp only [mul_assoc]
  have haddmem : ∀ {x y : F}, (∃ a ∈ W, ∃ b ∈ W, a ≠ 0 ∧ x = a⁻¹ * b) →
      (∃ a ∈ W, ∃ b ∈ W, a ≠ 0 ∧ y = a⁻¹ * b) → ∃ a ∈ W, ∃ b ∈ W, a ≠ 0 ∧ x + y = a⁻¹ * b := by
    rintro x y ⟨a, ha, b, hb, ha0, rfl⟩ ⟨c, hc, d, hd, hc0, rfl⟩
    obtain ⟨u, hu, w, hw, hu0, hw0, h⟩ := hOre a ha c hc ha0 hc0
    refine ⟨u * a, W.mul_mem hu ha, u * b + w * d,
      W.add_mem (W.mul_mem hu hb) (W.mul_mem hw hd), mul_ne_zero hu0 ha0, ?_⟩
    rw [mul_add]
    congr 1
    · rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hu0]
    · rw [h, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hw0]
  refine ⟨{ carrier := {x | ∃ a ∈ W, ∃ b ∈ W, a ≠ 0 ∧ x = a⁻¹ * b}
            mul_mem' := hmulmem
            add_mem' := haddmem
            algebraMap_mem' := fun r =>
              ⟨1, W.one_mem, algebraMap k F r, W.algebraMap_mem r, one_ne_zero, by simp⟩ },
    fun x hx => ⟨1, W.one_mem, x, hx, one_ne_zero, by simp⟩, ?_, fun x hx => hx⟩
  rintro x ⟨a, ha, b, hb, ha0, rfl⟩
  by_cases hb0 : b = 0
  · subst hb0
    simp
  · exact ⟨b, hb, a, ha, hb0, by rw [mul_inv_rev, inv_inv]⟩

end Cluster

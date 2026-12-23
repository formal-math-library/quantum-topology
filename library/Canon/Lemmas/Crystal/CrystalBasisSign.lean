/-
Crystal bases: sign changes.
-/
import Canon.Crystal.Lattice

/-!
# Crystal bases: signs

Let `(L, B)` be a crystal basis of a `ℚ(q)`-vector space for operators `e i`, `f i` and
subspaces `W μ`, in the sense of `Crystal.IsCrystalBasis`.

* `Crystal.IsCrystalBasis.neg_notMem`: the negative of a member of `B` is not a member of `B`.
* `Crystal.IsCrystalBasis.neg`: with `(L, B)` also `(L, -B)` is a crystal basis.
-/

namespace Crystal

open scoped Pointwise

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V] [Module ℚ V]
variable {ω ι : Type*} {W : ω → Submodule (RatFunc ℚ) V}
variable {e f : ι → Module.End (RatFunc ℚ) V} {L : Submodule regularAtZero V}
variable {B : Set (V ⧸ (RatFunc.X : RatFunc ℚ) • L)}

namespace IsCrystalBasis

/-- The negative of a member of a crystal basis is not a member. -/
theorem neg_notMem (h : IsCrystalBasis W e f L B) {b : V ⧸ (RatFunc.X : RatFunc ℚ) • L}
    (hb : b ∈ B) : -b ∉ B := by
  intro hb'
  have h2 := linearIndependent_iff.mp h.basis_indep
    (Finsupp.single ⟨b, hb⟩ 1 + Finsupp.single ⟨-b, hb'⟩ 1)
    (by rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      one_smul, one_smul, add_neg_cancel])
  have h3 := DFunLike.congr_fun h2 ⟨b, hb⟩
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.zero_apply] at h3
  by_cases he : (⟨b, hb⟩ : B) = ⟨-b, hb'⟩
  · rw [← he, Finsupp.single_eq_same] at h3
    norm_num at h3
  · rw [Finsupp.single_eq_of_ne he] at h3
    norm_num at h3

/-- With `(L, B)` also `(L, -B)` is a crystal basis: the conditions do not fix the signs of the
members of `B`. -/
theorem neg (h : IsCrystalBasis W e f L B) : IsCrystalBasis W e f L (-B) where
  lattice := h.lattice
  basis_indep := by
    have h1 : LinearIndependent ℚ
        (fun b : B => -(b : V ⧸ (RatFunc.X : RatFunc ℚ) • L)) :=
      h.basis_indep.map' (LinearEquiv.neg ℚ).toLinearMap (LinearEquiv.ker _)
    have h3 : Set.range (fun b : B => -(b : V ⧸ (RatFunc.X : RatFunc ℚ) • L)) = -B := by
      ext b
      constructor
      · rintro ⟨c, rfl⟩
        exact Set.mem_neg.mpr (by rw [neg_neg]; exact c.2)
      · intro hb
        exact ⟨⟨-b, Set.mem_neg.mp hb⟩, neg_neg b⟩
    exact h1.linearIndepOn_id' h3
  basis_span := fun x hx => by
    rw [Submodule.span_neg]
    exact h.basis_span x hx
  basis_mem := by
    intro b hb
    obtain ⟨μ, x, hx, hxμ, hxb⟩ := h.basis_mem (-b) (Set.mem_neg.mp hb)
    exact ⟨μ, -x, neg_mem hx, neg_mem hxμ, by rw [Submodule.Quotient.mk_neg, hxb, neg_neg]⟩
  weight_sum := h.weight_sum
  stable_e := h.stable_e
  stable_f := h.stable_f
  e_basis := by
    intro i x hx hb
    have hb' : (Submodule.Quotient.mk (-x) : V ⧸ (RatFunc.X : RatFunc ℚ) • L) ∈ B := by
      rw [Submodule.Quotient.mk_neg]
      exact Set.mem_neg.mp hb
    rcases h.e_basis i (-x) (neg_mem hx) hb' with h1 | h1
    · left
      rw [map_neg, Submodule.Quotient.mk_neg] at h1
      exact Set.mem_neg.mpr h1
    · right
      rwa [map_neg, Submodule.Quotient.mk_neg, neg_eq_zero] at h1
  f_basis := by
    intro i x hx hb
    have hb' : (Submodule.Quotient.mk (-x) : V ⧸ (RatFunc.X : RatFunc ℚ) • L) ∈ B := by
      rw [Submodule.Quotient.mk_neg]
      exact Set.mem_neg.mp hb
    rcases h.f_basis i (-x) (neg_mem hx) hb' with h1 | h1
    · left
      rw [map_neg, Submodule.Quotient.mk_neg] at h1
      exact Set.mem_neg.mpr h1
    · right
      rwa [map_neg, Submodule.Quotient.mk_neg, neg_eq_zero] at h1
  f_eq_iff := by
    intro i x hx y hy hbx hby
    have hbx' : (Submodule.Quotient.mk (-x) : V ⧸ (RatFunc.X : RatFunc ℚ) • L) ∈ B := by
      rw [Submodule.Quotient.mk_neg]
      exact Set.mem_neg.mp hbx
    have hby' : (Submodule.Quotient.mk (-y) : V ⧸ (RatFunc.X : RatFunc ℚ) • L) ∈ B := by
      rw [Submodule.Quotient.mk_neg]
      exact Set.mem_neg.mp hby
    have h1 := h.f_eq_iff i (-x) (neg_mem hx) (-y) (neg_mem hy) hbx' hby'
    rwa [map_neg, map_neg, Submodule.Quotient.mk_neg, Submodule.Quotient.mk_neg,
      Submodule.Quotient.mk_neg, Submodule.Quotient.mk_neg, neg_inj, neg_inj] at h1

end IsCrystalBasis

end Crystal

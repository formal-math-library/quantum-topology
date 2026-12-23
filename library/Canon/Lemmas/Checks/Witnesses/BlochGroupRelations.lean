/-
The Bloch group of Neumann and Yang, with the relations between the six values of a cross-ratio.
-/
import Canon.RingTheory.KTheory.PreBloch.Sanity

/-!
# The Bloch group with all relations of Neumann and Yang

Neumann and Yang divide the free abelian group on `ℂ ∖ {0, 1}` by the five-term relations in two
parameters and also by the relations between the symbols of `x`, `1 - 1/x`, `1/(1 - x)`, `1/x`,
`x/(x - 1)` and `1 - x`, the values of a cross-ratio in the possible orders of its points.  Over `ℂ`
this is the group of the five-term relations alone, and the map `[z] ↦ 2 (z ∧ (1 - z))` on it is
`PreBloch.nu`.

## Main results

* `Checks.BlochGroupRelations.relations_eq`: the two groups of relations are equal.
* `Checks.BlochGroupRelations.exists_addEquiv`: the map on them is `PreBloch.nu`.
-/

open PreBloch PreBlochSanity Additive

namespace Checks.BlochGroupRelations

/-- The relations of Neumann and Yang between the symbols `[x]` of the numbers `x ≠ 0, 1`. -/
noncomputable def relations : AddSubgroup (Shape →₀ ℤ) :=
  AddSubgroup.closure
    ({r | ∃ x y a b c : Shape, x.1 ≠ y.1 ∧ a.1 = y.1 / x.1 ∧ b.1 = (1 - x.1⁻¹) / (1 - y.1⁻¹) ∧
        c.1 = (1 - x.1) / (1 - y.1) ∧
        r = .single x 1 - .single y 1 + .single a 1 - .single b 1 + .single c 1} ∪
      {r | ∃ x w : Shape, (w.1 = 1 - x.1⁻¹ ∨ w.1 = (1 - x.1)⁻¹) ∧ r = .single x 1 - .single w 1} ∪
      {r | ∃ x w : Shape, (w.1 = x.1⁻¹ ∨ w.1 = x.1 / (x.1 - 1) ∨ w.1 = 1 - x.1) ∧
        r = .single x 1 + .single w 1})

/-- The relations of Neumann and Yang are the five-term relations. -/
theorem relations_eq : relations = fiveTermRelations := by
  have key (c : Shape →₀ ℤ) : c ∈ fiveTermRelations ↔ (c : Group) = 0 :=
    (QuotientAddGroup.eq_zero_iff c).symm
  refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) ?_
  · rintro _ ((⟨x, y, a, b, c, hxy, ha, hb, hc, rfl⟩ | ⟨x, w, h, rfl⟩) | ⟨x, w, h, rfl⟩)
    · rw [fiveTermRelations_eq]
      refine AddSubgroup.subset_closure ⟨![x, y, a, b, c], hxy, ha, hb, hc, ?_⟩
      simp [Fin.sum_univ_five]
      abel
    · refine (key _).2 ?_
      change Group.symbol x - Group.symbol w = 0
      rw [← symbolExt_coe w]
      rcases h with h | h <;> rw [h]
      exacts [by rw [(symbol_invsim x).1, sub_self], by rw [(symbol_invsim x).2.1, sub_self]]
    · refine (key _).2 ?_
      change Group.symbol x + Group.symbol w = 0
      rw [← symbolExt_coe w]
      obtain ⟨-, -, h₁, h₂, h₃⟩ := symbol_invsim x
      rcases h with h | h | h <;> rw [h]
      exacts [by rw [h₁, add_neg_cancel], by rw [h₂, add_neg_cancel], by rw [h₃, add_neg_cancel]]
  · rw [fiveTermRelations_eq, AddSubgroup.closure_le]
    rintro _ ⟨s, h, h₂, h₃, h₄, rfl⟩
    refine AddSubgroup.subset_closure (.inl (.inl ⟨s 0, s 1, s 2, s 3, s 4, h, h₂, h₃, h₄, ?_⟩))
    simp [Fin.sum_univ_five]
    abel

/-- **The map of Neumann and Yang.**  Their group is `PreBloch.Group`, with the same symbols, and
the one homomorphism on it with `[z] ↦ 2 (z ∧ (1 - z))` is `PreBloch.nu`. -/
theorem exists_addEquiv : ∃ e : (Shape →₀ ℤ) ⧸ relations ≃+ Group,
    (∀ z : Shape, e (Finsupp.single z 1 : Shape →₀ ℤ) = Group.symbol z) ∧
      ∀ ν : (Shape →₀ ℤ) ⧸ relations →+ ⋀[ℤ]^2 (Additive ℂˣ),
        (∀ (z : Shape) (h : 1 - z.1 ≠ 0), ν (Finsupp.single z 1 : Shape →₀ ℤ) =
          (2 : ℤ) • exteriorPower.ιMulti ℤ 2
            ![ofMul (Units.mk0 z.1 z.2.1), ofMul (Units.mk0 (1 - z.1) h)]) ↔
          ν = nu.comp e.toAddMonoidHom := by
  refine ⟨QuotientAddGroup.quotientAddEquivOfEq relations_eq, fun z => rfl,
    fun ν => ⟨fun h => ?_, ?_⟩⟩
  · refine QuotientAddGroup.addMonoidHom_ext _ ?_
    refine Finsupp.addHom_ext' fun z => AddMonoidHom.ext_int ?_
    exact (h z (sub_ne_zero.2 z.2.2.symm)).trans (nu_symbol z).symm
  · rintro rfl z h
    exact nu_symbol z

end Checks.BlochGroupRelations

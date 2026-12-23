/-
Classes of pure braids in the Drinfeld–Kohno Lie algebra.
-/
import Canon.Lemmas.Braid.Magnus.LowerCentral
import Canon.Lemmas.ChordDiagram.DrinfeldKohnoChords
import Canon.Lemmas.GroupTheory.LowerCentralLieSpan

/-!
# Classes of pure braids in the Drinfeld–Kohno Lie algebra

On the term `k` of the lower central series of the pure braid group (numbered from `0`) the term
of degree `k + 1` of the Magnus expansion is the chord diagram of exactly one element of degree
`k + 1` of the Drinfeld–Kohno Lie algebra, the class of the braid. Classes are additive, vanish
on the next term and turn commutators into brackets, and they span each degree.

## Main definitions and results

* `Braid.infinitesimalClass F k g`: the class, `0` outside the term `k`.
* `Braid.infinitesimalClass_mul`, `infinitesimalClass_commutator`, `infinitesimalClass_pureA`.
* `Braid.span_infinitesimalClass_eq`: the classes span.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped commutatorElement

namespace Braid

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra GroupAlgebra MonoidAlgebra

variable (F : Type*) [Field F] [CharZero F] {n : ℕ}

omit [CharZero F] in
/-- The leading term of an element of a term of the lower central series is the diagram of an
element of the Drinfeld–Kohno Lie algebra. -/
theorem exists_toChords_eq_leading (k : ℕ) {g : ↥(PureBraidGroup n)}
    (hg : g ∈ (⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries k) :
    ∃ y : DrinfeldKohnoLieAlgebra F n,
      toChords F n y = leading F n (k + 1) (single g (1 : F) - 1) := by
  have h := Subgroup.mem_lieSpan_of_mem_lowerCentralSeries (R := F)
    (fun k g => leading F n (k + 1) (single g (1 : F) - 1)) (closure_pureA n)
    (fun k g hg h hh => leading_single_mul hg hh)
    (fun k g hg => leading_eq_zero (single_sub_one_mem_augPow_of_mem_lowerCentralSeries hg))
    (fun k g hg h => (leading_single_commutator (b := 0) hg (Subgroup.mem_top h)).trans
      (LieRing.of_associative_ring_bracket _ _).symm) k g hg
  have hle : LieSubalgebra.lieSpan F (HorizontalAlgebra F n)
      ((fun g => leading F n (0 + 1) (single g (1 : F) - 1)) ''
        {x | ∃ s t : Fin n, s < t ∧ x = pureA s t}) ≤ (toChords F n).range :=
    LieSubalgebra.lieSpan_le.mpr (by
      rintro _ ⟨_, ⟨s, t, hst, rfl⟩, rfl⟩
      exact ⟨gen F s t hst.ne,
        (toChords_gen F s t hst.ne).trans (leading_single_pureA_sub_one F hst.ne).symm⟩)
  exact hle h

open Classical in
/-- The class in degree `k + 1` of the Drinfeld–Kohno Lie algebra of an element of the term `k`
of the lower central series of the pure braid group, `0` outside that term. -/
noncomputable def infinitesimalClass (k : ℕ) (g : ↥(PureBraidGroup n)) :
    DrinfeldKohnoLieAlgebra F n :=
  if hg : g ∈ (⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries k then
    (exists_toChords_eq_leading F k hg).choose else 0

variable {F} {a b : ℕ} {g h : ↥(PureBraidGroup n)}

omit [CharZero F] in
/-- The diagram of the class is the leading term. -/
theorem toChords_infinitesimalClass
    (hg : g ∈ (⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries a) :
    toChords F n (infinitesimalClass F a g) = leading F n (a + 1) (single g (1 : F) - 1) := by
  rw [infinitesimalClass, dif_pos hg]
  exact (exists_toChords_eq_leading F a hg).choose_spec

/-- The class has degree `a + 1`. -/
theorem infinitesimalClass_mem (a : ℕ) (g : ↥(PureBraidGroup n)) :
    infinitesimalClass F a g ∈ gradedPart F n (a + 1) := by
  by_cases hg : g ∈ (⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries a
  · refine mem_gradedPart_of_toChords_mem F ?_
    rw [toChords_infinitesimalClass hg]
    exact leading_mem n _ _
  · rw [infinitesimalClass, dif_neg hg]
    exact zero_mem _

/-- Classes are additive on a term of the lower central series. -/
theorem infinitesimalClass_mul
    (hg : g ∈ (⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries a)
    (hh : h ∈ (⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries a) :
    infinitesimalClass F a (g * h) = infinitesimalClass F a g + infinitesimalClass F a h := by
  refine toChords_injective F ?_
  rw [map_add, toChords_infinitesimalClass hg, toChords_infinitesimalClass hh,
    toChords_infinitesimalClass (mul_mem hg hh), leading_single_mul hg hh]

/-- Classes vanish on the next term. -/
theorem infinitesimalClass_eq_zero
    (hg : g ∈ (⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries (a + 1)) :
    infinitesimalClass F a g = 0 := by
  refine toChords_injective F ?_
  rw [map_zero, toChords_infinitesimalClass
    (Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ a) hg),
    leading_eq_zero (single_sub_one_mem_augPow_of_mem_lowerCentralSeries hg)]

/-- The class of a commutator is the bracket of the classes. -/
theorem infinitesimalClass_commutator
    (hg : g ∈ (⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries a)
    (hh : h ∈ (⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries b)
    (hgh : ⁅g, h⁆ ∈ (⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries (a + b + 1)) :
    infinitesimalClass F (a + b + 1) ⁅g, h⁆ =
      ⁅infinitesimalClass F a g, infinitesimalClass F b h⁆ := by
  refine toChords_injective F ?_
  rw [LieHom.map_lie, toChords_infinitesimalClass hg, toChords_infinitesimalClass hh,
    toChords_infinitesimalClass hgh, show a + b + 1 + 1 = a + 1 + (b + 1) by omega,
    leading_single_commutator hg hh, LieRing.of_associative_ring_bracket]

/-- The class of the braid `A s t` is the generator `t_st`. -/
theorem infinitesimalClass_pureA {s t : Fin n} (hst : s ≠ t) :
    infinitesimalClass F 0 (pureA s t) = gen F s t hst := by
  refine toChords_injective F ?_
  rw [toChords_infinitesimalClass (Subgroup.mem_top _), toChords_gen,
    leading_single_pureA_sub_one F hst]

/-- The bracket of a combination of classes with the class of a braid is a combination of classes
in the next degree. -/
theorem lie_mem_span_infinitesimalClass {y : DrinfeldKohnoLieAlgebra F n}
    (hy : y ∈ Submodule.span F (infinitesimalClass F a ''
      ((⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries a : Set ↥(PureBraidGroup n))))
    (p : ↥(PureBraidGroup n)) :
    ⁅y, infinitesimalClass F 0 p⁆ ∈ Submodule.span F (infinitesimalClass F (a + 1) ''
      ((⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries (a + 1) :
        Set ↥(PureBraidGroup n))) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    have hc : ⁅g, p⁆ ∈ (⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries (a + 1) :=
      Subgroup.commutator_mem_commutator hg (Subgroup.mem_top _)
    exact Submodule.subset_span
      ⟨_, hc, infinitesimalClass_commutator (b := 0) hg (Subgroup.mem_top _) hc⟩
  | zero => rw [zero_lie]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_lie]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_lie]; exact Submodule.smul_mem _ c hx

variable (F n) in
/-- Classes span each degree of the Drinfeld–Kohno Lie algebra. -/
theorem span_infinitesimalClass_eq (a : ℕ) :
    Submodule.span F (infinitesimalClass F a ''
      ((⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries a : Set ↥(PureBraidGroup n))) =
      gradedPart F n (a + 1) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨g, -, rfl⟩
    exact infinitesimalClass_mem a g
  rw [gradedPart, FreeLieAlgebra.gradedPart_succ_eq_leftNormed]
  induction a with
  | zero =>
    rw [FreeLieAlgebra.leftNormed, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    obtain ⟨i, j, hij, rfl⟩ := c.exists_eq_mk
    exact Submodule.subset_span
      ⟨pureA i j, Subgroup.mem_top _, infinitesimalClass_pureA hij⟩
  | succ a ih =>
    rw [FreeLieAlgebra.leftNormed, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨⟨z, c⟩, hz, rfl⟩, rfl⟩
    obtain ⟨i, j, hij, rfl⟩ := c.exists_eq_mk
    have h := lie_mem_span_infinitesimalClass (ih (Submodule.mem_map_of_mem hz)) (pureA i j)
    rw [infinitesimalClass_pureA hij] at h
    rw [SetLike.mem_coe]
    exact (LieHom.map_lie (DrinfeldKohnoLieAlgebra.mk F) z _).symm ▸ h

end Braid

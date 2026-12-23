/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Paste

/-!
# The part of a system of tetrahedra in a piece

When every tetrahedron of a system lies in a piece of the space or only touches its boundary, the
tetrahedra of the piece form a system of it.

## Main results

* `FieldTheoryResults.Orbifold.exists_part`: the system of a piece.
-/

open Set Function Topology
open DefectTQFT DefectTQFT.TetraSystem

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {W₁ W : Type} [TopologicalSpace W₁] [TopologicalSpace W] [T2Space W] [CompactSpace W₁]
  {B₁ : Set W₁} {B : Set W} {T : TetraSystem W B} {j : C(W₁, W)}

omit [CompactSpace W₁] in
/-- The tetrahedra of a chosen set cover a piece when the others only touch its boundary and
the inside of the piece is dense. -/
theorem exists_cell_of_piece (hd : Dense B₁ᶜ) (P : Fin T.card → Prop)
    (hoff : ∀ t, ¬P t → ∀ y x, T.cell t y = j x → x ∈ B₁) (x : W₁) :
    ∃ t y, P t ∧ T.cell t y = j x := by
  have hc : IsClosed (⋃ t ∈ {t | P t}, range (T.cell t)) :=
    (Set.toFinite _).isClosed_biUnion fun t _ => (isCompact_range (T.cell t).continuous).isClosed
  have hsub : B₁ᶜ ⊆ j ⁻¹' ⋃ t ∈ {t | P t}, range (T.cell t) := fun x hx => by
    obtain ⟨t, y, e⟩ := T.cell_surjective (j x)
    exact mem_iUnion₂.2 ⟨t, by_contra fun ht => hx (hoff t ht y x e), y, e⟩
  have hx : j x ∈ ⋃ t ∈ {t | P t}, range (T.cell t) :=
    closure_minimal hsub (hc.preimage j.continuous) (hd x)
  obtain ⟨t, ht, y, e⟩ := mem_iUnion₂.1 hx
  exact ⟨t, y, ht, e⟩

/-- **The system of a piece.**  The tetrahedra in a piece form a system of it, whose free faces
are those that are free or glued to a tetrahedron outside. -/
theorem exists_part (hj : Injective j) (hd : Dense B₁ᶜ) (P : Fin T.card → Prop)
    (hin : ∀ t, P t → ∀ y, T.cell t y ∈ range j)
    (hoff : ∀ t, ¬P t → ∀ y x, T.cell t y = j x → x ∈ B₁)
    (hmem : ∀ x, j x ∈ B → x ∈ B₁)
    (hbd : ∀ x ∈ B₁, j x ∈ B ∨ ∃ t y, ¬P t ∧ T.cell t y = j x) :
    ∃ (T₁ : TetraSystem W₁ B₁) (f : Fin T₁.card ≃ {t // P t}),
      (∀ a, T.cell (f a) = j.comp (T₁.cell a)) ∧ ∀ a, T.positive (f a) = T₁.positive a := by
  classical
  let f := (Fintype.equivFin {t // P t}).symm
  have hemb : IsClosedEmbedding j := j.continuous.isClosedEmbedding hj
  choose cell hcell using fun a y => hin (f a).1 (f a).2 y
  have hcont : ∀ a, Continuous (cell a) := fun a =>
    hemb.isInducing.continuous_iff.2
      ((T.cell (f a).1).continuous.congr fun y => (hcell a y).symm)
  let back : Fin T.card × Fin 4 → Option (Fin (Fintype.card {t // P t}) × Fin 4) := fun b =>
    if h : P b.1 then some (f.symm ⟨b.1, h⟩, b.2) else none
  have back_eq : ∀ {b c}, back b = some c ↔ ((f c.1).1, c.2) = b := fun {b c} => by
    by_cases h : P b.1
    · simp only [back, dif_pos h, Option.some.injEq, Prod.ext_iff, Equiv.symm_apply_eq,
        Subtype.ext_iff]
      exact and_congr eq_comm eq_comm
    · simp only [back, dif_neg h, reduceCtorEq, false_iff]
      exact fun e => h (e ▸ (f c.1).2)
  let mate : Fin (Fintype.card {t // P t}) × Fin 4 →
      Option (Fin (Fintype.card {t // P t}) × Fin 4) := fun a =>
    (T.mate ((f a.1).1, a.2)).bind back
  have mate_eq : ∀ {a c}, mate a = some c ↔
      T.mate ((f a.1).1, a.2) = some ((f c.1).1, c.2) := fun {a c} => by
    simp only [mate, Option.bind_eq_some_iff, back_eq]
    exact ⟨fun ⟨b, hb, e⟩ => e ▸ hb, fun h => ⟨_, h, rfl⟩⟩
  let T₁ : TetraSystem W₁ B₁ :=
    { card := Fintype.card {t // P t}
      cell := fun a => ⟨cell a, hcont a⟩
      positive := fun a => T.positive (f a).1
      mate := mate
      mate_symm := fun a c h => mate_eq.2 (T.mate_symm _ _ (mate_eq.1 h))
      mate_ne := fun a h => T.mate_ne _ (mate_eq.1 h)
      cell_face := fun a c h q => hj (by
        simpa [hcell] using T.cell_face _ _ (mate_eq.1 h) q)
      direction := fun a c h => T.direction _ _ (mate_eq.1 h)
      cell_injective := fun a c y y' hy e => by
        rcases T.cell_injective (f a).1 (f c).1 y y' hy
            ((hcell a y).symm.trans ((congrArg j e).trans (hcell c y'))) with
          ⟨h₁, h₂⟩ | ⟨i, i', hm, h⟩
        · exact Or.inl ⟨f.injective (Subtype.ext h₁), h₂⟩
        · exact Or.inr ⟨i, i', mate_eq.2 hm, h⟩
      cell_surjective := fun x => by
        obtain ⟨t, y, ht, e⟩ := exists_cell_of_piece hd P hoff x
        refine ⟨f.symm ⟨t, ht⟩, y, hj ?_⟩
        show j (cell _ y) = j x
        rw [hcell, Equiv.apply_symm_apply, e]
      mem_boundary := fun a y hy => by
        constructor
        · intro hx
          rcases hbd _ hx with hb | ⟨t, y', ht, e⟩
          · obtain ⟨i, hi, hm⟩ := (T.mem_boundary _ y hy).1 (hcell a y ▸ hb)
            exact ⟨i, hi, by simp [mate, hm]⟩
          · rcases T.cell_injective (f a).1 t y y' hy ((hcell a y).symm.trans e.symm) with
              ⟨h₁, -⟩ | ⟨i, i', hm, hi, -⟩
            · exact absurd ((f a).2) (h₁ ▸ ht)
            · exact ⟨i, hi, by simp [mate, hm, back, ht]⟩
        · rintro ⟨i, hi, hm⟩
          cases hT : T.mate ((f a).1, i) with
          | none => exact hmem _ ((hcell a y).symm ▸ (T.mem_boundary _ y hy).2 ⟨i, hi, hT⟩)
          | some b =>
            have hb : ¬P b.1 := fun hb => by simp [mate, hT, back, hb] at hm
            obtain ⟨q, rfl⟩ := exists_eq_map_succAbove hi
            exact hoff b.1 hb _ _ ((T.cell_face _ _ hT q).symm.trans (hcell a _).symm) }
  exact ⟨T₁, f, fun a => ContinuousMap.ext fun y => (hcell a y).symm, fun a => rfl⟩

end FieldTheoryResults.Orbifold

end

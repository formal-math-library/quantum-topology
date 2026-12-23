/-
The grading of the Drinfeld–Kohno Lie algebra by bracket depth.
-/
import Canon.Lemmas.ChordDiagram.DrinfeldKohnoChords

/-!
# The grading of the Drinfeld–Kohno Lie algebra

Over a field of characteristic zero the Drinfeld–Kohno Lie algebra has exactly one grading in which
the generators `t_ij` have degree one.

## Main results

* `ChordDiagram.DrinfeldKohnoLieAlgebra.isInternal_gradedPart`: it is the direct sum of its parts.
* `ChordDiagram.DrinfeldKohnoLieAlgebra.eq_gradedPart_iff`: there is no other grading.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ChordDiagram.DrinfeldKohnoLieAlgebra

variable {F : Type*} [Field F] [CharZero F] {n : ℕ}

/-- The Drinfeld–Kohno Lie algebra is the direct sum of its homogeneous parts. -/
theorem isInternal_gradedPart : DirectSum.IsInternal (gradedPart F n) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun d => ?_)
    (iSup_gradedPart F)
  refine Submodule.disjoint_def.2 fun a ha ha' => toChords_injective F ?_
  rw [map_zero]
  have hle : ⨆ e, ⨆ (_ : e ≠ d), gradedPart F n e ≤
      (⨆ e, ⨆ (_ : e ≠ d), HorizontalAlgebra.gradedPart F n e).comap (toChords F n).toLinearMap :=
    iSup₂_le fun e he v hv => Submodule.mem_iSup_of_mem e
      (Submodule.mem_iSup_of_mem he (toChords_mem_gradedPart F hv))
  exact Submodule.disjoint_def.1 ((DirectSum.Decomposition.isInternal
    (HorizontalAlgebra.gradedPart F n)).submodule_iSupIndep d) _ (toChords_mem_gradedPart F ha)
      (hle ha')

/-- **The grading by bracket depth** is the only grading of the Drinfeld–Kohno Lie algebra in which
the generators `t_ij` have degree one. -/
theorem eq_gradedPart_iff {p : ℕ → Submodule F (DrinfeldKohnoLieAlgebra F n)} :
    p = gradedPart F n ↔ DirectSum.IsInternal p ∧
      (∀ d e, ∀ a ∈ p d, ∀ b ∈ p e, ⁅a, b⁆ ∈ p (d + e)) ∧
      ∀ i j (h : i ≠ j), gen F i j h ∈ p 1 := by
  constructor
  · rintro rfl
    refine ⟨isInternal_gradedPart, ?_, fun i j h =>
      ⟨_, FreeLieAlgebra.of_mem_gradedPart_one _, rfl⟩⟩
    rintro d e _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨⁅x, y⁆, FreeLieAlgebra.lie_mem_gradedPart hx hy, LieHom.map_lie _ _ _⟩
  · rintro ⟨hp, hl, hg⟩
    have hm (m : FreeMagma (Chord n)) :
        mk F (FreeLieAlgebra.monomial F (Chord n) m) ∈ p m.length := by
      induction m using FreeMagma.recOnMul with
      | ih1 c =>
        obtain ⟨i, j, h, rfl⟩ := c.exists_eq_mk
        exact hg i j h
      | ih2 a b iha ihb =>
        rw [FreeLieAlgebra.monomial_mul, LieHom.map_lie]
        exact hl _ _ _ iha _ ihb
    have hle (d) : gradedPart F n d ≤ p d :=
      Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 (by rintro _ ⟨m, rfl, rfl⟩; exact hm m))
    refine funext fun d => le_antisymm (fun a ha => ?_) (hle d)
    have h : a ∈ gradedPart F n d ⊔ ⨆ e, ⨆ (_ : e ≠ d), gradedPart F n e := by
      rw [← iSup_split_single, iSup_gradedPart]
      exact Submodule.mem_top
    obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 h
    have h0 := Submodule.disjoint_def.1 (hp.submodule_iSupIndep d) c
      (by simpa using sub_mem ha (hle d hb)) (iSup₂_mono (fun e _ => hle e) hc)
    rwa [h0, add_zero]

end ChordDiagram.DrinfeldKohnoLieAlgebra

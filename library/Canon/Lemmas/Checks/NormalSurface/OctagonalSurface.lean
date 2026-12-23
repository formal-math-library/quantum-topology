import Canon.Lemmas.Checks.NormalSurface.OctagonBoundary

/-!
# Almost normal surfaces with an octagon, disc by disc

A surface is almost normal in the octagon-only sense exactly when it meets every tetrahedron in
disjoint properly embedded discs whose boundaries consist of three or four normal arcs, except for
one disc in one tetrahedron, whose boundary consists of eight.
-/

open Set NormalSurface NormalSurface.Checks Checks.NormalDisc

namespace TetrahedralGluing.Checks

variable {τ : Type*} (g : TetrahedralGluing τ)

/-- **All discs but one are triangles and squares.**  The surface meets every tetrahedron `t` in a
finite family `F t` of disjoint properly embedded discs.  One disc `D₀` in one tetrahedron `t₀` has
a boundary of eight normal arcs, all others have three or four. -/
theorem isOctagonalAlmostNormalSurface_iff (S : Set g.space) :
    g.IsOctagonalAlmostNormalSurface S ↔
      ∃ (F : τ → Set (Set (stdSimplex ℝ (Fin 4)))) (t₀ : τ), ∃ D₀ ∈ F t₀,
        (∀ t, (F t).Finite ∧ (F t).PairwiseDisjoint id ∧ ⋃₀ F t = g.tetrahedronPart t S ∧
          ∀ D ∈ F t, IsProperDisc D) ∧
        HasFaceArcs 8 D₀ ∧
        ∀ t, ∀ D ∈ F t, (t = t₀ → D ≠ D₀) → HasNormalArcs 3 D ∨ HasNormalArcs 4 D := by
  classical
  constructor
  · rintro ⟨t₀, A, B, hA, ⟨G, hGf, hGd, hG, rfl⟩, hAB, hU, hrest⟩
    choose! H hHf hHd hH hHU using hrest
    have hA' := isOctagon_iff.1 hA
    have hAG : ∀ D ∈ G, Disjoint A D := fun D hD => hAB.mono_right (subset_sUnion_of_mem hD)
    refine ⟨fun t => if t = t₀ then insert A G else H t, t₀, A, by simp, fun t => ?_, hA'.2,
      fun t D hD hne => ?_⟩
    · by_cases ht : t = t₀
      · subst ht
        simp only [if_true]
        refine ⟨hGf.insert A, hGd.insert fun D hD _ => hAG D hD, by rw [sUnion_insert, hU], ?_⟩
        rintro D (rfl | hD)
        exacts [hA'.1, (isNormalDisc_iff.1 (hG D hD)).1]
      · simp only [if_neg ht]
        exact ⟨hHf t ht, hHd t ht, hHU t ht, fun D hD => (isNormalDisc_iff.1 (hH t ht D hD)).1⟩
    · by_cases ht : t = t₀
      · subst ht
        simp only [if_true] at hD
        exact (isNormalDisc_iff.1 (hG D (hD.resolve_left (hne rfl)))).2
      · simp only [if_neg ht] at hD
        exact (isNormalDisc_iff.1 (hH t ht D hD)).2
  · rintro ⟨F, t₀, D₀, hD₀, hF, h8, h34⟩
    refine ⟨t₀, D₀, ⋃₀ (F t₀ \ {D₀}), isOctagon_iff.2 ⟨(hF t₀).2.2.2 D₀ hD₀, h8⟩,
      ⟨F t₀ \ {D₀}, (hF t₀).1.sdiff, (hF t₀).2.1.subset sdiff_subset, fun D hD => ?_, rfl⟩, ?_, ?_,
      fun t ht => ⟨F t, (hF t).1, (hF t).2.1, fun D hD => ?_, (hF t).2.2.1⟩⟩
    · exact isNormalDisc_iff.2 ⟨(hF t₀).2.2.2 D hD.1, h34 t₀ D hD.1 fun _ => hD.2⟩
    · exact disjoint_sUnion_right.2 fun D hD => (hF t₀).2.1 hD₀ hD.1 (Ne.symm hD.2)
    · rw [← (hF t₀).2.2.1, ← sUnion_insert, insert_sdiff_singleton, insert_eq_of_mem hD₀]
    · exact isNormalDisc_iff.2 ⟨(hF t).2.2.2 D hD, h34 t D hD fun h => (ht h).elim⟩

end TetrahedralGluing.Checks

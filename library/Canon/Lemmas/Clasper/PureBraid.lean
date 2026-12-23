/-
Links related by pure braids and `P'_k`-equivalence: first properties and examples.
-/
import Canon.Lemmas.Clasper.PureBraidInsertion
import Canon.Lemmas.Clasper.PureBraidRelated

/-!
# Pure braids and `P'_k`-equivalence

* The relations `P'_k` decrease with `k` (`Clasper.Link.PEquivalentUpToIsotopy.mono`).
* In Euclidean space ambient isotopic links without arcs are `P'_k`-equivalent for every `k`
  (`Clasper.Link.Equivalent.pEquivalentUpToIsotopy`), and the circles that contain a bent
  geometric braid of the `k`-th term are `P'_k`-equivalent to concentric circles
  (`Clasper.pEquivalentUpToIsotopy_braidCircles`).
-/

open scoped Manifold ContDiff

namespace Clasper

namespace Link

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {a c : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M}

/-- Links of which the second is obtained from the first, as they stand, by the insertion of a
pure braid of the `k`-th term of the lower central series are `P'_k`-equivalent. -/
theorem IsBraidInsertion.pEquivalentUpToIsotopy {γ γ' : Link I M P c} {k n : ℕ}
    {b : Braid.PureBraidGroup n}
    (hb : (b : Braid.BraidGroup n) ∈ (Braid.PureBraidGroup n).lowerCentralSeries (k - 1))
    (h : γ.IsBraidInsertion o γ' b) : γ.PEquivalentUpToIsotopy k γ' :=
  h.isRelatedByBraid.pEquivalentUpToIsotopy hb

/-- Two links in an oriented manifold are `P'_k`-equivalent exactly when some links ambient
isotopic to them are obtained from each other by the insertion of a pure braid of the `k`-th term
of the lower central series. -/
theorem pEquivalentUpToIsotopy_iff_exists_isBraidInsertion (o : Manifold.Orientation I M)
    {γ γ' : Link I M P c} {k : ℕ} :
    γ.PEquivalentUpToIsotopy k γ' ↔ ∃ γ₀ γ₀' : Link I M P c, γ.Equivalent γ₀ ∧
      γ'.Equivalent γ₀' ∧ ∃ (n : ℕ) (b : Braid.PureBraidGroup n),
        (b : Braid.BraidGroup n) ∈ (Braid.PureBraidGroup n).lowerCentralSeries (k - 1) ∧
          γ₀.IsBraidInsertion o γ₀' b :=
  (pEquivalentUpToIsotopy_iff_exists_isRelatedByBraid o).trans
    ⟨fun ⟨n, b, hb, γ₀, γ₀', h0, h0', h⟩ => ⟨γ₀, γ₀', h0, h0', n, b, hb, h⟩,
      fun ⟨γ₀, γ₀', h0, h0', n, b, hb, h⟩ => ⟨n, b, hb, γ₀, γ₀', h0, h0', h⟩⟩

/-- The relations `P'_k` decrease with `k`: `P'_k'`-equivalent links are `P'_k`-equivalent for
`k ≤ k'`. -/
theorem PEquivalentUpToIsotopy.mono {γ γ' : Link I M P c} {k k' : ℕ} (hk : k ≤ k')
    (h : γ.PEquivalentUpToIsotopy k' γ') : γ.PEquivalentUpToIsotopy k γ' := by
  obtain ⟨hE, n, b, hb, hrel⟩ := h
  exact ⟨hE, n, b,
    (Braid.PureBraidGroup n).lowerCentralSeries_antitone (Nat.sub_le_sub_right hk 1) hb, hrel⟩

/-- `P'_1`-equivalence is the relation of being related by some pure braid. -/
theorem pEquivalentUpToIsotopy_one_iff (o : Manifold.Orientation I M) {γ γ' : Link I M P c} :
    γ.PEquivalentUpToIsotopy 1 γ' ↔
      ∃ (n : ℕ) (b : Braid.PureBraidGroup n), γ.IsRelatedByBraid o γ' b :=
  (pEquivalentUpToIsotopy_iff_exists_isRelatedByBraid o).trans
    ⟨fun ⟨n, b, _, h⟩ => ⟨n, b, h⟩, fun ⟨n, b, h⟩ => ⟨n, b, b.2, h⟩⟩

end General

section Euclidean

variable {c : ℕ} {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}

/-- In Euclidean space, ambient isotopic links without arcs are `P'_k`-equivalent, for every
`k`: they are related by the braid without strands.  In particular every such link is
`P'_k`-equivalent to itself. -/
theorem Equivalent.pEquivalentUpToIsotopy {γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c}
    (h : γ.Equivalent γ') (k : ℕ) :
    γ.PEquivalentUpToIsotopy k γ' :=
  ((isRelatedByBraid_zero_iff_equivalent 1).2 h).pEquivalentUpToIsotopy (Subgroup.one_mem _)

end Euclidean

end Link

/-! ### Insertion of a pure braid into concentric circles -/

section BraidInsertion

open Link Braid Braid.ClosedBraid

variable {n : ℕ} {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}

/-- The concentric circles are `P'_k`-equivalent to the circles that contain the geometric braid
of a word whose braid lies in the `k`-th term of the lower central series of the pure braid
group. -/
theorem pEquivalentUpToIsotopy_braidCircles {k : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hk : BraidGroup.mk n (FreeGroup.mk w) ∈ (PureBraidGroup n).lowerCentralSeries (k - 1))
    (hw : strandPerm w = 1) :
    (ofLink (braidCircles ([] : List (Fin (n - 1) × Bool)) strandPerm_nil) :
        Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P n).PEquivalentUpToIsotopy
      k (ofLink (braidCircles w hw)) :=
  Link.IsBraidInsertion.pEquivalentUpToIsotopy (o := Manifold.Orientation.euclidean 3)
    (b := ⟨BraidGroup.mk n (FreeGroup.mk w),
      (PureBraidGroup n).lowerCentralSeries_antitone (Nat.zero_le _) hk⟩) hk
    (isBraidInsertion_braidCircles rfl)

end BraidInsertion

end Clasper

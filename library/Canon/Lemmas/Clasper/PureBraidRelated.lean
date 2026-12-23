import Canon.Clasper.PureBraidEquivalence
import Canon.Lemmas.Clasper.BraidInsertionDimension
import Canon.Lemmas.Clasper.PureBraidMirror

/-!
# `P'_k`-equivalent links are related by a pure braid

In an oriented manifold, `P'_k`-equivalence is, for every orientation, the relation of being
related by a braid of the `k`-th term of the lower central series.

## Main results

* `Clasper.Link.pEquivalentUpToIsotopy_iff_exists_isRelatedByBraid`
-/

open scoped Manifold ContDiff

namespace Clasper.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {a c : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M}

/-- The insertion of a braid for an orientation is a replacement in a cylinder that is embedded
preserving that orientation. -/
theorem isBraidInsertion_iff_exists_isCylinderReplacement
    {γ γ' : Link I M P c} {n : ℕ} {b : Braid.PureBraidGroup n} :
    γ.IsBraidInsertion o γ' b ↔ ∃ β i, Braid.IsGeometricBraidOf (b : Braid.BraidGroup n) β ∧
      (Manifold.Orientation.euclidean 3).Preserves o i ∧ γ.IsCylinderReplacement γ' n β i :=
  ⟨fun ⟨β, i, hβ, hi, hp, hrest⟩ =>
      ⟨β, i, hβ, hp, hi, bijective_mfderiv_of_preserves hp, hrest⟩,
    fun ⟨β, i, hβ, hp, hi, _, hrest⟩ => ⟨β, i, hβ, hi, hp, hrest⟩⟩

/-- Links related by a pure braid of the `k`-th term of the lower central series are
`P'_k`-equivalent. -/
theorem IsRelatedByBraid.pEquivalentUpToIsotopy {γ γ' : Link I M P c} {k n : ℕ}
    {b : Braid.PureBraidGroup n}
    (hb : (b : Braid.BraidGroup n) ∈ (Braid.PureBraidGroup n).lowerCentralSeries (k - 1))
    (h : γ.IsRelatedByBraid o γ' b) : γ.PEquivalentUpToIsotopy k γ' := by
  have hE := h.finrank_eq
  obtain ⟨γ₀, γ₀', h0, h0', hins⟩ := h
  obtain ⟨β, i, hβ, -, hr⟩ := isBraidInsertion_iff_exists_isCylinderReplacement.1 hins
  exact ⟨hE, n, b, hb, γ₀, γ₀', β, i, h0, h0', hβ, hr⟩

/-- `P'_k`-equivalent links in an oriented manifold are related, for that orientation, by a pure
braid of the `k`-th term of the lower central series: the terms are closed under mirror
images. -/
theorem PEquivalentUpToIsotopy.exists_isRelatedByBraid {γ γ' : Link I M P c} {k : ℕ}
    (h : γ.PEquivalentUpToIsotopy k γ') (o : Manifold.Orientation I M) :
    ∃ (n : ℕ) (b : Braid.PureBraidGroup n),
      (b : Braid.BraidGroup n) ∈ (Braid.PureBraidGroup n).lowerCentralSeries (k - 1) ∧
        γ.IsRelatedByBraid o γ' b := by
  obtain ⟨-, n, b, hb, γ₀, γ₀', β, i, h0, h0', hβ, hi, hbij, hinj, h1, h2, harc, hcirc⟩ := h
  rcases isBraidInsertion_or_mirror_of_bijective o hβ hi hbij hinj h1 h2 harc hcirc with h' | h'
  · exact ⟨n, b, hb, γ₀, γ₀', h0, h0', h'⟩
  · exact ⟨n, _, Braid.BraidGroup.mirror_mem_lowerCentralSeries hb, γ₀, γ₀', h0, h0', h'⟩

/-- **In an oriented manifold `P'_k`-equivalence is the relation by orientation-preserving
cylinders**, whatever the orientation. -/
theorem pEquivalentUpToIsotopy_iff_exists_isRelatedByBraid (o : Manifold.Orientation I M)
    {γ γ' : Link I M P c} {k : ℕ} :
    γ.PEquivalentUpToIsotopy k γ' ↔ ∃ (n : ℕ) (b : Braid.PureBraidGroup n),
      (b : Braid.BraidGroup n) ∈ (Braid.PureBraidGroup n).lowerCentralSeries (k - 1) ∧
        γ.IsRelatedByBraid o γ' b :=
  ⟨fun h => h.exists_isRelatedByBraid o, fun ⟨_, _, hb, h⟩ => h.pEquivalentUpToIsotopy hb⟩

end Clasper.Link

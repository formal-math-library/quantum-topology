import Canon.CobordismSingularities.Structured.Smoothing
import Canon.Lemmas.CobordismSingularities.Structured.WallPoints

/-!
# Fibrewise injective immersions of compact families are embeddings

A fibrewise injective immersion is given on points with vectors.  Where the family has the zero
vectors, it separates the points over every parameter; so on compact points it is a closed
embedding of spaces.  The strata of the fibres of a datum are compact, so a smoothing embeds
each of them.

## Main results

* `CobordismSingularities.IsFibrewiseInjectiveImmersion.exists_isClosedEmbedding`: on a
  compact part.
* `CobordismSingularities.StructuredSingularityDatum.IsSmoothing.exists_isClosedEmbedding`: a
  smoothing embeds every stratum of every fibre.
-/

open Bundle HigherBord Topology

open scoped ContDiff

namespace CobordismSingularities

/-- Over a parameter at which the family has the zero vectors, a fibrewise injective
immersion gives the points of a compact part a closed embedding in the space of sequences. -/
theorem IsFibrewiseInjectiveImmersion.exists_isClosedEmbedding {omitted : ℕ → ℕ} {l : ℕ}
    {D : Set (ExtSimplex l × PointVector)} {S : Set ((ExtSimplex l × PointVector) × PointVector)}
    (h : IsFibrewiseInjectiveImmersion omitted D S) (s : ExtSimplex l) {P : Set (ℕ → ℝ)}
    (hP : IsCompact P) (hD : ∀ e ∈ P, (s, ((e, 0) : PointVector)) ∈ D) :
    ∃ f : P → ℕ → ℝ, IsClosedEmbedding f ∧
      ∀ e : P, ((s, ((e : ℕ → ℝ), 0)), (f e, (0 : ℕ → ℝ))) ∈ S := by
  obtain ⟨σ, rfl, hc, hinj, -, hsm⟩ := h
  have hzero : ∀ e ∈ P, (σ (s, (e, 0))).2 = 0 := fun e he => by
    obtain ⟨U, -, hsU, r, r', Ψ, -, hr⟩ := hsm s
    obtain ⟨a, u, ha, hσ⟩ := hr _ (hD e he) hsU
    have hu : u = 0 := extendZero_injective r ((congrArg Prod.snd ha).symm.trans
      (funext fun i => by simp [extendZero]))
    rw [hσ, hu, map_zero]
    funext i
    simp [extendZero]
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP
  have hf : Continuous fun e : P => (σ (s, ((e : ℕ → ℝ), 0))).1 := by
    have h1 : Continuous fun e : P =>
        ((s, ((e : ℕ → ℝ), 0)) : ExtSimplex l × PointVector) :=
      continuous_const.prodMk (continuous_subtype_val.prodMk continuous_const)
    exact continuous_fst.comp (hc.comp_continuous h1 fun e => hD e e.2)
  refine ⟨_, hf.isClosedEmbedding fun e e' he => Subtype.ext ?_, fun e =>
    ⟨_, hD e e.2, Prod.ext rfl (Prod.ext rfl (hzero e e.2))⟩⟩
  exact congrArg (fun p : ExtSimplex l × PointVector => p.2.1) (hinj (hD e e.2) (hD e' e'.2)
    (Prod.ext rfl (Prod.ext he ((hzero e e.2).trans (hzero e' e'.2).symm))))

namespace StructuredSingularityDatum

variable {n k l : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- A smoothing embeds every stratum of the fibre over every parameter. -/
theorem IsSmoothing.exists_isClosedEmbedding {β : C(ExtSimplex l, X.TopFrame)}
    {S : SmoothingGraph k l} (h : X.IsSmoothing β S) (s : ExtSimplex l) (j : Fin (k + 1)) :
    ∃ f : {e : ℕ → ℝ | ∃ z ∈ X.link (Fin.last k) j, z.1.2.2.proj = (β s).proj ∧ z.1.1.1 = e} →
        ℕ → ℝ, IsClosedEmbedding f ∧
      ∀ e, ((s, ((Subtype.val e : ℕ → ℝ), 0)), (f e, (0 : ℕ → ℝ))) ∈ S j :=
  (h.1 j).exists_isClosedEmbedding s (X.isCompact_linkPoints (Fin.last k) j (β s).proj)
    fun _ ⟨z, hz, hx, he⟩ => he ▸
      X.zero_vector_mem_linkVectors (Fin.last k) j (e := z.1.1) ⟨z, hz, Prod.ext hx rfl⟩

end StructuredSingularityDatum

end CobordismSingularities

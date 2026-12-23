import Canon.Lemmas.FareySet.Holonomy

/-!
# Properties of labellings that are invariant under diagonal exchanges

On a Farey set with finitely many edge indices, any two ideal triangulations are joined by a
chain of diagonal exchanges, up to a re-indexing of the edges
(`FareySet.IdealTriangulation.exists_reflTransGen_isFlip`).  A property of the labellings of the
pairs of cusps that is kept by every diagonal exchange and by every re-indexing therefore holds
for all triangulations as soon as it holds for one of them.  This is the form in which a
statement about one triangulation of a surface (for instance, that it is the lift of a
triangulation of a given space) passes to all the others.

## Main results

* `FareySet.IdealTriangulation.forall_of_isFlip_of_reindex`: the transfer lemma.
* `FareySet.IdealTriangulation.forall_of_isFlip_of_map`: the same with the re-indexing written
  on the labelling.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Finite ι]

/-- A property of ideal triangulations on a Farey set with finitely many edge indices that is
kept by every diagonal exchange and by every re-indexing holds for all of them as soon as it
holds for one. -/
theorem forall_of_isFlip_of_reindex {P : IdealTriangulation G p cusp ι → Prop}
    (hflip : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι), T.IsFlip T' i → P T → P T')
    (hre : ∀ (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι), P T → P (T.reindex α))
    {T₀ : IdealTriangulation G p cusp ι} (h₀ : P T₀) (T : IdealTriangulation G p cusp ι) : P T := by
  have := T₀.isFareyAction
  obtain ⟨α, hα⟩ := exists_reflTransGen_isFlip T₀ T
  have h₁ : P (T.reindex α) := by
    generalize T.reindex α = U at hα
    induction hα with
    | refl => exact h₀
    | tail _ hstep ih =>
      obtain ⟨i, hi⟩ := hstep
      exact hflip _ _ i hi ih
  have h₂ := hre _ α⁻¹ h₁
  rwa [reindex_reindex, mul_inv_cancel, reindex_one] at h₂

/-- A property of the labellings of the pairs of cusps of a Farey set, with finitely many edge
indices, that is kept by every diagonal exchange and by every renaming of the indices holds for
the labelling of every ideal triangulation as soon as it holds for the labelling of one. -/
theorem forall_of_isFlip_of_map {W : (Sym2 C → Option ι) → Prop}
    (hflip : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι), T.IsFlip T' i → W T.label →
      W T'.label)
    (hre : ∀ (label : Sym2 C → Option ι) (α : Equiv.Perm ι), W label →
      W fun s => (label s).map α)
    {T₀ : IdealTriangulation G p cusp ι} (h₀ : W T₀.label) (T : IdealTriangulation G p cusp ι) :
    W T.label :=
  forall_of_isFlip_of_reindex (P := fun T => W T.label) hflip
    (fun T α h => hre T.label α.symm h) h₀ T

end IdealTriangulation

end FareySet

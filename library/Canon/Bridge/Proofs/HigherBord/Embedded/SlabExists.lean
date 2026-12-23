import Canon.Bridge.Proofs.HigherBord.Embedded.SlabCarried
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.SlabBordism

/-!
# The slab of an element between two distinct midpoints is a bordism

When the times of an element are pulled to two distinct midpoints it becomes an element whose ends
are thickenings of its two slices there, so its slab is a bordism between them; carried back along
the pull this bordism is embedded onto the slab of the element itself.

## Main results

* `Canon.Bordism.exists_isSlabEmbedding`.
-/

open CategoryTheory Simplicial Opposite Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

attribute [local instance] kanComplex_segalSpaces_pBordOfDim

variable {d : ℕ} {M N : UnorientedBord d} {v : ((segalSpaceOne d) _⦋1⦌) _⦋0⦌}
  {e₀ : M.manifold.carrier → ℕ → ℝ} {e₁ : N.manifold.carrier → ℕ → ℝ}

/-- Between two distinct midpoints of an element there is a bordism embedded onto the slab, with
the ends embedded as given onto the two slices. -/
theorem exists_isSlabEmbedding
    (h₀ : IsMidSlice (((segalSpaceOne d).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) v) M.manifold e₀)
    (h₁ : IsMidSlice (((segalSpaceOne d).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) v) N.manifold e₁)
    (hc : midOf v 0 < midOf v 1) :
    ∃ (W : UnorientedBordism M.manifold N.manifold) (ι : W.carrier → (ℕ → ℝ) × ℝ),
      IsSlabEmbedding W v e₀ e₁ ι := by
  let x : BordismFamilyOfDim (d + 1) 1 1 (stepIndex ⦋1⦌) (⦋0⦌ : SimplexCategory).len := v
  obtain ⟨r, G, J, hG, hr, hcr, hlen, hGout, hGin, hJlh⟩ := exists_isPull (v := x) hc
  have hend : ∀ i : Fin 2, ((segalSpaceOne d).vertexMap ⦋1⦌ i).app (op ⦋0⦌) hG.pulledEnd =
      midEnd (((segalSpaceOne d).vertexMap ⦋1⦌ i).app (op ⦋0⦌) v) _ (hG.within_vertex i) :=
    fun i ↦ (hG.edge.map ((segalSpaceOne d).vertexMap ⦋1⦌ i)).tgt_eq.symm.trans
      (hG.map_vertexMap_edge i ▸ (midPath _ _ (hG.within_vertex i)).tgt_eq)
  have t₀ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) hG.pulledEnd)
      M.manifold e₀ := hend 0 ▸ h₀.isThickening_midEnd _
  have t₁ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) hG.pulledEnd)
      N.manifold e₁ := hend 1 ▸ h₁.isThickening_midEnd _
  let u : BordismFamilyOfDim (d + 1) 1 1 (stepIndex ⦋1⦌) (SimplexCategory.mk 0).len := hG.pulledEnd
  have hu : ∀ (i : Fin 2), (u.intervals 0).lo i (stdSimplex.vertex 0) = midOf x i - r / 2 ∧
      (u.intervals 0).hi i (stdSimplex.vertex 0) = midOf x i + r / 2 := fun i ↦ by
    have h : u.intervals = J := (IntervalGrid.combine_of_one _ _ fun _ ↦ rfl).trans
      ((congrArg (IntervalGrid.reindex (b := ⦋0⦌) J _) (SimplexCategory.hom_zero_zero _)).trans
        (IntervalGrid.reindex_id (a := ⦋0⦌) J))
    rw [h]
    exact hJlh i _
  have hb₀ : IsProductBand u e₀ (midOf x 0) 1 (r / 4) :=
    IsThickening.isProductBand_in (g := stepMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
      (k' := stepIndex ⦋0⦌) t₀ rfl (by linarith)
      (show (u.intervals 0).lo (0 : Fin 2) _ < _ by linarith [(hu 0).1])
      (show _ ≤ (u.intervals 0).hi (0 : Fin 2) _ by linarith [(hu 0).2])
  have hb₁ : IsProductBand u e₁ (midOf x 1) (-1) (r / 4) :=
    IsThickening.isProductBand_out (g := stepMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
      (k'' := stepIndex ⦋0⦌) t₁ rfl (by linarith)
      (show (u.intervals 0).lo (1 : Fin 2) _ ≤ _ by linarith [(hu 1).1])
      (show _ < (u.intervals 0).hi (1 : Fin 2) _ by linarith [(hu 1).2])
  have hsep : midOf x 0 + r / 4 ≤ midOf x 1 - r / 4 := by linarith
  let f := slabEmbedding hb₀ hb₁ hsep
  have hs := slabBordism_isStraight hb₀ hb₁ hsep
  have hmem : ∀ {p : Point 1 0}, p.1.2 0 ∈ Icc (midOf x 0) (midOf x 1) → (p ∈ u.part 0 ↔
      ((p.1.1, fun _ ↦ p.1.2 0 + G (p.1.2 0)), stdSimplex.vertex 0) ∈ x.part 0) := fun {p} hp ↦ by
    refine hG.mem_pulledEnd.trans (and_iff_right ?_)
    intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hl := (hJlh (0 : Fin 2) (timeParam p).2).1
    have hh := (hJlh (1 : Fin 2) (timeParam p).2).2
    exact ⟨show (J 0).lo (0 : Fin 2) _ < p.1.2 0 by linarith [hp.1],
      show p.1.2 0 < (J 0).hi (1 : Fin 2) _ by linarith [hp.2]⟩
  have hrange : range f = pullSlab x G 1 := by
    ext q
    constructor
    · rintro ⟨w, rfl⟩
      have ht := slabPlace_mem hb₀ hb₁ hsep w
      have h := (mem_range_slabEmbedding_iff hb₀ hb₁ hsep
        (p := (((f w).1, fun _ ↦ (f w).2), stdSimplex.vertex 0)) ht).1 ⟨w, rfl⟩
      refine ⟨ht, ?_⟩
      simpa using (hmem (p := (((f w).1, fun _ ↦ (f w).2), stdSimplex.vertex 0)) ht).1 h
    · rintro ⟨ht, hq⟩
      exact (mem_range_slabEmbedding_iff hb₀ hb₁ hsep
        (p := ((q.1, fun _ ↦ q.2), stdSimplex.vertex 0)) ht).2 ((hmem ht).2 (by simpa using hq))
  obtain ⟨ι, hi, hinj, hι, hfix⟩ := hG.exists_slab_carried hr hlen hGout 1 0
    hs.exists_immersed hs.injective hrange
  have hG0 : ∀ i : Fin 2, G (midOf x i) = 0 := fun i ↦
    (hGin i _ (mem_closedBall_self hr.le)).trans (sub_self _)
  refine ⟨slabBordism hb₀ hb₁ hsep, ι, hi, hinj, ?_, fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [hι]
    simp [pullSlab, x]
  · rw [hfix _ (by rw [hs.apply_in]; exact hG0 0)]
    exact hs.apply_in y
  · rw [hfix _ (by rw [hs.apply_out]; exact hG0 1)]
    exact hs.apply_out y

end Canon.Bordism

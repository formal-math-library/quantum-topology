/-
Linear functors into Wehrli's category that keep the degree.
-/
import Canon.Lemmas.BarNatan.DottedPlanarLaws
import Canon.Lemmas.StatementNotions.Mutation.EllGrading

/-!
# Keeping the degree

A linear map onto a module with independent submodules `V i`, which carries the members `U i` of a
spanning family into the `V i`, carries each `U i` onto `V i`.  Hence a full linear functor into
Wehrli's category of dotted cobordisms that keeps the degree of cobordisms is full on the morphisms
of each degree.  Smoothings that differ by the names of their loops are isomorphic by a cobordism of
degree zero.

## Main results

* `ComparisonTheorems.WehrliEmbedded.map_eq_of_iSupIndep`
* `ComparisonTheorems.WehrliEmbedded.shiftedIso`
-/

open CategoryTheory BarNatan KhovanovB.Wehrli

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

/-- A linear map onto a module with independent submodules `V i` that carries the members `U i` of a
spanning family into the `V i` carries each `U i` onto `V i`. -/
theorem map_eq_of_iSupIndep {R M N ι : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] {U : ι → Submodule R M} {V : ι → Submodule R N} (hU : ⨆ i, U i = ⊤)
    (hV : iSupIndep V) {f : M →ₗ[R] N} (hf : Function.Surjective f)
    (h : ∀ i, U i ≤ (V i).comap f) (i : ι) : (U i).map f = V i := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (h i)) fun y hy => ?_
  obtain ⟨x, rfl⟩ := hf y
  have hx : x ∈ U i ⊔ ⨆ (j) (_ : j ≠ i), U j := by
    have : x ∈ ⨆ i, U i := hU ▸ Submodule.mem_top
    rwa [iSup_split_single _ i] at this
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  have hb' : f b ∈ ⨆ (j) (_ : j ≠ i), V j := by
    have : (⨆ (j) (_ : j ≠ i), U j) ≤ (⨆ (j) (_ : j ≠ i), V j).comap f :=
      iSup₂_le fun j hj => (h j).trans (Submodule.comap_mono (le_iSup₂_of_le j hj le_rfl))
    exact this hb
  have h0 : f b = 0 := by
    refine Submodule.disjoint_def.1 (hV i) _ ?_ hb'
    have := sub_mem hy (h i ha)
    rwa [map_add, add_sub_cancel_left] at this
  exact ⟨a, ha, by rw [map_add, h0, add_zero]⟩

variable {k : ℕ} {O O' : Smoothing k}

/-- Smoothings that differ by the names of their loops are isomorphic in degree zero. -/
def shiftedIso (a : O.Iso O') (n : ℤ) : (⟨O, n⟩ : ShiftedEll k) ≅ ⟨O', n⟩ where
  hom := ⟨CobEll.homMk (DottedCobordism.ofCobordism (Cobordism.ofIso a)), Submodule.subset_span
    ⟨_, (DottedCobordism.deg_ofCobordism_ofIso a).trans (sub_self n).symm, rfl⟩⟩
  inv := ⟨CobEll.homMk (DottedCobordism.ofCobordism (Cobordism.ofIso a.symm)), Submodule.subset_span
    ⟨_, (DottedCobordism.deg_ofCobordism_ofIso a.symm).trans (sub_self n).symm, rfl⟩⟩
  hom_inv_id := Subtype.ext (by
    refine (CobEll.homMk_comp _ _).trans ?_
    rw [← DottedCobordism.ofCobordism_comp, Cobordism.ofIso_comp_ofIso_symm]
    exact CobEll.homMk_id O)
  inv_hom_id := Subtype.ext (by
    refine (CobEll.homMk_comp _ _).trans ?_
    rw [← DottedCobordism.ofCobordism_comp, Cobordism.ofIso_symm_comp_ofIso]
    exact CobEll.homMk_id O')

end ComparisonTheorems.WehrliEmbedded

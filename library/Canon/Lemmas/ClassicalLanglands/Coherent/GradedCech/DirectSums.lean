import Canon.Lemmas.Algebra.Homology.DirectSumHomology
import Canon.Lemmas.ClassicalLanglands.Coherent.GradedCech.System

/-!
# Čech complexes of direct sums

If the modules of a system on non-empty sets are the direct sums of those of other systems, the
homology of its ordered complex is the direct sum of theirs.

## Main results

* `GradedCech.bijective_toModule_homologyMap`
-/

noncomputable section

open CategoryTheory Limits DirectSum

universe u

namespace GradedCech

variable {B : Type u} [CommRing B] {ι : Type} [Fintype ι] {W : Type*} [DecidableEq W]
  {L : W → Finset ι ⥤ ModuleCat.{u} B} {G : Finset ι ⥤ ModuleCat.{u} B} {α : ∀ w, L w ⟶ G}

/-- The cochains of a direct sum of systems. -/
theorem bijective_toModule_mapObj (h : ∀ S : Finset ι, S.Nonempty →
    Function.Bijective (DirectSum.toModule B W (G.obj S) fun w => ((α w).app S).hom)) (i : ℕ) :
    Function.Bijective (DirectSum.toModule B W ↑(FinsetComplex.obj G i) fun w =>
      (FinsetComplex.mapObj (α w) i).hom) := by
  classical
  replace h (S : FinsetComplex.Simplex ι i) := h S.1 (Finset.card_pos.1 (by rw [S.2]; omega))
  have hπ (S : FinsetComplex.Simplex ι i) :
      (Pi.π (fun S : FinsetComplex.Simplex ι i => G.obj S.1) S).hom ∘ₗ
        DirectSum.toModule B W ↑(FinsetComplex.obj G i) (fun w =>
          (FinsetComplex.mapObj (α w) i).hom) =
      DirectSum.toModule B W (G.obj S.1) (fun w => ((α w).app S.1).hom) ∘ₗ
        DirectSum.lmap fun w =>
          (Pi.π (fun S : FinsetComplex.Simplex ι i => (L w).obj S.1) S).hom :=
    DirectSum.linearMap_ext _ fun w => LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, DirectSum.lmap_lof, DirectSum.toModule_lof]
      exact π_mapObj (α w) x S
  refine ⟨(injective_iff_map_eq_zero _).2 fun d hd => DFinsupp.ext fun w => ext_obj fun S => ?_,
    fun x => ?_⟩
  · have h1 := LinearMap.congr_fun (hπ S) d
    rw [LinearMap.comp_apply, hd, map_zero] at h1
    have h2 := (h S).1 (h1.symm.trans (map_zero _).symm)
    exact (DFunLike.congr_fun h2 w).trans (map_zero _).symm
  · choose y hy using fun S : FinsetComplex.Simplex ι i =>
      (h S).2 (Pi.π (fun S : FinsetComplex.Simplex ι i => G.obj S.1) S x)
    choose z hz using fun w => exists_obj (G := L w) (n := i) fun S => y S w
    let s : Finset W := Finset.univ.biUnion fun S => (y S).support
    refine ⟨∑ w ∈ s, .lof B W _ w (z w), ext_obj fun S => (LinearMap.congr_fun (hπ S) _).trans ?_⟩
    rw [← hy, LinearMap.comp_apply]
    congr 1
    rw [map_sum, ← DirectSum.sum_support_of (y S)]
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_)
      (Finset.sum_subset (Finset.subset_biUnion_of_mem _ (Finset.mem_univ S)) fun w _ hw => ?_).symm
    · rw [DirectSum.lmap_lof, DirectSum.lof_eq_of]
      exact congrArg _ (hz w S)
    · rw [DFinsupp.notMem_support_iff.1 hw, map_zero]

variable [LinearOrder ι]

/-- **The homology of the Čech complex of a direct sum.** -/
theorem bijective_toModule_homologyMap (h : ∀ S : Finset ι, S.Nonempty →
    Function.Bijective (DirectSum.toModule B W (G.obj S) fun w => ((α w).app S).hom)) (i : ℕ) :
    Function.Bijective (DirectSum.toModule B W ((FinsetComplex.complex G).homology i) fun w =>
      (HomologicalComplex.homologyMap (FinsetComplex.map (α w)) i).hom) :=
  HomologicalComplex.bijective_toModule_homologyMap (fun w => FinsetComplex.map (α w))
    (bijective_toModule_mapObj h) i

end GradedCech

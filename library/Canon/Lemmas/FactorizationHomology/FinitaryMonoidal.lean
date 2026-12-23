import Canon.Lemmas.FactorizationHomology.Clopen
import Canon.Lemmas.FurtherTheory.GluedHomology.DisjointUnion
import Canon.Lemmas.FurtherTheory.GluedHomology.GoodCover
import Canon.Lemmas.InfinityCat.FamilyFibres
import Canon.Lemmas.Links2.FinitaryUnion

/-!
# Finitary manifolds with disjoint union

Finite disjoint unions of finitary manifolds are finitary.  So the finitary manifolds of one
dimension are one of the classes of manifolds whose ∞-category is symmetric monoidal with disjoint
union.

## Main results

* `FactorizationHomology.isFinitaryManifold_of_disjoint_open_cover`
* `FactorizationHomology.isSymmetricMonoidal_mfldOp`
-/

universe u

open CategoryTheory Set Topology InfinityCat FurtherTheory

namespace FactorizationHomology

variable {n : ℕ}

/-- A space that is the disjoint union of finitely many open subsets, each of them a finitary
manifold, is a finitary manifold. -/
theorem isFinitaryManifold_of_disjoint_open_cover {M : Type u} [TopologicalSpace M] {ι : Type*}
    [Finite ι] (W : ι → Set M) (ho : ∀ i, IsOpen (W i)) (hd : Pairwise (Function.onFun Disjoint W))
    (hc : ⋃ i, W i = univ) (h : ∀ i, IsFinitaryManifold n (W i)) : IsFinitaryManifold n M :=
  have hW : IsHomeomorph fun x : Σ i, W i => x.2.1 :=
    ⟨continuous_sigma fun _ => continuous_subtype_val,
      isOpenMap_sigma.2 fun i => (ho i).isOpenMap_subtype_val,
      Subtype.val_injective.comp (sigmaToiUnion_injective W hd),
      fun x => (mem_iUnion.1 (hc ▸ mem_univ x)).elim fun i hi => ⟨⟨i, x, hi⟩, rfl⟩⟩
  (Published2.FinitaryUnion.sigma h).of_isOpenEmbedding hW.homeomorph.symm.isOpenEmbedding
    hW.homeomorph.symm.isClosedEmbedding.isClosed_range

/-- The ∞-category of finitary manifolds, with disjoint union, is symmetric monoidal. -/
theorem isSymmetricMonoidal_mfldOp (n : ℕ) : IsSymmetricMonoidal (MfldOp.proj.{u} n) := by
  let P : GluedHomology.ManifoldClass.{u} n :=
    { Mem M _ := IsFinitaryManifold n M
      t2Space h := h.1
      exists_chart h := (GluedHomology.allManifolds_of_isFinitaryManifold _ h).2
      of_homeomorph h e :=
        h.of_isOpenEmbedding e.symm.isOpenEmbedding e.symm.isClosedEmbedding.isClosed_range
      of_disjoint_cover W := isFinitaryManifold_of_disjoint_open_cover W
      disk := GluedHomology.isFinitaryManifold_of_homeomorph_fin_prod (m := 1)
        (Homeomorph.ulift.trans (Homeomorph.uniqueProd (Fin 1) _).symm) }
  have hP : ∀ (M : Type u) [TopologicalSpace M], IsFinitaryManifold n M → P.Mem M := fun _ _ h => h
  have := GluedHomology.isIso_goodCoverIncl hP fun _ _ h => h
  exact (GluedHomology.isSymmetricMonoidal_proj P).of_isPullback
    (t := GluedHomology.goodCoverIncl hP) (IsPullback.of_horiz_isIso
      ⟨(GluedHomology.goodCoverIncl_comp_proj hP).trans (Category.comp_id _).symm⟩)

end FactorizationHomology

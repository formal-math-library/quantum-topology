/-
Pairwise disjoint intervals and pairwise disjoint open subsets of a surface with a given union.
-/
import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.FactorizationHomology.IntervalCoCartesian
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.DisjointCover
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoherentOver
import Canon.Lemmas.InfinityCat.OperadicNerveUnion

/-!
# Disjoint unions of intervals and of open subsets of a surface

The target of a coCartesian edge of families of disc-like open subsets is covered by the members
of the source, and pairwise disjoint open subsets of a surface that cover an open subset exhibit
it as their disjoint union.  These are the two facts behind the preimage map being monoidal.

## Main results

* `FactorizationHomology.IntervalOp.Fam.mem_subset_pushMem_of_isCoCartesianEdge`
* `FactorizationHomology.Surface.isDisjointUnion_homOfLE`
-/

universe u

open CategoryTheory Simplicial Opposite Set InfinityCat

noncomputable section

namespace FactorizationHomology

namespace IntervalOp.Fam

variable {J : Set ℝ}

/-- A member of the target of a coCartesian edge of families of disc-like open subsets is
contained in the union of the members of the source that are sent to it. -/
theorem mem_subset_pushMem_of_isCoCartesianEdge {X Y : Fam.{u} J} (f : X ⟶ Y)
    (he : IsCoCartesianEdge (IntervalOp.proj.{u} J) (ComposableArrows.mk₁ f)) (j : Fin Y.card) :
    Y.mem j ⊆ pushMem X f.down.1 j := by
  let S₀ : (nerve (Fam.{u} J)) _⦋2⦌ := ComposableArrows.mk₂ f (𝟙 Y)
  obtain ⟨σ, h₂, h₁, hτ⟩ := he.exists_two_simplex
    (ComposableArrows.mk₁ (toPush X f.down.1 f.down.2.1)) (ComposableArrows.ext₀ rfl)
    ((IntervalOp.proj.{u} J).app _ S₀)
    ((SSet.δ_naturality_apply (IntervalOp.proj.{u} J) (2 : Fin 3) S₀).symm.trans
      (congrArg (fun z => (IntervalOp.proj.{u} J).app _ z) (nerve.δ₂_mk₂_eq f (𝟙 Y))))
    ((SSet.δ_naturality_apply (IntervalOp.proj.{u} J) (1 : Fin 3) S₀).symm.trans
      ((congrArg (fun z => (IntervalOp.proj.{u} J).app _ z) (nerve.δ₁_mk₂_eq f (𝟙 Y))).trans
        (by rw [Category.comp_id]
            exact ComposableArrows.ext₁ rfl rfl
              ((Category.id_comp _).trans (Category.comp_id _)).symm)))
  obtain ⟨A, B, C, g₁, g₂, rfl⟩ : ∃ (A B C : Fam.{u} J) (g₁ : A ⟶ B) (g₂ : B ⟶ C),
      σ = ComposableArrows.mk₂ g₁ g₂ := ComposableArrows.mk₂_surjective σ
  obtain rfl : A = X := congrArg (fun z : ComposableArrows (Fam.{u} J) 1 => z.obj 0) h₁
  obtain rfl : B = Y := congrArg (fun z : ComposableArrows (Fam.{u} J) 1 => z.obj 1) h₂
  obtain rfl : C = push A f.down.1 f.down.2.1 :=
    congrArg (fun z : ComposableArrows (Fam.{u} J) 1 => z.obj 1) h₁
  have hg : (Fam.index J).map g₂ = 𝟙 _ :=
    CoherentNerve.hom_eq_of_sigma_mk_eq (congrArg (fun z : ComposableArrows FinPtd.{u + 1} 2 =>
      (⟨z.obj 1, z.obj 2, z.map' 1 2⟩ : Σ a b : FinPtd.{u + 1}, a ⟶ b)) hτ)
  exact g₂.down.2.2 j j (congrFun hg j)

end IntervalOp.Fam

namespace Surface

variable {s : Bool}

/-- Pairwise disjoint open subsets that cover an open subset `W` of a surface exhibit `W` as
their disjoint union. -/
theorem isDisjointUnion_homOfLE (M : Surface.{u} s) {ι : Type} [Finite ι]
    (U : ι → TopologicalSpace.Opens M) (W : TopologicalSpace.Opens M) (h : ∀ i, U i ≤ W)
    (hd : Pairwise fun i j => Disjoint (U i : Set M) (U j)) (hc : (W : Set M) ⊆ ⋃ i, U i) :
    IsDisjointUnion (Surface.forget.{u} s) (fun i => M.restrict (U i)) (M.restrict W)
      fun i => M.homOfLE (h i) := by
  have hrange : ∀ i, range ((Surface.forget s).map (M.homOfLE (h i))) =
      Subtype.val ⁻¹' (U i : Set M) := fun i => by
    rw [Surface.range_forget_map]
    ext x
    refine ⟨?_, fun hx => ⟨⟨x.1, hx⟩, Subtype.ext ?_⟩⟩
    · rintro ⟨y, rfl⟩
      refine Eq.mpr (congrArg (fun z : W => z.1 ∈ (U i : Set M))
        (toContinuousMap_homOfLE M (h i) y)) ?_
      exact y.2
    · exact congrArg Subtype.val (toContinuousMap_homOfLE M (h i) ⟨x.1, hx⟩)
  have hdisj : Pairwise fun i j => Disjoint (range ((Surface.forget s).map (M.homOfLE (h i))))
      (range ((Surface.forget s).map (M.homOfLE (h j)))) := fun i j hij => by
    simp only [hrange]
    exact (hd hij).preimage _
  have hcover : ⋃ i, range ((Surface.forget s).map (M.homOfLE (h i))) = univ := by
    simp only [hrange]
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hc x.2)
    exact mem_iUnion.2 ⟨i, hi⟩
  exact isDisjointUnion_of_cover _ hdisj hcover

end Surface

end FactorizationHomology

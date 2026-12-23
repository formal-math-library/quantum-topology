import Canon.Lemmas.ComparisonTheorems.RelativeTensor.BarConstruction
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.EndsFamilies
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.IntervalUnions

/-!
# The values on the disc-like sets with both ends are the terms of the bar construction

Let `T` be a symmetric monoidal functor on the families of disc-like open subsets of `[-1, 1]`, and
let the algebra `E` over `AssocRL` agree with it on the intervals.  Let `S` be the two-sided bar
construction of `E`.  On the disc-like sets that contain both ends, `T` is naturally equivalent to
`S` after the count of gaps.

Both are pushed forward, along the same maps of pointed finite sets, from equivalent families: the
values on the components of a set, and the terms `(M, A, …, A, N)` before they are tensored.

## Main results

* `ComparisonTheorems.IntervalModules.areNaturallyEquivalentOver_bar`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Set
open InfinityCat FactorizationHomology FactorizationHomology.Bridge ComparisonTheorems.IntervalAlgebra

namespace ComparisonTheorems.IntervalModules

/-- A disc-like set with both ends is the complement of its gaps. -/
theorem outside_data (U : EndsDisc.{u}) : (EndsDisc.data U).outside = U.obj.down.1 :=
  congrArg (fun W : EndsDisc.{u} => W.obj.down.1) (GapData.toDisc_data U)

/-- The morphism from the family of the components of a disc-like set with both ends to the set. -/
noncomputable def endsMerge : endsFamilies.{u} ⋙ IntervalFam.toFam _ ⟶
    IntervalOp.Disc.containsEnds.ι ⋙ IntervalOp.Disc.single (Icc (-1 : ℝ) 1) where
  app U := IntervalOp.Fam.homMk (fun _ => some (0 : Fin 1))
    ⟨fun _ _ _ _ _ hne => Set.disjoint_left.2 fun _ hx hx' => hne.lt_or_gt.elim
        (fun h => (GapData.lt_of_mem_piece h hx hx').false)
        (fun h => (GapData.lt_of_mem_piece h hx' hx).false),
      fun _ _ _ _ hx => (outside_data U).subset (GapData.mem_outside_of_mem_piece hx)⟩
  naturality _ _ _ := IntervalOp.Fam.hom_ext rfl

/-- A disc-like set with both ends is the disjoint union of its components. -/
theorem isCoCartesianEdge_endsMerge (U : EndsDisc.{u}) :
    IsCoCartesianEdge (IntervalOp.{u} (Icc (-1 : ℝ) 1)).2
      (ComposableArrows.mk₁ (endsMerge.app U)) := by
  refine IntervalOp.Fam.isCoCartesianEdge_of_mem_eq _ fun j => subset_antisymm (fun x hx => ?_)
    (iUnion₂_subset fun a ha => (endsMerge.app U).down.2.2 a j ha)
  obtain ⟨i, hi⟩ := mem_iUnion.1
    (((outside_data U).symm.trans (EndsDisc.data U).iUnion_piece).subset hx)
  exact mem_iUnion₂.2 ⟨i, congrArg some (Subsingleton.elim (α := Fin 1) _ _), hi⟩

/-- No component of a disc-like set with both ends is discarded. -/
theorem component_endsMerge_index (k : (nerve EndsDisc.{u}) _⦋0⦌) : ∃ n,
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫
      nerveHomotopy endsMerge ≫ (IntervalOp.{u} (Icc (-1 : ℝ) 1)).2) = (NFin.fold n).edge := by
  obtain ⟨U, rfl⟩ := nerveEquiv.symm.surjective k
  refine ⟨(EndsDisc.data U).deg + 2, (congrArg ((IntervalOp.{u} (Icc (-1 : ℝ) 1)).2.app (op ⦋1⦌))
    (component_nerveHomotopy endsMerge U)).trans ?_⟩
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **The values on the disc-like sets with both ends are the terms of the bar construction.**  Let
the algebra `E` over `AssocRL` agree with `T` on the intervals, and let `S` be its two-sided bar
construction.  Then `T` is, on the disc-like sets with both ends, naturally equivalent to `S` after
the count of gaps. -/
theorem areNaturallyEquivalentOver_bar {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    {T : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V}
    (hT : IsSymMonFunctor (IntervalOp (Icc (-1 : ℝ) 1)).2 q T) {E : assocRL.{u + 1}.1 ⟶ V}
    (hET : AreNaturallyEquivalentOver q (nerveMap (IntervalFam.toOperators (Icc (-1) 1)) ≫ E)
      (IntervalFam.discs (Icc (-1) 1) ≫ T))
    {S : nerve (AsSmall.{u + 1} SimplexCategoryᵒᵖ) ⟶ (underlying q : SSet.{u + 1})}
    (hS : IsBarConstruction q E S) :
    AreNaturallyEquivalentOver q (nerveMap BothEnds.ι ≫
        nerveMap (IntervalOp.Disc.single (Icc (-1 : ℝ) 1)) ≫ T)
      (gaps ≫ S ≫ (underlying q).ι) := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  obtain ⟨hq, hE, G, h₀, h₁, hG⟩ := hS
  have hq := hq.isCoCartesianFibration
  have e₀ : ι₀ ≫ gaps.{u} ▷ Δ[1] ≫ G =
      endsMap ≫ nerveMap (IntervalFam.toOperators (Icc (-1) 1)) ≫ E := by
    rw [ι₀_comp_assoc, h₀, ← Category.assoc, ← endsMap_toOperators]
    rfl
  have e₁ : ι₁ ≫ gaps.{u} ▷ Δ[1] ≫ G = gaps ≫ S ≫ (underlying q).ι := by
    rw [ι₁_comp_assoc, h₁]
  have e₀' : ι₀ ≫ nerveHomotopy endsMerge ≫ T = endsMap ≫ IntervalFam.discs (Icc (-1) 1) ≫ T :=
    (ι₀_nerveHomotopy_assoc endsMerge T).trans rfl
  have e₁' : ι₁ ≫ nerveHomotopy endsMerge ≫ T = nerveMap BothEnds.ι ≫
      nerveMap (IntervalOp.Disc.single (Icc (-1 : ℝ) 1)) ≫ T :=
    (ι₁_nerveHomotopy_assoc endsMerge T).trans rfl
  rw [← e₁, ← e₁']
  refine hq.areNaturallyEquivalentOver_ends _ _ ?_ (fun k => ?_) (fun k => ?_) ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (nerveHomotopy endsMerge ≫ ·) hT.1).trans
      (foldHomotopy_ext ?_ ?_ component_endsMerge_index fun k => ?_))
    · exact (ι₀_nerveHomotopy_assoc endsMerge _).trans ((congrArg (· ≫ q) e₀).trans
        (congrArg (fun F => endsMap ≫ nerveMap (IntervalFam.toOperators (Icc (-1) 1)) ≫ F)
          hE.1)).symm
    · rw [Category.assoc, ι₁_comp_assoc, reassoc_of% h₁, fibre_ι_comp, comp_const, comp_const]
      exact ι₁_nerveHomotopy_assoc endsMerge _
    · rw [Category.assoc, HoCat.component_whiskerRight]
      exact (hG _).2
  · obtain ⟨U, rfl⟩ := nerveEquiv.symm.surjective k
    exact (congrArg (IsCoCartesianEdge q) (congrArg (T.app _)
      (component_nerveHomotopy endsMerge U))).mpr (hT.2 _ (isCoCartesianEdge_endsMerge U))
  · rw [HoCat.component_whiskerRight]
    exact (hG _).1
  · rw [e₀, e₀']
    exact CatTransfer.areNaturallyEquivalentOver_symm hq
      (CatTransfer.areNaturallyEquivalentOver_comp_left endsMap hET)

end ComparisonTheorems.IntervalModules

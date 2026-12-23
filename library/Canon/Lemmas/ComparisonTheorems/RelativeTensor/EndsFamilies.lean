import Canon.FactorizationHomology.IntervalAlgebra.ModulePairs
import Canon.Lemmas.FactorizationHomology.AssocRL.EndIntervals
import Canon.Lemmas.FactorizationHomology.AssocRL.FullyFaithful
import Canon.Lemmas.FactorizationHomology.GapConfiguration
import Canon.FurtherNotions.IntervalBar

/-!
# The components of a disc-like set with both ends

A disc-like open subset of `[-1, 1]` that contains both end points is the disjoint union of the
intervals between its gaps.  In increasing order their colours are those of the families
`(M, A, …, A, N)` in the two-sided bar construction, at the ordered set of the gaps.

## Main definitions and results

* `ComparisonTheorems.IntervalModules.endsFamilies`: the functor that sends a set to the family of its
  components.
* `ComparisonTheorems.IntervalModules.endsMap_toOperators`: the colours of these families.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Set
open InfinityCat FactorizationHomology FactorizationHomology.Bridge ComparisonTheorems.IntervalAlgebra

namespace ComparisonTheorems.IntervalModules

/-- An element lies below the inverse image of a cut if and only if its image lies below the cut. -/
theorem castSucc_lt_map'_iff {m n : ℕ} (f : Fin (n + 1) →o Fin (m + 1)) (x : Fin (m + 2))
    (j : Fin (n + 1)) : j.castSucc < SimplexCategory.II.map' f x ↔ (f j).castSucc < x := by
  rw [← not_le, ← not_le, not_iff_not]
  refine ⟨fun h => ?_, fun h =>
    Finset.min'_le _ _ ((SimplexCategory.II.castSucc_mem_finset_iff f x j).2 h)⟩
  obtain ⟨y, hy⟩ | hy := Fin.eq_castSucc_or_eq_last (SimplexCategory.II.map' f x)
  · rw [hy, Fin.castSucc_le_castSucc_iff] at h
    exact ((SimplexCategory.II.map'_eq_castSucc_iff f x y).1 hy).1.trans
      (Fin.castSucc_le_castSucc_iff.2 (f.monotone h))
  · exact absurd (Fin.last_le_iff.1 (hy ▸ h)) j.castSucc_ne_last

/-- The gaps are in increasing order. -/
theorem monotone_stop (X : GapData) : Monotone X.stop := fun i j h => by
  rcases h.eq_or_lt with rfl | h
  exacts [le_rfl, (X.separated h).le.trans (X.start_le_stop j)]

/-- The points of the component `i` lie above the gaps `0, …, i - 1` and no others. -/
theorem stop_lt_iff_of_mem_piece {X : GapData} {i : Fin (X.deg + 2)} {x : ℝ} (hx : x ∈ X.piece i)
    (j : Fin (X.deg + 1)) : X.stop j < x ↔ j.castSucc < i := by
  induction i using Fin.cases with
  | zero =>
    exact iff_of_false (not_lt.2 (hx.2.le.trans ((X.start_le_stop 0).trans
      (monotone_stop X (Fin.zero_le j))))) (Fin.not_lt_zero _)
  | succ k =>
    simp only [GapData.piece, Fin.cases_succ] at hx
    rw [Fin.castSucc_lt_succ_iff]
    refine ⟨fun h => le_of_not_gt fun hlt => ?_, fun h => (monotone_stop X h).trans_lt ?_⟩
    · split_ifs at hx with hk
      · exact absurd j.2 (by have := Fin.lt_def.1 hlt; omega)
      · exact lt_irrefl _ (h.trans (hx.2.trans_le ((X.start_le_stop _).trans
          (monotone_stop X (Fin.le_def.2 (Nat.succ_le_of_lt (Fin.lt_def.1 hlt)))))))
    · split_ifs at hx <;> exact hx.1

/-- The components of a configuration lie in those of a larger one, and their numbers are the
inverse images of cuts. -/
theorem piece_subset_piece {X Y : GapData} (h : X ≤ Y) (i : Fin (X.deg + 2)) :
    X.piece i ⊆ Y.piece (SimplexCategory.II.map' (GapData.index h) i) := by
  intro x hx
  have hx' := GapData.mem_outside_of_mem_piece hx
  obtain ⟨k, hk⟩ := mem_iUnion.1 (Y.iUnion_piece ▸ GapData.outside_mono h hx')
  have key (j : Fin (Y.deg + 1)) : j.castSucc < k ↔
      j.castSucc < SimplexCategory.II.map' (GapData.index h) i := by
    obtain ⟨hj₁, hj₂⟩ := GapData.index_spec h j
    rw [castSucc_lt_map'_iff, ← stop_lt_iff_of_mem_piece hx, ← stop_lt_iff_of_mem_piece hk]
    refine ⟨fun hlt => (hx'.2 (GapData.index h j)).resolve_left fun hlt' => ?_,
      fun hlt => hj₂.trans_lt hlt⟩
    exact lt_irrefl _ (((hlt'.trans_le hj₁).trans_le (Y.start_le_stop j)).trans hlt)
  have le_of {a b : Fin (Y.deg + 2)} (hab : ∀ j : Fin (Y.deg + 1), j.castSucc < a →
      j.castSucc < b) : a ≤ b := le_of_not_gt fun hlt => by
    have hb := Fin.castSucc_castPred b (hlt.trans_le (Fin.le_last a)).ne
    exact lt_irrefl _ ((hab _ (hb.trans_lt hlt)).trans_eq hb.symm)
  exact le_antisymm (le_of fun j => (key j).1) (le_of fun j => (key j).2) ▸ hk

/-- The colours of the components are those of the two-sided bar construction. -/
theorem colour_piece (X : GapData) (i : Fin (X.deg + 2)) :
    IntervalFam.colour (Icc (-1) 1) (X.piece i) = barColour i := by
  rw [barColour]
  split_ifs with hi hi'
  · subst hi
    exact colour_eq_L_iff.2 ⟨-1, ⟨le_rfl, X.neg_one_lt 0⟩, isLeast_Icc (by norm_num)⟩
  · subst hi'
    refine (colour_eq_R_iff (X.isBasic_piece _)).2 ⟨1, ?_, isGreatest_Icc (by norm_num)⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (X.iUnion_piece.subset
      (show (1 : ℝ) ∈ X.outside from ⟨by norm_num, fun j => .inr (X.stop_lt_one j)⟩))
    obtain ⟨j, rfl⟩ | rfl := k.eq_castSucc_or_eq_last
    · exact absurd ((stop_lt_iff_of_mem_piece hk j).1 (X.stop_lt_one j)) (lt_irrefl _)
    · exact hk
  · rcases colour_cases (IntervalFam.colour (Icc (-1) 1) (X.piece i)) with h | h | h
    · exact h
    · obtain ⟨x, hx, hx'⟩ := colour_eq_L_iff.1 h
      obtain rfl : x = -1 := hx'.unique (isLeast_Icc (by norm_num))
      exact absurd ((stop_lt_iff_of_mem_piece hx 0).2 (Fin.pos_iff_ne_zero.2 hi))
        ((X.neg_one_lt 0).le.trans (X.start_le_stop 0)).not_gt
    · obtain ⟨x, hx, hx'⟩ := (colour_eq_R_iff (X.isBasic_piece _)).1 h
      obtain rfl : x = 1 := hx'.unique (isGreatest_Icc (by norm_num))
      obtain ⟨j, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
      · exact absurd ((stop_lt_iff_of_mem_piece hx j).1 (X.stop_lt_one j)) (lt_irrefl _)
      · exact absurd rfl hi'

/-- The family of the components of a disc-like set with both ends, in increasing order. -/
noncomputable def endsFamily (U : EndsDisc.{u}) : IntervalFam.{u} (Icc (-1) 1) :=
  .up ⟨(EndsDisc.data U).deg + 2, fun i =>
    ⟨(EndsDisc.data U).piece i, (EndsDisc.data U).isBasic_piece i⟩⟩

/-- The morphism of families of components given by an inclusion. -/
noncomputable def endsFamilyMap {U U' : EndsDisc.{u}} (a : U ⟶ U') : endsFamily U ⟶ endsFamily U' :=
  have e (W : EndsDisc.{u}) : (endsFamily W).colours.colour = barColour :=
    funext (colour_piece (EndsDisc.data W))
  have h := EndsDisc.data_mono a.hom.down.down
  ⟨⟨_, fun j => by
      rw [e, e]
      exact isHom_bar.{u} (IntervalOp.gapMap a.hom.down.down) j⟩, fun i j hj => by
      obtain rfl := Option.some.inj hj
      exact EndsDisc.index_data a.hom.down.down h ▸ piece_subset_piece h i,
    fun _ => (pairwise_sortedFibre _ _).imp fun h _ hx _ hx' => GapData.lt_of_mem_piece h hx hx'⟩

/-- The functor that sends a disc-like set with both ends to the family of its components. -/
noncomputable def endsFamilies : EndsDisc.{u} ⥤ IntervalFam.{u} (Icc (-1) 1) where
  obj := endsFamily
  map := endsFamilyMap
  map_id U := toFam_map_injective (IntervalOp.Fam.hom_ext (funext fun i => congrArg some
    ((congrArg (SimplexCategory.II.map' · i) (IntervalOp.gapMap_id U)).trans
      (SimplexCategory.II.map'_id i))))
  map_comp a b := toFam_map_injective (IntervalOp.Fam.hom_ext (funext fun i => congrArg some
    ((congrArg (SimplexCategory.II.map' · i)
      (IntervalOp.gapMap_comp a.hom.down.down b.hom.down.down)).trans
        (SimplexCategory.II.map'_map' (IntervalOp.gapMap b.hom.down.down)
          (IntervalOp.gapMap a.hom.down.down) i).symm)))

/-- The map of nerves given by the families of components. -/
noncomputable def endsMap : nerve EndsDisc.{u} ⟶ nerve (IntervalFam.{u} (Icc (-1) 1)) where
  app _ := ↾fun X => (endsFamilies.mapComposableArrows _).obj X

/-- Morphisms of the category of operators with the same maps and the same orders are equal, also
between equal colourings. -/
theorem heq_hom {m n : ℕ} {σ σ' : Fin m → AssocRL.Colour} {τ τ' : Fin n → AssocRL.Colour}
    (hσ : σ = σ') (hτ : τ = τ') {f : AssocRL.Operators.of.{u} σ ⟶ .of τ}
    {g : AssocRL.Operators.of.{u} σ' ⟶ .of τ'} (h : f.1 = g.1) : HEq f g := by
  subst hσ hτ
  exact heq_of_eq (Subtype.ext h)

/-- **The colours of the components**, in their order, are the families of the two-sided bar
construction after the count of gaps. -/
theorem endsMap_toOperators :
    endsMap.{u} ≫ nerveMap (IntervalFam.toOperators (Icc (-1) 1)) = gaps ≫ barFamilies := by
  ext d X
  exact CategoryTheory.Functor.hext (fun k => congrArg AssocRL.Operators.of
    (funext (colour_piece (EndsDisc.data (X.obj k)))))
    fun k l f => heq_hom (funext (colour_piece _)) (funext (colour_piece _)) rfl

end ComparisonTheorems.IntervalModules

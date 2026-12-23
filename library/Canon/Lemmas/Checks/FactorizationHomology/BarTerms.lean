import Canon.FactorizationHomology.IntervalAlgebra
import Canon.Lemmas.FactorizationHomology.IntervalCoCartesian
import Canon.Lemmas.InfinityCat.BaseChange

/-!
# The terms of the bar construction of a relative tensor product

The relative tensor product of a pair of modules on `[-1, 1]` is the colimit of a simplicial
object.  Its terms and its maps are the values of the pair on the disc-like open subsets with both
end points and on their inclusions, read through the count of gaps.  The value on a disjoint union
of intervals is the tensor product of the values on the intervals.

## Main results

* `Checks.BarTerms.exists_simplicialObject`: the simplicial object, with its terms and maps.
* `Checks.BarTerms.exists_tensor`: the value on a disjoint union is a tensor product.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat FactorizationHomology
open FactorizationHomology.IntervalOp

namespace Checks.BarTerms

/-- The relative tensor product is the colimit of a simplicial object `S` whose pullback along the
count of gaps is the functor of the values of the pair: on the sets with `p + 1` gaps the pair has
the value of `S` at `[p]`, and on an inclusion the value of `S` at the map of gaps. -/
theorem exists_simplicialObject {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    {B : (IntervalOp.{u} Set.univ).1 ⟶ V} {T : (IntervalOp.{u} (Set.Icc (-1 : ℝ) 1)).1 ⟶ V}
    {c : nerve (Disc.{u} (Set.Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ V}
    (h : IsRelativeTensorProduct q B T c) :
    ∃ (S : NDelta.{u + 1} 1 ⟶ (underlying q : SSet.{u + 1}))
      (values : nerve Disc.containsEnds.{u}.FullSubcategory ⟶ (underlying q : SSet.{u + 1}))
      (bar : NDelta.{u + 1} 1 ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1}))
      (y : (underlying q : SSet.{u + 1}) _⦋0⦌),
      IsColimitCocone bar y ∧ ι₀ ≫ bar = S ∧
        values ≫ (underlying q).ι =
          nerveMap Disc.containsEnds.ι ≫ nerveMap (Disc.single (Set.Icc (-1 : ℝ) 1)) ≫ T ∧
        AreNaturallyEquivalent values (Disc.gapsMap ≫ S) := by
  obtain ⟨-, h₀, g, x, hg, -, bar, y, hbar, hn⟩ := h
  refine ⟨ι₀ ≫ bar, nerveMap Disc.containsEnds.ι ≫ ι₀ ≫ g, bar, y, hbar, rfl, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, hg, h₀]
  · have := hn.comp_left ι₀
    rwa [ι₀_comp_assoc, ι₀_comp_assoc] at this

/-- The value of an algebra on a finite disjoint union of disc-like open subsets is the tensor
product of the values on the members: there are an object over `⟨k⟩` with the values on the members
as its components, along coCartesian edges over the maps `ρ^i`, and a coCartesian edge from it, over
the map that sends all `k` points to one, to the value on the union. -/
theorem exists_tensor {J : Set ℝ} {V : SSet.{1}} {q : V ⟶ NFin.{1}} {T : (IntervalOp.{0} J).1 ⟶ V}
    (hT : IsAlgebra J q T) {k : ℕ} (I : Fin k → {U : Set ℝ // IsDiscLike J U})
    (hI : Pairwise (Function.onFun Disjoint fun i => (I i).1)) (hU : IsDiscLike J (⋃ i, (I i).1)) :
    ∃ (x : V _⦋0⦌) (f : Edge x (T.app _ (pt hU))),
      (IsCoCartesianEdge q f.edge ∧ q.app _ f.edge = (NFin.fold k).edge) ∧
        ∀ i, ∃ r : Edge x (T.app _ (pt (I i).2)),
          IsCoCartesianEdge q r.edge ∧ q.app _ r.edge = (NFin.rho k i).edge := by
  have key : ∀ {X Y : Fam.{0} J} (g : X ⟶ Y),
      (∀ j, Y.mem j = ⋃ i, ⋃ (_ : g.down.1 i = some j), X.mem i) →
        IsCoCartesianEdge q ((nerve.edgeMk g).map T).edge ∧
          q.app _ ((nerve.edgeMk g).map T).edge =
            (nerve.edgeMk ((Fam.index J).map g)).edge := fun g hg => by
    refine ⟨hT.2.1.2 _ ((Fam.isCoCartesianEdge_mk₁_iff g).2 hg), ?_⟩
    have h := congrArg (fun φ : (IntervalOp.{0} J).1 ⟶ NFin.{1} => φ.app _ (nerve.edgeMk g).edge)
      hT.2.1.1
    exact h.trans (nerveMap_app_mk₁ (Fam.index J) g)
  refine ⟨T.app _ (nerveEquiv.symm (Fam.of I)), (nerve.edgeMk (Fam.homMk (X := Fam.of I)
    (Y := Fam.single hU) (fun _ => some 0) ⟨fun i i' _ _ _ hne => hI hne,
      fun i _ _ => Set.subset_iUnion (fun i => (I i).1) i⟩)).map T, key _ fun j => ?_, fun i => ?_⟩
  · exact Set.iUnion_congr fun i =>
      (iSup_pos (f := fun _ => (I i).1) (congrArg some (Subsingleton.elim 0 j))).symm
  · refine ⟨(nerve.edgeMk (Fam.homMk (X := Fam.of I) (Y := Fam.single (I i).2)
      (fun i' => if i' = i then some 0 else none) ⟨fun i₁ i₂ j h₁ h₂ hne => ?_,
        fun i' j h => ?_⟩)).map T, key _ fun j => ?_⟩
    · exact absurd ((Option.ite_none_right_eq_some.1 h₁).1.trans
        (Option.ite_none_right_eq_some.1 h₂).1.symm) hne
    · rw [(Option.ite_none_right_eq_some.1 h).1]
    · refine subset_antisymm (Set.subset_iUnion₂_of_subset i ?_ subset_rfl)
        (Set.iUnion₂_subset fun i' h => ?_)
      · exact (if_pos rfl).trans (congrArg some (Subsingleton.elim 0 j))
      · rw [(Option.ite_none_right_eq_some.1 h).1]

end Checks.BarTerms

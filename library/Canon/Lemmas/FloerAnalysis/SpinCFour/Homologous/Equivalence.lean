/-
Being homologous is an equivalence relation.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Algebra
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.Curves

/-!
# Being homologous is an equivalence relation

On a compact four-manifold being homologous is an equivalence relation of pairs `(J, P)`, so two
pairs have the same `Spin^c` structure exactly if they are homologous.

## Main results

* `FloerAnalysis.AlmostComplexPair.equivalence_homologous`: the equivalence relation.
* `FloerAnalysis.AlmostComplexPair.spinC_eq_iff`: pairs with the same `Spin^c` structure.
-/

open Set
open scoped Manifold ContDiff

namespace FloerAnalysis.AlmostComplexPair

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] [CompactSpace X] [T2Space X] {oX : Manifold.Orientation (𝓡∂ 4) X}
  {S S' S'' : AlmostComplexPair oX}

/-- Every pair is homologous to itself: its points lie on a one-manifold. -/
theorem Homologous.refl (S : AlmostComplexPair oX) : S.Homologous S := by
  obtain ⟨C, -, hC, hPC, -⟩ := exists_joinedOff_one_of_punctures oX isOpen_univ
    (subset_univ (S.punctures : Set X)) S.isInterior (w := fun _ => 1) continuousOn_const
    (fun _ _ => one_ne_zero) isCompact_empty (empty_subset _) fun _ _ => rfl
  exact ⟨C, fun _ => S.J, hC, union_subset hPC hPC,
    S.isAlmostComplex.mono (compl_subset_compl.2 hPC), fun _ _ => ⟨rfl, rfl⟩⟩

/-- **Being homologous is transitive.** -/
theorem Homologous.trans (h : S.Homologous S') (h' : S'.Homologous S'') : S.Homologous S'' := by
  obtain ⟨C, H, hC, hPC, hH, hH01⟩ := h
  obtain ⟨C', H', hC', hPC', hH', hH01'⟩ := h'
  have hl : (C ∪ C')ᶜ ⊆ Cᶜ := compl_subset_compl.2 subset_union_left
  have hr : (C ∪ C')ᶜ ⊆ C'ᶜ := compl_subset_compl.2 subset_union_right
  obtain ⟨G, hG, hG01⟩ := (hH.mono hl).exists_trans (hH'.mono hr) fun x hx =>
    (hH01 x (hl hx)).2.trans (hH01' x (hr hx)).1.symm
  exact homologous_of_liesOnSmoothCurves (hC.isCompact.isClosed.union hC'.isCompact.isClosed)
    (hC.liesOnSmoothCurves.union hC'.liesOnSmoothCurves)
    (union_subset_union (subset_union_left.trans hPC) (subset_union_right.trans hPC')) hG
    fun x hx => ⟨(hG01 x hx).1.trans (hH01 x (hl hx)).1, (hG01 x hx).2.trans (hH01' x (hr hx)).2⟩

/-- **Being homologous is an equivalence relation.** -/
theorem equivalence_homologous :
    Equivalence (Homologous : AlmostComplexPair oX → AlmostComplexPair oX → Prop) :=
  ⟨.refl, .symm, .trans⟩

/-- **Pairs with the same `Spin^c` structure** are the homologous ones. -/
theorem spinC_eq_iff : (S.spinC : SpinCStructure oX) = S'.spinC ↔ S.Homologous S' :=
  equivalence_homologous.quot_mk_eq_iff S S'

end FloerAnalysis.AlmostComplexPair

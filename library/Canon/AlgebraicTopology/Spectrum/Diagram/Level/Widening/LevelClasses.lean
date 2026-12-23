import Canon.AlgebraicTopology.Spectrum.Diagram.Level

universe u

namespace LevelClassesWidening

open CategoryTheory HomotopicalAlgebra.DiagramSpace

/-- At the one level `𝟭 TopCat` and the Sierpiński space `Prop`: the map `Prop → ∗` is a level
fibration, the identity of `Prop` is a level equivalence and a level acyclic fibration, and the
level `Prop` is not weak Hausdorff, so MMSS's standing assumption (levels in `T`) fails of it.
The fibration is a map that is not an isomorphism; the two other facts are at the identity, a
degenerate map on the non-weak-Hausdorff level. -/
theorem sierpinski_level_classes :
    levelFibrations (fun _ : PUnit.{1} => 𝟭 TopCat.{0})
        (TopCat.ofHom (ContinuousMap.const Prop ()) : TopCat.of Prop ⟶ TopCat.of Unit) ∧
      levelEquivalences (fun _ : PUnit.{1} => 𝟭 TopCat.{0}) (𝟙 (TopCat.of Prop)) ∧
      levelAcyclicFibrations (fun _ : PUnit.{1} => 𝟭 TopCat.{0}) (𝟙 (TopCat.of Prop)) ∧
      ¬ WeakHausdorffSpace.{u} ((𝟭 TopCat.{0}).obj (TopCat.of Prop)) := by
  have hw : TopCat.weakHomotopyEquivalences (𝟙 (TopCat.of Prop)) := by
    refine ⟨⟨fun a b hab => ?_, fun a => ⟨a, ?_⟩⟩,
      fun n x => ⟨fun a b hab => ?_, fun a => ⟨a, ?_⟩⟩⟩
    · induction a
      induction b
      exact hab
    · induction a
      rfl
    · revert hab
      exact Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin n) x)
        (s₂ := GenLoop.Homotopic.setoid (Fin n) x) a b fun _ _ h => h
    · exact Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) x) a fun _ => rfl
  have hs : TopCat.IsSerreFibration (𝟙 (TopCat.of Prop)) :=
    fun _ _ H hH => ⟨H, fun c => hH c, rfl⟩
  have hnot : ¬ WeakHausdorffSpace.{u} Prop := by
    intro h
    have hc : IsClosed ({True} : Set Prop) := by
      have hr := h.isClosed_range (CompHaus.of PUnit.{u + 1}) (ContinuousMap.const _ True)
      convert hr using 1
      ext y
      exact ⟨fun hy => ⟨PUnit.unit, (Set.mem_singleton_iff.1 hy).symm⟩,
        fun ⟨_, hy⟩ => Set.mem_singleton_iff.2 hy.symm⟩
    have hmem : ({True}ᶜ : Set Prop) ∈ nhds False :=
      hc.isOpen_compl.mem_nhds fun hF => false_ne_true (Set.mem_singleton_iff.1 hF)
    rw [nhds_false, Filter.mem_top] at hmem
    have hT : True ∈ ({True}ᶜ : Set Prop) := by
      rw [hmem]
      exact Set.mem_univ _
    exact hT (Set.mem_singleton _)
  refine ⟨fun _ n g H _ => ⟨g.comp ContinuousMap.fst, fun _ => rfl, ?_⟩,
    fun _ => hw, (MorphismProperty.inf_iff _ _ _).2 ⟨fun _ => hw, fun _ => hs⟩, hnot⟩
  ext
  exact Subsingleton.elim (α := Unit) _ _

end LevelClassesWidening

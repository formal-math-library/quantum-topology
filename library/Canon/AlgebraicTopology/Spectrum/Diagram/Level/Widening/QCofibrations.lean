import Canon.AlgebraicTopology.Spectrum.Diagram.Level

universe u

namespace QCofibrationsWidening

open CategoryTheory HomotopicalAlgebra.DiagramSpace

/-- At the one level `𝟭 TopCat`: the inclusion `Prop → Prop ⊕ ∗` (a point added beside the
Sierpiński space, no isomorphism) is a q-cofibration, the identity of `Prop` is a level acyclic
q-cofibration, and the level `Prop` is not weak Hausdorff, so MMSS's standing assumption (levels in
`T`) fails of it. The acyclic fact is at the identity, a degenerate map on that level. -/
theorem sierpinski_qCofibrations :
    qCofibrations (fun _ : PUnit.{1} => 𝟭 TopCat.{0})
        (TopCat.ofHom ⟨Sum.inl, continuous_inl⟩ : TopCat.of Prop ⟶ TopCat.of (Prop ⊕ Unit)) ∧
      levelAcyclicQCofibrations (fun _ : PUnit.{1} => 𝟭 TopCat.{0}) (𝟙 (TopCat.of Prop)) ∧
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
  have hsurj : ∀ {A B : TopCat.{0}} (p : A ⟶ B), TopCat.weakHomotopyEquivalences p →
      TopCat.IsSerreFibration p → Function.Surjective p.hom := by
    intro A B p hwp hsp y
    obtain ⟨a, ha⟩ := hwp.1.2 (ZerothHomotopy.mk y)
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
    have ha' : ZerothHomotopy.mk (p.hom x) = ZerothHomotopy.mk y := ha
    obtain ⟨γ⟩ : Joined (p.hom x) y := Quotient.exact ha'
    obtain ⟨G, -, hG⟩ := hsp 0 (ContinuousMap.const _ x)
      (γ.toContinuousMap.comp ContinuousMap.snd) fun _ => γ.source
    exact ⟨G (fun i => i.elim0, 1),
      (congrArg (fun F => F (fun i => i.elim0, 1)) hG).trans γ.target⟩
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
  refine ⟨?_, (MorphismProperty.inf_iff _ _ _).2 ⟨fun _ => hw, ?_⟩, hnot⟩
  · intro A B p hp
    obtain ⟨hs, hwp⟩ := hp
    refine ⟨fun {t b} sq => ?_⟩
    obtain ⟨a, ha⟩ := hsurj p (hwp ()) (hs ()) (b.hom (Sum.inr ()))
    let l : TopCat.of (Prop ⊕ Unit) ⟶ A :=
      TopCat.ofHom ⟨Sum.elim t.hom (fun _ => a), t.hom.continuous.sumElim continuous_const⟩
    refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
    · ext x
      rfl
    · ext x
      rcases x with x | _
      · exact ConcreteCategory.congr_hom sq.w x
      · exact ha
  · intro A B p _
    infer_instance

end QCofibrationsWidening

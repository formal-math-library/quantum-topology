/-
Proof of the one-relator presentation by standard generators.
-/
import Canon.Export.Manifold.SurfacePresentation.Statements
import Canon.Lemmas.Export.Manifold.SurfaceRelator
import Canon.Lemmas.Surface.StandardGenerators.Basic

/-!
# The presented surface group, proved

Surface groups are Hopfian, so generators satisfying the relation present the group, and a
presentation identifies the group with the quotient of the free group.
-/

noncomputable section

universe u

open scoped Manifold ContDiff commutatorElement

namespace Export.Manifold

/-- Standard generators give an isomorphism from the one-relator group, and so do any generators
satisfying the relation.

Route: the group of a closed surface has one presentation with the product of commutators as
relator, from its model as a disc with bands. Surface groups are Hopfian: for genus at most one
they are commutative, and for greater genus
`QuantumRep.SUn.Hexagon.exists_isDiscreteFaithful_mk_comp` makes them groups of real matrices, which
are residually finite by Malcev's theorem. So any generators satisfying the relation present the
group (`Surface.IsPresentedBySurfaceRelation.of_closure_eq_top`), and
`Export.exists_mulEquiv_of_presentation`, the first isomorphism theorem for the lift of the
generators, gives the isomorphism. -/
theorem exists_mulEquiv_presentedGroup_proved {π : Type u} [Group π] {g : ℕ} (a b : Fin g → π)
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (x : S) (e : π ≃* FundamentalGroup.Concat S x)
    (hab : Surface.IsStandardGeneratorSystem o x (e ∘ a) (e ∘ b) Fin.elim0) :
    (∃ θ : PresentedGroup ({(List.ofFn fun i : Fin g =>
        ⁅(FreeGroup.of (Sum.inl i) : FreeGroup (Fin g ⊕ Fin g)),
          FreeGroup.of (Sum.inr i)⁆).prod} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃* π,
      ∀ i, θ (PresentedGroup.of (Sum.inl i)) = a i ∧ θ (PresentedGroup.of (Sum.inr i)) = b i) ∧
    ∀ c d : Fin g → π, Subgroup.closure (Set.range c ∪ Set.range d) = ⊤ →
      (List.ofFn fun i => ⁅c i, d i⁆).prod = 1 →
      ∃ θ : PresentedGroup ({(List.ofFn fun i : Fin g =>
        ⁅(FreeGroup.of (Sum.inl i) : FreeGroup (Fin g ⊕ Fin g)),
          FreeGroup.of (Sum.inr i)⁆).prod} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃* π,
        ∀ i, θ (PresentedGroup.of (Sum.inl i)) = c i ∧ θ (PresentedGroup.of (Sum.inr i)) = d i := by
  have h := hab.isPresentedBySurfaceRelation
  suffices key : ∀ c d : Fin g → π,
      Surface.IsPresentedBySurfaceRelation (e ∘ c) (e ∘ d) Fin.elim0 →
      ∃ θ : PresentedGroup ({(List.ofFn fun i : Fin g =>
        ⁅(FreeGroup.of (Sum.inl i) : FreeGroup (Fin g ⊕ Fin g)),
          FreeGroup.of (Sum.inr i)⁆).prod} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃* π,
        ∀ i, θ (PresentedGroup.of (Sum.inl i)) = c i ∧
          θ (PresentedGroup.of (Sum.inr i)) = d i by
    refine ⟨key a b h, fun c d hgen hrel => key c d (h.of_closure_eq_top ?_ ?_)⟩
    · rw [Set.range_eq_empty Fin.elim0, Set.union_empty, Set.range_comp, Set.range_comp,
        ← Set.image_union]
      exact (MonoidHom.map_closure e.toMonoidHom _).symm.trans
        (hgen ▸ Subgroup.map_top_of_surjective _ e.surjective)
    · simpa [map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement] using
        congrArg e hrel
  intro c d hcd
  obtain ⟨θ, hθ⟩ := Export.exists_mulEquiv_of_presentation hcd.1 hcd.2
  let ι : FreeGroup (Fin g ⊕ Fin g) ≃* FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin 0) :=
    FreeGroup.freeGroupCongr (Equiv.sumEmpty _ _).symm
  refine ⟨((QuotientGroup.congr _ _ ι ?_).trans θ).trans e.symm, fun i => ⟨?_, ?_⟩⟩
  · refine (Subgroup.map_normalClosure _ ι.toMonoidHom ι.surjective).trans ?_
    rw [Set.image_singleton]
    congr 2
    simp [ι, FreeGroup.freeGroupCongr, map_list_prod, List.map_ofFn, Function.comp_def,
      map_commutatorElement]
  · exact (congrArg e.symm (hθ (Sum.inl (Sum.inl i)))).trans (e.symm_apply_apply _)
  · exact (congrArg e.symm (hθ (Sum.inl (Sum.inr i)))).trans (e.symm_apply_apply _)

end Export.Manifold

end

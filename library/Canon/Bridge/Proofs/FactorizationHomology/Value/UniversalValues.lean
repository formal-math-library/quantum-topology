import Canon.Bridge.Proofs.FactorizationHomology.Extension.Choice

/-!
# Values of universal cocones

Two universal cocones at one object have equivalent vertices.  At an object of the domain of the
functor the cocone of the morphisms into it is universal, so the value of the functor there is the
value of every universal cocone.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.LinearStructure

universe w vC uC

variable {k : Type w} [CommRing k] {C : Type uC} [Category.{vC} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {hC : ContinuousComp C} {P : C → Prop}
  {F : DiskFunctor.{w, w + 1} hC P} {L : F.LinearStructure k}

/-- A universal cocone is carried to another at the same object by an equivalence. -/
theorem IsUniversal.exists_equivalence_iso {M : C}
    {D D' : Canon.PresentableLinearCategory.{w, w, w + 1} k} {G : F.PathCocone M D.carrier}
    {G' : F.PathCocone M D'.carrier} (hG : L.IsUniversal G) (hG' : L.IsUniversal G') :
    ∃ Φ : D ⟶ D', Φ.functor.IsEquivalence ∧ Nonempty (G.postcomp Φ.functor ≅ G') := by
  obtain ⟨Φ, ⟨e⟩⟩ := hG.exists_factor D' G' hG'.isLinearLeg
  obtain ⟨Ψ, ⟨e'⟩⟩ := hG'.exists_factor D G hG.isLinearLeg
  obtain ⟨θ, -, -⟩ := hG.existsUnique D (Φ ≫ Ψ) (𝟙 D)
    ((PathCocone.postcompComp G Φ.functor Ψ.functor).symm ≪≫
      PathCocone.postcompMapIso e Ψ.functor ≪≫ e' ≪≫ (PathCocone.postcompId G).symm)
  obtain ⟨θ', -, -⟩ := hG'.existsUnique D' (Ψ ≫ Φ) (𝟙 D')
    ((PathCocone.postcompComp G' Ψ.functor Φ.functor).symm ≪≫
      PathCocone.postcompMapIso e' Φ.functor ≪≫ e ≪≫ (PathCocone.postcompId G').symm)
  exact ⟨Φ, (CategoryTheory.Equivalence.mk Φ.functor Ψ.functor θ.symm θ').isEquivalence_functor,
    ⟨e⟩⟩

/-- Universal cocones at one object have equivalent vertices. -/
theorem IsUniversal.nonempty_equivalence {M : C}
    {D D' : Canon.PresentableLinearCategory.{w, w, w + 1} k} {G : F.PathCocone M D.carrier}
    {G' : F.PathCocone M D'.carrier} (hG : L.IsUniversal G) (hG' : L.IsUniversal G') :
    Nonempty (D.carrier ≌ D'.carrier) := by
  obtain ⟨Φ, _, -⟩ := hG.exists_equivalence_iso hG'
  exact ⟨Φ.functor.asEquivalence⟩

/-- At an object with the property the cocone of the morphisms into it is universal. -/
theorem isUniversal_tautCocone (D : {D : C // P D}) :
    L.IsUniversal (D := L.value D) (F.tautCocone D) := by
  let p : L.Pick (fun _ => False) D.1 := Pick.taut D id
  refine ⟨fun X f => p.isLinearLeg X f, fun E G hG => ?_, fun E Φ Φ' e => ?_⟩
  · let f := p.out (asPr E) G hG (fun h => h.elim)
    exact ⟨{ functor := f.fn
             additive := f.good.1
             linear := f.good.2.1
             preservesColimits := f.good.2.2 }, ⟨f.filler⟩⟩
  · exact p.existsUnique (asPr E) (fun h => h.elim)
      ⟨Φ.additive, Φ.linear, Φ.preservesColimits⟩ ⟨Φ'.additive, Φ'.linear, Φ'.preservesColimits⟩ e

end FactorizationHomology.Bridge.DiskFunctor.LinearStructure

end

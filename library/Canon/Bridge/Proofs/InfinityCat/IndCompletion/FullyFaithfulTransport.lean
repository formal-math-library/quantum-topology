import Canon.Bridge.Proofs.InfinityCat.Equivalence.OfFullyFaithful
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DenseTransport
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Full faithfulness into a full part and in a larger universe

The fibres of slices over vertices, which are the mapping spaces, are unchanged by a full
inclusion and are lifted by lifting to a larger universe.  So a map into a full part is fully
faithful when its composite with the inclusion is, and the lift of a fully faithful map is fully
faithful.

See more: Lurie, *Higher topos theory*, Definition 1.2.10.1 and Section 1.2.11.

## Main results

* `InfinityCat.isFullyFaithful_of_fullInclusion`, `InfinityCat.isFullyFaithful_ulift`
-/

open CategoryTheory Simplicial Opposite SSet

universe v u

noncomputable section

namespace SSet

variable {X Y : SSet.{u}}

/-- The simplices of the point. -/
abbrev stdSimplexZeroObj (m : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{u}).obj m :=
  stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0)

/-- A vertex fibre of a slice over a vertex consists of the simplices lying over the point. -/
theorem mem_vertexFibre_overVertex_iff {y : X _⦋0⦌} {x : (Δ[0] : SSet.{u}) ⟶ X}
    {m : SimplexCategoryᵒᵖ} (z : (overVertex y).obj m) :
    z ∈ (vertexFibre (overVertex.forget y) x).obj m ↔
      (overVertex.forget y).app m z = x.app m (stdSimplexZeroObj m) :=
  ⟨fun ⟨_, hp⟩ ↦ hp.symm.trans (congrArg (x.app m) (eq_of_stdSimplex_zero _ _)),
    fun h ↦ ⟨_, h.symm⟩⟩

/-- A full inclusion is an equivalence on spaces of maps. -/
theorem IsFullInclusion.isHomEquivalence {i : X ⟶ Y} (hi : IsFullInclusion i) :
    IsHomEquivalence i := fun x y ↦ by
  have : ∀ m, IsIso ((fibreMap i x y).app m) := fun m ↦ by
    rw [isIso_iff_bijective]
    refine ⟨fun z z' h ↦ Subtype.ext (Subtype.ext (hi.app_injective ?_)), fun w ↦ ?_⟩
    · exact congrArg
        (fun w : (vertexFibre (overVertex.forget (i.app _ y)) (x ≫ i) : SSet.{u}).obj m ↦ w.1.1) h
    · obtain ⟨p, hp⟩ := w.2
      obtain ⟨ρ, hρ, hρ'⟩ := overVertex.exists_mapTo_eq hi w.1 (τ := x.app m p) hp
      exact ⟨⟨ρ, p, hρ'.symm⟩, Subtype.ext hρ⟩
  have := NatIso.isIso_of_isIso_app (fibreMap i x y)
  exact Canon.IsWeakEquivalence.of_isIso _

/-- The vertex fibres of the slices of a lift are the lifts of the vertex fibres. -/
def uliftVertexFibreIso (x : (Δ[0] : SSet.{u}) ⟶ X) (y : X _⦋0⦌)
    (x' : (Δ[0] : SSet.{max u v}) ⟶ uliftFunctor.{v}.obj X)
    (hx : ∀ m, x'.app m (stdSimplexZeroObj m) = ULift.up (x.app m (stdSimplexZeroObj m))) :
    uliftFunctor.{v}.obj (vertexFibre (overVertex.forget y) x : SSet.{u}) ≅
      (vertexFibre (overVertex.forget (ULift.up y : (uliftFunctor.{v}.obj X) _⦋0⦌)) x' :
        SSet.{max u v}) :=
  NatIso.ofComponents
    (fun m ↦ Equiv.toIso
      { toFun := fun z ↦ ⟨⟨⟨z.down.1.1⟩, congrArg ULift.up z.down.1.2⟩,
          (mem_vertexFibre_overVertex_iff _).2 ((congrArg ULift.up
            ((mem_vertexFibre_overVertex_iff _).1 z.down.2)).trans (hx m).symm)⟩
        invFun := fun z ↦ ⟨⟨⟨z.1.1.down, congrArg ULift.down z.1.2⟩,
          (mem_vertexFibre_overVertex_iff _).2 (congrArg ULift.down
            (((mem_vertexFibre_overVertex_iff z.1).1 z.2).trans (hx m)))⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })
    fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- The lift of an equivalence on spaces of maps is one. -/
theorem IsHomEquivalence.ulift {f : X ⟶ Y} (hf : IsHomEquivalence f) :
    IsHomEquivalence (uliftFunctor.{v}.map f) := fun x y ↦ by
  obtain ⟨a, rfl⟩ : ∃ a, x = const a :=
    ⟨yonedaEquiv x, (yonedaEquiv.symm_apply_apply x).symm.trans
      (InfinityCat.altSliceOver.yonedaEquiv_symm_eq_const _)⟩
  obtain ⟨y⟩ := y
  obtain ⟨a⟩ := a
  have h : Canon.IsWeakEquivalence (uliftFunctor.{v}.map (fibreMap f (const a) y)) := by
    rw [HigherCat.Bridge.isWeakEquivalence_iff, ← Ulift.isWeakEquivalence_iff_higherCat,
      Ulift.isWeakEquivalence_map_iff, Ulift.isWeakEquivalence_iff_higherCat,
      ← HigherCat.Bridge.isWeakEquivalence_iff]
    exact hf (const a) y
  have e : fibreMap (uliftFunctor.{v}.map f)
        (const (Y := uliftFunctor.{v}.obj X) (ULift.up a)) (ULift.up y) =
      (uliftVertexFibreIso (const a) y _ fun _ ↦ rfl).inv ≫
        uliftFunctor.{v}.map (fibreMap f (const a) y) ≫
          (uliftVertexFibreIso (const a ≫ f) (f.app _ y) _ fun _ ↦ rfl).hom :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  rw [e]
  exact (@Canon.IsWeakEquivalence.of_isIso _ _ _ (Iso.isIso_inv _)).comp
    (h.comp (@Canon.IsWeakEquivalence.of_isIso _ _ _ (Iso.isIso_hom _)))

end SSet

namespace InfinityCat

variable {C D D' : SSet.{u}}

/-- A map into a full part is fully faithful when its composite with the inclusion is. -/
theorem isFullyFaithful_of_fullInclusion [Quasicategory C] [Quasicategory D] [Quasicategory D']
    {f : C ⟶ D} {i : D ⟶ D'} (hi : IsFullInclusion i) (h : IsFullyFaithful (f ≫ i)) :
    IsFullyFaithful f :=
  isFullyFaithful_iff_isHomEquivalence.2
    ((isFullyFaithful_iff_isHomEquivalence.1 h).of_comp hi.isHomEquivalence)

/-- The lift of a fully faithful map is fully faithful. -/
theorem isFullyFaithful_ulift [Quasicategory C] [Quasicategory D]
    [Quasicategory (uliftFunctor.{v}.obj C)] [Quasicategory (uliftFunctor.{v}.obj D)]
    {f : C ⟶ D} (h : IsFullyFaithful f) : IsFullyFaithful (uliftFunctor.{v}.map f) :=
  isFullyFaithful_iff_isHomEquivalence.2 (isFullyFaithful_iff_isHomEquivalence.1 h).ulift

end InfinityCat

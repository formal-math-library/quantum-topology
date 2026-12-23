/-
Left Kan extensions from disks are continuous.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.Theories.EmbeddedDescent

/-!
# Continuity of left Kan extensions from disks

In a sequential union of open submanifolds each finite set of points lies in a member, and the
members around a given set form a final segment.  So a functor left Kan extended from disks turns
sequential unions into colimits.

## Main results

* `BManifold.isContinuous_of_leftKanExtended`

See more: Ayala, Francis, Tanaka, *Factorization homology of stratified spaces*, section 2.6.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SSet Topology InfinityCat Set

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  {V : SSet.{1}} {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q]
  {F : mfldTensor B P ⟶ V} [IsManifoldProperty P] [Quasicategory snglrNerve]
  [∀ X Y : SnglrFam, KanComplex (SimplicialCategory.sHom X Y)]
  [∀ X Y : ConicallySmoothStratifiedSpace, KanComplex (embeddingSpace X Y)]

/-- **Left Kan extensions from disks are continuous.** -/
theorem isContinuous_of_leftKanExtended (hlan : IsLeftKanExtendedFromDisks B q F) :
    IsContinuous B q F := by
  intro M d hmono hunion hd
  refine ⟨(d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ underlyingMap F hlan.1,
    (underlyingMap F hlan.1).app _ M, ?_, rfl, ?_⟩
  · simp only [Category.assoc, underlyingMap_ι]
  refine isColimitCocone_of_isByEmbeddings hlan.1 hlan d hd (fun A hA => ?_) fun A hA => ?_
  · choose k hk using fun p => mem_iUnion.1 (hunion ▸ mem_univ p : p ∈ ⋃ k : ℕ,
      overRange M (d.app _ (nerveEquiv.symm (ULift.up k))))
    obtain ⟨N, hN⟩ := (hA.image k).bddAbove
    exact ⟨ULift.up N, fun p hp => hmono (hN ⟨p, hp, rfl⟩) (hk p)⟩
  · let Q : ℕ → Prop := fun k => A ⊆ overRange M (d.app _ (nerveEquiv.symm (ULift.up k)))
    have hQ : ∃ k, Q k := hA.imp' ULift.down fun _ h => h
    classical
    have : Quiver.IsThin (ObjectProperty.FullSubcategory fun t : ULift.{1} ℕ => Q t.down) :=
      fun _ _ => ⟨fun _ _ => InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
    let k₀ : ObjectProperty.FullSubcategory fun t : ULift.{1} ℕ => Q t.down :=
      ⟨ULift.up (Nat.find hQ), Nat.find_spec hQ⟩
    exact isWeakEquivalence_terminalFrom_nerve_of_choice (fun _ => k₀) k₀
      (fun t => ⟨ObjectProperty.homMk (homOfLE (Nat.find_min' hQ t.property :))⟩)
      (fun _ => ⟨𝟙 k₀⟩) fun _ => ⟨𝟙 k₀⟩

end BManifold

end

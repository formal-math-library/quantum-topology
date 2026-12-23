import Canon.Bridge.Proofs.HigherCat.Completion.Transfer
import Canon.Bridge.Proofs.HigherCat.Completion.UnderlyingMonoid
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.InjectiveReplacement

/-!
# A completed underlying Segal space to compare with

An n-uple Segal space has a completion of its underlying n-fold Segal space which is injectively
fibrant. Every completion of the underlying Segal space of an n-uple space that is linked to it
by levelwise weak homotopy equivalences then has a Dwyer–Kan equivalence to that completion: maps
into an injectively fibrant space extend, up to homotopy, along such equivalences.

## Main results

* `HigherCat.Bridge.exists_levelwise_to_iff`
* `HigherCat.Bridge.exists_completion_with_comparisons`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open NUpleSimplicialSpace

variable {n : ℕ} {X B B' : NUpleSimplicialSpace.{u} n}

/-- A map in the component of a levelwise weak equivalence into an injectively fibrant space is
one as well. -/
theorem forall_isWeakEquivalence_of_π₀_eq (hX : Canon.IsInjectivelyFibrant X) {f g : B ⟶ X}
    (h : SSet.π₀.mk (Canon.mapSpace.ofHom f) = SSet.π₀.mk (Canon.mapSpace.ofHom g))
    (hf : ∀ K, IsWeakEquivalence (f.app K)) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (g.app K) := by
  obtain ⟨q, rfl, rfl⟩ := Canon.pathDiagram.exists_eval_eq_of_π₀_eq hX h
  have e := fun i => (isWeakEquivalence_iff _).1
    (Canon.pathDiagram.isLevelwiseWeakEquivalence_eval hX.kanComplex_obj i K)
  exact (IsWeakEquivalence.of_comp_right (e 0) (hf K)).comp (e 1)

/-- Having a levelwise weak equivalence to a given injectively fibrant space is invariant under
levelwise weak equivalences. -/
theorem exists_levelwise_to_iff (hX : Canon.IsInjectivelyFibrant X) (w : B ⟶ B')
    (hw : ∀ K, IsWeakEquivalence (w.app K)) :
    (∃ e : B ⟶ X, ∀ K, IsWeakEquivalence (e.app K)) ↔
      ∃ e : B' ⟶ X, ∀ K, IsWeakEquivalence (e.app K) := by
  refine ⟨fun ⟨e, he⟩ => ?_, fun ⟨e, he⟩ => ⟨w ≫ e, fun K => (hw K).comp (he K)⟩⟩
  obtain ⟨g, hg⟩ := Canon.mapSpace.exists_comp_eq_of_levelwise hX
    (fun K => (isWeakEquivalence_iff _).2 (hw K)) e
  exact ⟨g, fun K => IsWeakEquivalence.of_comp_left (hw K)
    (forall_isWeakEquivalence_of_π₀_eq hX hg.symm he K)⟩

/-- Two completions of one space have levelwise weak equivalences to the same injectively fibrant
spaces. -/
theorem exists_levelwise_to_iff_of_isCompletion {n : ℕ}
    {X A B B' : NUpleSimplicialSpace.{u} (n + 1)} (hX : Canon.IsInjectivelyFibrant X)
    {i : A ⟶ B} {i' : A ⟶ B'} (hi : IsCompletion i) (hi' : IsCompletion i') :
    (∃ e : B ⟶ X, ∀ K, IsWeakEquivalence (e.app K)) ↔
      ∃ e : B' ⟶ X, ∀ K, IsWeakEquivalence (e.app K) := by
  obtain ⟨L, η, hL⟩ := Canon.MultiSimplicialSpace.exists_completion_functor.{u} (n + 1)
  have hη : ∀ Z : NUpleSimplicialSpace.{u} (n + 1), IsNFoldSegal Z → IsCompletion (η.app Z) :=
    fun Z hZ =>
      have h := Canon.MultiSimplicialSpace.isCompletion_of_completionCells
        (canon_isNFoldSegalSpace hZ fun K => hZ.1.kanComplex_obj 0 K.unop) (hL Z).1 (hL Z).2
      ⟨hZ, isCompleteNFoldSegal_of_canon h.isComplete, isDwyerKanEquivalence_of_universal h⟩
  have key : ∀ {B : NUpleSimplicialSpace.{u} (n + 1)} {i : A ⟶ B}, IsCompletion i →
      ((∃ e : B ⟶ X, ∀ K, IsWeakEquivalence (e.app K)) ↔
        ∃ e : L.obj A ⟶ X, ∀ K, IsWeakEquivalence (e.app K)) := fun {B i} hi =>
    have hB := hη B hi.2.1.1
    (exists_levelwise_to_iff hX (η.app B)
        (hB.2.2.isWeakEquivalence_app_of_isCompleteNFoldSegal hi.2.1 hB.2.1)).trans
      (exists_levelwise_to_iff hX (L.map i)
        (hi.isWeakEquivalence_app_map_completion η (hη A hi.1) hB)).symm
  exact (key hi).trans (key hi').symm

/-- An (n + 1)-uple Segal space has a completion of its underlying fold Segal space with a
Dwyer–Kan equivalence from every completion of the underlying fold Segal space of a space linked
to it by levelwise weak equivalences of diagrams of Kan complexes. -/
theorem exists_completion_with_comparisons {n : ℕ} (Y₀ : NUpleSimplicialSpace.{u} (n + 1))
    (hY₀ : IsNUpleSegal Y₀) :
    ∃ (X : NUpleSimplicialSpace.{u} (n + 1)) (i : (underlyingSegal (n + 1)).obj Y₀ ⟶ X),
      IsCompleteNFoldSegal X ∧ IsCompletion i ∧
        ∀ Y : NUpleSimplicialSpace.{u} (n + 1), Relation.EqvGen
          (fun A A' : NUpleSimplicialSpace.{u} (n + 1) =>
            (∀ K, SSet.KanComplex (A.obj K)) ∧ (∀ K, SSet.KanComplex (A'.obj K)) ∧
              ∃ f : A ⟶ A', ∀ K, IsWeakEquivalence (f.app K)) Y Y₀ →
          ∀ (B : NUpleSimplicialSpace.{u} (n + 1)) (c : (underlyingSegal (n + 1)).obj Y ⟶ B),
            IsCompletion c → ∃ e : B ⟶ X, IsDwyerKanEquivalence e := by
  obtain ⟨L, η, hL⟩ := Canon.MultiSimplicialSpace.exists_completion_functor.{u} (n + 1)
  let U := underlyingSegal.{u} (n + 1)
  have hU : ∀ Y : NUpleSimplicialSpace.{u} (n + 1), IsNUpleSegal Y →
      IsNFoldSegal (U.obj Y) := fun Y hY =>
    isNFoldSegal_underlyingSegal _ _ (fun K => hY.kanComplex_obj 0 K.unop) hY
  have hc : ∀ Y : NUpleSimplicialSpace.{u} (n + 1), IsNUpleSegal Y →
      IsCompletion (η.app (U.obj Y)) := fun Y hY =>
    have h := Canon.MultiSimplicialSpace.isCompletion_of_completionCells
      (canon_isNFoldSegalSpace (hU Y hY) fun K => (hU Y hY).1.kanComplex_obj 0 K.unop)
      (hL _).1 (hL _).2
    ⟨hU Y hY, isCompleteNFoldSegal_of_canon h.isComplete, isDwyerKanEquivalence_of_universal h⟩
  have h₀ := hc Y₀ hY₀
  let X : NUpleSimplicialSpace.{u} (n + 1) := Canon.InjectiveReplacement.obj (L.obj (U.obj Y₀))
  let r : L.obj (U.obj Y₀) ⟶ X := Canon.InjectiveReplacement.unit (L.obj (U.obj Y₀))
  have hr : ∀ K, IsWeakEquivalence (r.app K) := fun K => (isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit (L.obj (U.obj Y₀)) K)
  have kL : ∀ K, SSet.KanComplex ((L.obj (U.obj Y₀)).obj K) := fun K => h₀.2.1.2.1 K.unop
  have hX : Canon.IsInjectivelyFibrant X := Canon.InjectiveReplacement.isInjectivelyFibrant kL
  have cX : IsCompleteNFoldSegal X :=
    (isCompleteNFoldSegal_iff_of_levelwise r kL hX.kanComplex_obj hr).1 h₀.2.1
  refine ⟨X, η.app _ ≫ r, cX, ⟨h₀.1, cX, h₀.2.2.comp_of_isNFoldSegal
    ((isSurjDwyerKan_of_forall_isWeakEquivalence r kL hX.kanComplex_obj hr).isDwyerKanEquivalence
      hX.kanComplex_obj) cX.1⟩, fun Y hY B c hB => ?_⟩
  let P : NUpleSimplicialSpace.{u} (n + 1) → Prop := fun A => IsNUpleSegal A ∧
    ∃ e : L.obj (U.obj A) ⟶ X, ∀ K, IsWeakEquivalence (e.app K)
  have hP : P Y ↔ P Y₀ := by
    refine (⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩ :
        Equivalence fun A A' => P A ↔ P A').eqvGen_iff.1
      (Relation.EqvGen.mono (fun A A' ⟨kA, kA', f, hf⟩ => ?_) _ _ hY)
    have hS := isNUpleSegal_iff_of_levelwise f kA kA' hf
    have key : IsNUpleSegal A → IsNUpleSegal A' →
        ((∃ e : L.obj (U.obj A) ⟶ X, ∀ K, IsWeakEquivalence (e.app K)) ↔
          ∃ e : L.obj (U.obj A') ⟶ X, ∀ K, IsWeakEquivalence (e.app K)) := fun sA sA' =>
      exists_levelwise_to_iff_of_isCompletion hX (hc A sA)
        ((hc A' sA').levelwise_comp (fun K => (hU A sA).1.kanComplex_obj 0 K.unop)
          (fun K => (hU A' sA').1.kanComplex_obj 0 K.unop)
          fun K => isWeakEquivalence_underlyingSegal_map_app _ _ _ f kA kA' hf K)
    exact ⟨fun h => ⟨hS.1 h.1, (key h.1 (hS.1 h.1)).1 h.2⟩,
      fun h => ⟨hS.2 h.1, (key (hS.2 h.1) h.1).2 h.2⟩⟩
  obtain ⟨sY, hT⟩ := hP.2 ⟨hY₀, r, hr⟩
  obtain ⟨e, he⟩ := (exists_levelwise_to_iff_of_isCompletion hX (hc Y sY) hB).1 hT
  exact ⟨e, (isSurjDwyerKan_of_forall_isWeakEquivalence e (fun K => hB.2.1.2.1 K.unop)
    hX.kanComplex_obj he).isDwyerKanEquivalence hX.kanComplex_obj⟩

end HigherCat.Bridge

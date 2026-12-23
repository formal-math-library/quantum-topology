/-
Classes with one linking matrix are joined by what joins delta steps.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.Word
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Delta.WordSteps
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BlowDown.Pivot
import Canon.FiniteTypeFoundations.FiniteType.Proofs.UnimodularPresentation
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Classification
import Canon.FiniteTypeFoundations.FiniteType.Proofs.DeltaClasses.DeltaClassification

/-!
# Classes with one linking matrix

Presentations of two classes with one linking matrix are joined by pivots, which keep the class,
and by delta steps of their words.  So a relation which joins the classes of the two words of
every delta step joins, repeated, any two classes with one linking matrix.  For surgeries along
Y-graphs this is the reach of the calculus of linking matrices.

## Main results

* `FiniteTypeFoundations.reflTransGen_of_hasLinking_of_deltaStep`: the chain.
* `FiniteTypeFoundations.reflTransGen_isYGraphSurgery_of_hasLinking`: reach.
-/

open TangleB Relation
open Autonomous.WordCat (Slab)

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ} {r : CobordismClass g f → CobordismClass g f → Prop}

/-- **What joins delta steps joins classes with one linking matrix.** -/
theorem reflTransGen_of_hasLinking_of_deltaStep
    (hstep : ∀ {W W' : List (Slab RibbonCat.sig)} {x y : CobordismClass g f},
      DeltaStep (pairSigns f) (pairSigns g) W W' →
        PresentsWord (pairSigns f) (pairSigns g) W x →
        PresentsWord (pairSigns f) (pairSigns g) W' y → ReflTransGen r x y ∧ ReflTransGen r y x)
    {a b : LagrangianClass g f} {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ}
    (ha : a.HasLinking L) (hb : b.HasLinking L) : ReflTransGen r a.1 b.1 := by
  refine reflTransGen_of_hasLinking
    (Realises := fun Q x => ∃ S, HasWrithe S Q.2 ∧ IsPresentedClass S x) ?_
    (fun Q hQ => by
      obtain ⟨S, x, h⟩ := exists_hasWrithe_isPresentedClass Q hQ
      exact ⟨x, S, h⟩)
    exists_common_realisation
    (fun c L hL => by
      obtain ⟨k, U, C, N, S, hU, hN, hdet, hs, hW, hx⟩ := hL.exists_hasWrithe
      exact ⟨k, U, C, N, hU, hN, hdet, hs, S, hW, hx⟩)
    ha hb
  rintro Q x y - ⟨S, ⟨hS, D, hD, hW⟩, hx⟩ ⟨S', ⟨hS', D', hD', hW'⟩, hy⟩
  have hv : ∀ {T : FramedTangleB (g + f) Q.1} {E : QTangleDecomposition (ArcIndex g f ⊕ Fin Q.1)}
      {z : CobordismClass g f}, IsPresentedClass T z →
        E.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin Q.1))) T →
        boundarySigns E.bottom = pairSigns f ∧ boundarySigns E.top = pairSigns g := by
    rintro T E z ⟨B, M, hB, -⟩ hE
    obtain ⟨⟨hb, ht⟩, -⟩ := hE.isClassOf_slabWord
    obtain ⟨et, eb⟩ := boundary_signs_of_isSurgeryPresentation hB
    exact ⟨hb.symm.trans eb, ht.symm.trans et⟩
  obtain ⟨hb₁, ht₁⟩ := hv hx hD
  obtain ⟨hb₂, ht₂⟩ := hv hy hD'
  have h₁ : PresentsWord (pairSigns f) (pairSigns g) D.slabWord x :=
    hb₁ ▸ ht₁ ▸ PresentsWord.of_diagram hS hD hx
  have h₂ : PresentsWord (pairSigns f) (pairSigns g) D'.slabWord y :=
    hb₂ ▸ ht₂ ▸ PresentsWord.of_diagram hS' hD' hy
  have hgen := eqvGen_deltaStep_of_writhe_eq hS hS' hD hD' fun u v => by rw [hW, hW']
  rw [hb₁, ht₁] at hgen
  suffices key : ∀ W W', EqvGen (DeltaStep (pairSigns f) (pairSigns g)) W W' →
      (∀ x, PresentsWord (pairSigns f) (pairSigns g) W x →
        ∃ y, PresentsWord (pairSigns f) (pairSigns g) W' y ∧ ReflTransGen r x y) ∧
      ∀ x, PresentsWord (pairSigns f) (pairSigns g) W' x →
        ∃ y, PresentsWord (pairSigns f) (pairSigns g) W y ∧ ReflTransGen r x y by
    obtain ⟨z, hz, hxz⟩ := (key _ _ hgen).1 x h₁
    exact hz.unique h₂ ▸ hxz
  intro W W' h
  induction h with
  | rel W W' h =>
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, -⟩ := PresentsWord.exists_of_deltaStep h hx
      exact ⟨y, hy, (hstep h hx hy).1⟩
    · obtain ⟨y, hy, -⟩ := PresentsWord.exists_of_deltaStep_symm h hx
      exact ⟨y, hy, (hstep h hy hx).2⟩
  | refl W => exact ⟨fun x hx => ⟨x, hx, .refl⟩, fun x hx => ⟨x, hx, .refl⟩⟩
  | symm W W' _ ih => exact ih.symm
  | trans W W' W'' _ _ i j =>
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, e⟩ := i.1 x hx
      obtain ⟨z, hz, e'⟩ := j.1 y hy
      exact ⟨z, hz, e.trans e'⟩
    · obtain ⟨y, hy, e⟩ := j.2 x hx
      obtain ⟨z, hz, e'⟩ := i.2 y hy
      exact ⟨z, hz, e.trans e'⟩

/-- **Surgeries along Y-graphs join classes with one linking matrix.** -/
theorem reflTransGen_isYGraphSurgery_of_hasLinking {a b : LagrangianClass g f}
    {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ} (ha : a.HasLinking L) (hb : b.HasLinking L) :
    ReflTransGen (fun a b : CobordismClass g f => ∃ M N : Cobordism g f,
      Quot.mk _ M = a ∧ Quot.mk _ N = b ∧ M.IsYGraphSurgery N) a.1 b.1 := by
  refine reflTransGen_of_hasLinking_of_deltaStep (fun {W W' x y} h hx hy => ⟨?_, ?_⟩) ha hb
  · obtain ⟨z, hz, e⟩ := PresentsWord.exists_of_deltaStep h hx
    obtain rfl := hz.unique hy
    exact e.elim (fun e => e ▸ .refl) fun e => .single e
  · obtain ⟨z, hz, e⟩ := PresentsWord.exists_of_deltaStep_symm h hy
    obtain rfl := hz.unique hx
    exact e.elim (fun e => e ▸ .refl) fun e => .single e

end FiniteTypeFoundations

end

/-
Images of standard markings and of their moves under homeomorphisms.
-/
import Canon.Lemmas.BordismPresentation.Markings.Lego.Joined
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Transfer

/-!
# Images of moves

A homeomorphism of a surface which preserves orientation and marked points carries standard markings
to standard markings and moves to moves of the same kind.

## Main definitions

* `AdditionalLemmas.Lego.imageStd f M`: the image of a standard marking, if the boundary is fixed.

## Main results

* `AdditionalLemmas.Lego.Letter.Leads.image`, `AdditionalLemmas.Lego.Letter.Leads.of_isImage`: moves go to
  moves.
-/

open scoped Manifold ContDiff
open Set Surface BordismPresentation BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N M' N' : StandardMarking X} {l : Letter} {σ : S ≃ₜ S}

/-- The image of a standard marking. -/
def imageStd (f : homeoGroup X.orientation (∅ : Set S)) (M : StandardMarking X) :
    StandardMarking X :=
  ⟨imageMarking f M.1, isStandard_imageMarking f M.2⟩

/-- The image under a product of homeomorphisms in two steps. -/
theorem isImage_of_mul {f : homeoGroup X.orientation (∅ : Set S)}
    (h : Marking.IsImage (σ * (f : S ≃ₜ S)) M.1 N.1) : Marking.IsImage σ (imageStd f M).1 N.1 := by
  have := (isImage_imageMarking f M.1).symm.trans h
  rwa [mul_inv_cancel_right] at this

variable [T2Space S]

/-- Moves go to moves. -/
theorem Letter.Leads.image (h : l.Leads (cls M) (cls N))
    (f : homeoGroup X.orientation (∅ : Set S)) :
    l.Leads (cls (imageStd f M)) (cls (imageStd f N)) := by
  have hk : ∀ {k : MoveKind} {P Q : Marking X}, k.Rel P Q →
      k.Rel (imageMarking f P) (imageMarking f Q) := fun {k} {P Q} h => by
    cases k
    exacts [isTwistMove_imageMarking f h, isBraidingMove_imageMarking f h,
      isFusionMove_imageMarking f h, isSMove_imageMarking f h]
  obtain ⟨P, Q, hP, hQ, h⟩ := h
  have e : ∀ {P : Marking X} {M : StandardMarking X}, P.toClass = (cls M).1 →
      (imageMarking f P).toClass = (cls (imageStd f M)).1 := fun {P M} h => by
    rw [← markingClassImage_toClass, h]
    rfl
  cases l
  exacts [⟨_, _, e hP, e hQ, hk h⟩, ⟨_, _, e hP, e hQ, hk h⟩]

/-- Moves go to moves under homeomorphisms which preserve orientation and marked points. -/
theorem Letter.Leads.of_isImage {g n : ℕ} (h : l.Leads (cls M) (cls N)) (hS : IsOfType S g n 0)
    (ho : PreservesInside X.orientation X.orientation σ)
    (hm : σ '' X.markedPoints = X.markedPoints) (hM : Marking.IsImage σ M.1 M'.1)
    (hN : Marking.IsImage σ N.1 N'.1) : l.Leads (cls M') (cls N') := by
  have hσ := isInnerModel_homeomorph hS σ ho hm M.1
  have e : ∀ {P P' : StandardMarking X}, Marking.IsImage σ P.1 P'.1 → pushStd hσ M.2 P = P' :=
    fun {P P'} h => by
      obtain ⟨a₁, a₂, a₃⟩ := push_interior hσ P.1
      exact Subtype.ext (Marking.ext (a₁.trans h.1.symm) (a₂.trans h.2.1.symm)
        (a₃.trans h.2.2.symm))
  rw [← e hM, ← e hN]
  exact leads_push hσ M.2 h

end AdditionalLemmas.Lego

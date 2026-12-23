/-
The squared coloured brackets of a sublink among those of the link.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkPresentation
import Canon.Other.Proofs.Lemmas.Skein.Slide.Bridge
import Canon.Other.Proofs.Lemmas.Skein.Slide.SublinkThread
import Canon.Other.Proofs.QuantumInvariant.WRT.KirbyColour

/-!
# Deleting components in a sum of squared coloured brackets

The colour zero deletes a component, so the coloured brackets of a sublink at the colours of a
set containing zero are among those of the link.  Hence the sum of their squared absolute values
is at most that of the link.

## Main results

* `Canon.LinkDiagram.sum_sq_norm_coloredBracket_restrictTo_le`
-/

noncomputable section

namespace Canon.LinkDiagram

open Skein.SpaceBracket

variable {R : Type*} [CommRing R] (A : Rˣ) {D D' : LinkDiagram} {F : SpatialFramedLink}
  {C : Finset (Fin F.numComponents)}

/-- With the components outside a sublink coloured zero the coloured bracket is that of the
sublink, for one injective map of the colourings from any set of colours that has a zero. -/
theorem RepresentsFramed.exists_injective_evalAt_coloredBracket_eq {α : Type*} (f : α → ℤ) {o : α}
    (ho : f o = 0) (hD : D.RepresentsFramed F) (hD' : D'.RepresentsFramed (F.restrictTo C)) :
    ∃ g : (D'.Component → α) → D.Component → α, Function.Injective g ∧
      ∀ c, evalAt A (D.coloredBracket (f ∘ g c)) = evalAt A (D'.coloredBracket (f ∘ c)) := by
  obtain ⟨κ, -, hκ⟩ := hD.exists_evalAt_coloredBracket_eq A
  obtain ⟨κ', -, hκ'⟩ := hD'.exists_evalAt_coloredBracket_eq A
  let ι : Fin (F.restrictTo C).numComponents ↪ Fin F.numComponents :=
    (C.orderEmbOfFin rfl).toEmbedding
  let e : (D'.Component → α) → Fin F.numComponents → α := fun c =>
    Function.extend ι (c ∘ κ'.symm) fun _ => o
  have he : ∀ c j, e c (ι j) = c (κ'.symm j) := fun c j => ι.injective.extend_apply _ _ j
  refine ⟨fun c => e c ∘ κ, fun c c' h => ?_, fun c => ?_⟩
  · funext y
    obtain ⟨j, rfl⟩ := κ'.symm.surjective y
    have := congrFun h (κ.symm (ι j))
    simpa [he] using this
  · refine (hκ (f ∘ e c)).trans ?_
    rw [threadValue_sublink A F.toFramedLink ι]
    · refine Eq.trans ?_ ((congrArg (fun c => evalAt A (D'.coloredBracket c))
        (show f ∘ c = (f ∘ c ∘ κ'.symm) ∘ κ' from funext fun y => by simp)).trans (hκ' _)).symm
      exact congrArg (threadValue A _) (funext fun j => congrArg _ (congrArg f (he c j)))
    · intro j hj
      exact (congrArg (fun b => Polynomial.Chebyshev.S R (f b))
        (Function.extend_apply' _ _ _ hj)).trans (by simp [ho])

open scoped Classical in
/-- The squared absolute values of the coloured brackets of a sublink at the colours below `m`
add up to at most those of the link. -/
theorem sum_sq_norm_coloredBracket_restrictTo_le (hD : D.RepresentsFramed F)
    (hD' : D'.RepresentsFramed (F.restrictTo C)) (a : ℂˣ) (m : ℕ) [NeZero m] :
    ∑ c : D'.Component → Fin m, ‖bracketEval a (D'.coloredBracket fun y => (c y : ℤ))‖ ^ 2 ≤
      ∑ c : D.Component → Fin m, ‖bracketEval a (D.coloredBracket fun y => (c y : ℤ))‖ ^ 2 := by
  obtain ⟨g, hg, heq⟩ := hD.exists_injective_evalAt_coloredBracket_eq a
    (fun i : Fin m => (i : ℤ)) (o := 0) (by simp) hD'
  let G : (D'.Component → Fin m) ↪ (D.Component → Fin m) := ⟨g, hg⟩
  let w : (D.Component → Fin m) → ℝ := fun c =>
    ‖bracketEval a (D.coloredBracket fun y => (c y : ℤ))‖ ^ 2
  calc _ = ∑ c ∈ Finset.univ.map G, w c := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun c _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) (heq c).symm
    _ ≤ ∑ c, w c := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

end Canon.LinkDiagram

end

/-
Cofolds from folds of reversed surfaces.
-/
import Canon.Lemmas.BordismPresentation.Model.Build
import Canon.Lemmas.BordismPresentation.Model.Fold.Reverse

/-!
# Cofolds from folds

The reverse of a bordism has the same points with the two ends exchanged, so the time reversal of a
fold of the reverse of `S` and `S` is a cofold of the reverse of `S` and `S`.  Hence an input of
the circle exists as soon as every surface with a non-empty end has a fold.

## Main results

* `BordismPresentation.Model.exists_isCofoldMap_of_reverse`: cofolds from folds.
* `BordismPresentation.Model.exists_isCircleInput_of_foldMaps`: the input from folds alone.
-/

open BordismB BordismB.TwoBordism Oriented

noncomputable section

namespace BordismPresentation.Model

/-- A fold of the reverse of `S` gives, reversed in time, a cofold of `S`. -/
theorem exists_isCofoldMap_of_reverse {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N)
    (h : ∃ W q, Fold.IsFoldMap (BuildInput.reversePoint (BordismB.reverse S)) W q) :
    ∃ W q, Fold.IsCofoldMap (BuildInput.reversePoint S) W q := by
  obtain ⟨W, q, hq⟩ := h
  have hc := Fold.IsFoldMap.timeReverse (S := BordismB.reverse S)
    (S' := BordismB.reverse (BordismB.reverse S)) (Homeomorph.refl S.carrier) (fun _ => rfl)
    (fun _ => rfl) hq
  have key : ∀ (T : BordismB M N) (r : T.carrier → (BordismB.reverse S).carrier), T = S →
      HEq r (BuildInput.reversePoint S) → (∃ W q, Fold.IsCofoldMap r W q) →
        ∃ W q, Fold.IsCofoldMap (BuildInput.reversePoint S) W q := by
    rintro T r rfl hr
    cases eq_of_heq hr
    exact id
  exact key _ _ (BordismB.reverse_reverse S) HEq.rfl ⟨_, _, hc⟩

/-- An input of the circle exists as soon as every surface with a non-empty end has a fold over
its reverse. -/
theorem exists_isCircleInput_of_foldMaps
    (hfold : ∀ {M N : ClosedOrientedManifold 1} (S : BordismB M N),
      Nonempty (M.carrier ⊕ N.carrier) → ∃ W q, Fold.IsFoldMap (BuildInput.reversePoint S) W q) :
    ∃ I : BuildInput, I.IsCircleInput := by
  obtain ⟨A, m, ι, u, κ, α, l, r, β, θ, rfl, -, -, h, -⟩ := exists_circle_balancedCells
  have hcirc : Nonempty circle.carrier := ⟨(1 : Circle)⟩
  obtain ⟨Wη, qη, hη⟩ := hfold m (hcirc.map Sum.inr)
  obtain ⟨Wε, qε, hε⟩ :=
    exists_isCofoldMap_of_reverse m (hfold (BordismB.reverse m) (hcirc.map Sum.inl))
  obtain ⟨Wν, qν, hν⟩ := hfold u (hcirc.map Sum.inr)
  obtain ⟨Wμ, qμ, hμ⟩ :=
    exists_isCofoldMap_of_reverse u (hfold (BordismB.reverse u) (hcirc.map Sum.inl))
  exact ⟨⟨m, u, α, l, r, β, θ, Class.mk Wη, Class.mk Wε, Class.mk Wν, Class.mk Wμ⟩,
    ⟨⟨ι, κ, h⟩, ⟨Wη, qη, rfl, hη⟩, ⟨Wε, qε, rfl, hε⟩, ⟨Wν, qν, rfl, hν⟩, ⟨Wμ, qμ, rfl, hμ⟩⟩⟩

end BordismPresentation.Model

/-
Euler characteristics of surfaces between states checked by tables.
-/
import Canon.ClarkMorrisonWalker.StepEntry
import Canon.Lemmas.ClarkMorrisonWalker.Components
import Canon.Lemmas.ClarkMorrisonWalker.TableLabels

/-!
# Euler characteristics checked by tables

The Euler characteristic of a surface between states is read from labels of its regions and
boundary curves.

## Main results

* `ClarkMorrisonWalker.TableLabels.eulerChar_stateSurface_eq`: the Euler characteristic.
-/

noncomputable section

namespace ClarkMorrisonWalker.TableLabels

open CategoryTheory Sum Function Relation Diagram Diagram.PD

variable {D D' : PD} {o : D.Orientation} {o' : D'.Orientation} {s : D.State} {s' : D'.State}
  {mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s'}
  {join : TwoPoint D D' → TwoPoint D D' → Prop}

/-- The Euler characteristic of a surface between states is twice its regions less its boundary
curves and its seams. -/
theorem eulerChar_stateSurface_eq {n k : ℕ} (h : IsSeamPairing (stateMate mate))
    (L : PointLabelling mate join (Fin n)) (M : PointLabelling mate (fun _ _ => False) (Fin k))
    (ρ : Fin k → Fin n) (hρ : ∀ p, ρ (M.label p) = L.label p) :
    (stateSurface h join).eulerChar = 2 * (n : ℤ) - k -
      ((Fintype.card {c // D.IsDisorientedAt o s c} +
        Fintype.card {c // D'.IsDisorientedAt o' s' c} : ℕ) : ℤ) := by
  let _ := Fintype.ofEquiv (Fin n) (regionLabelEquiv h join L).symm
  rw [DisorientedSurface.eulerChar, finsum_eq_sum_of_fintype, DisorientedSurface.natCard_entry]
  refine congrArg₂ (· - ·) ?_ ?_
  · rw [Fintype.sum_equiv (regionLabelEquiv h join L) _ (fun r => (2 : ℤ) - Nat.card {i // ρ i = r})
      fun r => euler_stateSurface h join L M ρ hρ r]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Nat.cast_sum, ← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv ρ),
      Nat.card_eq_fintype_card, Fintype.card_fin]
    ring
  · exact congrArg Nat.cast (congrArg₂ (· + ·)
      (Nat.card_eq_fintype_card (α := {c // D.IsDisorientedAt o s c}))
      (Nat.card_eq_fintype_card (α := {c // D'.IsDisorientedAt o' s' c})))

end ClarkMorrisonWalker.TableLabels

end

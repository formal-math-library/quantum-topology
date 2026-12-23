/-
The maps of a second move, read by a rule for the components in the hole.
-/
import Canon.ClarkMorrisonWalker.MoveOneTwo

/-!
# The rule of a second move

The entries of the maps that add a bigon are those of one rule for seams, joins and coefficient in
the hole, `BigonAllowed`.

## Main definitions and results

* `ClarkMorrisonWalker.BigonAllowed`: what a second move allows in its hole.
* `ClarkMorrisonWalker.isBigonMap_iff_isActEntry`: the two forms of the maps agree.
* `ClarkMorrisonWalker.bigonCoeff_eq_ite`: the coefficient as a case distinction.
* `ClarkMorrisonWalker.bigonCoeff_of_mixed`: the coefficient read by the directions of the strands.
-/

open BarNatan Sum
open BarNatan.OrientedTangleDiagram (parallel bigon)

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The sign of the reordering is minus one exactly where crossing `0` is positive and both
crossings are resolved against the directions. -/
theorem bigonCoeff_eq_ite (a c : Bool) (w : (bigon a c).State) :
    bigonCoeff R a c w =
      if (bigon a c).sign ⟨0, Nat.two_pos⟩ = 1 ∧ ∀ i, w i ≠ decide ((bigon a c).sign i ≠ 1) then -1
      else 1 := by
  have key : ∀ (a c : Bool) (w : Fin 2 → Bool),
      (Finset.univ.filter fun p : Fin 2 × Fin 2 =>
        w p.1 ≠ decide ((bigon a c).sign p.1 ≠ 1) ∧ w p.2 ≠ decide ((bigon a c).sign p.2 ≠ 1) ∧
          p.1 < p.2 ∧
          (if (bigon a c).sign ⟨0, Nat.two_pos⟩ = 1 then Fin.revPerm else Equiv.refl (Fin 2)) p.2 <
            (if (bigon a c).sign ⟨0, Nat.two_pos⟩ = 1 then Fin.revPerm else Equiv.refl (Fin 2)) p.1).card =
        if (bigon a c).sign ⟨0, Nat.two_pos⟩ = 1 ∧
          ∀ i : Fin 2, w i ≠ decide ((bigon a c).sign i ≠ 1) then 1 else 0 := by
    decide +kernel
  have hk := congrArg (fun n : ℕ => (((-1 : ℤ) ^ n : ℤ) : R)) (key a c w)
  refine Eq.trans ?_ (hk.trans ?_)
  · unfold bigonCoeff cubeInvSign cubeInv
    rw [← Set.ncard_coe_finset]
    refine congrArg (fun S : Set (Fin 2 × Fin 2) => (((-1 : ℤ) ^ S.ncard : ℤ) : R)) ?_
    ext p
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, decide_eq_true_eq]
    rfl
  · by_cases h : (bigon a c).sign ⟨0, Nat.two_pos⟩ = 1 ∧
        ∀ i, w i ≠ decide ((bigon a c).sign i ≠ 1)
    · erw [if_pos h, if_pos h]; simp
    · erw [if_neg h, if_neg h]; simp

/-- On the two smoothings that differ at the two crossings the coefficient is one along the
directions, and against them minus one exactly for strands of one direction, the pictures that
number the positive crossing first. -/
theorem bigonCoeff_of_mixed (a c : Bool) {w : (bigon a c).State}
    (hw : ∀ i, w (Fin.rev i) = !w i) :
    bigonCoeff R a c w =
      if ∀ i, w i = decide ((bigon a c).sign i ≠ 1) then 1 else if a = c then -1 else 1 := by
  have h : ∀ a c : Bool, ∀ w : Fin 2 → Bool, (∀ i, w (Fin.rev i) = !w i) →
      (((bigon a c).sign ⟨0, Nat.two_pos⟩ = 1 ∧
          ∀ i : Fin 2, w i ≠ decide ((bigon a c).sign i ≠ 1)) ↔
        ¬(∀ i : Fin 2, w i = decide ((bigon a c).sign i ≠ 1)) ∧ a = c) := by
    decide +kernel
  have h' := h a c w hw
  rw [bigonCoeff_eq_ite]
  by_cases ho : ∀ i : Fin 2, w i = decide ((bigon a c).sign i ≠ 1)
  · exact (if_neg fun k => (h'.1 k).1 ho).trans (if_pos ho).symm
  · by_cases hac : a = c
    · exact (if_pos (h'.2 ⟨ho, hac⟩)).trans ((if_neg ho).trans (if_pos hac)).symm
    · exact (if_neg fun k => hac (h'.1 k).2).trans ((if_neg ho).trans (if_neg hac)).symm

/-- What the second move that adds the bigon `bigon a c` allows in its hole: into the two
smoothings that differ at the two crossings a seam from each mark to the mark of the other kind at
the other crossing, no joins of its own and the coefficient `bigonCoeff`; into the others
nothing. -/
def BigonAllowed (a c : Bool) : LocalComponents R (parallel a c) (bigon a c) :=
  fun _ w k mate join =>
  (∀ i, w (Fin.rev i) = !w i) ∧ k = bigonCoeff R a c w ∧
      mate = Sum.map id (fun x => (Fin.rev x.1, !x.2)) ∧ join = fun _ _ => False

/-- The maps that add a bigon are those whose entries follow `BigonAllowed`. -/
theorem isBigonMap_iff_isActEntry {d : ℕ} {ss : Fin d → List Bool} {a c : Bool}
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) []}
    {T : ∀ j, OrientedTangleDiagram (ss j)} {m J ν hJ m' J' ν' hJ'}
    {φ : recordComplex R ω (D.composite (withActive (parallel a c) T) (m := m) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive (bigon a c) T) (m := m') J' ν' hJ')} :
    IsBigonMap a c φ ↔
      ∀ s t, IsActEntry D T J ν hJ J' ν' hJ' (BigonAllowed a c) s t (chainEntry φ s t) := by
  refine forall_congr' fun s => forall_congr' fun t => ?_
  constructor
  · rintro (⟨⟨hout, hw⟩, y, ⟨h, rfl⟩, hx⟩ | ⟨hno, hx⟩)
    · exact .inl ⟨hout, _, _, _, ⟨hw, rfl, rfl, rfl⟩, h, hx⟩
    · exact .inr ⟨fun hout k mate join hk => hno ⟨hout, hk.1⟩, hx⟩
  · rintro (⟨hout, k, mate, join, ⟨hw, rfl, rfl, rfl⟩, h, hx⟩ | ⟨hno, hx⟩)
    · exact .inl ⟨⟨hout, hw⟩, _, ⟨h, rfl⟩, hx⟩
    · exact .inr ⟨fun hall => hno hall.1 _ _ _ ⟨hall.2, rfl, rfl, rfl⟩, hx⟩

end ClarkMorrisonWalker

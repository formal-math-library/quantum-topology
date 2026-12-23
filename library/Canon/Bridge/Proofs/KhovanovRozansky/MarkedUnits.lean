import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Elimination
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.LocalMap

/-!
# The matrix units of one row and of one crossing of a marked cube

Putting in and taking out a row, and making a crossing wide or smoothed, generate the maps that
send the chains with a given state of that row or crossing to those with another and kill the
others, with the sign of the places after it.

## Main definitions

* `Canon.Bridge.KhovanovRozansky.rowUnit`, `Canon.Bridge.KhovanovRozansky.wideUnit`: these maps.

## Main results

* `Canon.Bridge.KhovanovRozansky.rowUnit_apply`, `Canon.Bridge.KhovanovRozansky.wideUnit_apply`:
  their values.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open Canon.LinkHomology.KhovanovRozansky (LinkMarking koszulDifferential koszulSign
  koszulSign_mul_self)

/-- The set with the membership of `r` set to `x`. -/
def setMem {α : Type*} [DecidableEq α] (S : Finset α) (r : α) (x : Bool) : Finset α :=
  bif x then insert r S else S.erase r

theorem mem_setMem {α : Type*} [DecidableEq α] {S : Finset α} {r q : α} {x : Bool} :
    q ∈ setMem S r x ↔ if q = r then x = true else q ∈ S := by
  cases x <;> by_cases h : q = r <;> simp [setMem, h]

theorem setMem_eq_self {α : Type*} [DecidableEq α] {S : Finset α} {r : α} {x : Bool}
    (h : decide (r ∈ S) = x) : setMem S r x = S := by
  ext q
  subst h
  by_cases hq : q = r <;> simp [mem_setMem, hq]

variable {R : Type*} [CommRing R] {N : ℕ}

/-- The sign of a row does not depend on whether the row is in. -/
theorem koszulSign_erase_self (S : Finset (Fin N)) (r : Fin N) :
    (koszulSign (S.erase r) r : R) = koszulSign S r := by
  unfold koszulSign
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)]

variable {D : LinkDiagram} (μ : LinkMarking D)

theorem rowUp_apply (r : Fin μ.numRows) (v : μ.Chain) (s : Finset (Fin D.numCrossings))
    (S : Finset (Fin μ.numRows)) :
    μ.rowUp r v s S = if r ∈ S then koszulSign S r * v s (S.erase r) else 0 := by
  show (∑ i ∈ S,
      koszulSign (S.erase i) i * Pi.single (M := fun _ => μ.Ring) r 1 i * v s (S.erase i)) +
    ∑ i ∈ Sᶜ, koszulSign S i * (0 : Fin μ.numRows → μ.Ring) i * v s (insert i S) = _
  simp [Pi.single_apply, mul_ite, ite_mul, Finset.sum_ite_eq', koszulSign_erase_self]

theorem rowDown_apply (r : Fin μ.numRows) (v : μ.Chain) (s : Finset (Fin D.numCrossings))
    (S : Finset (Fin μ.numRows)) :
    μ.rowDown r v s S = if r ∈ S then 0 else koszulSign S r * v s (insert r S) := by
  show (∑ i ∈ S, koszulSign (S.erase i) i * (0 : Fin μ.numRows → μ.Ring) i * v s (S.erase i)) +
    ∑ i ∈ Sᶜ, koszulSign S i * Pi.single (M := fun _ => μ.Ring) r 1 i * v s (insert i S) = _
  simp [Pi.single_apply, mul_ite, ite_mul, Finset.sum_ite_eq']

/-- The map from the state `x` of a row to the state `y`. -/
def rowUnit (r : Fin μ.numRows) : Bool → Bool → μ.Chain →ₗ[ℚ] μ.Chain
  | false, true => μ.rowUp r
  | true, false => μ.rowDown r
  | false, false => μ.rowDown r ∘ₗ μ.rowUp r
  | true, true => μ.rowUp r ∘ₗ μ.rowDown r

/-- The sign with which a map of one row acts. -/
def rowUnitSign (r : Fin μ.numRows) (x y : Bool) (S : Finset (Fin μ.numRows)) : μ.Ring :=
  if x = y then 1 else koszulSign S r

theorem rowUnit_apply (r : Fin μ.numRows) (x y : Bool) (v : μ.Chain)
    (s : Finset (Fin D.numCrossings)) (S : Finset (Fin μ.numRows)) :
    rowUnit μ r x y v s S =
      if decide (r ∈ S) = y then rowUnitSign μ r x y S * v s (setMem S r x) else 0 := by
  cases x <;> cases y <;> by_cases h : r ∈ S <;>
    simp [rowUnit, rowUnitSign, rowUp_apply, rowDown_apply, h, setMem,
      Finset.insert_erase, koszulSign_erase_self, ← mul_assoc, koszulSign_mul_self]
  all_goals
    rw [← koszulSign_erase_self (insert r S), Finset.erase_insert h, koszulSign_mul_self, one_mul]

/-- The map from the state `x` of a crossing, wide or not, to the state `y`. -/
def wideUnit (c : Fin D.numCrossings) : Bool → Bool → μ.Chain →ₗ[ℚ] μ.Chain
  | false, true => μ.wideUp c
  | true, false => μ.wideDown c
  | false, false => μ.wideDown c ∘ₗ μ.wideUp c
  | true, true => μ.wideUp c ∘ₗ μ.wideDown c

/-- The sign with which a map of one crossing acts. -/
def wideUnitSign (c : Fin D.numCrossings) (x y : Bool) (s : Finset (Fin D.numCrossings)) : μ.Ring :=
  if x = y then 1 else koszulSign s c

theorem edgeSign_eq (s : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) :
    ((Canon.LinkHomology.KhovanovRozansky.Marking.edgeSign
      (VirtualTangleDiagram.ofLinkDiagram D) s c : ℤ) : R) = koszulSign s c := by
  simp [Canon.LinkHomology.KhovanovRozansky.Marking.edgeSign, koszulSign]
  rfl

theorem wideUp_apply (c : Fin D.numCrossings) (v : μ.Chain) (s : Finset (Fin D.numCrossings))
    (S : Finset (Fin μ.numRows)) :
    μ.wideUp c v s S = if c ∈ s then koszulSign s c * v (s.erase c) S else 0 := by
  simp only [LinkMarking.wideUp, LinearMap.pi_apply]
  split
  · rw [LinearMap.smul_apply, LinearMap.proj_apply, Pi.smul_apply, Int.cast_smul_eq_zsmul,
      zsmul_eq_mul, edgeSign_eq]
  · rfl

theorem wideDown_apply (c : Fin D.numCrossings) (v : μ.Chain) (s : Finset (Fin D.numCrossings))
    (S : Finset (Fin μ.numRows)) :
    μ.wideDown c v s S = if c ∈ s then 0 else koszulSign s c * v (insert c s) S := by
  simp only [LinkMarking.wideDown, LinearMap.pi_apply]
  split
  · rfl
  · rw [LinearMap.smul_apply, LinearMap.proj_apply, Pi.smul_apply, Int.cast_smul_eq_zsmul,
      zsmul_eq_mul, edgeSign_eq]

theorem wideUnit_apply (c : Fin D.numCrossings) (x y : Bool) (v : μ.Chain)
    (s : Finset (Fin D.numCrossings)) (S : Finset (Fin μ.numRows)) :
    wideUnit μ c x y v s S =
      if decide (c ∈ s) = y then wideUnitSign μ c x y s * v (setMem s c x) S else 0 := by
  cases x <;> cases y <;> by_cases h : c ∈ s <;>
    simp [wideUnit, wideUnitSign, wideUp_apply, wideDown_apply, h, setMem,
      Finset.insert_erase, koszulSign_erase_self, ← mul_assoc, koszulSign_mul_self]
  all_goals
    rw [← koszulSign_erase_self (insert c s), Finset.erase_insert h, koszulSign_mul_self, one_mul]

/-- The product of a map of a crossing and maps of two rows. -/
theorem unitTriple_apply (c : Fin D.numCrossings) {r₀ r₁ : Fin μ.numRows} (hne : r₁ ≠ r₀)
    (w w' x₀ y₀ x₁ y₁ : Bool) (v : μ.Chain) (s : Finset (Fin D.numCrossings))
    (S : Finset (Fin μ.numRows)) :
    (wideUnit μ c w w' ∘ₗ rowUnit μ r₀ x₀ y₀ ∘ₗ rowUnit μ r₁ x₁ y₁) v s S =
      if decide (c ∈ s) = w' ∧ decide (r₀ ∈ S) = y₀ ∧ decide (r₁ ∈ S) = y₁ then
        wideUnitSign μ c w w' s * rowUnitSign μ r₀ x₀ y₀ S *
          rowUnitSign μ r₁ x₁ y₁ (setMem S r₀ x₀) *
            v (setMem s c w) (setMem (setMem S r₀ x₀) r₁ x₁)
      else 0 := by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, wideUnit_apply, rowUnit_apply, rowUnit_apply,
    show decide (r₁ ∈ setMem S r₀ x₀) = decide (r₁ ∈ S) from
      decide_eq_decide.2 (by rw [mem_setMem, if_neg hne])]
  split_ifs <;> simp_all [mul_assoc]

end Canon.Bridge.KhovanovRozansky

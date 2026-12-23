/-
Tests for the cube of resolutions of a rank two Frobenius system.
-/
import Canon.Khovanov.RankTwoCube
import Canon.Khovanov.RankTwoFrobenius
import Canon.Khovanov.Basic.Sanity
import Canon.Khovanov.Lee
import Canon.Lemmas.Khovanov.RankTwoSigns

/-!
# Tests for the cube of a rank two Frobenius system

The structure constants are those of the algebra `A`; at `(h, t) = (0, 0)` and `(0, 1)` the matrix
is that of Khovanov and that of Lee; on the curls with one crossing it is the product and the
comultiplication.  The standard signs `(-1) ^ ξ` are a sign assignment of every diagram and every
other sign assignment gives the same matrix up to signs of the basis states.
-/

namespace KhovanovB

namespace RankTwoCubeSanity

open Diagram Diagram.Example BasicSanity

open scoped TensorProduct QuadraticAlgebra

universe u

variable {R : Type u} [CommRing R] (h t : R)

/-- Instance. On every diagram the standard signs, `-1` to the number of crossings before the
changed one that have the 1-smoothing, are a sign assignment. -/
theorem edgeSign_isSignAssignment (D : PD) : IsSignAssignment D edgeSign :=
  ⟨fun _ _ => neg_one_pow_eq_or ℤ _,
    fun s _ _ hne hc hc' => CubeCommutes.edgeSign_antisymm s hne hc hc'⟩

/-- Value. The non-zero structure constants: `X · X = h X + t`, `Δ 1` has `-h` at `1 ⊗ 1`, and
`Δ X` has `t` there; the units have the coefficient `1`. -/
theorem table_values :
    rankTwoMulCoeff h t true true true = h ∧ rankTwoMulCoeff h t true true false = t ∧
      rankTwoMulCoeff h t false true true = 1 ∧ rankTwoMulCoeff h t true false false = 0 ∧
      rankTwoComulCoeff h t false false false = -h ∧ rankTwoComulCoeff h t false true false = 1 ∧
      rankTwoComulCoeff h t false true true = 0 ∧ rankTwoComulCoeff h t true false false = t ∧
      rankTwoComulCoeff h t true true true = 1 ∧ rankTwoComulCoeff h t true true false = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The basis vector of a label in `A`: `1` for `false`, `X` for `true`. -/
def basisVec (a : Bool) : QuadraticAlgebra R t h := if a then ω else 1

/-- Link. The structure constants of the product are the coordinates of the products of the
basis vectors of `A`. -/
theorem mulCoeff_eq (a b c : Bool) :
    rankTwoMulCoeff h t a b c =
      if c then (basisVec h t a * basisVec h t b).im else (basisVec h t a * basisVec h t b).re := by
  cases a <;> cases b <;> cases c <;> simp [rankTwoMulCoeff, basisVec]

/-- Link. The structure constants of the comultiplication are the coordinates of `Δ` on the
basis vectors of `A`. -/
theorem comulCoeff_eq (a : Bool) :
    rankTwoComul h t (basisVec h t a) =
      ∑ b, ∑ c, rankTwoComulCoeff h t a b c • (basisVec h t b ⊗ₜ[R] basisVec h t c) := by
  cases a <;>
    simp [rankTwoComulCoeff, basisVec, rankTwoComul_one, rankTwoComul_omega] <;> module

/-- Give-back. At `h = t = 0` with the standard signs the matrix is that of the Khovanov
differential. -/
theorem incidence_zero_zero (D : PD) (x y : EnhancedState D) :
    rankTwoIncidence (0 : R) 0 D edgeSign (edgeSign_isSignAssignment _) x y = (incidence D
        x y : R) := by
  have hm : ∀ a b c, rankTwoMulCoeff (0 : R) 0 a b c = (mulCoeff a b c : R) := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [rankTwoMulCoeff, mulCoeff]
  have hc : ∀ a b c, rankTwoComulCoeff (0 : R) 0 a b c = (comulCoeff a b c : R) := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [rankTwoComulCoeff, comulCoeff]
  unfold rankTwoIncidence incidence cubeIncidence
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold rankTwoEdgeCoeff edgeIncidence
  split_ifs <;> simp [hm, hc]

/-- Give-back. At `h = 0`, `t = 1` with the standard signs the matrix is that of Lee. -/
theorem incidence_zero_one (D : PD) (x y : EnhancedState D) :
    rankTwoIncidence (0 : R) 1 D edgeSign (edgeSign_isSignAssignment _) x y = (leeIncidence D
        x y : R) := by
  have hm : ∀ a b c, rankTwoMulCoeff (0 : R) 1 a b c = (leeMulCoeff a b c : R) := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [rankTwoMulCoeff, leeMulCoeff]
  have hc : ∀ a b c, rankTwoComulCoeff (0 : R) 1 a b c = (leeComulCoeff a b c : R) := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [rankTwoComulCoeff, leeComulCoeff]
  unfold rankTwoIncidence leeIncidence cubeIncidence
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold rankTwoEdgeCoeff edgeIncidence
  split_ifs <;> simp [hm, hc]

/-- Value. On the curl with one positive crossing the edge merges two circles: `X ⊗ X` goes to
`h X + t`, here with `h = 2`, `t = 3`. -/
theorem incidence_kink (w : EnhancedState kink) :
    rankTwoIncidence (2 : ℤ) 3 kink edgeSign (edgeSign_isSignAssignment _)
        (mk kink (kst false) [kd 0, kd 2] []) w =
      if w = mk kink (kst true) [kd 0] [] then 2
      else if w = mk kink (kst true) [] [] then 3 else 0 := by
  revert w
  decide

/-- Value. On the curl with one negative crossing the edge splits a circle: `1` goes to
`1 ⊗ X + X ⊗ 1 - h`, here with `h = 2`, `t = 3`. -/
theorem incidence_kinkNeg (w : EnhancedState kinkNeg) :
    rankTwoIncidence (2 : ℤ) 3 kinkNeg edgeSign (edgeSign_isSignAssignment _)
        (mk kinkNeg (nst false) [] []) w =
      if w = mk kinkNeg (nst true) [nd 0] [] ∨ w = mk kinkNeg (nst true) [nd 2] [] then 1
      else if w = mk kinkNeg (nst true) [] [] then -2 else 0 := by
  revert w
  decide

/-- Value. The same product on the curl whose darts are numbered from the overcrossing strand. -/
theorem incidence_kinkTurned :
    rankTwoIncidence (2 : ℤ) 3 kinkTurned edgeSign (edgeSign_isSignAssignment _)
        ⟨fun _ => false, fun _ => true⟩ ⟨fun _ => true, fun _ => true⟩ = 2 ∧
      rankTwoIncidence (2 : ℤ) 3 kinkTurned edgeSign (edgeSign_isSignAssignment _)
        ⟨fun _ => false, fun _ => true⟩ ⟨fun _ => true, fun _ => false⟩ = 3 := by
  decide

/-- Value. On the same curl the split of `X` has no part at `1 ⊗ X` or `X ⊗ 1`, although `h` is
not zero: it goes to `X ⊗ X + t`, here with `h = 2`, `t = 3`. -/
theorem incidence_kinkNeg_X (w : EnhancedState kinkNeg) :
    rankTwoIncidence (2 : ℤ) 3 kinkNeg edgeSign (edgeSign_isSignAssignment _)
        (mk kinkNeg (nst false) [nd 0] []) w =
      if w = mk kinkNeg (nst true) [nd 0, nd 2] [] then 1
      else if w = mk kinkNeg (nst true) [] [] then 3 else 0 := by
  revert w
  decide

/-- Instance. The negative of a sign assignment is one, so the signs may all be reversed. -/
theorem isSignAssignment_neg {D : PD} {σ : D.State → D.Crossing → ℤ}
    (hσ : IsSignAssignment D σ) : IsSignAssignment D fun s c => -σ s c :=
  ⟨fun s c => (hσ.1 s c).elim (fun e => Or.inr (by simp [e])) fun e => Or.inl (by simp [e]),
    fun s c c' hne hc hc' => by simpa only [neg_mul_neg] using hσ.2 s c c' hne hc hc'⟩

/-- Non-example. The constant signs `1` are no sign assignment of the Hopf diagram, so they give
no matrix of a cube. -/
theorem not_isSignAssignment_one : ¬ IsSignAssignment hopf fun _ _ => 1 := fun h =>
  absurd (h.2 (fun _ => false) (0 : Fin 2) (1 : Fin 2)
    (show (0 : Fin 2) ≠ 1 by decide) rfl rfl) (by decide)

/-- Property. For every `h`, `t`, every sign assignment and every diagram the square of the
matrix is zero: the faces of the cube commute. -/
theorem incidence_sq (D : PD) {σ : D.State → D.Crossing → ℤ} (hσ : IsSignAssignment D σ)
    (x z : EnhancedState D) :
    ∑ y, rankTwoIncidence h t D σ hσ x y * rankTwoIncidence h t D σ hσ y z = 0 :=
  RankTwo.sum_signedEdgeSum_mul_eq_zero D.isPlanar hσ h t (rankTwoMulCoeff h t)
    (rankTwoComulCoeff h t) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (rankTwoEdgeCoeff h t D)
    (fun _ _ _ => rfl) x z

/-- Property. A homomorphism of rings carries the matrix to that of the images of `h` and `t`. -/
theorem incidence_map {S : Type u} [CommRing S] (φ : R →+* S) (D : PD)
    (σ : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ) (x y : EnhancedState D) :
    φ (rankTwoIncidence h t D σ hσ x y) = rankTwoIncidence (φ h) (φ t) D σ hσ x y := by
  unfold rankTwoIncidence rankTwoEdgeCoeff rankTwoMulCoeff rankTwoComulCoeff
  simp only [map_sum, map_mul, map_intCast, apply_ite φ, map_zero, map_one, map_neg]

/-- Property. The signs enter linearly: reversing all signs negates the matrix. -/
theorem incidence_neg (D : PD) (σ : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ)
    (hσ' : IsSignAssignment D fun s c => -σ s c) (x y : EnhancedState D) :
    rankTwoIncidence h t D (fun s c => -σ s c) hσ' x y = -rankTwoIncidence h t D σ hσ x y := by
  unfold rankTwoIncidence
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  push_cast
  ring

/-- Property. The choice of the signs does not matter: for every sign assignment the matrix is
that of the standard signs conjugated by a diagonal matrix of signs, so the two cubes give
isomorphic complexes. -/
theorem incidence_signs_iso (D : PD) {σ : D.State → D.Crossing → ℤ} (hσ : IsSignAssignment D σ) :
    ∃ η : D.State → ℤ, (∀ s, η s * η s = 1) ∧ ∀ x y : EnhancedState D,
      rankTwoIncidence h t D σ hσ x y =
        (η x.state : R) * rankTwoIncidence h t D edgeSign (edgeSign_isSignAssignment _)
            x y * (η y.state : R) := by
  obtain ⟨η, hη, he⟩ := RankTwo.exists_gauge_edgeSum (K := R) hσ
  refine ⟨η, hη, he (rankTwoEdgeCoeff h t D) fun c x y hne => ?_⟩
  unfold rankTwoEdgeCoeff at hne
  split_ifs at hne with hc h1 h2
  all_goals first
    | exact ⟨hc.1, hc.2.1⟩
    | exact absurd rfl hne

/-- Non-example. With `h` and `t` not zero the matrix is not that of Khovanov: on the curl with
one positive crossing `X ⊗ X` does not go to zero. -/
theorem incidence_kink_ne :
    rankTwoIncidence (2 : ℤ) 3 kink edgeSign (edgeSign_isSignAssignment _)
        (mk kink (kst false) [kd 0, kd 2] [])
        (mk kink (kst true) [] []) ≠
      incidence kink (mk kink (kst false) [kd 0, kd 2] []) (mk kink (kst true) [] []) := by
  decide

end RankTwoCubeSanity

end KhovanovB
